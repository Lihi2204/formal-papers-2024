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

public import PaperLib.Probability.Control.BellmanDuality
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Infinite-Horizon Discounted MDPs: Canonical Bridges, Bellman Operators, and Residuals

This module formalizes the foundational setting of Section 2 (up to Proposition 3) and the residual
and Jacobian operators of Sections 3–4 of Matilde Gargiani, Robin Sieber, Efe Balta, Dominic
Liao-McPherson, and John Lygeros, *Inexact Policy Iteration Methods for Large-Scale Markov Decision
Processes* (`arXiv:2404.06136v1`), directly atop the canonical MDP and row-stochastic matrix
carriers in `PaperLib.Probability.Control.BellmanDuality` and `Mathlib.Analysis.Matrix.Normed`.

## Main declarations

- `Papers.«arxiv-2404.06136».DiscountedMDP`: finite-space infinite-horizon discounted MDP tuple
  `(P, g, R, γ)` with `ProbabilityTheory.IsMDPTransitionKernel P`, `|g(i, a)| ≤ R` (`R > 0`), and
  `γ ∈ (0, 1)`.
- `Papers.«arxiv-2404.06136».DiscountedMDP.policyMatrix`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.policyCostVec`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.policyBellmanOp`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.bellmanOp`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.policyCost`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.optimalCost`: canonical bridges to `P^π`, `g^π`, `T_π`,
  `T`, `V^π`, and `V^*`.
- `Papers.«arxiv-2404.06136».DiscountedMDP.IsGreedyPolicy`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.greedyPolicy`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.IsOptimalPolicy`: deterministic stationary greedy and
  optimal policy predicates and canonical selector.
- `Papers.«arxiv-2404.06136».DiscountedMDP.policyJacobian`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.bellmanResidual`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.policyResidual`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.policyEvalResidual`: policy Jacobian `I - γ P^π` (with
  invertibility and `ℓ_∞` operator-norm bounds `‖I - γ P^π‖ ≤ 1 + γ` and
  `‖(I - γ P^π)⁻¹‖ ≤ (1 - γ)⁻¹`) and Bellman/policy evaluation residuals `r`, `r^π`, and `Φ^π`.
- `Papers.«arxiv-2404.06136».DiscountedMDP.bellmanOp_iterate_mono`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.bellmanOp_not_coord_monotone_fin_two`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.norm_bellmanOp_iterate_sub_le`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.bellmanOp_iterate_add_smul_unitVec`: monotonicity
  (repaired pointwise order monotonicity together with a `Fin 2` regular-MDP counterexample to the
  printed coordinatewise product inequality), `γ`-contractivity in the `ℓ_∞` norm, and
  shift-invariance for `T^k` and `T_π^k`.

## Source correspondence

- `sn-article.tex:223-319` (`\label{eq:cumulative_cost}`, `\label{eq:optimal_cost}`,
  `\label{eq:Bellman_eq_pi}`, `\label{eq:Bellman_eq_pi*}`, `\label{eq:Tpi_operator}`,
  `\label{eq:T_operator}`, `\label{eq: linear_system_PE}`): `DiscountedMDP`, `policyMatrix`,
  `policyCostVec`, `policyBellmanOp`, `bellmanOp`, `policyCost`, `optimalCost`, `IsGreedyPolicy`,
  `greedyPolicy`, `IsOptimalPolicy`, `policyJacobian`, `policyJacobian_mulVec_policyCost`.
- `sn-article.tex:261-266` (`\label{prop: monotonicity}`): `policyBellmanOp_iterate_mono`,
  `bellmanOp_iterate_mono`, `bellmanOp_iterate_sub_mul_nonneg_of_le_or_ge`,
  `bellmanOp_not_coord_monotone_fin_two`.
- `sn-article.tex:268-273` (`\label{prop: gamma_contractivity}`):
  `norm_policyBellmanOp_iterate_sub_le`, `norm_bellmanOp_iterate_sub_le`.
- `sn-article.tex:275-281` (`\label{prop: shift_invariance}`): `unitVec`,
  `policyBellmanOp_iterate_add_smul_unitVec`, `bellmanOp_iterate_add_smul_unitVec`.
- `sn-article.tex:589-609`, `sn-article.tex:1015` (`\label{eq: bellman_residual_function}`):
  `bellmanResidual`, `policyResidual`, `policyEvalResidual`, `linfty_opNorm_policyJacobian_inv_le`,
  `norm_bellmanResidual_sub_le`.

## Formalization notes

- Proposition 1 (`\label{prop: monotonicity}`, `sn-article.tex:261-266`) writes the coordinatewise
  product inequality `((T^k V)(i) - (T^k V')(i)) (V(i) - V'(i)) ≥ 0` for arbitrary `V, V'`. For
  `|\mathcal{S}| ≥ 2` and `k ≥ 1`, incomparable vectors `V, V'` violate this inequality on a
  regular MDP (`bellmanOp_not_coord_monotone_fin_two`). The standard Bellman monotonicity property
  cited from Bertsekas (2012, Ch. 1) and used throughout the paper (`sn-article.tex:441, 921`) is
  pointwise order monotonicity `V ≤ V' → T^k V ≤ T^k V'` (`bellmanOp_iterate_mono`), under which
  the coordinatewise product inequality holds whenever `V ≤ V' ∨ V' ≤ V`
  (`bellmanOp_iterate_sub_mul_nonneg_of_le_or_ge`).
-/

@[expose] public section

namespace Papers.arxiv_2404_06136

open Finset Matrix ProbabilityTheory
open scoped BigOperators NNReal Matrix.Norms.Operator

/-! ### Finite-Space Infinite-Horizon Discounted MDP Structure and Canonical Bridges -/

/-- A finite-space infinite-horizon discounted Markov decision process
`(\mathcal{S}, \mathcal{A}, P, g, \gamma)` with row-stochastic transition kernel `P`, stage-cost
function `g : S → A → ℝ` bounded in `[-R, R]` (`R > 0`), and discount factor `γ ∈ (0, 1)`. -/
@[ext]
structure DiscountedMDP (S A : Type*) [Fintype S] [Fintype A] where
  /-- Transition probability kernel `P(i, a, j)` of moving from state `i` to `j` under `a`. -/
  P : S → A → S → ℝ
  /-- Stage-cost function `g(i, a) ∈ [-R, R]`. -/
  g : S → A → ℝ
  /-- Positive bound `R > 0` on stage-cost magnitudes. -/
  R : ℝ
  /-- Discount factor `γ ∈ (0, 1)`. -/
  γ : ℝ
  /-- Row-stochasticity of `P(·, a, ·)` for every action `a`. -/
  isKernel : IsMDPTransitionKernel P
  /-- Uniform stage-cost bound `|g(i, a)| ≤ R`. -/
  cost_le : ∀ i a, |g i a| ≤ R
  /-- Positivity `0 < R` of the stage-cost bound. -/
  R_pos : 0 < R
  /-- Positivity `0 < γ` of the discount factor. -/
  γ_pos : 0 < γ
  /-- Contraction bound `γ < 1` of the discount factor. -/
  γ_lt_one : γ < 1

namespace DiscountedMDP

/-- The unit vector `e : S → ℝ` taking value `1` identically on `S`. -/
def unitVec {S : Type*} : S → ℝ := fun _ ↦ 1

lemma unitVec_def {S : Type*} : unitVec (S := S) = fun _ ↦ 1 := rfl

@[simp, grind =]
lemma unitVec_apply {S : Type*} (i : S) : unitVec i = 1 := rfl

section BasicAPI
variable {S A : Type*} [Fintype S] [Fintype A] (M : DiscountedMDP S A)

lemma γ_nonneg : 0 ≤ M.γ := M.γ_pos.le

lemma one_sub_γ_pos : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one

lemma one_sub_γ_ne_zero : 1 - M.γ ≠ 0 := M.one_sub_γ_pos.ne'

lemma one_add_γ_pos : 0 < 1 + M.γ := by linarith [M.γ_pos]

lemma R_nonneg : 0 ≤ M.R := M.R_pos.le

lemma P_nonneg (i : S) (a : A) (j : S) : 0 ≤ M.P i a j := M.isKernel.nonneg i a j

lemma P_sum_eq_one (i : S) (a : A) : ∑ j : S, M.P i a j = 1 := M.isKernel.sum_eq_one i a

/-- Transition probability matrix `P^π ∈ ℝ^{S × S}` associated with a deterministic stationary
policy `π : S → A`, defined via canonical `ProbabilityTheory.mdpPolicyTransitionMatrix`. -/
noncomputable def policyMatrix (π : S → A) : Matrix S S ℝ :=
  mdpPolicyTransitionMatrix M.P (deterministicPolicyMatrix π)

lemma policyMatrix_def (π : S → A) :
    M.policyMatrix π = mdpPolicyTransitionMatrix M.P (deterministicPolicyMatrix π) := rfl

@[simp, grind =]
lemma policyMatrix_apply (π : S → A) (i j : S) : M.policyMatrix π i j = M.P i (π i) j :=
  mdpPolicyTransitionMatrix_deterministicPolicyMatrix M.P π i j

lemma isStochasticMatrix_policyMatrix (π : S → A) : IsStochasticMatrix (M.policyMatrix π) :=
  isStochasticMatrix_mdpPolicyTransitionMatrix M.isKernel
    (isStochasticMatrix_deterministicPolicyMatrix π)

lemma policyMatrix_mem_rowStochastic [DecidableEq S] (π : S → A) :
    M.policyMatrix π ∈ Matrix.rowStochastic ℝ S :=
  mdpPolicyTransitionMatrix_mem_rowStochastic M.isKernel
    (isStochasticMatrix_deterministicPolicyMatrix π)

lemma policyMatrix_nonneg (π : S → A) (i j : S) : 0 ≤ M.policyMatrix π i j := by
  rw [policyMatrix_apply]
  exact M.P_nonneg i (π i) j

lemma policyMatrix_row_sum (π : S → A) (i : S) : ∑ j : S, M.policyMatrix π i j = 1 := by
  simp_rw [policyMatrix_apply]
  exact M.P_sum_eq_one i (π i)

@[simp]
lemma policyMatrix_mulVec_unitVec (π : S → A) : M.policyMatrix π *ᵥ unitVec = unitVec := by
  ext i
  simp [mulVec, dotProduct, M.P_sum_eq_one i (π i)]

/-- Stage-cost vector `g^π : S → ℝ` associated with a deterministic policy `π : S → A`, defined via
canonical `ProbabilityTheory.mdpPolicyCost`. -/
noncomputable def policyCostVec (π : S → A) : S → ℝ :=
  mdpPolicyCost M.g (deterministicPolicyMatrix π)

lemma policyCostVec_def (π : S → A) :
    M.policyCostVec π = mdpPolicyCost M.g (deterministicPolicyMatrix π) := rfl

@[simp, grind =]
lemma policyCostVec_apply (π : S → A) (i : S) : M.policyCostVec π i = M.g i (π i) :=
  mdpPolicyCost_deterministicPolicyMatrix M.g π i

/-- Every deterministic policy cost vector satisfies `‖g^π‖_∞ ≤ R`. -/
theorem norm_policyCostVec_le (π : S → A) : ‖M.policyCostVec π‖ ≤ M.R := by
  rw [pi_norm_le_iff_of_nonneg M.R_nonneg]
  intro i
  rw [Real.norm_eq_abs, policyCostVec_apply]
  exact M.cost_le i (π i)

/-- Bellman operator `T_π : (S → ℝ) → (S → ℝ)` associated with deterministic policy `π : S → A`,
defined via canonical `ProbabilityTheory.mdpPolicyBellmanOp`. -/
noncomputable def policyBellmanOp (π : S → A) (V : S → ℝ) : S → ℝ :=
  mdpPolicyBellmanOp M.P M.g M.γ (deterministicPolicyMatrix π) V

lemma policyBellmanOp_def (π : S → A) (V : S → ℝ) :
    M.policyBellmanOp π V = mdpPolicyBellmanOp M.P M.g M.γ (deterministicPolicyMatrix π) V := rfl

@[simp, grind =]
lemma policyBellmanOp_apply (π : S → A) (V : S → ℝ) (i : S) :
    M.policyBellmanOp π V i = M.g i (π i) + M.γ * ∑ j : S, M.P i (π i) j * V j := by
  rw [policyBellmanOp_def, mdpPolicyBellmanOp_apply, mdpPolicyCost_deterministicPolicyMatrix]
  simp_rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix]

/-- Matrix-vector form `T_π V = g^π + γ P^π V` of the policy Bellman operator. -/
theorem policyBellmanOp_eq_add_smul_mulVec (π : S → A) (V : S → ℝ) :
    M.policyBellmanOp π V = M.policyCostVec π + M.γ • (M.policyMatrix π *ᵥ V) := by
  ext i
  simp [policyBellmanOp_apply, mulVec, dotProduct]

/-- Infinite-horizon cumulative discounted cost `V^π : S → ℝ` under policy `π : S → A`, defined via
canonical `ProbabilityTheory.mdpPolicyValue`. -/
noncomputable def policyCost (π : S → A) : S → ℝ :=
  mdpPolicyValue M.P M.g M.γ (deterministicPolicyMatrix π)

lemma policyCost_def (π : S → A) :
    M.policyCost π = mdpPolicyValue M.P M.g M.γ (deterministicPolicyMatrix π) := rfl

/-- Bellman fixed-point equation `T_π V^π = V^π`. -/
@[simp]
theorem policyBellmanOp_policyCost (π : S → A) :
    M.policyBellmanOp π (M.policyCost π) = M.policyCost π :=
  mdpPolicyBellmanOp_mdpPolicyValue M.isKernel M.g M.γ_nonneg M.γ_lt_one
    (isStochasticMatrix_deterministicPolicyMatrix π)

/-- Uniqueness of `V^π` as the fixed point of `T_π`. -/
theorem eq_policyCost_of_fixedPt (π : S → A) {V : S → ℝ} (hV : M.policyBellmanOp π V = V) :
    V = M.policyCost π :=
  eq_mdpPolicyValue_of_fixedPt M.isKernel M.g M.γ_nonneg M.γ_lt_one
    (isStochasticMatrix_deterministicPolicyMatrix π) hV

/-- Optimal Bellman operator `T : (S → ℝ) → (S → ℝ)` minimizing one-step expected discounted cost
over all actions, defined via `ProbabilityTheory.mdpBellmanValueOp`. -/
noncomputable def bellmanOp [Nonempty A] (V : S → ℝ) : S → ℝ :=
  mdpBellmanValueOp M.P M.g M.γ V

lemma bellmanOp_def [Nonempty A] (V : S → ℝ) : M.bellmanOp V = mdpBellmanValueOp M.P M.g M.γ V :=
  rfl

@[simp, grind =]
lemma bellmanOp_apply [Nonempty A] (V : S → ℝ) (i : S) :
    M.bellmanOp V i =
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ M.g i a + M.γ * ∑ j : S, M.P i a j * V j) :=
  mdpBellmanValueOp_apply M.P M.g M.γ V i

lemma bellmanOp_le_action [Nonempty A] (V : S → ℝ) (i : S) (a : A) :
    M.bellmanOp V i ≤ M.g i a + M.γ * ∑ j : S, M.P i a j * V j := by
  rw [bellmanOp_apply]
  exact Finset.inf'_le _ (Finset.mem_univ a)

lemma le_bellmanOp_iff [Nonempty A] {W V : S → ℝ} :
    W ≤ M.bellmanOp V ↔ ∀ i a, W i ≤ M.g i a + M.γ * ∑ j : S, M.P i a j * V j := by
  constructor
  · intro h i a
    exact (h i).trans (M.bellmanOp_le_action V i a)
  · intro h i
    rw [bellmanOp_apply]
    exact Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ h i a

/-- For every deterministic policy `π`, `T V ≤ T_π V` pointwise. -/
theorem bellmanOp_le_policyBellmanOp [Nonempty A] (π : S → A) (V : S → ℝ) :
    M.bellmanOp V ≤ M.policyBellmanOp π V := by
  intro i
  rw [policyBellmanOp_apply]
  exact M.bellmanOp_le_action V i (π i)

/-- Optimal infinite-horizon discounted cost `V^* : S → ℝ`, defined via canonical
`ProbabilityTheory.mdpOptimalValue`. -/
noncomputable def optimalCost [Nonempty A] : S → ℝ :=
  mdpOptimalValue M.P M.g M.γ

lemma optimalCost_def [Nonempty A] : M.optimalCost = mdpOptimalValue M.P M.g M.γ := rfl

/-- Optimal Bellman fixed-point equation `T V^* = V^*`. -/
@[simp]
theorem bellmanOp_optimalCost [Nonempty A] : M.bellmanOp M.optimalCost = M.optimalCost :=
  mdpBellmanValueOp_mdpOptimalValue M.isKernel M.g M.γ_nonneg M.γ_lt_one

/-- Uniqueness of `V^*` as the fixed point of `T`. -/
theorem eq_optimalCost_of_fixedPt [Nonempty A] {V : S → ℝ} (hV : M.bellmanOp V = V) :
    V = M.optimalCost :=
  eq_mdpOptimalValue_of_fixedPt M.isKernel M.g M.γ_nonneg M.γ_lt_one hV

/-- Pointwise optimality `V^* ≤ V^π` over all deterministic stationary policies `π`. -/
theorem optimalCost_le_policyCost [Nonempty A] (π : S → A) : M.optimalCost ≤ M.policyCost π :=
  fun i ↦ mdpOptimalValue_le_mdpPolicyValue M.isKernel M.g M.γ_nonneg M.γ_lt_one
    (isStochasticMatrix_deterministicPolicyMatrix π) i

/-! ### Greedy and Optimal Policies -/

/-- A deterministic policy `π : S → A` is greedy with respect to `V : S → ℝ` if `T_π V = T V`. -/
def IsGreedyPolicy [Nonempty A] (V : S → ℝ) (π : S → A) : Prop :=
  M.policyBellmanOp π V = M.bellmanOp V

lemma isGreedyPolicy_def [Nonempty A] (V : S → ℝ) (π : S → A) :
    M.IsGreedyPolicy V π = (M.policyBellmanOp π V = M.bellmanOp V) := rfl

@[simp, grind =]
lemma isGreedyPolicy_iff [Nonempty A] {V : S → ℝ} {π : S → A} :
    M.IsGreedyPolicy V π ↔ M.policyBellmanOp π V = M.bellmanOp V := Iff.rfl

/-- Statewise argmin characterization of `IsGreedyPolicy`. -/
theorem isGreedyPolicy_iff_forall [Nonempty A] {V : S → ℝ} {π : S → A} :
    M.IsGreedyPolicy V π ↔
      ∀ i a, M.g i (π i) + M.γ * ∑ j : S, M.P i (π i) j * V j ≤
        M.g i a + M.γ * ∑ j : S, M.P i a j * V j := by
  rw [isGreedyPolicy_iff, funext_iff]
  refine ⟨fun h i a ↦ ?_, fun h i ↦ le_antisymm ?_ (M.bellmanOp_le_policyBellmanOp π V i)⟩
  · rw [← M.policyBellmanOp_apply π V i, h i]
    exact M.bellmanOp_le_action V i a
  · rw [policyBellmanOp_apply, bellmanOp_apply]
    exact Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ h i a

/-- Canonical greedy-policy selector choosing a minimizing action at each state. -/
noncomputable def greedyPolicy [Nonempty A] (V : S → ℝ) : S → A :=
  fun i ↦ (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a ↦ M.g i a + M.γ * ∑ j : S, M.P i a j * V j)).choose

lemma greedyPolicy_def [Nonempty A] (V : S → ℝ) :
    M.greedyPolicy V = fun i ↦ (Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a ↦ M.g i a + M.γ * ∑ j : S, M.P i a j * V j)).choose := rfl

/-- `M.greedyPolicy V` is always greedy with respect to `V`. -/
theorem isGreedyPolicy_greedyPolicy [Nonempty A] (V : S → ℝ) :
    M.IsGreedyPolicy V (M.greedyPolicy V) := by
  rw [isGreedyPolicy_iff]
  ext i
  rw [policyBellmanOp_apply, bellmanOp_apply]
  exact (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a ↦ M.g i a + M.γ * ∑ j : S, M.P i a j * V j)).choose_spec.2.symm

/-- Evaluating `T_π` at `π = M.greedyPolicy V` yields `T V`. -/
@[simp]
theorem policyBellmanOp_greedyPolicy [Nonempty A] (V : S → ℝ) :
    M.policyBellmanOp (M.greedyPolicy V) V = M.bellmanOp V :=
  (M.isGreedyPolicy_iff).mp (M.isGreedyPolicy_greedyPolicy V)

/-- For every value vector `V`, there exists at least one greedy deterministic policy. -/
theorem exists_isGreedyPolicy [Nonempty A] (V : S → ℝ) : ∃ π : S → A, M.IsGreedyPolicy V π :=
  ⟨M.greedyPolicy V, M.isGreedyPolicy_greedyPolicy V⟩

/-- Pointwise characterization `IsLeast { (T_π V)(i) | π ∈ Π } ((T V)(i))` over deterministic
policies `π : S → A`. -/
theorem isLeast_policyBellmanOp [Nonempty A] (V : S → ℝ) (i : S) :
    IsLeast (Set.range fun π : S → A ↦ M.policyBellmanOp π V i) (M.bellmanOp V i) := by
  refine ⟨⟨M.greedyPolicy V, ?_⟩, ?_⟩
  · exact congr_fun (M.isGreedyPolicy_greedyPolicy V) i
  · rintro _ ⟨π, rfl⟩
    exact M.bellmanOp_le_policyBellmanOp π V i

/-- A deterministic policy `π : S → A` is optimal if `V^π = V^*`. -/
def IsOptimalPolicy [Nonempty A] (π : S → A) : Prop :=
  M.policyCost π = M.optimalCost

lemma isOptimalPolicy_def [Nonempty A] (π : S → A) :
    M.IsOptimalPolicy π = (M.policyCost π = M.optimalCost) := rfl

@[simp, grind =]
lemma isOptimalPolicy_iff [Nonempty A] {π : S → A} :
    M.IsOptimalPolicy π ↔ M.policyCost π = M.optimalCost := Iff.rfl

/-- A deterministic policy `π` is optimal if and only if it is greedy at `V^*`. -/
theorem isOptimalPolicy_iff_isGreedyPolicy_optimalCost [Nonempty A] {π : S → A} :
    M.IsOptimalPolicy π ↔ M.IsGreedyPolicy M.optimalCost π := by
  rw [isOptimalPolicy_iff, isGreedyPolicy_iff]
  constructor
  · intro h
    rw [← h, M.policyBellmanOp_policyCost, h, M.bellmanOp_optimalCost]
  · intro h
    symm
    apply M.eq_policyCost_of_fixedPt
    rw [h, M.bellmanOp_optimalCost]

/-- Existence of a deterministic stationary optimal policy. -/
theorem exists_isOptimalPolicy [Nonempty A] : ∃ π : S → A, M.IsOptimalPolicy π :=
  ⟨M.greedyPolicy M.optimalCost,
    M.isOptimalPolicy_iff_isGreedyPolicy_optimalCost.mpr (M.isGreedyPolicy_greedyPolicy _)⟩

/-- Pointwise characterization `IsLeast { V^π(i) | π ∈ Π } (V^*(i))`. -/
theorem isLeast_policyCost [Nonempty A] (i : S) :
    IsLeast (Set.range fun π : S → A ↦ M.policyCost π i) (M.optimalCost i) := by
  obtain ⟨π₀, hπ₀⟩ := M.exists_isOptimalPolicy
  refine ⟨⟨π₀, congr_fun hπ₀ i⟩, ?_⟩
  rintro _ ⟨π, rfl⟩
  exact M.optimalCost_le_policyCost π i

/-! ### Monotonicity, `γ`-Contractivity, and Shift-Invariance -/

/-- Pointwise monotonicity of `T_π`: `V ≤ V' → T_π V ≤ T_π V'`. -/
theorem policyBellmanOp_mono (π : S → A) : Monotone (M.policyBellmanOp π) := by
  intro V V' hVV' i
  simp only [policyBellmanOp_apply]
  have hsum : ∑ j : S, M.P i (π i) j * V j ≤ ∑ j : S, M.P i (π i) j * V' j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hVV' j) (M.P_nonneg i (π i) j)
  linarith [mul_le_mul_of_nonneg_left hsum M.γ_nonneg]

/-- Pointwise monotonicity of `T`: `V ≤ V' → T V ≤ T V'`. -/
theorem bellmanOp_mono [Nonempty A] : Monotone M.bellmanOp := by
  intro V V' hVV'
  rw [le_bellmanOp_iff]
  intro i a
  have hsum : ∑ j : S, M.P i a j * V j ≤ ∑ j : S, M.P i a j * V' j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hVV' j) (M.P_nonneg i a j)
  linarith [M.bellmanOp_le_action V i a, mul_le_mul_of_nonneg_left hsum M.γ_nonneg]

/-- Iterated pointwise monotonicity `V ≤ V' → T_π^k V ≤ T_π^k V'` for all `k ≥ 0`. -/
theorem policyBellmanOp_iterate_mono (π : S → A) (k : ℕ) : Monotone ((M.policyBellmanOp π)^[k]) :=
  (M.policyBellmanOp_mono π).iterate k

/-- Iterated pointwise monotonicity `V ≤ V' → T^k V ≤ T^k V'` for all `k ≥ 0`. -/
theorem bellmanOp_iterate_mono [Nonempty A] (k : ℕ) : Monotone (M.bellmanOp^[k]) :=
  M.bellmanOp_mono.iterate k

/-- Whenever `V ≤ V'` or `V' ≤ V`, `((T^k V)(i) - (T^k V')(i)) * (V(i) - V'(i)) ≥ 0` holds for
every `i ∈ S` and `k ≥ 0`. -/
theorem bellmanOp_iterate_sub_mul_nonneg_of_le_or_ge [Nonempty A] {V V' : S → ℝ}
    (h : V ≤ V' ∨ V' ≤ V) (k : ℕ) (i : S) :
    0 ≤ (M.bellmanOp^[k] V i - M.bellmanOp^[k] V' i) * (V i - V' i) := by
  rcases h with hle | hge
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (M.bellmanOp_iterate_mono k hle i)) (sub_nonpos.mpr (hle i))
  · exact mul_nonneg
      (sub_nonneg.mpr (M.bellmanOp_iterate_mono k hge i)) (sub_nonneg.mpr (hge i))

/-- Iterated `γ`-contractivity of `T_π`: `‖T_π^k V - T_π^k V'‖_∞ ≤ γ^k ‖V - V'‖_∞` for all
`k ≥ 0`. -/
theorem norm_policyBellmanOp_iterate_sub_le (π : S → A) (V V' : S → ℝ) (k : ℕ) :
    ‖(M.policyBellmanOp π)^[k] V - (M.policyBellmanOp π)^[k] V'‖ ≤ M.γ ^ k * ‖V - V'‖ := by
  let c : ℝ≥0 := ⟨M.γ, M.γ_nonneg⟩
  have hcontr : ContractingWith c (M.policyBellmanOp π) :=
    contractingWith_mdpPolicyBellmanOp M.isKernel M.g M.γ_nonneg M.γ_lt_one
      (isStochasticMatrix_deterministicPolicyMatrix π)
  have hlip := (hcontr.toLipschitzWith.iterate k).dist_le_mul V V'
  have hc : ((c ^ k : ℝ≥0) : ℝ) = M.γ ^ k := NNReal.coe_pow c k
  rwa [dist_eq_norm, dist_eq_norm, hc] at hlip

/-- Iterated `γ`-contractivity of `T`: `‖T^k V - T^k V'‖_∞ ≤ γ^k ‖V - V'‖_∞` for all `k ≥ 0`. -/
theorem norm_bellmanOp_iterate_sub_le [Nonempty A] (V V' : S → ℝ) (k : ℕ) :
    ‖M.bellmanOp^[k] V - M.bellmanOp^[k] V'‖ ≤ M.γ ^ k * ‖V - V'‖ := by
  let c : ℝ≥0 := ⟨M.γ, M.γ_nonneg⟩
  have hcontr : ContractingWith c M.bellmanOp :=
    contractingWith_mdpBellmanValueOp M.isKernel M.g M.γ_nonneg M.γ_lt_one
  have hlip := (hcontr.toLipschitzWith.iterate k).dist_le_mul V V'
  have hc : ((c ^ k : ℝ≥0) : ℝ) = M.γ ^ k := NNReal.coe_pow c k
  rwa [dist_eq_norm, dist_eq_norm, hc] at hlip

lemma norm_policyBellmanOp_sub_le (π : S → A) (V V' : S → ℝ) :
    ‖M.policyBellmanOp π V - M.policyBellmanOp π V'‖ ≤ M.γ * ‖V - V'‖ := by
  simpa using M.norm_policyBellmanOp_iterate_sub_le π V V' 1

lemma norm_bellmanOp_sub_le [Nonempty A] (V V' : S → ℝ) :
    ‖M.bellmanOp V - M.bellmanOp V'‖ ≤ M.γ * ‖V - V'‖ := by
  simpa using M.norm_bellmanOp_iterate_sub_le V V' 1

/-- Superharmonic bound `T_π V ≤ V → V^π ≤ V` via contraction iteration of `T_π`. -/
theorem policyCost_le_of_policyBellmanOp_le (π : S → A) {V : S → ℝ}
    (hV : M.policyBellmanOp π V ≤ V) : M.policyCost π ≤ V := by
  have hcontr : ContractingWith ⟨M.γ, M.γ_nonneg⟩ (M.policyBellmanOp π) :=
    contractingWith_mdpPolicyBellmanOp M.isKernel M.g M.γ_nonneg M.γ_lt_one
      (isStochasticMatrix_deterministicPolicyMatrix π)
  have htend := hcontr.tendsto_iterate_fixedPoint V
  have hfp : hcontr.fixedPoint (M.policyBellmanOp π) = M.policyCost π :=
    M.eq_policyCost_of_fixedPt π (Function.IsFixedPt.eq hcontr.fixedPoint_isFixedPt)
  rw [hfp] at htend
  have hiter : ∀ k : ℕ, (M.policyBellmanOp π)^[k] V ≤ V := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (M.policyBellmanOp_mono π ih).trans hV
  intro i
  exact le_of_tendsto (tendsto_pi_nhds.mp htend i) (Filter.Eventually.of_forall fun k ↦ hiter k i)

/-- Subharmonic bound `V ≤ T_π V → V ≤ V^π`. -/
theorem le_policyCost_of_le_policyBellmanOp (π : S → A) {V : S → ℝ}
    (hV : V ≤ M.policyBellmanOp π V) : V ≤ M.policyCost π := by
  have hcontr : ContractingWith ⟨M.γ, M.γ_nonneg⟩ (M.policyBellmanOp π) :=
    contractingWith_mdpPolicyBellmanOp M.isKernel M.g M.γ_nonneg M.γ_lt_one
      (isStochasticMatrix_deterministicPolicyMatrix π)
  have htend := hcontr.tendsto_iterate_fixedPoint V
  have hfp : hcontr.fixedPoint (M.policyBellmanOp π) = M.policyCost π :=
    M.eq_policyCost_of_fixedPt π (Function.IsFixedPt.eq hcontr.fixedPoint_isFixedPt)
  rw [hfp] at htend
  have hiter : ∀ k : ℕ, V ≤ (M.policyBellmanOp π)^[k] V := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hV.trans (M.policyBellmanOp_mono π ih)
  intro i
  exact ge_of_tendsto (tendsto_pi_nhds.mp htend i) (Filter.Eventually.of_forall fun k ↦ hiter k i)

/-- Superharmonic bound `T V ≤ V → V^* ≤ V` for the optimal Bellman operator. -/
theorem optimalCost_le_of_bellmanOp_le [Nonempty A] {V : S → ℝ} (hV : M.bellmanOp V ≤ V) :
    M.optimalCost ≤ V := by
  have hcontr : ContractingWith ⟨M.γ, M.γ_nonneg⟩ M.bellmanOp :=
    contractingWith_mdpBellmanValueOp M.isKernel M.g M.γ_nonneg M.γ_lt_one
  have htend := hcontr.tendsto_iterate_fixedPoint V
  have hfp : hcontr.fixedPoint M.bellmanOp = M.optimalCost :=
    M.eq_optimalCost_of_fixedPt (Function.IsFixedPt.eq hcontr.fixedPoint_isFixedPt)
  rw [hfp] at htend
  have hiter : ∀ k : ℕ, M.bellmanOp^[k] V ≤ V := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (M.bellmanOp_mono ih).trans hV
  intro i
  exact le_of_tendsto (tendsto_pi_nhds.mp htend i) (Filter.Eventually.of_forall fun k ↦ hiter k i)

/-- One-step shift-invariance `T_π (V + r • e) = T_π V + (γ * r) • e`. -/
theorem policyBellmanOp_add_smul_unitVec (π : S → A) (V : S → ℝ) (r : ℝ) :
    M.policyBellmanOp π (V + r • unitVec) = M.policyBellmanOp π V + (M.γ * r) • unitVec := by
  ext i
  simp only [policyBellmanOp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply,
    mul_one, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M.P_sum_eq_one i (π i), one_mul]
  ring

/-- One-step shift-invariance `T (V + r • e) = T V + (γ * r) • e`. -/
theorem bellmanOp_add_smul_unitVec [Nonempty A] (V : S → ℝ) (r : ℝ) :
    M.bellmanOp (V + r • unitVec) = M.bellmanOp V + (M.γ * r) • unitVec := by
  ext i
  apply le_antisymm
  · obtain ⟨π, hπ⟩ := M.exists_isGreedyPolicy V
    have hle := M.bellmanOp_le_policyBellmanOp π (V + r • unitVec) i
    have heq := congr_fun (M.policyBellmanOp_add_smul_unitVec π V r) i
    rw [(M.isGreedyPolicy_iff).mp hπ] at heq
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, mul_one] at heq ⊢
    linarith
  · obtain ⟨π, hπ⟩ := M.exists_isGreedyPolicy (V + r • unitVec)
    have hle := M.bellmanOp_le_policyBellmanOp π V i
    have heq := congr_fun (M.policyBellmanOp_add_smul_unitVec π V r) i
    rw [(M.isGreedyPolicy_iff).mp hπ] at heq
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, mul_one] at heq ⊢
    linarith

/-- Iterated shift-invariance of `T_π`: `T_π^k (V + r • e) = T_π^k V + (γ^k * r) • e` for all
`k ≥ 0`. -/
theorem policyBellmanOp_iterate_add_smul_unitVec (π : S → A) (V : S → ℝ) (r : ℝ) (k : ℕ) :
    (M.policyBellmanOp π)^[k] (V + r • unitVec) =
      (M.policyBellmanOp π)^[k] V + (M.γ ^ k * r) • unitVec := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      M.policyBellmanOp_add_smul_unitVec]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, mul_one]
    ring

/-- Iterated shift-invariance of `T`: for all `V : S → ℝ`, `r ∈ ℝ`, and `k ≥ 0`,
`T^k (V + r • e) = T^k V + (γ^k * r) • e`. -/
theorem bellmanOp_iterate_add_smul_unitVec [Nonempty A] (V : S → ℝ) (r : ℝ) (k : ℕ) :
    M.bellmanOp^[k] (V + r • unitVec) = M.bellmanOp^[k] V + (M.γ ^ k * r) • unitVec := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      M.bellmanOp_add_smul_unitVec]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, mul_one]
    ring

/-- Shift-invariance of greedy policies: `π` is greedy at `V + r • e` iff `π` is greedy at `V`. -/
theorem isGreedyPolicy_add_smul_unitVec_iff [Nonempty A] (V : S → ℝ) (r : ℝ) (π : S → A) :
    M.IsGreedyPolicy (V + r • unitVec) π ↔ M.IsGreedyPolicy V π := by
  rw [isGreedyPolicy_iff, isGreedyPolicy_iff, M.policyBellmanOp_add_smul_unitVec,
    M.bellmanOp_add_smul_unitVec, add_left_inj]

/-- Uniform bound `‖V^π‖_∞ ≤ R / (1 - γ)` on policy value vectors. -/
theorem norm_policyCost_le (π : S → A) : ‖M.policyCost π‖ ≤ M.R / (1 - M.γ) := by
  have h0 : M.policyBellmanOp π 0 = M.policyCostVec π := by
    ext i; simp [policyBellmanOp_apply]
  have h2 : ‖M.policyCost π‖ ≤
      ‖M.policyBellmanOp π 0‖ + ‖M.policyBellmanOp π (M.policyCost π) - M.policyBellmanOp π 0‖ := by
    calc
      ‖M.policyCost π‖ = ‖M.policyBellmanOp π (M.policyCost π)‖ := by
        rw [M.policyBellmanOp_policyCost]
      _ ≤ ‖M.policyBellmanOp π 0‖ +
            ‖M.policyBellmanOp π (M.policyCost π) - M.policyBellmanOp π 0‖ :=
        norm_le_insert' _ _
  have h3 : ‖M.policyBellmanOp π (M.policyCost π) - M.policyBellmanOp π 0‖ ≤
      M.γ * ‖M.policyCost π‖ := by
    simpa using M.norm_policyBellmanOp_sub_le π (M.policyCost π) 0
  have hcost : ‖M.policyBellmanOp π 0‖ ≤ M.R := by
    rw [h0]; exact M.norm_policyCostVec_le π
  rw [le_div_iff₀ M.one_sub_γ_pos]
  linarith

/-- Uniform bound `‖V^*‖_∞ ≤ R / (1 - γ)` on the optimal cost vector. -/
theorem norm_optimalCost_le [Nonempty A] : ‖M.optimalCost‖ ≤ M.R / (1 - M.γ) := by
  obtain ⟨π, hπ⟩ := M.exists_isOptimalPolicy
  rw [← (M.isOptimalPolicy_iff).mp hπ]
  exact M.norm_policyCost_le π

/-! ### Bellman Residuals (Without `DecidableEq S`) -/

/-- Policy Bellman residual `r^π(V) = V - T_π V`. -/
noncomputable def policyResidual (π : S → A) (V : S → ℝ) : S → ℝ :=
  V - M.policyBellmanOp π V

lemma policyResidual_def (π : S → A) (V : S → ℝ) :
    M.policyResidual π V = V - M.policyBellmanOp π V := rfl

/-- The policy Bellman residual vanishes at `V^π`. -/
@[simp]
theorem policyResidual_policyCost (π : S → A) : M.policyResidual π (M.policyCost π) = 0 := by
  rw [policyResidual_def, M.policyBellmanOp_policyCost, sub_self]

/-- Bellman residual function `r(V) = V - T V`. -/
noncomputable def bellmanResidual [Nonempty A] (V : S → ℝ) : S → ℝ :=
  V - M.bellmanOp V

lemma bellmanResidual_def [Nonempty A] (V : S → ℝ) : M.bellmanResidual V = V - M.bellmanOp V := rfl

/-- The Bellman residual vanishes at `V^*`. -/
@[simp]
theorem bellmanResidual_optimalCost [Nonempty A] : M.bellmanResidual M.optimalCost = 0 := by
  rw [bellmanResidual_def, M.bellmanOp_optimalCost, sub_self]

/-- `r(V) = 0` if and only if `V = V^*`. -/
theorem bellmanResidual_eq_zero_iff [Nonempty A] {V : S → ℝ} :
    M.bellmanResidual V = 0 ↔ V = M.optimalCost := by
  rw [bellmanResidual_def, sub_eq_zero]
  exact ⟨fun h ↦ M.eq_optimalCost_of_fixedPt h.symm, fun h ↦ by rw [h, M.bellmanOp_optimalCost]⟩

/-- Global `(1 + γ)`-Lipschitz continuity of `r` in the `ℓ_∞` norm. -/
theorem norm_bellmanResidual_sub_le [Nonempty A] (V V' : S → ℝ) :
    ‖M.bellmanResidual V - M.bellmanResidual V'‖ ≤ (1 + M.γ) * ‖V - V'‖ := by
  have hsplit : M.bellmanResidual V - M.bellmanResidual V' =
      (V - V') - (M.bellmanOp V - M.bellmanOp V') := by
    ext i; simp [bellmanResidual_def]; ring
  rw [hsplit]
  calc
    ‖(V - V') - (M.bellmanOp V - M.bellmanOp V')‖
      ≤ ‖V - V'‖ + ‖M.bellmanOp V - M.bellmanOp V'‖ := norm_sub_le _ _
    _ ≤ ‖V - V'‖ + M.γ * ‖V - V'‖ := add_le_add_right (M.norm_bellmanOp_sub_le V V') _
    _ = (1 + M.γ) * ‖V - V'‖ := by ring

/-- Bound `‖r(V)‖_∞ ≤ (1 + γ) ‖V - V^*‖_∞` relative to the optimal cost vector. -/
theorem norm_bellmanResidual_le [Nonempty A] (V : S → ℝ) :
    ‖M.bellmanResidual V‖ ≤ (1 + M.γ) * ‖V - M.optimalCost‖ := by
  simpa [M.bellmanResidual_optimalCost] using M.norm_bellmanResidual_sub_le V M.optimalCost

/-! ### Policy Jacobian `I - γ P^π` and `ℓ_∞` Operator Norms -/

section ResidualsAndJacobian
variable [DecidableEq S]

/-- Every row-stochastic matrix has `ℓ_∞` operator norm bounded by `1`. -/
theorem linfty_opNorm_le_one_of_isStochasticMatrix {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    ‖Q‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  change ↑(Finset.univ.sup fun i : S ↦ ∑ j : S, ‖Q i j‖₊) ≤ (1 : ℝ)
  exact_mod_cast Finset.sup_le fun i _ ↦ le_of_eq <| by
    rw [← NNReal.coe_inj, NNReal.coe_sum, NNReal.coe_one]
    simp_rw [coe_nnNorm, Real.norm_of_nonneg (hQ.nonneg i _)]
    exact hQ.row_sum i

/-- On a nonempty state space, every row-stochastic matrix has exact `ℓ_∞` operator norm `1`. -/
theorem linfty_opNorm_eq_one_of_isStochasticMatrix [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) : ‖Q‖ = 1 := by
  apply le_antisymm (linfty_opNorm_le_one_of_isStochasticMatrix hQ)
  obtain ⟨i₀⟩ := ‹Nonempty S›
  have hQi : (Q *ᵥ unitVec) i₀ = 1 := by
    simp [mulVec, dotProduct, unitVec, hQ.row_sum i₀]
  have h1 : (1 : ℝ) ≤ ‖Q *ᵥ unitVec‖ := by
    have := norm_le_pi_norm (Q *ᵥ unitVec) i₀
    rwa [hQi, norm_one] at this
  have hu : ‖(unitVec : S → ℝ)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; simp [unitVec]
  have h2 : ‖Q *ᵥ unitVec‖ ≤ ‖Q‖ * 1 :=
    (Matrix.linfty_opNorm_mulVec Q unitVec).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg Q))
  linarith

/-- On a nonempty state space, every policy transition matrix `P^π` has `ℓ_∞` operator norm `1`. -/
@[simp]
theorem linfty_opNorm_policyMatrix [Nonempty S] (π : S → A) : ‖M.policyMatrix π‖ = 1 :=
  linfty_opNorm_eq_one_of_isStochasticMatrix (M.isStochasticMatrix_policyMatrix π)

/-- If `Q` is row-stochastic and `0 ≤ γ < 1`, then `I - γ Q` is invertible (`IsUnit`) and
`‖(I - γ Q)⁻¹‖_∞ ≤ 1 / (1 - γ)`. -/
theorem isUnit_and_linfty_opNorm_inv_le_of_isStochasticMatrix {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) :
    IsUnit (1 - M.γ • Q) ∧ ‖(1 - M.γ • Q)⁻¹‖ ≤ 1 / (1 - M.γ) := by
  have hQle : ‖M.γ • Q‖ ≤ M.γ := by
    rw [norm_smul, Real.norm_of_nonneg M.γ_nonneg]
    exact mul_le_of_le_one_right M.γ_nonneg (linfty_opNorm_le_one_of_isStochasticMatrix hQ)
  have hnorm : ‖M.γ • Q‖ < 1 := hQle.trans_lt M.γ_lt_one
  have hu : IsUnit ((1 : Matrix S S ℝ) - M.γ • Q) := isUnit_one_sub_of_norm_lt_one hnorm
  refine ⟨hu, ?_⟩
  have hid : ((1 : Matrix S S ℝ) - M.γ • Q)⁻¹ =
      1 + M.γ • Q * ((1 : Matrix S S ℝ) - M.γ • Q)⁻¹ := by
    have hmul : ((1 : Matrix S S ℝ) - M.γ • Q) * ((1 : Matrix S S ℝ) - M.γ • Q)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
    rw [sub_mul, one_mul] at hmul
    exact eq_add_of_sub_eq hmul
  have h1le : ‖(1 : Matrix S S ℝ)‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_def]
    change ↑(Finset.univ.sup fun i : S ↦ ∑ j : S, ‖(1 : Matrix S S ℝ) i j‖₊) ≤ (1 : ℝ)
    exact_mod_cast Finset.sup_le fun i _ ↦ by
      simp [Matrix.one_apply, apply_ite nnNorm]
  have htri : ‖((1 : Matrix S S ℝ) - M.γ • Q)⁻¹‖ ≤
      1 + M.γ * ‖((1 : Matrix S S ℝ) - M.γ • Q)⁻¹‖ :=
    calc
      ‖((1 : Matrix S S ℝ) - M.γ • Q)⁻¹‖
        = ‖(1 : Matrix S S ℝ) + M.γ • Q * ((1 : Matrix S S ℝ) - M.γ • Q)⁻¹‖ :=
          congr_arg norm hid
      _ ≤ ‖(1 : Matrix S S ℝ)‖ + ‖M.γ • Q * ((1 : Matrix S S ℝ) - M.γ • Q)⁻¹‖ := norm_add_le _ _
      _ ≤ 1 + ‖M.γ • Q‖ * ‖((1 : Matrix S S ℝ) - M.γ • Q)⁻¹‖ :=
          add_le_add h1le (norm_mul_le _ _)
      _ ≤ 1 + M.γ * ‖((1 : Matrix S S ℝ) - M.γ • Q)⁻¹‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_right hQle (norm_nonneg _)) 1
  rw [le_div_iff₀ M.one_sub_γ_pos]
  linarith

/-- Policy evaluation Jacobian matrix `J_π = I - γ P^π`. -/
noncomputable def policyJacobian (π : S → A) : Matrix S S ℝ :=
  1 - M.γ • M.policyMatrix π

lemma policyJacobian_def (π : S → A) : M.policyJacobian π = 1 - M.γ • M.policyMatrix π := rfl

/-- `I - γ P^π` is always nonsingular (`IsUnit`). -/
theorem isUnit_policyJacobian (π : S → A) : IsUnit (M.policyJacobian π) :=
  (M.isUnit_and_linfty_opNorm_inv_le_of_isStochasticMatrix
    (M.isStochasticMatrix_policyMatrix π)).1

/-- Uniform `ℓ_∞` inverse operator-norm bound `‖(I - γ P^π)⁻¹‖_∞ ≤ 1 / (1 - γ)`. -/
theorem linfty_opNorm_policyJacobian_inv_le (π : S → A) :
    ‖(M.policyJacobian π)⁻¹‖ ≤ 1 / (1 - M.γ) :=
  (M.isUnit_and_linfty_opNorm_inv_le_of_isStochasticMatrix
    (M.isStochasticMatrix_policyMatrix π)).2

/-- Uniform `ℓ_∞` operator-norm bound `‖I - γ P^π‖_∞ ≤ 1 + γ`. -/
theorem linfty_opNorm_policyJacobian_le (π : S → A) : ‖M.policyJacobian π‖ ≤ 1 + M.γ := by
  rw [policyJacobian_def]
  have h1le : ‖(1 : Matrix S S ℝ)‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_def]
    change ↑(Finset.univ.sup fun i : S ↦ ∑ j : S, ‖(1 : Matrix S S ℝ) i j‖₊) ≤ (1 : ℝ)
    exact_mod_cast Finset.sup_le fun i _ ↦ by
      simp [Matrix.one_apply, apply_ite nnNorm]
  have h2 : ‖M.γ • M.policyMatrix π‖ ≤ M.γ := by
    rw [norm_smul, Real.norm_of_nonneg M.γ_nonneg]
    exact mul_le_of_le_one_right M.γ_nonneg
      (linfty_opNorm_le_one_of_isStochasticMatrix (M.isStochasticMatrix_policyMatrix π))
  calc
    ‖(1 : Matrix S S ℝ) - M.γ • M.policyMatrix π‖
      ≤ ‖(1 : Matrix S S ℝ)‖ + ‖M.γ • M.policyMatrix π‖ := norm_sub_le _ _
    _ ≤ 1 + M.γ := add_le_add h1le h2

/-- Linear-system characterization `(I - γ P^π) V^π = g^π` of policy evaluation. -/
@[simp]
theorem policyJacobian_mulVec_policyCost (π : S → A) :
    M.policyJacobian π *ᵥ M.policyCost π = M.policyCostVec π := by
  have h := M.policyBellmanOp_policyCost π
  rw [M.policyBellmanOp_eq_add_smul_mulVec] at h
  rw [policyJacobian_def, sub_mulVec, one_mulVec, smul_mulVec]
  ext i
  have hi := congr_fun h i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at hi ⊢
  linarith

/-- Explicit inverse formula `(I - γ P^π)⁻¹ g^π = V^π`. -/
@[simp]
theorem policyJacobian_inv_mulVec_policyCostVec (π : S → A) :
    (M.policyJacobian π)⁻¹ *ᵥ M.policyCostVec π = M.policyCost π := by
  rw [← M.policyJacobian_mulVec_policyCost π, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (M.isUnit_policyJacobian π)),
    one_mulVec]

/-- Linear-system expression `r^π(V) = (I - γ P^π) V - g^π` for the policy Bellman residual. -/
theorem policyResidual_eq_jacobian_mulVec_sub (π : S → A) (V : S → ℝ) :
    M.policyResidual π V = M.policyJacobian π *ᵥ V - M.policyCostVec π := by
  rw [policyResidual_def, M.policyBellmanOp_eq_add_smul_mulVec, policyJacobian_def,
    sub_mulVec, one_mulVec, smul_mulVec]
  ext i; simp; ring

/-- Policy evaluation linear-system residual `Φ^π(V) = g^π - (I - γ P^π) V`. -/
noncomputable def policyEvalResidual (π : S → A) (V : S → ℝ) : S → ℝ :=
  M.policyCostVec π - M.policyJacobian π *ᵥ V

lemma policyEvalResidual_def (π : S → A) (V : S → ℝ) :
    M.policyEvalResidual π V = M.policyCostVec π - M.policyJacobian π *ᵥ V := rfl

/-- Sign identity `Φ^π(V) = -r^π(V)` relating the linear-system and Bellman residuals. -/
theorem policyEvalResidual_eq_neg_policyResidual (π : S → A) (V : S → ℝ) :
    M.policyEvalResidual π V = -M.policyResidual π V := by
  rw [policyEvalResidual_def, M.policyResidual_eq_jacobian_mulVec_sub, neg_sub]

/-- The policy evaluation linear-system residual vanishes at `V^π`. -/
@[simp]
theorem policyEvalResidual_policyCost (π : S → A) :
    M.policyEvalResidual π (M.policyCost π) = 0 := by
  rw [policyEvalResidual_def, M.policyJacobian_mulVec_policyCost, sub_self]

/-- When `π` is greedy at `V`, `r(V) = r^π(V) = (I - γ P^π) V - g^π`. -/
theorem bellmanResidual_eq_of_isGreedyPolicy [Nonempty A] {V : S → ℝ} {π : S → A}
    (hπ : M.IsGreedyPolicy V π) :
    M.bellmanResidual V = M.policyJacobian π *ᵥ V - M.policyCostVec π := by
  rw [bellmanResidual_def, ← (M.isGreedyPolicy_iff).mp hπ, ← policyResidual_def,
    M.policyResidual_eq_jacobian_mulVec_sub]

end ResidualsAndJacobian
end BasicAPI

/-! ### Counterexample to Coordinatewise Product Monotonicity -/

/-- On a regular two-state `DiscountedMDP` with positive transition probabilities (`1/4` and
`3/4`), zero stage costs, `R = 1`, and `γ = 1/2`, the coordinatewise product
`((T V)(0) - (T V')(0)) * (V(0) - V'(0))` is strictly negative (`-5/8 < 0`) for the incomparable
value vectors `V = ![1, 0]` and `V' = ![0, 2]`. -/
theorem bellmanOp_not_coord_monotone_fin_two :
    ∃ (M : DiscountedMDP (Fin 2) (Fin 1)) (V V' : Fin 2 → ℝ) (i : Fin 2),
      (∀ s s' : Fin 2, 0 < M.P s 0 s') ∧
      (M.bellmanOp^[1] V i - M.bellmanOp^[1] V' i) * (V i - V' i) < 0 := by
  let M : DiscountedMDP (Fin 2) (Fin 1) :=
    { P := fun i _ j ↦ if i = j then 1 / 4 else 3 / 4
      g := fun _ _ ↦ 0
      R := 1
      γ := 1 / 2
      isKernel := by
        rw [isMDPTransitionKernel_iff]
        intro a
        refine ⟨fun s s' ↦ by split_ifs <;> norm_num, fun s ↦ ?_⟩
        fin_cases s <;> simp [Fin.sum_univ_two] <;> norm_num
      cost_le := fun _ _ ↦ by norm_num
      R_pos := by norm_num
      γ_pos := by norm_num
      γ_lt_one := by norm_num }
  refine ⟨M, ![1, 0], ![0, 2], 0, ?_, ?_⟩
  · intro s s'
    fin_cases s <;> fin_cases s' <;> simp [M]
  · have h1 : M.bellmanOp ![1, 0] 0 = 1 / 8 := by
      simp [bellmanOp_apply, M, Fin.sum_univ_two, Finset.univ_unique]
      norm_num
    have h2 : M.bellmanOp ![0, 2] 0 = 3 / 4 := by
      simp [bellmanOp_apply, M, Fin.sum_univ_two, Finset.univ_unique]
      norm_num
    simp only [Function.iterate_one, h1, h2, Matrix.cons_val_zero]
    norm_num

end DiscountedMDP

end Papers.arxiv_2404_06136
