module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arash Khojaste, Geoffrey Pritchard, and
   Golbon Zakeri, "Quantile Fourier regressions for decision making under uncertainty",
   arXiv:2409.10455 (v1), https://arxiv.org/abs/2409.10455. Original paper copyright (c) 2024
   Arash Khojaste, Geoffrey Pritchard, and Golbon Zakeri, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs formalized in Lean 4 (Apache-2.0); no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10455.Cyclostationary
public import Mathlib.Data.ZMod.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Periodic Markov Decision Processes and Cyclostationary Linear Programming

This module formalizes Section 4 ("A Markov decision process", lines 391–466, `\eqref{eq:MDPLP}`)
and the subperiod-versus-seasonal policy comparison underlying Section 6 (lines 798–845) of
Arash Khojaste, Geoffrey Pritchard, and Golbon Zakeri, *"Quantile Fourier regressions for decision
making under uncertainty"*, `arXiv:2409.10455v1`, under standard Lean axioms:

1. **Periodic MDP transition kernels, randomized policies, and cycle-stationary laws**:
   finite-state, finite-action `T`-periodic transition probabilities `IsPeriodicMDPTransition`,
   randomized `T`-periodic policies `IsPeriodicPolicy` (including deterministic and uniform
   policies), policy-induced Markov transition kernels `policyTransition` and step costs
   `policyStepCost`, cycle-stationary state distributions `IsCycleStationary`, and unconditional
   existence of cycle-stationary distributions (`exists_isCycleStationary_policyTransition`) via
   Cesàro averaging on the compact probability simplex.
2. **Periodic MDP linear program `\eqref{eq:MDPLP}` and policy recovery**:
   occupation-measure feasibility `IsMDPLPFeasible`, cycle and per-step average objectives
   `mdpCycleCost` and `mdpAvgCost`, LP optimality `IsMDPLPOptimal`, flow-balance mass conservation
   across `ZMod T`, the forward occupation map `policyOccupation`, and guarded policy recovery
   `recoveredPolicy` ($d_{ikt} = y_{ikt} / \sum_{k'} y_{ik't}$ whenever the state marginal is
   nonzero) satisfying exact round-trip occupation reconstruction `policyOccupation_recoveredPolicy`
   and cycle stationarity of `stateMarginal y`.
3. **Global LP attainment, policy optimality equivalence, and cyclostationary trajectory laws**:
   compactness and nonemptiness of the feasible polytope, unconditional existence of optimal
   occupation measures (`exists_isMDPLPOptimal`), exact equivalence between LP optimality and
   minimization over all randomized periodic policies and cycle-stationary distributions, and
   measure-theoretic realization on `ℕ → S × K` via `ProbabilityTheory.inhomogMarkovLaw` proving
   `ProbabilityTheory.IsCyclostationary` with period `T`, exact state-action marginals `y i k t`,
   and exact expected per-cycle cost `mdpCycleCost c y`.
4. **Subperiod policy lifting and strict seasonal advantage**:
   lifting `H`-periodic policies along `H ∣ T` (`liftSubperiodPolicy`, `IsSubperiodPolicy`),
   universal domination by optimal `T`-periodic LP solutions, and a concrete two-state, two-action,
   `T = 2` MDP where the optimal `2`-periodic policy strictly outperforms every `1`-periodic policy.

## Main declarations

- `IsPeriodicMDPTransition`, `IsPeriodicPolicy`, `policyTransition`, `policyStepCost`,
  `IsCycleStationary`, `exists_isCycleStationary_policyTransition`.
- `IsMDPLPFeasible`, `mdpCycleCost`, `mdpAvgCost`, `IsMDPLPOptimal`, `policyOccupation`,
  `stateMarginal`, `recoveredPolicy`, `policyOccupation_recoveredPolicy`.
- `exists_isMDPLPOptimal`, `isMDPLPOptimal_iff_forall_policy`, `mdpInitMeasure`,
  `mdpStepKernel`, `mdpTrajectoryLaw`, `isCyclostationary_mdpTrajectoryLaw`,
  `mdpTrajectoryLaw_real_eval_eq`, `sum_integral_mdpTrajectoryLaw_eq_mdpCycleCost`.
- `liftSubperiodPolicy`, `IsSubperiodPolicy`, `mdpCycleCost_le_liftSubperiodPolicy`,
  `seasonalWitness_strict_subperiod_gap`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.10455v1`):
- Section 4, lines 395–442 (MDP components, randomized periodic policies, cyclostationary regime):
  `IsPeriodicMDPTransition`, `IsPeriodicPolicy`, `policyTransition`, `policyStepCost`,
  `IsCycleStationary`, `exists_isCycleStationary_policyTransition`.
- Section 4, lines 448–466, `\eqref{eq:MDPLP}` (periodic MDP linear program and policy recovery
  $d_{ikt} = y_{ikt} / \sum_{k'} y_{ik't}$): `IsMDPLPFeasible`, `mdpCycleCost`, `mdpAvgCost`,
  `IsMDPLPOptimal`, `sum_flow_balance_eq`, `policyOccupation`, `stateMarginal`, `recoveredPolicy`,
  `recoveredPolicy_eq_div`, `isPeriodicPolicy_recoveredPolicy`,
  `policyOccupation_recoveredPolicy`, `isCycleStationary_stateMarginal_recoveredPolicy`,
  `exists_isMDPLPOptimal`, `isMDPLPOptimal_iff_forall_policy`.
- Section 4, lines 441–446 & Section 2, lines 117–122 (measure-theoretic cyclostationary process
  realization): `mdpInitMeasure`, `mdpStepKernel`, `mdpTrajectoryLaw`,
  `isCyclostationary_mdpTrajectoryLaw`, `mdpTrajectoryLaw_real_eval_eq`,
  `sum_integral_mdpTrajectoryLaw_eq_mdpCycleCost`.
- Section 2, lines 201–206 & Section 6, lines 798–845 (commensurate subperiod vs full-cycle
  policies): `liftSubperiodPolicy`, `IsSubperiodPolicy`, `isPeriodicPolicy_liftSubperiodPolicy`,
  `mdpCycleCost_le_liftSubperiodPolicy`, `mdpCycleCost_le_of_isSubperiodPolicy`,
  `seasonalWitness_strict_subperiod_gap`.

## Formalization Notes

None. (In line 465, the recovery quotient $d_{ikt} = y_{ikt} / \sum_{k'=0}^K y_{ik't}$ leaves the
zero-marginal case $\sum_{k'} y_{ik't} = 0$ tacit, as standard in linear-programming MDP
formulations; `recoveredPolicy` assigns a valid fallback action `k₀` on unvisited state-time pairs
while preserving $d_{ikt} = y_{ikt} / \sum_{k'} y_{ik't}$ whenever $\sum_{k'} y_{ik't} \ne 0$ and
satisfying $(\sum_{k'} y_{ik't}) d_{ikt} = y_{ikt}$ everywhere.)
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2409_10455

/-! ### 1. Periodic MDP Transition Kernels, Randomized Policies, and Cycle-Stationary Laws -/

section TransitionsAndPolicies

/-- A finite-state `T`-periodic MDP transition kernel `P i j t k` representing the probability
$P_{ijt}(k)$ of transitioning from state `i : S` to state `j : S` at cycle time `t : ZMod T` under
action `k : K`. -/
def IsPeriodicMDPTransition {S K : Type*} [Fintype S] (T : ℕ)
    (P : S → S → ZMod T → K → ℝ) : Prop :=
  (∀ i j t k, 0 ≤ P i j t k) ∧ ∀ i t k, ∑ j : S, P i j t k = 1

/-- Definitional unfolding of `IsPeriodicMDPTransition`. -/
theorem isPeriodicMDPTransition_def {S K : Type*} [Fintype S] (T : ℕ)
    (P : S → S → ZMod T → K → ℝ) :
    IsPeriodicMDPTransition T P =
      ((∀ i j t k, 0 ≤ P i j t k) ∧ ∀ i t k, ∑ j : S, P i j t k = 1) := rfl

@[simp, grind =]
theorem isPeriodicMDPTransition_iff {S K : Type*} [Fintype S] {T : ℕ}
    {P : S → S → ZMod T → K → ℝ} :
    IsPeriodicMDPTransition T P ↔
      (∀ i j t k, 0 ≤ P i j t k) ∧ ∀ i t k, ∑ j : S, P i j t k = 1 := Iff.rfl

/-- Nonnegativity of transition probabilities under `IsPeriodicMDPTransition`. -/
theorem IsPeriodicMDPTransition.nonneg {S K : Type*} [Fintype S] {T : ℕ}
    {P : S → S → ZMod T → K → ℝ} (hP : IsPeriodicMDPTransition T P)
    (i j : S) (t : ZMod T) (k : K) : 0 ≤ P i j t k := hP.1 i j t k

/-- Row normalization $\sum_j P_{ijt}(k) = 1$ under `IsPeriodicMDPTransition`. -/
theorem IsPeriodicMDPTransition.sum_eq_one {S K : Type*} [Fintype S] {T : ℕ}
    {P : S → S → ZMod T → K → ℝ} (hP : IsPeriodicMDPTransition T P)
    (i : S) (t : ZMod T) (k : K) : ∑ j : S, P i j t k = 1 := hP.2 i t k

/-- A randomized `T`-periodic policy `d i k t` giving the probability $d_{ikt}$ of selecting action
`k : K` in state `i : S` at cycle time `t : ZMod T`. -/
def IsPeriodicPolicy {S K : Type*} [Fintype K] (T : ℕ)
    (d : S → K → ZMod T → ℝ) : Prop :=
  (∀ i k t, 0 ≤ d i k t) ∧ ∀ i t, ∑ k : K, d i k t = 1

/-- Definitional unfolding of `IsPeriodicPolicy`. -/
theorem isPeriodicPolicy_def {S K : Type*} [Fintype K] (T : ℕ) (d : S → K → ZMod T → ℝ) :
    IsPeriodicPolicy T d = ((∀ i k t, 0 ≤ d i k t) ∧ ∀ i t, ∑ k : K, d i k t = 1) := rfl

@[simp, grind =]
theorem isPeriodicPolicy_iff {S K : Type*} [Fintype K] {T : ℕ} {d : S → K → ZMod T → ℝ} :
    IsPeriodicPolicy T d ↔ (∀ i k t, 0 ≤ d i k t) ∧ ∀ i t, ∑ k : K, d i k t = 1 := Iff.rfl

/-- Nonnegativity of action probabilities under `IsPeriodicPolicy`. -/
theorem IsPeriodicPolicy.nonneg {S K : Type*} [Fintype K] {T : ℕ} {d : S → K → ZMod T → ℝ}
    (hd : IsPeriodicPolicy T d) (i : S) (k : K) (t : ZMod T) : 0 ≤ d i k t := hd.1 i k t

/-- Action normalization $\sum_k d_{ikt} = 1$ under `IsPeriodicPolicy`. -/
theorem IsPeriodicPolicy.sum_eq_one {S K : Type*} [Fintype K] {T : ℕ} {d : S → K → ZMod T → ℝ}
    (hd : IsPeriodicPolicy T d) (i : S) (t : ZMod T) : ∑ k : K, d i k t = 1 := hd.2 i t

/-- Deterministic `T`-periodic policy concentrating mass `1` on action `π i t` in state `i` at
cycle time `t`. -/
def deterministicPolicy {S K : Type*} [DecidableEq K] {T : ℕ} (π : S → ZMod T → K) :
    S → K → ZMod T → ℝ :=
  fun i k t ↦ if k = π i t then 1 else 0

/-- Definitional unfolding of `deterministicPolicy`. -/
theorem deterministicPolicy_def {S K : Type*} [DecidableEq K] {T : ℕ} (π : S → ZMod T → K) :
    deterministicPolicy π = fun i k t ↦ if k = π i t then 1 else 0 := rfl

@[simp, grind =]
theorem deterministicPolicy_apply {S K : Type*} [DecidableEq K] {T : ℕ} (π : S → ZMod T → K)
    (i : S) (k : K) (t : ZMod T) :
    deterministicPolicy π i k t = if k = π i t then 1 else 0 := rfl

/-- Every deterministic decision rule `π : S → ZMod T → K` induces a valid `IsPeriodicPolicy`. -/
theorem isPeriodicPolicy_deterministicPolicy {S K : Type*} [Fintype K] [DecidableEq K] {T : ℕ}
    (π : S → ZMod T → K) : IsPeriodicPolicy T (deterministicPolicy π) :=
  ⟨fun i k t ↦ by dsimp [deterministicPolicy]; split_ifs <;> norm_num,
    fun i t ↦ by simp [deterministicPolicy]⟩

/-- Uniform randomized `T`-periodic policy assigning probability `(|K|)⁻¹` to every action. -/
noncomputable def uniformPolicy (S K : Type*) [Fintype K] (T : ℕ) : S → K → ZMod T → ℝ :=
  fun _ _ _ ↦ (Fintype.card K : ℝ)⁻¹

/-- Definitional unfolding of `uniformPolicy`. -/
theorem uniformPolicy_def (S K : Type*) [Fintype K] (T : ℕ) :
    uniformPolicy S K T = fun _ _ _ ↦ (Fintype.card K : ℝ)⁻¹ := rfl

@[simp, grind =]
theorem uniformPolicy_apply (S K : Type*) [Fintype K] (T : ℕ) (i : S) (k : K) (t : ZMod T) :
    uniformPolicy S K T i k t = (Fintype.card K : ℝ)⁻¹ := rfl

/-- On a nonempty finite action space `K`, `uniformPolicy S K T` satisfies `IsPeriodicPolicy`. -/
theorem isPeriodicPolicy_uniformPolicy (S K : Type*) [Fintype K] [Nonempty K] (T : ℕ) :
    IsPeriodicPolicy T (uniformPolicy S K T) := by
  refine ⟨fun _ _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), fun _ _ ↦ ?_⟩
  have hcard : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [uniformPolicy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hcard

/-- Policy-induced one-step state transition probability
$Q_t(i, j) = \sum_{k \in K} d_{ikt} P_{ijt}(k)$ at cycle time `t`. -/
def policyTransition {S K : Type*} [Fintype K] {T : ℕ}
    (P : S → S → ZMod T → K → ℝ) (d : S → K → ZMod T → ℝ) (t : ZMod T) (i j : S) : ℝ :=
  ∑ k : K, d i k t * P i j t k

/-- Definitional unfolding of `policyTransition`. -/
theorem policyTransition_def {S K : Type*} [Fintype K] {T : ℕ}
    (P : S → S → ZMod T → K → ℝ) (d : S → K → ZMod T → ℝ) :
    policyTransition P d = fun t i j ↦ ∑ k : K, d i k t * P i j t k := rfl

@[simp, grind =]
theorem policyTransition_apply {S K : Type*} [Fintype K] {T : ℕ}
    (P : S → S → ZMod T → K → ℝ) (d : S → K → ZMod T → ℝ) (t : ZMod T) (i j : S) :
    policyTransition P d t i j = ∑ k : K, d i k t * P i j t k := rfl

/-- Nonnegativity of policy-induced state transition probabilities. -/
theorem policyTransition_nonneg {S K : Type*} [Fintype S] [Fintype K] {T : ℕ}
    {P : S → S → ZMod T → K → ℝ} {d : S → K → ZMod T → ℝ}
    (hP : IsPeriodicMDPTransition T P) (hd : IsPeriodicPolicy T d)
    (t : ZMod T) (i j : S) : 0 ≤ policyTransition P d t i j :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hd.nonneg i k t) (hP.nonneg i j t k)

/-- Row stochasticity $\sum_{j \in S} Q_t(i, j) = 1$ of `policyTransition P d t`. -/
theorem sum_policyTransition_eq_one {S K : Type*} [Fintype S] [Fintype K] {T : ℕ}
    {P : S → S → ZMod T → K → ℝ} {d : S → K → ZMod T → ℝ}
    (hP : IsPeriodicMDPTransition T P) (hd : IsPeriodicPolicy T d)
    (t : ZMod T) (i : S) : ∑ j : S, policyTransition P d t i j = 1 := by
  calc ∑ j : S, ∑ k : K, d i k t * P i j t k
      = ∑ k : K, d i k t * ∑ j : S, P i j t k := by
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    _ = ∑ k : K, d i k t := by simp [hP.sum_eq_one]
    _ = 1 := hd.sum_eq_one i t

/-- Policy-induced expected immediate cost $\sum_{k \in K} d_{ikt} c_{ikt}$ in state `i` at cycle
time `t`. -/
def policyStepCost {S K : Type*} [Fintype K] {T : ℕ}
    (c : S → K → ZMod T → ℝ) (d : S → K → ZMod T → ℝ) (t : ZMod T) (i : S) : ℝ :=
  ∑ k : K, d i k t * c i k t

/-- Definitional unfolding of `policyStepCost`. -/
theorem policyStepCost_def {S K : Type*} [Fintype K] {T : ℕ}
    (c : S → K → ZMod T → ℝ) (d : S → K → ZMod T → ℝ) :
    policyStepCost c d = fun t i ↦ ∑ k : K, d i k t * c i k t := rfl

@[simp, grind =]
theorem policyStepCost_apply {S K : Type*} [Fintype K] {T : ℕ}
    (c : S → K → ZMod T → ℝ) (d : S → K → ZMod T → ℝ) (t : ZMod T) (i : S) :
    policyStepCost c d t i = ∑ k : K, d i k t * c i k t := rfl

/-- A `ZMod T`-indexed family of state probability distributions `μ` is *cycle-stationary* for a
periodic state transition family `Q : ZMod T → S → S → ℝ` if each `μ t` is a probability vector on
`S` and $\mu_{t+1}(j) = \sum_{i \in S} \mu_t(i) Q_t(i, j)$ for all `t : ZMod T` and `j : S`. -/
def IsCycleStationary {S : Type*} [Fintype S] {T : ℕ}
    (Q : ZMod T → S → S → ℝ) (μ : ZMod T → S → ℝ) : Prop :=
  (∀ t i, 0 ≤ μ t i) ∧ (∀ t, ∑ i : S, μ t i = 1) ∧
    ∀ t j, μ (t + 1) j = ∑ i : S, μ t i * Q t i j

/-- Definitional unfolding of `IsCycleStationary`. -/
theorem isCycleStationary_def {S : Type*} [Fintype S] {T : ℕ}
    (Q : ZMod T → S → S → ℝ) (μ : ZMod T → S → ℝ) :
    IsCycleStationary Q μ =
      ((∀ t i, 0 ≤ μ t i) ∧ (∀ t, ∑ i : S, μ t i = 1) ∧
        ∀ t j, μ (t + 1) j = ∑ i : S, μ t i * Q t i j) := rfl

@[simp, grind =]
theorem isCycleStationary_iff {S : Type*} [Fintype S] {T : ℕ}
    {Q : ZMod T → S → S → ℝ} {μ : ZMod T → S → ℝ} :
    IsCycleStationary Q μ ↔
      (∀ t i, 0 ≤ μ t i) ∧ (∀ t, ∑ i : S, μ t i = 1) ∧
        ∀ t j, μ (t + 1) j = ∑ i : S, μ t i * Q t i j := Iff.rfl

/-- Natural-time step relation connecting `n : ℕ` to `(n : ZMod T)` for cycle-stationary state
laws. -/
theorem IsCycleStationary.natCast_succ {S : Type*} [Fintype S] {T : ℕ}
    {Q : ZMod T → S → S → ℝ} {μ : ZMod T → S → ℝ} (hμ : IsCycleStationary Q μ)
    (n : ℕ) (j : S) :
    μ ((n + 1 : ℕ) : ZMod T) j = ∑ i : S, μ (n : ZMod T) i * Q (n : ZMod T) i j := by
  simpa only [Nat.cast_add, Nat.cast_one] using hμ.2.2 (n : ZMod T) j

/-- Probability simplex `{ν : S → ℝ | (∀ i, 0 ≤ ν i) ∧ ∑ i, ν i = 1}` on `S`. -/
private def probSimplexSet (S : Type*) [Fintype S] : Set (S → ℝ) :=
  {ν | (∀ i, 0 ≤ ν i) ∧ ∑ i : S, ν i = 1}

private theorem isCompact_probSimplexSet (S : Type*) [Fintype S] :
    IsCompact (probSimplexSet S) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : S ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : probSimplexSet S ⊆ Set.pi Set.univ fun _ : S ↦ Set.Icc (0 : ℝ) 1 :=
    fun ν hν i _ ↦ ⟨hν.1 i, hν.2 ▸ Finset.single_le_sum (fun j _ ↦ hν.1 j) (Finset.mem_univ i)⟩
  have hclosed : IsClosed (probSimplexSet S) := by
    simp only [probSimplexSet, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

private def stepLinear {S : Type*} [Fintype S] (M : S → S → ℝ) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun ν j := ∑ i : S, ν i * M i j
  map_add' u v := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r u := by ext j; simp [mul_assoc, Finset.mul_sum]

private theorem stepLinear_mem_probSimplexSet {S : Type*} [Fintype S] {M : S → S → ℝ}
    (hM_nn : ∀ i j, 0 ≤ M i j) (hM_sum : ∀ i, ∑ j : S, M i j = 1)
    {ν : S → ℝ} (hν : ν ∈ probSimplexSet S) :
    stepLinear M ν ∈ probSimplexSet S := by
  refine ⟨fun j ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hν.1 i) (hM_nn i j), ?_⟩
  calc ∑ j : S, ∑ i : S, ν i * M i j
      = ∑ i : S, ν i * ∑ j : S, M i j := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    _ = ∑ i : S, ν i := by simp [hM_sum]
    _ = 1 := hν.2

private theorem exists_fixedPoint_probSimplexSet {S : Type*} [Fintype S] [Nonempty S]
    (L : (S → ℝ) →ₗ[ℝ] (S → ℝ)) (hL : ∀ ν ∈ probSimplexSet S, L ν ∈ probSimplexSet S)
    (hcont : Continuous L) :
    ∃ μ₀ ∈ probSimplexSet S, L μ₀ = μ₀ := by
  classical
  let s₀ : S := Classical.arbitrary S
  let ν₀ : S → ℝ := fun i ↦ if i = s₀ then 1 else 0
  have hν₀ : ν₀ ∈ probSimplexSet S :=
    ⟨fun i ↦ by dsimp [ν₀]; split_ifs <;> norm_num, by simp [ν₀]⟩
  have hiter : ∀ n : ℕ, (L^[n] ν₀) ∈ probSimplexSet S := fun n ↦ by
    induction n with
    | zero => exact hν₀
    | succ n ih => simpa only [Function.iterate_succ_apply'] using hL _ ih
  let cesaro : ℕ → S → ℝ := fun N i ↦
    (((N : ℝ) + 1))⁻¹ * ∑ n ∈ Finset.range (N + 1), (L^[n] ν₀) i
  have hcesaro_mem : ∀ N, cesaro N ∈ probSimplexSet S := fun N ↦ by
    refine ⟨fun i ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun n _ ↦ (hiter n).1 i), ?_⟩
    calc ∑ i : S, (((N : ℝ) + 1))⁻¹ * ∑ n ∈ Finset.range (N + 1), (L^[n] ν₀) i
        = (((N : ℝ) + 1))⁻¹ * ∑ n ∈ Finset.range (N + 1), ∑ i : S, (L^[n] ν₀) i := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (((N : ℝ) + 1))⁻¹ * ((N : ℝ) + 1) := by simp [(hiter _).2]
      _ = 1 := inv_mul_cancel₀ (by positivity)
  obtain ⟨μ₀, hμ₀_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_probSimplexSet S).tendsto_subseq hcesaro_mem
  refine ⟨μ₀, hμ₀_mem, funext fun j ↦ sub_eq_zero.mp ?_⟩
  have hdiff_cont : Tendsto (fun k ↦ L (cesaro (φ k)) j - cesaro (φ k) j) atTop
      (𝓝 (L μ₀ j - μ₀ j)) :=
    (((continuous_apply j).comp hcont).sub (continuous_apply j)).tendsto μ₀ |>.comp hφ_lim
  have hL_cesaro : ∀ N, L (cesaro N) j - cesaro N j =
      (((N : ℝ) + 1))⁻¹ * ((L^[N + 1] ν₀) j - ν₀ j) := fun N ↦ by
    have hlin : cesaro N = (((N : ℝ) + 1))⁻¹ • ∑ n ∈ Finset.range (N + 1), L^[n] ν₀ := by
      ext i; simp [cesaro, Finset.sum_apply]
    have hmap : L (cesaro N) j =
        (((N : ℝ) + 1))⁻¹ * ∑ n ∈ Finset.range (N + 1), (L^[n + 1] ν₀) j := by
      rw [hlin, map_smul, map_sum]
      simp [Finset.sum_apply, Function.iterate_succ_apply']
    rw [hmap, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun n ↦ (L^[n] ν₀) j) (N + 1), Function.iterate_zero_apply]
  have hzero : Tendsto (fun N : ℕ ↦ L (cesaro N) j - cesaro N j) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (((N : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero_norm (fun N ↦ ?_) hinv
    have hpos : (0 : ℝ) < ((N : ℝ) + 1)⁻¹ := by positivity
    rw [hL_cesaro N, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    have hle1 : (L^[N + 1] ν₀) j ≤ 1 :=
      (hiter (N + 1)).2 ▸ Finset.single_le_sum (fun i _ ↦ (hiter (N + 1)).1 i) (Finset.mem_univ j)
    have hνle1 : ν₀ j ≤ 1 :=
      hν₀.2 ▸ Finset.single_le_sum (fun i _ ↦ hν₀.1 i) (Finset.mem_univ j)
    have h01 : 0 ≤ (L^[N + 1] ν₀) j := (hiter (N + 1)).1 j
    have h02 : 0 ≤ ν₀ j := hν₀.1 j
    exact mul_le_of_le_one_right hpos.le (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
  exact tendsto_nhds_unique hdiff_cont (hzero.comp hφ_mono.tendsto_atTop)

private def cyclePropLinear {S : Type*} [Fintype S] {T : ℕ} (Q : ZMod T → S → S → ℝ) :
    ℕ → ((S → ℝ) →ₗ[ℝ] (S → ℝ))
  | 0 => LinearMap.id
  | r + 1 => (stepLinear (Q (r : ZMod T))).comp (cyclePropLinear Q r)

/-- Unconditional existence of a cycle-stationary state distribution for any row-stochastic
`ZMod T`-indexed transition family on a nonempty finite state space (`[NeZero T]`). -/
theorem exists_isCycleStationary {S : Type*} [Fintype S] [Nonempty S] {T : ℕ} [NeZero T]
    {Q : ZMod T → S → S → ℝ} (hQ_nn : ∀ t i j, 0 ≤ Q t i j)
    (hQ_sum : ∀ t i, ∑ j : S, Q t i j = 1) :
    ∃ μ : ZMod T → S → ℝ, IsCycleStationary Q μ := by
  have hprop_mem : ∀ (r : ℕ) {ν : S → ℝ}, ν ∈ probSimplexSet S →
      cyclePropLinear Q r ν ∈ probSimplexSet S := fun r ↦ by
    induction r with
    | zero => exact fun hν ↦ hν
    | succ r ih =>
      exact fun hν ↦
        stepLinear_mem_probSimplexSet (hQ_nn (r : ZMod T)) (hQ_sum (r : ZMod T)) (ih hν)
  have hprop_cont : ∀ r : ℕ, Continuous (cyclePropLinear Q r) := fun r ↦ by
    induction r with
    | zero => exact continuous_id
    | succ r ih =>
      have hstep : Continuous (stepLinear (Q (r : ZMod T))) := by
        change Continuous (fun (ν : S → ℝ) (j : S) ↦ ∑ i : S, ν i * Q (r : ZMod T) i j)
        fun_prop
      exact hstep.comp ih
  obtain ⟨μ₀, hμ₀_mem, hμ₀_fix⟩ :=
    exists_fixedPoint_probSimplexSet (cyclePropLinear Q T) (fun ν hν ↦ hprop_mem T hν)
      (hprop_cont T)
  let μ : ZMod T → S → ℝ := fun t ↦ cyclePropLinear Q t.val μ₀
  refine ⟨μ, fun t i ↦ (hprop_mem t.val hμ₀_mem).1 i,
    fun t ↦ (hprop_mem t.val hμ₀_mem).2, fun t j ↦ ?_⟩
  have hlt : t.val < T := ZMod.val_lt t
  have hcast : (t.val : ZMod T) = t := ZMod.natCast_zmod_val t
  by_cases hlast : t.val + 1 < T
  · have hval : (t + 1).val = t.val + 1 := by
      nth_rw 1 [← hcast]
      rw [← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast_of_lt hlast]
    dsimp [μ]
    rw [hval, cyclePropLinear, LinearMap.comp_apply, hcast]
    rfl
  · have heqT : t.val + 1 = T := by omega
    have ht1 : t + 1 = 0 := by
      rw [← hcast, ← Nat.cast_one, ← Nat.cast_add, heqT, ZMod.natCast_self]
    calc μ (t + 1) j
        = μ₀ j := by simp [μ, ht1, cyclePropLinear]
      _ = cyclePropLinear Q T μ₀ j := by rw [hμ₀_fix]
      _ = cyclePropLinear Q (t.val + 1) μ₀ j := by rw [heqT]
      _ = ∑ i : S, μ t i * Q t i j := by
          simp [μ, cyclePropLinear, LinearMap.comp_apply, hcast, stepLinear]

/-- Unconditional existence of a cycle-stationary state distribution under any `T`-periodic MDP
transition kernel `P` and randomized `T`-periodic policy `d`. -/
theorem exists_isCycleStationary_policyTransition {S K : Type*} [Fintype S] [Nonempty S]
    [Fintype K] {T : ℕ} [NeZero T] {P : S → S → ZMod T → K → ℝ} {d : S → K → ZMod T → ℝ}
    (hP : IsPeriodicMDPTransition T P) (hd : IsPeriodicPolicy T d) :
    ∃ μ : ZMod T → S → ℝ, IsCycleStationary (policyTransition P d) μ :=
  exists_isCycleStationary (policyTransition_nonneg hP hd) (sum_policyTransition_eq_one hP hd)

end TransitionsAndPolicies

/-! ### 2. Periodic MDP Linear Program `\eqref{eq:MDPLP}` and Policy Recovery -/

section LinearProgramAndRecovery

/-- Feasibility of a state-action-time occupation variable `y : S → K → ZMod T → ℝ` for the
periodic MDP linear program `\eqref{eq:MDPLP}`: nonnegativity $y_{ikt} \ge 0$, per-period unit
normalization $\sum_{i, k} y_{ikt} = 1$, and periodic flow conservation
$\sum_k y_{j, k, t+1} - \sum_{i, k} y_{ikt} P_{ijt}(k) = 0$. -/
def IsMDPLPFeasible {S K : Type*} [Fintype S] [Fintype K] {T : ℕ}
    (P : S → S → ZMod T → K → ℝ) (y : S → K → ZMod T → ℝ) : Prop :=
  (∀ i k t, 0 ≤ y i k t) ∧ (∀ t : ZMod T, ∑ i : S, ∑ k : K, y i k t = 1) ∧
    ∀ (t : ZMod T) (j : S),
      ∑ k : K, y j k (t + 1) - ∑ i : S, ∑ k : K, y i k t * P i j t k = 0

/-- Definitional unfolding of `IsMDPLPFeasible`. -/
theorem isMDPLPFeasible_def {S K : Type*} [Fintype S] [Fintype K] {T : ℕ}
    (P : S → S → ZMod T → K → ℝ) (y : S → K → ZMod T → ℝ) :
    IsMDPLPFeasible P y =
      ((∀ i k t, 0 ≤ y i k t) ∧ (∀ t : ZMod T, ∑ i : S, ∑ k : K, y i k t = 1) ∧
        ∀ (t : ZMod T) (j : S),
          ∑ k : K, y j k (t + 1) - ∑ i : S, ∑ k : K, y i k t * P i j t k = 0) := rfl

@[simp, grind =]
theorem isMDPLPFeasible_iff {S K : Type*} [Fintype S] [Fintype K] {T : ℕ}
    {P : S → S → ZMod T → K → ℝ} {y : S → K → ZMod T → ℝ} :
    IsMDPLPFeasible P y ↔
      (∀ i k t, 0 ≤ y i k t) ∧ (∀ t : ZMod T, ∑ i : S, ∑ k : K, y i k t = 1) ∧
        ∀ (t : ZMod T) (j : S),
          ∑ k : K, y j k (t + 1) - ∑ i : S, ∑ k : K, y i k t * P i j t k = 0 := Iff.rfl

/-- Equality form of the flow-balance constraint in `\eqref{eq:MDPLP}`. -/
theorem IsMDPLPFeasible.flow_eq {S K : Type*} [Fintype S] [Fintype K] {T : ℕ}
    {P : S → S → ZMod T → K → ℝ} {y : S → K → ZMod T → ℝ} (hy : IsMDPLPFeasible P y)
    (t : ZMod T) (j : S) :
    ∑ k : K, y j k (t + 1) = ∑ i : S, ∑ k : K, y i k t * P i j t k :=
  sub_eq_zero.mp (hy.2.2 t j)

/-- Every feasible occupation entry satisfies `y i k t ≤ 1`. -/
theorem IsMDPLPFeasible.le_one {S K : Type*} [Fintype S] [Fintype K] {T : ℕ}
    {P : S → S → ZMod T → K → ℝ} {y : S → K → ZMod T → ℝ} (hy : IsMDPLPFeasible P y)
    (i : S) (k : K) (t : ZMod T) : y i k t ≤ 1 := by
  have h1 : y i k t ≤ ∑ k' : K, y i k' t :=
    Finset.single_le_sum (fun k' _ ↦ hy.1 i k' t) (Finset.mem_univ k)
  have h2 : ∑ k' : K, y i k' t ≤ ∑ i' : S, ∑ k' : K, y i' k' t :=
    Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun k' _ ↦ hy.1 i' k' t)
      (Finset.mem_univ i)
  exact h1.trans (h2.trans (hy.2.1 t).le)

/-- Mass conservation of the flow-balance equations: under `IsPeriodicMDPTransition T P`
(`[NeZero T]`), any `y` satisfying the homogeneous flow-balance equations of `\eqref{eq:MDPLP}`
has constant total mass `∑ i, ∑ k, y i k t` across all `t : ZMod T`. -/
theorem sum_flow_balance_eq {S K : Type*} [Fintype S] [Fintype K] {T : ℕ} [NeZero T]
    {P : S → S → ZMod T → K → ℝ} {y : S → K → ZMod T → ℝ}
    (hP : IsPeriodicMDPTransition T P)
    (hflow : ∀ (t : ZMod T) (j : S),
      ∑ k : K, y j k (t + 1) - ∑ i : S, ∑ k : K, y i k t * P i j t k = 0)
    (t s : ZMod T) :
    ∑ i : S, ∑ k : K, y i k t = ∑ i : S, ∑ k : K, y i k s := by
  have hstep : ∀ u : ZMod T,
      ∑ j : S, ∑ k : K, y j k (u + 1) = ∑ i : S, ∑ k : K, y i k u := fun u ↦ by
    calc ∑ j : S, ∑ k : K, y j k (u + 1)
        = ∑ j : S, ∑ i : S, ∑ k : K, y i k u * P i j u k :=
          Finset.sum_congr rfl fun j _ ↦ sub_eq_zero.mp (hflow u j)
      _ = ∑ i : S, ∑ k : K, y i k u * ∑ j : S, P i j u k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      _ = ∑ i : S, ∑ k : K, y i k u := by simp [hP.sum_eq_one]
  have hnat : ∀ n : ℕ, ∑ i : S, ∑ k : K, y i k (n : ZMod T) = ∑ i : S, ∑ k : K, y i k 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_add, Nat.cast_one, hstep, ih]
  rw [← ZMod.natCast_zmod_val t, ← ZMod.natCast_zmod_val s, hnat t.val, hnat s.val]

/-- Total expected cycle cost objective $\sum_{t \in \mathrm{ZMod}\,T} \sum_{i \in S} \sum_{k \in K}
c_{ikt} y_{ikt}$ of `\eqref{eq:MDPLP}`. -/
def mdpCycleCost {S K : Type*} [Fintype S] [Fintype K] {T : ℕ} [NeZero T]
    (c : S → K → ZMod T → ℝ) (y : S → K → ZMod T → ℝ) : ℝ :=
  ∑ t : ZMod T, ∑ i : S, ∑ k : K, c i k t * y i k t

/-- Definitional unfolding of `mdpCycleCost`. -/
theorem mdpCycleCost_def {S K : Type*} [Fintype S] [Fintype K] {T : ℕ} [NeZero T]
    (c : S → K → ZMod T → ℝ) (y : S → K → ZMod T → ℝ) :
    mdpCycleCost c y = ∑ t : ZMod T, ∑ i : S, ∑ k : K, c i k t * y i k t := rfl

/-- Long-run average per-step cost $(1 / T) \sum_{t, i, k} c_{ikt} y_{ikt}$ over one periodic
cycle of length `T`. -/
noncomputable def mdpAvgCost {S K : Type*} [Fintype S] [Fintype K] {T : ℕ} [NeZero T]
    (c : S → K → ZMod T → ℝ) (y : S → K → ZMod T → ℝ) : ℝ :=
  mdpCycleCost c y / (T : ℝ)

/-- Definitional unfolding of `mdpAvgCost`. -/
theorem mdpAvgCost_def {S K : Type*} [Fintype S] [Fintype K] {T : ℕ} [NeZero T]
    (c : S → K → ZMod T → ℝ) (y : S → K → ZMod T → ℝ) :
    mdpAvgCost c y = mdpCycleCost c y / (T : ℝ) := rfl

/-- Optimality of `y` for the periodic MDP linear program `\eqref{eq:MDPLP}`: `y` is feasible and
minimizes `mdpCycleCost c` among all feasible occupation variables. -/
def IsMDPLPOptimal {S K : Type*} [Fintype S] [Fintype K] {T : ℕ} [NeZero T]
    (P : S → S → ZMod T → K → ℝ) (c : S → K → ZMod T → ℝ) (y : S → K → ZMod T → ℝ) : Prop :=
  IsMDPLPFeasible P y ∧ ∀ y', IsMDPLPFeasible P y' → mdpCycleCost c y ≤ mdpCycleCost c y'

/-- Definitional unfolding of `IsMDPLPOptimal`. -/
theorem isMDPLPOptimal_def {S K : Type*} [Fintype S] [Fintype K] {T : ℕ} [NeZero T]
    (P : S → S → ZMod T → K → ℝ) (c : S → K → ZMod T → ℝ) (y : S → K → ZMod T → ℝ) :
    IsMDPLPOptimal P c y =
      (IsMDPLPFeasible P y ∧
        ∀ y', IsMDPLPFeasible P y' → mdpCycleCost c y ≤ mdpCycleCost c y') := rfl

@[simp, grind =]
theorem isMDPLPOptimal_iff {S K : Type*} [Fintype S] [Fintype K] {T : ℕ} [NeZero T]
    {P : S → S → ZMod T → K → ℝ} {c : S → K → ZMod T → ℝ} {y : S → K → ZMod T → ℝ} :
    IsMDPLPOptimal P c y ↔
      IsMDPLPFeasible P y ∧
        ∀ y', IsMDPLPFeasible P y' → mdpCycleCost c y ≤ mdpCycleCost c y' := Iff.rfl

/-- Minimizing total cycle cost `mdpCycleCost c` is equivalent to minimizing per-step average cost
`mdpAvgCost c` when `[NeZero T]`. -/
theorem isMDPLPOptimal_iff_mdpAvgCost {S K : Type*} [Fintype S] [Fintype K] {T : ℕ} [NeZero T]
    {P : S → S → ZMod T → K → ℝ} {c : S → K → ZMod T → ℝ} {y : S → K → ZMod T → ℝ} :
    IsMDPLPOptimal P c y ↔
      IsMDPLPFeasible P y ∧ ∀ y', IsMDPLPFeasible P y' → mdpAvgCost c y ≤ mdpAvgCost c y' := by
  have hT : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  simp only [isMDPLPOptimal_iff, mdpAvgCost_def, div_le_div_iff_of_pos_right hT]

/-- State-action-time occupation distribution $y_{ikt} = \mu_t(i) d_{ikt}$ induced by a
`ZMod T`-indexed state law `μ` and periodic policy `d`. -/
def policyOccupation {S K : Type*} {T : ℕ}
    (μ : ZMod T → S → ℝ) (d : S → K → ZMod T → ℝ) (i : S) (k : K) (t : ZMod T) : ℝ :=
  μ t i * d i k t

/-- Definitional unfolding of `policyOccupation`. -/
theorem policyOccupation_def {S K : Type*} {T : ℕ}
    (μ : ZMod T → S → ℝ) (d : S → K → ZMod T → ℝ) :
    policyOccupation μ d = fun i k t ↦ μ t i * d i k t := rfl

@[simp, grind =]
theorem policyOccupation_apply {S K : Type*} {T : ℕ}
    (μ : ZMod T → S → ℝ) (d : S → K → ZMod T → ℝ) (i : S) (k : K) (t : ZMod T) :
    policyOccupation μ d i k t = μ t i * d i k t := rfl

/-- Summing `policyOccupation μ d` over actions recovers the state marginal `μ t i`. -/
theorem sum_policyOccupation_eq {S K : Type*} [Fintype K] {T : ℕ}
    {μ : ZMod T → S → ℝ} {d : S → K → ZMod T → ℝ} (hd : IsPeriodicPolicy T d)
    (i : S) (t : ZMod T) : ∑ k : K, policyOccupation μ d i k t = μ t i := by
  rw [policyOccupation_def, ← Finset.mul_sum, hd.sum_eq_one, mul_one]

/-- Every randomized `T`-periodic policy `d` and cycle-stationary distribution `μ` for
`policyTransition P d` produce an LP-feasible occupation variable `policyOccupation μ d`. -/
theorem isMDPLPFeasible_policyOccupation {S K : Type*} [Fintype S] [Fintype K] {T : ℕ}
    {P : S → S → ZMod T → K → ℝ} {d : S → K → ZMod T → ℝ} {μ : ZMod T → S → ℝ}
    (hd : IsPeriodicPolicy T d) (hμ : IsCycleStationary (policyTransition P d) μ) :
    IsMDPLPFeasible P (policyOccupation μ d) := by
  refine ⟨fun i k t ↦ mul_nonneg (hμ.1 t i) (hd.1 i k t), fun t ↦ ?_, fun t j ↦ ?_⟩
  · simp_rw [sum_policyOccupation_eq hd]; exact hμ.2.1 t
  · rw [sum_policyOccupation_eq hd j (t + 1), hμ.2.2 t j]
    have hsum : ∑ i : S, ∑ k : K, policyOccupation μ d i k t * P i j t k =
        ∑ i : S, μ t i * policyTransition P d t i j :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Finset.mul_sum, mul_assoc]
    rw [hsum, sub_self]

/-- Cycle cost of `policyOccupation μ d` equals the state-marginal expectation of
`policyStepCost c d`. -/
theorem mdpCycleCost_policyOccupation {S K : Type*} [Fintype S] [Fintype K] {T : ℕ} [NeZero T]
    (c : S → K → ZMod T → ℝ) (μ : ZMod T → S → ℝ) (d : S → K → ZMod T → ℝ) :
    mdpCycleCost c (policyOccupation μ d) =
      ∑ t : ZMod T, ∑ i : S, μ t i * policyStepCost c d t i := by
  unfold mdpCycleCost policyOccupation policyStepCost
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- State marginal $\mu_t(i) = \sum_{k \in K} y_{ikt}$ of an LP variable `y`. -/
def stateMarginal {S K : Type*} [Fintype K] {T : ℕ}
    (y : S → K → ZMod T → ℝ) (t : ZMod T) (i : S) : ℝ :=
  ∑ k : K, y i k t

/-- Definitional unfolding of `stateMarginal`. -/
theorem stateMarginal_def {S K : Type*} [Fintype K] {T : ℕ} (y : S → K → ZMod T → ℝ) :
    stateMarginal y = fun t i ↦ ∑ k : K, y i k t := rfl

@[simp, grind =]
theorem stateMarginal_apply {S K : Type*} [Fintype K] {T : ℕ}
    (y : S → K → ZMod T → ℝ) (t : ZMod T) (i : S) :
    stateMarginal y t i = ∑ k : K, y i k t := rfl

/-- Guarded LP-to-policy recovery (Section 4, line 465): recovers
$d_{ikt} = y_{ikt} / \sum_{k' \in K} y_{ik't}$ whenever the state marginal
$\sum_{k' \in K} y_{ik't}$ is nonzero, and assigns deterministic fallback action `k₀` when
$\sum_{k' \in K} y_{ik't} = 0$. -/
noncomputable def recoveredPolicy {S K : Type*} [Fintype K] {T : ℕ}
    (k₀ : K) (y : S → K → ZMod T → ℝ) (i : S) (k : K) (t : ZMod T) : ℝ :=
  if ∑ k' : K, y i k' t = 0 then @ite ℝ (k = k₀) (Classical.propDecidable _) 1 0
  else y i k t / ∑ k' : K, y i k' t

/-- Definitional unfolding of `recoveredPolicy`. -/
theorem recoveredPolicy_def {S K : Type*} [Fintype K] {T : ℕ}
    (k₀ : K) (y : S → K → ZMod T → ℝ) (i : S) (k : K) (t : ZMod T) :
    recoveredPolicy k₀ y i k t =
      if ∑ k' : K, y i k' t = 0 then @ite ℝ (k = k₀) (Classical.propDecidable _) 1 0
      else y i k t / ∑ k' : K, y i k' t := rfl

/-- Whenever $\sum_{k' \in K} y_{ik't} \ne 0$ (in particular when $0 < \sum_{k'} y_{ik't}$),
`recoveredPolicy` reduces to the exact quotient $y_{ikt} / \sum_{k'} y_{ik't}$ of Section 4,
line 465. -/
theorem recoveredPolicy_eq_div {S K : Type*} [Fintype K] {T : ℕ}
    (k₀ : K) {y : S → K → ZMod T → ℝ} {i : S} (k : K) {t : ZMod T}
    (hne : ∑ k' : K, y i k' t ≠ 0) :
    recoveredPolicy k₀ y i k t = y i k t / ∑ k' : K, y i k' t := by
  simp [recoveredPolicy_def, hne]

/-- For any LP-feasible `y` and fallback action `k₀ : K`, `recoveredPolicy k₀ y` is a valid
randomized `T`-periodic policy. -/
theorem isPeriodicPolicy_recoveredPolicy {S K : Type*} [Fintype S] [Fintype K] {T : ℕ}
    {P : S → S → ZMod T → K → ℝ} {y : S → K → ZMod T → ℝ}
    (hy : IsMDPLPFeasible P y) (k₀ : K) :
    IsPeriodicPolicy T (recoveredPolicy k₀ y) := by
  classical
  refine ⟨fun i k t ↦ ?_, fun i t ↦ ?_⟩
  · by_cases h0 : ∑ k' : K, y i k' t = 0
    · simp only [recoveredPolicy_def, h0, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [recoveredPolicy_def, h0, ↓reduceIte]
      exact div_nonneg (hy.1 i k t) (Finset.sum_nonneg fun k' _ ↦ hy.1 i k' t)
  · by_cases h0 : ∑ k' : K, y i k' t = 0
    · have hfn : (fun k : K ↦ recoveredPolicy k₀ y i k t) =
          fun k : K ↦ @ite ℝ (k = k₀) (Classical.propDecidable _) 1 0 := by
        ext k; simp [recoveredPolicy_def, h0]
      rw [hfn]
      convert Finset.sum_ite_eq' (Finset.univ : Finset K) k₀ (fun _ ↦ (1 : ℝ))
      simp
    · have hfn : (fun k : K ↦ recoveredPolicy k₀ y i k t) =
          fun k : K ↦ y i k t / ∑ k' : K, y i k' t := by
        ext k; simp [recoveredPolicy_def, h0]
      rw [hfn, ← Finset.sum_div, div_self h0]

/-- Exact round-trip occupation identity: for any LP-feasible `y` and `k₀ : K`,
`policyOccupation (stateMarginal y) (recoveredPolicy k₀ y) = y` pointwise at all `(i, k, t)`,
including unvisited state-time pairs where `stateMarginal y t i = 0`. -/
theorem policyOccupation_recoveredPolicy {S K : Type*} [Fintype S] [Fintype K] {T : ℕ}
    {P : S → S → ZMod T → K → ℝ} {y : S → K → ZMod T → ℝ}
    (hy : IsMDPLPFeasible P y) (k₀ : K) :
    policyOccupation (stateMarginal y) (recoveredPolicy k₀ y) = y := by
  ext i k t
  rw [policyOccupation_apply, stateMarginal_apply, recoveredPolicy_def]
  by_cases h0 : ∑ k' : K, y i k' t = 0
  · simp only [h0, ↓reduceIte, zero_mul]
    have hle : y i k t ≤ ∑ k' : K, y i k' t :=
      Finset.single_le_sum (fun k' _ ↦ hy.1 i k' t) (Finset.mem_univ k)
    linarith [hy.1 i k t]
  · simp only [h0, ↓reduceIte]
    exact mul_div_cancel₀ (y i k t) h0

/-- For any LP-feasible `y` and fallback action `k₀ : K`, `stateMarginal y` is cycle-stationary
under `policyTransition P (recoveredPolicy k₀ y)`. -/
theorem isCycleStationary_stateMarginal_recoveredPolicy {S K : Type*} [Fintype S] [Fintype K]
    {T : ℕ} {P : S → S → ZMod T → K → ℝ} {y : S → K → ZMod T → ℝ}
    (hy : IsMDPLPFeasible P y) (k₀ : K) :
    IsCycleStationary (policyTransition P (recoveredPolicy k₀ y)) (stateMarginal y) := by
  refine ⟨fun t i ↦ Finset.sum_nonneg fun k _ ↦ hy.1 i k t, fun t ↦ hy.2.1 t, fun t j ↦ ?_⟩
  rw [stateMarginal_apply, hy.flow_eq t j]
  have hocc := congrFun₃ (policyOccupation_recoveredPolicy hy k₀)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [policyTransition_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, ← policyOccupation_apply, hocc i k t]

end LinearProgramAndRecovery

/-! ### 3. Global LP Attainment, Policy Equivalence, and Cyclostationary Trajectory Realization -/

section AttainmentAndCyclostationaryProcess

/-- The feasible region `{y | IsMDPLPFeasible P y}` of `\eqref{eq:MDPLP}` is compact in the
product topology on `S → K → ZMod T → ℝ`. -/
theorem isCompact_isMDPLPFeasible {S K : Type*} [Fintype S] [Fintype K] {T : ℕ}
    (P : S → S → ZMod T → K → ℝ) :
    IsCompact {y : S → K → ZMod T → ℝ | IsMDPLPFeasible P y} := by
  let box : Set (S → K → ZMod T → ℝ) :=
    Set.pi Set.univ fun _ : S ↦ Set.pi Set.univ fun _ : K ↦ Set.pi Set.univ fun _ : ZMod T ↦
      Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {y | IsMDPLPFeasible P y} ⊆ box := fun y hy i _ k _ t _ ↦
    ⟨hy.1 i k t, hy.le_one i k t⟩
  have heval : ∀ (i : S) (k : K) (t : ZMod T),
      Continuous (fun y : S → K → ZMod T → ℝ ↦ y i k t) := fun _ _ _ ↦ by fun_prop
  have hclosed : IsClosed {y : S → K → ZMod T → ℝ | IsMDPLPFeasible P y} := by
    simp only [isMDPLPFeasible_iff, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun i ↦ isClosed_iInter fun k ↦ isClosed_iInter fun t ↦
      isClosed_Ici.preimage (heval i k t)).inter
      ((isClosed_iInter fun t ↦ isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun t ↦ isClosed_iInter fun j ↦
        isClosed_eq (by fun_prop) continuous_const))
  exact hbox.of_isClosed_subset hclosed hsub

/-- Nonemptiness of the feasible polytope `{y | IsMDPLPFeasible P y}` on nonempty finite state and
action spaces (`[NeZero T]`). -/
theorem nonempty_isMDPLPFeasible {S K : Type*} [Fintype S] [Nonempty S] [Fintype K] [Nonempty K]
    {T : ℕ} [NeZero T] {P : S → S → ZMod T → K → ℝ} (hP : IsPeriodicMDPTransition T P) :
    {y : S → K → ZMod T → ℝ | IsMDPLPFeasible P y}.Nonempty := by
  have hd := isPeriodicPolicy_uniformPolicy S K T
  obtain ⟨μ, hμ⟩ := exists_isCycleStationary_policyTransition hP hd
  exact ⟨policyOccupation μ (uniformPolicy S K T), isMDPLPFeasible_policyOccupation hd hμ⟩

/-- Unconditional global attainment of an optimal solution `y*` to the periodic MDP linear program
`\eqref{eq:MDPLP}`. -/
theorem exists_isMDPLPOptimal {S K : Type*} [Fintype S] [Nonempty S] [Fintype K] [Nonempty K]
    {T : ℕ} [NeZero T] {P : S → S → ZMod T → K → ℝ} (hP : IsPeriodicMDPTransition T P)
    (c : S → K → ZMod T → ℝ) :
    ∃ y : S → K → ZMod T → ℝ, IsMDPLPOptimal P c y := by
  have hcont : Continuous (mdpCycleCost c) := by unfold mdpCycleCost; fun_prop
  obtain ⟨y, hy_mem, hy_min⟩ :=
    (isCompact_isMDPLPFeasible P).exists_isMinOn (nonempty_isMDPLPFeasible hP) hcont.continuousOn
  exact ⟨y, hy_mem, fun y' hy' ↦ hy_min hy'⟩

/-- Exact equivalence between LP optimality of `y*` in `\eqref{eq:MDPLP}` and minimizing the
cycle-averaged expected policy cost over all randomized `T`-periodic policies `d` and
cycle-stationary state distributions `μ`. -/
theorem isMDPLPOptimal_iff_forall_policy {S K : Type*} [Fintype S] [Fintype K] [Nonempty K]
    {T : ℕ} [NeZero T] {P : S → S → ZMod T → K → ℝ} {c : S → K → ZMod T → ℝ}
    {y : S → K → ZMod T → ℝ} :
    IsMDPLPOptimal P c y ↔
      IsMDPLPFeasible P y ∧
        ∀ (d : S → K → ZMod T → ℝ) (μ : ZMod T → S → ℝ),
          IsPeriodicPolicy T d → IsCycleStationary (policyTransition P d) μ →
            mdpCycleCost c y ≤ ∑ t : ZMod T, ∑ i : S, μ t i * policyStepCost c d t i := by
  refine ⟨fun ⟨hy, hopt⟩ ↦ ⟨hy, fun d μ hd hμ ↦ ?_⟩, fun ⟨hy, hpol⟩ ↦ ⟨hy, fun y' hy' ↦ ?_⟩⟩
  · rw [← mdpCycleCost_policyOccupation]
    exact hopt _ (isMDPLPFeasible_policyOccupation hd hμ)
  · let k₀ : K := Classical.arbitrary K
    have hocc := policyOccupation_recoveredPolicy hy' k₀
    calc mdpCycleCost c y
        ≤ ∑ t : ZMod T, ∑ i : S,
            stateMarginal y' t i * policyStepCost c (recoveredPolicy k₀ y') t i :=
          hpol _ _ (isPeriodicPolicy_recoveredPolicy hy' k₀)
            (isCycleStationary_stateMarginal_recoveredPolicy hy' k₀)
      _ = mdpCycleCost c (policyOccupation (stateMarginal y') (recoveredPolicy k₀ y')) :=
          (mdpCycleCost_policyOccupation c _ _).symm
      _ = mdpCycleCost c y' := by rw [hocc]

/-- The recovered policy `recoveredPolicy k₀ y` and `stateMarginal y` achieve expected cycle cost
equal to `mdpCycleCost c y`. -/
theorem sum_stateMarginal_policyStepCost_recoveredPolicy {S K : Type*} [Fintype S] [Fintype K]
    {T : ℕ} [NeZero T] {P : S → S → ZMod T → K → ℝ} {y : S → K → ZMod T → ℝ}
    (hy : IsMDPLPFeasible P y) (c : S → K → ZMod T → ℝ) (k₀ : K) :
    (∑ t : ZMod T, ∑ i : S, stateMarginal y t i * policyStepCost c (recoveredPolicy k₀ y) t i) =
      mdpCycleCost c y := by
  rw [← mdpCycleCost_policyOccupation, policyOccupation_recoveredPolicy hy k₀]

/-- Evaluation, Lebesgue integral, and Bochner integral helpers for finite weighted sums of Dirac
measures `∑ q ∈ s, ENNReal.ofReal (w q) • Measure.dirac q`. -/
private theorem finset_sum_dirac_apply {α : Type*} [MeasurableSpace α]
    (s : Finset α) (w : α → ℝ) (A : Set α) (hA : MeasurableSet A) :
    (∑ q ∈ s, ENNReal.ofReal (w q) • Measure.dirac q) A =
      ∑ q ∈ s, ENNReal.ofReal (w q) * A.indicator 1 q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, smul_apply, Measure.dirac_apply' a hA,
      smul_eq_mul, ih, Finset.sum_insert ha]

private theorem lintegral_finset_sum_dirac {α : Type*}
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (s : Finset α) (w : α → ℝ) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ q ∈ s, ENNReal.ofReal (w q) • Measure.dirac q) =
      ∑ q ∈ s, ENNReal.ofReal (w q) * f q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac' a Measurable.of_discrete, smul_eq_mul, ih, Finset.sum_insert ha]

private theorem integral_finset_sum_dirac {α : Type*}
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (s : Finset α) {w : α → ℝ} (hw : ∀ q ∈ s, 0 ≤ w q) (g : α → ℝ) :
    ∫ x, g x ∂(∑ q ∈ s, ENNReal.ofReal (w q) • Measure.dirac q) =
      ∑ q ∈ s, w q * g q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hga : ‖g a‖ₑ < ⊤ := by simp [eNorm_lt_top]
    have hint_a : Integrable g (ENNReal.ofReal (w a) • Measure.dirac a) :=
      (integrable_dirac hga).smul_measure ENNReal.ofReal_ne_top
    have hint_s : Integrable g (∑ q ∈ s, ENNReal.ofReal (w q) • Measure.dirac q) := by
      clear ha ih hint_a hw hga
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        have hgb : ‖g b‖ₑ < ⊤ := by simp [eNorm_lt_top]
        rw [Finset.sum_insert hb]
        exact ((integrable_dirac hgb).smul_measure ENNReal.ofReal_ne_top).add_measure iht
    rw [Finset.sum_insert ha, integral_add_measure hint_a hint_s, integral_smul_measure,
      integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hw a (Finset.mem_insert_self a s)),
      ih (fun q hq ↦ hw q (Finset.mem_insert_of_mem hq)), Finset.sum_insert ha]

private noncomputable def sliceMeasure {S K : Type*} [Fintype S] [Fintype K]
    [MeasurableSpace (S × K)] {T : ℕ} (y : S → K → ZMod T → ℝ) (t : ZMod T) :
    Measure (S × K) :=
  ∑ q : S × K, ENNReal.ofReal (y q.1 q.2 t) • Measure.dirac q

/-- Initial state-action probability measure on `S × K` at time `0 : ZMod T` induced by `y`. -/
noncomputable def mdpInitMeasure {S K : Type*} [Fintype S] [Fintype K]
    [MeasurableSpace (S × K)] {T : ℕ} (y : S → K → ZMod T → ℝ) : Measure (S × K) :=
  ∑ q : S × K, ENNReal.ofReal (y q.1 q.2 0) • Measure.dirac q

/-- Definitional unfolding of `mdpInitMeasure`. -/
theorem mdpInitMeasure_def {S K : Type*} [Fintype S] [Fintype K] [MeasurableSpace (S × K)]
    {T : ℕ} (y : S → K → ZMod T → ℝ) :
    mdpInitMeasure y = ∑ q : S × K, ENNReal.ofReal (y q.1 q.2 0) • Measure.dirac q := rfl

/-- When `y` is LP-feasible, `mdpInitMeasure y` is a probability measure on `S × K`. -/
theorem isProbabilityMeasure_mdpInitMeasure {S K : Type*} [Fintype S] [Fintype K]
    [MeasurableSpace (S × K)] {T : ℕ} {P : S → S → ZMod T → K → ℝ} {y : S → K → ZMod T → ℝ}
    (hy : IsMDPLPFeasible P y) : IsProbabilityMeasure (mdpInitMeasure y) := by
  refine ⟨?_⟩
  rw [mdpInitMeasure_def, finset_sum_dirac_apply _ _ _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun q _ ↦ hy.1 q.1 q.2 0, Fintype.sum_prod_type, hy.2.1 0,
    ENNReal.ofReal_one]

/-- Time-inhomogeneous `T`-periodic Markov transition kernel on state-action pairs `S × K` induced
by `P` and randomized policy `d`: from `(i, k)` at time `n : ℕ`, transition to `(j, k')` with
probability $P_{i, j, n \bmod T}(k) \, d_{j, k', (n+1) \bmod T}$. -/
noncomputable def mdpStepKernel {S K : Type*} [Fintype S] [Fintype K]
    [MeasurableSpace (S × K)] [DiscreteMeasurableSpace (S × K)] {T : ℕ}
    (P : S → S → ZMod T → K → ℝ) (d : S → K → ZMod T → ℝ) (n : ℕ) :
    Kernel (S × K) (S × K) where
  toFun p := ∑ q : S × K,
    ENNReal.ofReal (P p.1 q.1 (n : ZMod T) p.2 * d q.1 q.2 ((n + 1 : ℕ) : ZMod T)) •
      Measure.dirac q
  measurable' := Measurable.of_discrete

@[simp, grind =]
theorem mdpStepKernel_apply {S K : Type*} [Fintype S] [Fintype K]
    [MeasurableSpace (S × K)] [DiscreteMeasurableSpace (S × K)] {T : ℕ}
    (P : S → S → ZMod T → K → ℝ) (d : S → K → ZMod T → ℝ) (n : ℕ) (p : S × K) :
    mdpStepKernel P d n p = ∑ q : S × K,
      ENNReal.ofReal (P p.1 q.1 (n : ZMod T) p.2 * d q.1 q.2 ((n + 1 : ℕ) : ZMod T)) •
        Measure.dirac q := rfl

/-- `mdpStepKernel P d` is `T`-periodic in `n : ℕ`. -/
@[simp, grind =]
theorem mdpStepKernel_add_period {S K : Type*} [Fintype S] [Fintype K]
    [MeasurableSpace (S × K)] [DiscreteMeasurableSpace (S × K)] {T : ℕ}
    (P : S → S → ZMod T → K → ℝ) (d : S → K → ZMod T → ℝ) (n : ℕ) :
    mdpStepKernel P d (n + T) = mdpStepKernel P d n := by
  ext p : 1
  have h1 : ((n + T : ℕ) : ZMod T) = (n : ZMod T) := by simp
  have h2 : ((n + T + 1 : ℕ) : ZMod T) = ((n + 1 : ℕ) : ZMod T) := by
    rw [show n + T + 1 = n + 1 + T by omega, Nat.cast_add, ZMod.natCast_self, add_zero]
  simp only [mdpStepKernel_apply, h1, h2]

/-- Each `mdpStepKernel P d n` is a Markov kernel whenever `hP : IsPeriodicMDPTransition T P` and
`hd : IsPeriodicPolicy T d`. -/
theorem isMarkovKernel_mdpStepKernel {S K : Type*} [Fintype S] [Fintype K]
    [MeasurableSpace (S × K)] [DiscreteMeasurableSpace (S × K)] {T : ℕ}
    {P : S → S → ZMod T → K → ℝ} {d : S → K → ZMod T → ℝ}
    (hP : IsPeriodicMDPTransition T P) (hd : IsPeriodicPolicy T d) (n : ℕ) :
    IsMarkovKernel (mdpStepKernel P d n) := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  rw [mdpStepKernel_apply, finset_sum_dirac_apply _ _ _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun q _ ↦
    mul_nonneg (hP.1 p.1 q.1 _ p.2) (hd.1 q.1 q.2 _), Fintype.sum_prod_type]
  have hsum :
      (∑ j : S, ∑ k' : K, P p.1 j (n : ZMod T) p.2 * d j k' ((n + 1 : ℕ) : ZMod T)) = 1 := by
    calc ∑ j : S, ∑ k' : K, P p.1 j (n : ZMod T) p.2 * d j k' ((n + 1 : ℕ) : ZMod T)
        = ∑ j : S, P p.1 j (n : ZMod T) p.2 * ∑ k' : K, d j k' ((n + 1 : ℕ) : ZMod T) := by
          simp_rw [← Finset.mul_sum]
      _ = ∑ j : S, P p.1 j (n : ZMod T) p.2 := by simp [hd.sum_eq_one]
      _ = 1 := hP.sum_eq_one p.1 (n : ZMod T) p.2
  rw [hsum, ENNReal.ofReal_one]

/-- Canonical Ionescu–Tulcea trajectory probability measure on `ℕ → S × K` generated by an
LP-feasible occupation solution `y` and its recovered policy `recoveredPolicy k₀ y`. -/
noncomputable def mdpTrajectoryLaw {S K : Type*} [Fintype S] [Fintype K]
    [MeasurableSpace (S × K)] [DiscreteMeasurableSpace (S × K)] {T : ℕ}
    (k₀ : K) (P : S → S → ZMod T → K → ℝ) (y : S → K → ZMod T → ℝ)
    (hP : IsPeriodicMDPTransition T P) (hy : IsMDPLPFeasible P y) :
    Measure (ℕ → S × K) :=
  have := isMarkovKernel_mdpStepKernel hP (isPeriodicPolicy_recoveredPolicy hy k₀)
  ProbabilityTheory.inhomogMarkovLaw (mdpInitMeasure y) (mdpStepKernel P (recoveredPolicy k₀ y))

/-- `mdpTrajectoryLaw` is a probability measure on `ℕ → S × K`. -/
theorem isProbabilityMeasure_mdpTrajectoryLaw {S K : Type*} [Fintype S] [Fintype K]
    [MeasurableSpace (S × K)] [DiscreteMeasurableSpace (S × K)] {T : ℕ}
    (k₀ : K) {P : S → S → ZMod T → K → ℝ} {y : S → K → ZMod T → ℝ}
    (hP : IsPeriodicMDPTransition T P) (hy : IsMDPLPFeasible P y) :
    IsProbabilityMeasure (mdpTrajectoryLaw k₀ P y hP hy) := by
  have := isProbabilityMeasure_mdpInitMeasure hy
  have := isMarkovKernel_mdpStepKernel hP (isPeriodicPolicy_recoveredPolicy hy k₀)
  unfold mdpTrajectoryLaw
  infer_instance

private theorem inhomogMarginal_mdpStepKernel_eq_sliceMeasure {S K : Type*} [Fintype S] [Fintype K]
    [MeasurableSpace (S × K)] [DiscreteMeasurableSpace (S × K)] {T : ℕ}
    (k₀ : K) {P : S → S → ZMod T → K → ℝ} {y : S → K → ZMod T → ℝ}
    (hP : IsPeriodicMDPTransition T P) (hy : IsMDPLPFeasible P y) (n : ℕ) :
    ProbabilityTheory.inhomogMarginal (mdpInitMeasure y)
        (mdpStepKernel P (recoveredPolicy k₀ y)) n =
      sliceMeasure y (n : ZMod T) := by
  have hd := isPeriodicPolicy_recoveredPolicy hy k₀
  induction n with
  | zero => simp [mdpInitMeasure_def, sliceMeasure]
  | succ n ih =>
    rw [ProbabilityTheory.inhomogMarginal_succ, ih]
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), sliceMeasure,
      lintegral_finset_sum_dirac Finset.univ, sliceMeasure,
      finset_sum_dirac_apply Finset.univ _ s hs]
    have hstep_eval : ∀ p : S × K,
        mdpStepKernel P (recoveredPolicy k₀ y) n p s =
          ∑ q : S × K,
            ENNReal.ofReal
              (P p.1 q.1 (n : ZMod T) p.2 * recoveredPolicy k₀ y q.1 q.2 ((n + 1 : ℕ) : ZMod T)) *
              s.indicator 1 q :=
      fun p ↦ finset_sum_dirac_apply Finset.univ _ s hs
    simp_rw [hstep_eval, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    have hcoeff : (∑ p : S × K, y p.1 p.2 (n : ZMod T) *
        (P p.1 q.1 (n : ZMod T) p.2 * recoveredPolicy k₀ y q.1 q.2 ((n + 1 : ℕ) : ZMod T))) =
        y q.1 q.2 ((n + 1 : ℕ) : ZMod T) := by
      rw [Fintype.sum_prod_type]
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      rw [← hy.flow_eq (n : ZMod T) q.1, ← Nat.cast_one, ← Nat.cast_add,
        ← stateMarginal_apply, ← policyOccupation_apply,
        congrFun₃ (policyOccupation_recoveredPolicy hy k₀) q.1 q.2 ((n + 1 : ℕ) : ZMod T)]
    rw [← hcoeff, ENNReal.ofReal_sum_of_nonneg]
    · exact Finset.sum_congr rfl fun p _ ↦ (ENNReal.ofReal_mul (hy.1 p.1 p.2 _)).symm
    · exact fun p _ ↦ mul_nonneg (hy.1 p.1 p.2 _)
        (mul_nonneg (hP.1 p.1 q.1 _ p.2) (hd.1 q.1 q.2 _))

/-- Genuine measure-theoretic cyclostationarity (Section 4, lines 441–442): for every LP-feasible
`y`, the state-action coordinate process `Z t ω := ω t` on `ℕ → S × K` is strictly cyclostationary
with period `T` under `mdpTrajectoryLaw k₀ P y hP hy`. -/
theorem isCyclostationary_mdpTrajectoryLaw {S K : Type*} [Fintype S] [Fintype K]
    [MeasurableSpace (S × K)] [DiscreteMeasurableSpace (S × K)] {T : ℕ}
    (k₀ : K) {P : S → S → ZMod T → K → ℝ} {y : S → K → ZMod T → ℝ}
    (hP : IsPeriodicMDPTransition T P) (hy : IsMDPLPFeasible P y) :
    ProbabilityTheory.IsCyclostationary (fun t (ω : ℕ → S × K) ↦ ω t)
      (mdpTrajectoryLaw k₀ P y hP hy) T := by
  have := isProbabilityMeasure_mdpInitMeasure hy
  have := isMarkovKernel_mdpStepKernel hP (isPeriodicPolicy_recoveredPolicy hy k₀)
  unfold mdpTrajectoryLaw
  refine ProbabilityTheory.isCyclostationary_inhomogMarkovLaw
    (mdpStepKernel_add_period P (recoveredPolicy k₀ y)) ?_
  rw [inhomogMarginal_mdpStepKernel_eq_sliceMeasure k₀ hP hy T, ZMod.natCast_self]
  rfl

/-- Exact marginal realization (Section 4, lines 462–463): at every time `n : ℕ`, state `i : S`,
and action `k : K`, the probability under `mdpTrajectoryLaw` of `{ω | ω n = (i, k)}` equals
`y i k (n : ZMod T)`. -/
theorem mdpTrajectoryLaw_real_eval_eq {S K : Type*} [Fintype S] [Fintype K]
    [MeasurableSpace (S × K)] [DiscreteMeasurableSpace (S × K)] {T : ℕ}
    (k₀ : K) {P : S → S → ZMod T → K → ℝ} {y : S → K → ZMod T → ℝ}
    (hP : IsPeriodicMDPTransition T P) (hy : IsMDPLPFeasible P y)
    (n : ℕ) (i : S) (k : K) :
    (mdpTrajectoryLaw k₀ P y hP hy).real {ω | ω n = (i, k)} = y i k (n : ZMod T) := by
  classical
  have := isMarkovKernel_mdpStepKernel hP (isPeriodicPolicy_recoveredPolicy hy k₀)
  have hpre : {ω : ℕ → S × K | ω n = (i, k)} = (fun ω : ℕ → S × K ↦ ω n) ⁻¹' {(i, k)} := rfl
  rw [Measure.real, hpre, ← Measure.map_apply (measurable_pi_apply n) MeasurableSet.of_discrete]
  unfold mdpTrajectoryLaw
  rw [ProbabilityTheory.map_eval_inhomogMarkovLaw,
    inhomogMarginal_mdpStepKernel_eq_sliceMeasure k₀ hP hy n, sliceMeasure,
    finset_sum_dirac_apply Finset.univ _ {(i, k)} MeasurableSet.of_discrete]
  have hsum : (∑ q : S × K, ENNReal.ofReal (y q.1 q.2 (n : ZMod T)) *
      ({(i, k)} : Set (S × K)).indicator 1 q) = ENNReal.ofReal (y i k (n : ZMod T)) := by
    rw [Finset.sum_eq_single (i, k)]
    · simp
    · intro q _ hq
      rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hq), mul_zero]
    · simp
  rw [hsum, ENNReal.toReal_ofReal (hy.1 i k (n : ZMod T))]

/-- Exact expected cycle cost realization: for every cycle index `m : ℕ`, the sum over
`r : Fin T` of the expected immediate costs at times `m * T + r.1` under `mdpTrajectoryLaw`
equals `mdpCycleCost c y`. -/
theorem sum_integral_mdpTrajectoryLaw_eq_mdpCycleCost {S K : Type*} [Fintype S] [Fintype K]
    [MeasurableSpace (S × K)] [DiscreteMeasurableSpace (S × K)] {T : ℕ} [NeZero T]
    (k₀ : K) {P : S → S → ZMod T → K → ℝ} {y : S → K → ZMod T → ℝ}
    (hP : IsPeriodicMDPTransition T P) (hy : IsMDPLPFeasible P y)
    (c : S → K → ZMod T → ℝ) (m : ℕ) :
    (∑ r : Fin T, ∫ ω, c (ω (m * T + r.1)).1 (ω (m * T + r.1)).2 ((m * T + r.1 : ℕ) : ZMod T)
      ∂(mdpTrajectoryLaw k₀ P y hP hy)) = mdpCycleCost c y := by
  have := isMarkovKernel_mdpStepKernel hP (isPeriodicPolicy_recoveredPolicy hy k₀)
  have hint : ∀ n : ℕ,
      (∫ ω, c (ω n).1 (ω n).2 (n : ZMod T) ∂(mdpTrajectoryLaw k₀ P y hP hy)) =
        ∑ i : S, ∑ k : K, c i k (n : ZMod T) * y i k (n : ZMod T) := fun n ↦ by
    let g : S × K → ℝ := fun q ↦ c q.1 q.2 (n : ZMod T)
    change ∫ ω, g (ω n) ∂(mdpTrajectoryLaw k₀ P y hP hy) = _
    rw [← integral_map (measurable_pi_apply n).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
    unfold mdpTrajectoryLaw
    rw [ProbabilityTheory.map_eval_inhomogMarkovLaw,
      inhomogMarginal_mdpStepKernel_eq_sliceMeasure k₀ hP hy n, sliceMeasure,
      integral_finset_sum_dirac Finset.univ (fun q _ ↦ hy.1 q.1 q.2 _) g, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  simp_rw [hint]
  have hcast : ∀ r : Fin T, ((m * T + r.1 : ℕ) : ZMod T) = (ZMod.finEquiv T) r := fun r ↦ by
    have heq : (ZMod.finEquiv T) r = (r.1 : ZMod T) := by
      refine ZMod.val_injective T ?_
      rcases T with _ | n
      · exact (NeZero.ne 0 rfl).elim
      · simp only [ZMod.finEquiv, ZMod.val_natCast_of_lt r.isLt]
        rfl
    simp [heq]
  simp_rw [hcast]
  rw [mdpCycleCost_def]
  exact Equiv.sum_comp (ZMod.finEquiv T).toEquiv
    (fun t : ZMod T ↦ ∑ i : S, ∑ k : K, c i k t * y i k t)

end AttainmentAndCyclostationaryProcess

/-! ### 4. Subperiod Policy Comparison and Non-Degenerate Separation Witness -/

section SubperiodComparison

/-- Lift an `H`-periodic policy `d₀ : S → K → ZMod H → ℝ` to a `T`-periodic policy via
`(t.val : ZMod H)` (modeling commensurate subperiod rules such as diurnal-only plans within an
annual cycle when `H ∣ T`). -/
def liftSubperiodPolicy {S K : Type*} {H T : ℕ} (d₀ : S → K → ZMod H → ℝ) :
    S → K → ZMod T → ℝ :=
  fun i k t ↦ d₀ i k (t.val : ZMod H)

/-- Definitional unfolding of `liftSubperiodPolicy`. -/
theorem liftSubperiodPolicy_def {S K : Type*} {H T : ℕ} (d₀ : S → K → ZMod H → ℝ) :
    liftSubperiodPolicy (T := T) d₀ = fun i k (t : ZMod T) ↦ d₀ i k (t.val : ZMod H) := rfl

@[simp, grind =]
theorem liftSubperiodPolicy_apply {S K : Type*} {H T : ℕ} (d₀ : S → K → ZMod H → ℝ)
    (i : S) (k : K) (t : ZMod T) :
    liftSubperiodPolicy d₀ i k t = d₀ i k (t.val : ZMod H) := rfl

/-- Predicate characterizing `T`-periodic policies induced by lifting an `H`-periodic policy. -/
def IsSubperiodPolicy {S K : Type*} [Fintype K] (H T : ℕ) (d : S → K → ZMod T → ℝ) : Prop :=
  ∃ d₀ : S → K → ZMod H → ℝ, IsPeriodicPolicy H d₀ ∧ d = liftSubperiodPolicy d₀

/-- Definitional unfolding of `IsSubperiodPolicy`. -/
theorem isSubperiodPolicy_def {S K : Type*} [Fintype K] (H T : ℕ) (d : S → K → ZMod T → ℝ) :
    IsSubperiodPolicy H T d =
      ∃ d₀ : S → K → ZMod H → ℝ, IsPeriodicPolicy H d₀ ∧ d = liftSubperiodPolicy d₀ := rfl

@[simp, grind =]
theorem isSubperiodPolicy_iff {S K : Type*} [Fintype K] {H T : ℕ} {d : S → K → ZMod T → ℝ} :
    IsSubperiodPolicy H T d ↔
      ∃ d₀ : S → K → ZMod H → ℝ, IsPeriodicPolicy H d₀ ∧ d = liftSubperiodPolicy d₀ := Iff.rfl

/-- Every `H`-periodic randomized policy `d₀` lifts to a valid `T`-periodic randomized policy. -/
theorem isPeriodicPolicy_liftSubperiodPolicy {S K : Type*} [Fintype K] {H T : ℕ}
    {d₀ : S → K → ZMod H → ℝ} (hd₀ : IsPeriodicPolicy H d₀) :
    IsPeriodicPolicy T (liftSubperiodPolicy d₀) :=
  ⟨fun i k t ↦ hd₀.1 i k (t.val : ZMod H), fun i t ↦ hd₀.2 i (t.val : ZMod H)⟩

/-- When `H ∣ T`, evaluating `liftSubperiodPolicy d₀` at `(n : ZMod T)` agrees with `d₀` at
`(n : ZMod H)` for every discrete time `n : ℕ`. -/
theorem liftSubperiodPolicy_natCast {S K : Type*} {H T : ℕ}
    (hHT : H ∣ T) (d₀ : S → K → ZMod H → ℝ) (i : S) (k : K) (n : ℕ) :
    liftSubperiodPolicy (T := T) d₀ i k (n : ZMod T) = d₀ i k (n : ZMod H) := by
  rw [liftSubperiodPolicy_apply, ZMod.val_natCast]
  have hdiv : ((n % T + T * (n / T) : ℕ) : ZMod H) = (n : ZMod H) := by rw [Nat.mod_add_div]
  have hT0 : (T : ZMod H) = 0 := (ZMod.natCast_eq_zero_iff T H).mpr hHT
  have hmod : ((n % T : ℕ) : ZMod H) = (n : ZMod H) := by
    simpa [Nat.cast_add, Nat.cast_mul, hT0] using hdiv
  rw [hmod]

/-- Universal domination of subperiod policies: for any commensurate subperiod `H ∣ T`, the optimal
`T`-periodic LP solution `y*` achieves cycle cost at most that of every lifted `H`-periodic policy
`liftSubperiodPolicy d₀` under any cycle-stationary distribution `μ`, while `liftSubperiodPolicy d₀`
acts genuinely `H`-periodically along `ℕ`. -/
theorem mdpCycleCost_le_liftSubperiodPolicy {S K : Type*} [Fintype S] [Fintype K]
    {H T : ℕ} [NeZero T] (hHT : H ∣ T)
    {P : S → S → ZMod T → K → ℝ} {c : S → K → ZMod T → ℝ} {y : S → K → ZMod T → ℝ}
    (hy : IsMDPLPOptimal P c y) {d₀ : S → K → ZMod H → ℝ} (hd₀ : IsPeriodicPolicy H d₀)
    {μ : ZMod T → S → ℝ}
    (hμ : IsCycleStationary (policyTransition P (liftSubperiodPolicy (T := T) d₀)) μ) :
    (∀ i k (n : ℕ), liftSubperiodPolicy (T := T) d₀ i k (n : ZMod T) = d₀ i k (n : ZMod H)) ∧
      mdpCycleCost c y ≤
        ∑ t : ZMod T, ∑ i : S, μ t i * policyStepCost c (liftSubperiodPolicy (T := T) d₀) t i := by
  refine ⟨liftSubperiodPolicy_natCast hHT d₀, ?_⟩
  rw [← mdpCycleCost_policyOccupation]
  exact hy.2 _ (isMDPLPFeasible_policyOccupation (isPeriodicPolicy_liftSubperiodPolicy hd₀) hμ)

/-- Direct cycle-cost inequality for any `IsSubperiodPolicy H T d` and cycle-stationary `μ`. -/
theorem mdpCycleCost_le_of_isSubperiodPolicy {S K : Type*} [Fintype S] [Fintype K]
    {H T : ℕ} [NeZero T] {P : S → S → ZMod T → K → ℝ} {c : S → K → ZMod T → ℝ}
    {y : S → K → ZMod T → ℝ} (hy : IsMDPLPOptimal P c y)
    {d : S → K → ZMod T → ℝ} (hd : IsSubperiodPolicy H T d)
    {μ : ZMod T → S → ℝ} (hμ : IsCycleStationary (policyTransition P d) μ) :
    mdpCycleCost c y ≤ ∑ t : ZMod T, ∑ i : S, μ t i * policyStepCost c d t i := by
  rcases hd with ⟨d₀, hd₀, rfl⟩
  rw [← mdpCycleCost_policyOccupation]
  exact hy.2 _ (isMDPLPFeasible_policyOccupation (isPeriodicPolicy_liftSubperiodPolicy hd₀) hμ)

/-- Concrete two-state, two-action, `T = 2` transition kernel placing uniform probability `1 / 2`
on each next state in `Bool`. -/
noncomputable def seasonalWitnessP : Bool → Bool → ZMod 2 → Bool → ℝ :=
  fun _ _ _ _ ↦ 1 / 2

/-- State-and-season-dependent cost on `Bool × Bool × ZMod 2`: matching action `k` to season
`t = 1` incurs cost `0`, whereas mismatching incurs cost `1` in state `false` and `2` in state
`true`. -/
def seasonalWitnessCost (i k : Bool) (t : ZMod 2) : ℝ :=
  (if i then 2 else 1) * (if k = decide (t.val = 1) then 0 else 1)

/-- Optimal `2`-periodic occupation variable selecting action `false` at `t = 0` and action `true`
at `t = 1` with state probability `1 / 2` on each of the two states. -/
noncomputable def seasonalWitnessOptY : Bool → Bool → ZMod 2 → ℝ :=
  fun _ k t ↦ (1 / 2) * (if k = decide (t.val = 1) then 1 else 0)

/-- Strict seasonal advantage witness (Section 6, Table 1 qualitative phenomenon): on the
non-degenerate two-state (`Bool`), two-action (`Bool`), `T = 2` MDP `(seasonalWitnessP,
seasonalWitnessCost)`, `seasonalWitnessOptY` is an optimal `2`-periodic LP solution with cycle cost
`0`, whereas *every* `1`-periodic policy `d₀` under *every* cycle-stationary law `μ` incurs cycle
cost `3 / 2 > 0`. -/
theorem seasonalWitness_strict_subperiod_gap :
    IsPeriodicMDPTransition 2 seasonalWitnessP ∧
      IsMDPLPOptimal seasonalWitnessP seasonalWitnessCost seasonalWitnessOptY ∧
      mdpCycleCost seasonalWitnessCost seasonalWitnessOptY = 0 ∧
      ∀ (d₀ : Bool → Bool → ZMod 1 → ℝ) (μ : ZMod 2 → Bool → ℝ),
        IsPeriodicPolicy 1 d₀ →
        IsCycleStationary (policyTransition seasonalWitnessP (liftSubperiodPolicy d₀)) μ →
          mdpCycleCost seasonalWitnessCost seasonalWitnessOptY <
            ∑ t : ZMod 2, ∑ i : Bool,
              μ t i * policyStepCost seasonalWitnessCost (liftSubperiodPolicy d₀) t i := by
  have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hv0 : ZMod.val (0 : ZMod 2) = 0 := rfl
  have hv1 : ZMod.val (1 : ZMod 2) = 1 := rfl
  have ht2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := fun t ↦ by
    fin_cases t
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hP : IsPeriodicMDPTransition 2 seasonalWitnessP :=
    ⟨fun _ _ _ _ ↦ by norm_num [seasonalWitnessP],
      fun _ _ _ ↦ by simp only [Fintype.sum_bool, seasonalWitnessP]; norm_num⟩
  have hy_feas : IsMDPLPFeasible seasonalWitnessP seasonalWitnessOptY := by
    refine ⟨fun i k t ↦ by dsimp [seasonalWitnessOptY]; split_ifs <;> norm_num, fun t ↦ ?_,
      fun t j ↦ ?_⟩
    · rcases ht2 t with rfl | rfl <;>
        (simp only [Fintype.sum_bool, seasonalWitnessOptY, hv0, hv1]; norm_num)
    · rcases ht2 t with rfl | rfl <;> fin_cases j <;>
        (simp only [Fintype.sum_bool, seasonalWitnessOptY, seasonalWitnessP,
          show (1 : ZMod 2) + 1 = 0 by decide, zero_add, hv0, hv1]; norm_num)
  have hy_cost : mdpCycleCost seasonalWitnessCost seasonalWitnessOptY = 0 := by
    simp only [mdpCycleCost_def, huniv2,
      Finset.sum_insert (by decide : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2))),
      Finset.sum_singleton, Fintype.sum_bool, seasonalWitnessCost, seasonalWitnessOptY, hv0, hv1]
    norm_num
  have hy_opt : IsMDPLPOptimal seasonalWitnessP seasonalWitnessCost seasonalWitnessOptY := by
    refine ⟨hy_feas, fun y' hy' ↦ ?_⟩
    rw [hy_cost]
    refine Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
    refine mul_nonneg ?_ (hy'.1 i k t)
    dsimp [seasonalWitnessCost]
    split_ifs <;> norm_num
  refine ⟨hP, hy_opt, hy_cost, fun d₀ μ hd₀ hμ ↦ ?_⟩
  rw [hy_cost]
  have hμ_half : ∀ (t : ZMod 2) (j : Bool), μ t j = 1 / 2 := fun t j ↦ by
    have hprev := hμ.2.2 (t - 1) j
    rw [sub_add_cancel] at hprev
    rw [hprev]
    have hpt : ∀ i : Bool,
        policyTransition seasonalWitnessP (liftSubperiodPolicy d₀) (t - 1) i j = 1 / 2 := fun i ↦ by
      simp only [policyTransition_apply, seasonalWitnessP, ← Finset.sum_mul,
        (isPeriodicPolicy_liftSubperiodPolicy hd₀).sum_eq_one, one_mul]
    simp_rw [hpt, ← Finset.sum_mul, hμ.2.1 (t - 1), one_mul]
  have hf : d₀ false false 0 + d₀ false true 0 = 1 := by
    simpa [Fintype.sum_bool, add_comm] using hd₀.2 false 0
  have ht : d₀ true false 0 + d₀ true true 0 = 1 := by
    simpa [Fintype.sum_bool, add_comm] using hd₀.2 true 0
  have hval : (∑ t : ZMod 2, ∑ i : Bool,
      μ t i * policyStepCost seasonalWitnessCost (liftSubperiodPolicy d₀) t i) = 3 / 2 := by
    have hz1 : (1 : ZMod 1) = 0 := Subsingleton.elim _ _
    simp only [huniv2, Finset.sum_insert (by decide : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2))),
      Finset.sum_singleton, Fintype.sum_bool, hμ_half, policyStepCost_apply,
      liftSubperiodPolicy_apply, seasonalWitnessCost, hv0, hv1, Nat.cast_zero, Nat.cast_one, hz1]
    norm_num
    linarith
  linarith

end SubperiodComparison

end Papers.arxiv_2409_10455
