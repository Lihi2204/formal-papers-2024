module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Gugat, Michael Herty, Jiehong Liu,
   Chiara Segala, "The turnpike property for high-dimensional interacting agent systems in
   discrete time", arXiv:2404.06134 (v1), https://arxiv.org/abs/2404.06134. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06134.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Discrete-Time Multi-Agent Optimal Control: Dynamic Programming and Existence

Cost non-negativity, optimal value bounds, static equilibrium properties, uncontrolled total-sum
conservation under symmetric interaction kernels, the discrete dynamic programming principle
(Bellman's principle of optimality), and existence of finite-horizon optimal controls via
finite-dimensional compactness and coercivity.

## Main declarations

- `Papers.arxiv_2404_06134.runningCost_nonneg`, `Papers.arxiv_2404_06134.discreteCost_nonneg`,
  `Papers.arxiv_2404_06134.discreteCost_bddBelow`,
  `Papers.arxiv_2404_06134.optimalValue_le_discreteCost`,
  `Papers.arxiv_2404_06134.optimalValue_nonneg`,
  `Papers.arxiv_2404_06134.isOptimalControl_le`,
  `Papers.arxiv_2404_06134.isOptimalControl_of_forall_le`: non-negativity, lower boundedness,
  and optimality characterization for `discreteCost` and `optimalValue`.
- `Papers.arxiv_2404_06134.isStationaryPair_constAgentState_zero`,
  `Papers.arxiv_2404_06134.runningCost_constAgentState_zero`,
  `Papers.arxiv_2404_06134.supplyRate_eq_runningCost`,
  `Papers.arxiv_2404_06134.runningCost_eq_zero_iff`,
  `Papers.arxiv_2404_06134.eulerTrajectory_constAgentState_zero`,
  `Papers.arxiv_2404_06134.optimalValue_constAgentState_eq_zero`,
  `Papers.arxiv_2404_06134.uncontrolled_sum_eq_of_symmetric`: static equilibrium properties at
  the consensus state `\bar{ψ}` and mean conservation for symmetric kernels.
- `Papers.arxiv_2404_06134.discreteCost_add`,
  `Papers.arxiv_2404_06134.optimalValue_le_add`,
  `Papers.arxiv_2404_06134.isOptimalControl_shift`: horizon splitting, dynamic programming
  inequality, and Bellman sub-optimality of shifted optimal controls.
- `Papers.arxiv_2404_06134.exists_isOptimalControl`: existence of a minimizing control
  sequence `uOpt : ℕ → AgentState d N` for any continuous kernel `P` and `N, h, γ > 0`.

## Source correspondence

In `arXiv:2404.06134v1`:
- Section 2, Eqs. (11)--(13): static equilibrium at `(\bar{ψ}, 0)` and zero optimal value at
  consensus.
- Section 2, Lemma 2.1: discrete dynamic programming principle (`optimalValue_le_add`,
  `isOptimalControl_shift`, `isOptimalControl_shift_of_times`).
- Section 5 (Test 1): conservation of total agent sum for uncontrolled dynamics under symmetric
  interaction kernels (`uncontrolled_sum_eq_of_symmetric`).
-/

public section

namespace Papers.arxiv_2404_06134

/-! ### 1. Cost and optimal value API -/

section CostAndOptimalValue

/-- Non-negativity of the running tracking-plus-Tikhonov cost `g(ψ, u)` for `γ ≥ 0`. -/
theorem runningCost_nonneg {d N : ℕ} {γ : ℝ} {ψBar : EuclideanSpace ℝ (Fin d)}
    {ψ u : AgentState d N} (_ : 0 < N) (hγ : 0 ≤ γ) :
    0 ≤ runningCost γ ψBar ψ u := by
  rw [runningCost_def]
  exact mul_nonneg (by positivity)
    (add_nonneg (agentNormSq_nonneg _) (mul_nonneg hγ (agentNormSq_nonneg _)))

/-- Non-negativity of the finite-horizon discrete objective `J_N` for `h ≥ 0` and `γ ≥ 0`. -/
theorem discreteCost_nonneg {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ} {ψBar : EuclideanSpace ℝ (Fin d)} {h : ℝ} {M : ℕ}
    {ψ₀ : AgentState d N} {u : ℕ → AgentState d N}
    (hN : 0 < N) (hh : 0 ≤ h) (hγ : 0 ≤ γ) :
    0 ≤ discreteCost P γ ψBar h M ψ₀ u := by
  rw [discreteCost_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg hh (runningCost_nonneg hN hγ)

/-- The range of the finite-horizon objective over all control sequences is bounded below. -/
theorem discreteCost_bddBelow {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ} {ψBar : EuclideanSpace ℝ (Fin d)} {h : ℝ} {M : ℕ}
    {ψ₀ : AgentState d N}
    (hN : 0 < N) (hh : 0 ≤ h) (hγ : 0 ≤ γ) :
    BddBelow (Set.range fun u : ℕ → AgentState d N ↦ discreteCost P γ ψBar h M ψ₀ u) :=
  ⟨0, by rintro _ ⟨u, rfl⟩; exact discreteCost_nonneg hN hh hγ⟩

/-- The optimal value `v_N(ψ₀)` is at most the discrete cost of any admissible control `u`. -/
theorem optimalValue_le_discreteCost {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ} {ψBar : EuclideanSpace ℝ (Fin d)} {h : ℝ} {M : ℕ}
    {ψ₀ : AgentState d N} {u : ℕ → AgentState d N}
    (hN : 0 < N) (hh : 0 ≤ h) (hγ : 0 ≤ γ) :
    optimalValue P γ ψBar h M ψ₀ ≤ discreteCost P γ ψBar h M ψ₀ u := by
  rw [optimalValue_def]
  exact csInf_le (discreteCost_bddBelow hN hh hγ) ⟨u, rfl⟩

/-- Non-negativity of the optimal value `v_N(ψ₀)` for `h ≥ 0` and `γ ≥ 0`. -/
theorem optimalValue_nonneg {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ} {ψBar : EuclideanSpace ℝ (Fin d)} {h : ℝ} {M : ℕ}
    {ψ₀ : AgentState d N}
    (hN : 0 < N) (hh : 0 ≤ h) (hγ : 0 ≤ γ) :
    0 ≤ optimalValue P γ ψBar h M ψ₀ := by
  rw [optimalValue_def]
  exact le_csInf ⟨_, ⟨0, rfl⟩⟩ (by rintro _ ⟨u, rfl⟩; exact discreteCost_nonneg hN hh hγ)

/-- An optimal control achieves a discrete cost no larger than any competing control `u`. -/
theorem isOptimalControl_le {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ} {ψBar : EuclideanSpace ℝ (Fin d)} {h : ℝ} {M : ℕ}
    {ψ₀ : AgentState d N} {uOpt : ℕ → AgentState d N}
    (hN : 0 < N) (hh : 0 ≤ h) (hγ : 0 ≤ γ)
    (hOpt : IsOptimalControl P γ ψBar h M ψ₀ uOpt)
    (u : ℕ → AgentState d N) :
    discreteCost P γ ψBar h M ψ₀ uOpt ≤ discreteCost P γ ψBar h M ψ₀ u := by
  rw [isOptimalControl_iff] at hOpt
  rw [hOpt]
  exact optimalValue_le_discreteCost hN hh hγ

/-- Any control whose discrete cost is at most that of every competing control is optimal. -/
theorem isOptimalControl_of_forall_le {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ} {ψBar : EuclideanSpace ℝ (Fin d)} {h : ℝ} {M : ℕ}
    {ψ₀ : AgentState d N} {uOpt : ℕ → AgentState d N}
    (hMin : ∀ u, discreteCost P γ ψBar h M ψ₀ uOpt ≤ discreteCost P γ ψBar h M ψ₀ u) :
    IsOptimalControl P γ ψBar h M ψ₀ uOpt := by
  rw [isOptimalControl_iff, optimalValue_def]
  apply le_antisymm
  · exact le_csInf ⟨_, ⟨uOpt, rfl⟩⟩ (by rintro _ ⟨u, rfl⟩; exact hMin u)
  · exact csInf_le ⟨discreteCost P γ ψBar h M ψ₀ uOpt, by rintro _ ⟨u, rfl⟩; exact hMin u⟩
      ⟨uOpt, rfl⟩

end CostAndOptimalValue

/-! ### 2. Static equilibrium and uncontrolled mean conservation -/

section StaticAndConservation

/-- The consensus configuration `constAgentState N ψBar` with zero control is stationary. -/
theorem isStationaryPair_constAgentState_zero {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ψBar : EuclideanSpace ℝ (Fin d)} (_ : 0 < N) :
    IsStationaryPair P (constAgentState N ψBar) 0 := by
  rw [isStationaryPair_iff]
  ext k
  simp

/-- The running cost vanishes at the stationary consensus pair `(constAgentState N ψBar, 0)`. -/
theorem runningCost_constAgentState_zero {d N : ℕ} {γ : ℝ}
    {ψBar : EuclideanSpace ℝ (Fin d)} :
    runningCost γ ψBar (constAgentState N ψBar) 0 = 0 := by
  rw [runningCost_def, sub_self]
  simp

/-- The consensus pair `(constAgentState N ψBar, 0)` minimizes the static cost `runningCost`
among all stationary state-control pairs `IsStationaryPair P ψStat uStat`. -/
theorem static_problem_optimal {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ} {ψBar : EuclideanSpace ℝ (Fin d)}
    (hN : 0 < N) (hγ : 0 ≤ γ) :
    IsStationaryPair P (constAgentState N ψBar) 0 ∧
      ∀ ψStat uStat : AgentState d N,
        IsStationaryPair P ψStat uStat →
        runningCost γ ψBar (constAgentState N ψBar) 0 ≤ runningCost γ ψBar ψStat uStat := by
  refine ⟨isStationaryPair_constAgentState_zero hN, fun ψStat uStat _ ↦ ?_⟩
  rw [runningCost_constAgentState_zero]
  exact runningCost_nonneg hN hγ

/-- Since `g(\bar{ψ}, 0) = 0`, the supply rate `ω(ψ, u)` coincides with `g(ψ, u)`. -/
theorem supplyRate_eq_runningCost {d N : ℕ} {γ : ℝ}
    {ψBar : EuclideanSpace ℝ (Fin d)} {ψ u : AgentState d N} :
    supplyRate γ ψBar ψ u = runningCost γ ψBar ψ u := by
  rw [supplyRate_def, runningCost_constAgentState_zero, sub_zero]

private lemma agentNormSq_eq_zero_iff {d N : ℕ} (w : AgentState d N) :
    agentNormSq w = 0 ↔ w = 0 := by
  rw [agentNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

/-- For `N > 0` and `γ > 0`, `g(ψ, u) = 0` holds if and only if `ψ = constAgentState N ψBar`
and `u = 0`. -/
theorem runningCost_eq_zero_iff {d N : ℕ} {γ : ℝ}
    {ψBar : EuclideanSpace ℝ (Fin d)} {ψ u : AgentState d N}
    (hN : 0 < N) (hγ : 0 < γ) :
    runningCost γ ψBar ψ u = 0 ↔ ψ = constAgentState N ψBar ∧ u = 0 := by
  constructor
  · intro h
    rw [runningCost_def, mul_eq_zero] at h
    have hpos : (1 / (N : ℝ)) ≠ 0 := by positivity
    have hsum : agentNormSq (ψ - constAgentState N ψBar) + γ * agentNormSq u = 0 :=
      h.resolve_left hpos
    rw [add_eq_zero_iff_of_nonneg (agentNormSq_nonneg _)
      (mul_nonneg hγ.le (agentNormSq_nonneg _))] at hsum
    rcases hsum with ⟨hψ, hu⟩
    rw [mul_eq_zero] at hu
    have hu₀ : agentNormSq u = 0 := hu.resolve_left hγ.ne'
    exact ⟨sub_eq_zero.mp ((agentNormSq_eq_zero_iff _).mp hψ),
      (agentNormSq_eq_zero_iff _).mp hu₀⟩
  · rintro ⟨rfl, rfl⟩
    exact runningCost_constAgentState_zero

/-- Starting at `constAgentState N ψBar` with identically zero control, the explicit-Euler
trajectory remains at `constAgentState N ψBar` at every step. -/
theorem eulerTrajectory_constAgentState_zero {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {h : ℝ} {ψBar : EuclideanSpace ℝ (Fin d)} (hN : 0 < N) :
    ∀ i : ℕ, eulerTrajectory P h (constAgentState N ψBar) 0 i = constAgentState N ψBar
  | 0 => by simp
  | i + 1 => by
    have hstat : agentDrift P (constAgentState N ψBar) 0 = 0 :=
      isStationaryPair_constAgentState_zero hN
    rw [eulerTrajectory_succ, eulerTrajectory_constAgentState_zero hN i,
      eulerStep_def, Pi.zero_apply, hstat, smul_zero, add_zero]

/-- Starting at the consensus configuration `constAgentState N ψBar`, the optimal value is `0`. -/
theorem optimalValue_constAgentState_eq_zero {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ} {ψBar : EuclideanSpace ℝ (Fin d)} {h : ℝ} {M : ℕ}
    (hN : 0 < N) (hh : 0 ≤ h) (hγ : 0 ≤ γ) :
    optimalValue P γ ψBar h M (constAgentState N ψBar) = 0 := by
  apply le_antisymm _ (optimalValue_nonneg hN hh hγ)
  refine (optimalValue_le_discreteCost (u := 0) hN hh hγ).trans_eq ?_
  rw [discreteCost_def]
  apply Finset.sum_eq_zero fun i _ ↦ ?_
  rw [eulerTrajectory_constAgentState_zero hN i, Pi.zero_apply,
    runningCost_constAgentState_zero, mul_zero]

private lemma sum_agentDrift_zero_of_symmetric {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : IsSymmetricKernel P) (ψ : AgentState d N) :
    ∑ k : Fin N, agentDrift P ψ 0 k = 0 := by
  simp only [agentDrift_apply, Pi.zero_apply, add_zero, ← Finset.smul_sum]
  suffices hsum : ∑ k : Fin N, ∑ l : Fin N, P (ψ k) (ψ l) • (ψ l - ψ k) = 0 by
    rw [hsum, smul_zero]
  set S : EuclideanSpace ℝ (Fin d) :=
    ∑ k : Fin N, ∑ l : Fin N, P (ψ k) (ψ l) • (ψ l - ψ k)
  have hswap : S = -S := by
    calc
      S = ∑ l : Fin N, ∑ k : Fin N, P (ψ k) (ψ l) • (ψ l - ψ k) := Finset.sum_comm
      _ = ∑ k : Fin N, ∑ l : Fin N, P (ψ l) (ψ k) • (ψ k - ψ l) := rfl
      _ = ∑ k : Fin N, ∑ l : Fin N, -(P (ψ k) (ψ l) • (ψ l - ψ k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hP (ψ l) (ψ k), ← neg_sub (ψ l) (ψ k), smul_neg]
      _ = -S := by simp [S, Finset.sum_neg_distrib]
  have htwo : (2 : ℝ) • S = 0 := by
    rw [two_smul]
    nth_rw 2 [hswap]
    exact add_neg_cancel S
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- When `P` is symmetric (`P(x, y) = P(y, x)`), the uncontrolled explicit-Euler dynamics
conserves the total agent sum `∑_k ψ_k^i = ∑_k ψ_k^0` at every step `i`. -/
theorem uncontrolled_sum_eq_of_symmetric {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {h : ℝ} {ψ₀ : AgentState d N}
    (hP : IsSymmetricKernel P) (_ : 0 < N) :
    ∀ i : ℕ, ∑ k : Fin N, eulerTrajectory P h ψ₀ 0 i k = ∑ k : Fin N, ψ₀ k
  | 0 => by simp
  | i + 1 => by
    rw [eulerTrajectory_succ, Pi.zero_apply]
    simp only [eulerStep_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
      sum_agentDrift_zero_of_symmetric hP, smul_zero, add_zero]
    exact uncontrolled_sum_eq_of_symmetric hP ‹0 < N› i

end StaticAndConservation

/-! ### 3. Discrete dynamic programming principle -/

section DynamicProgrammingPrinciple

/-- Additivity of the discrete finite-horizon cost across a split horizon `a + b`. -/
theorem discreteCost_add {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ} {ψBar : EuclideanSpace ℝ (Fin d)} {h : ℝ}
    (a b : ℕ) (ψ₀ : AgentState d N) (u : ℕ → AgentState d N) :
    discreteCost P γ ψBar h (a + b) ψ₀ u =
      discreteCost P γ ψBar h a ψ₀ u +
        discreteCost P γ ψBar h b (eulerTrajectory P h ψ₀ u a) (fun k ↦ u (a + k)) := by
  rw [discreteCost_def, discreteCost_def, discreteCost_def, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eulerTrajectory_add]

/-- Dynamic programming inequality: splitting horizon `a + b` at step `a` bounds `v_{a+b}(ψ₀)`
by the initial `a`-step cost plus the optimal value from the intermediate state `ψ^a`. -/
theorem optimalValue_le_add {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ} {ψBar : EuclideanSpace ℝ (Fin d)} {h : ℝ}
    (hN : 0 < N) (hh : 0 ≤ h) (hγ : 0 ≤ γ)
    (a b : ℕ) (ψ₀ : AgentState d N) (u : ℕ → AgentState d N) :
    optimalValue P γ ψBar h (a + b) ψ₀ ≤
      discreteCost P γ ψBar h a ψ₀ u +
        optimalValue P γ ψBar h b (eulerTrajectory P h ψ₀ u a) := by
  suffices hsub :
      optimalValue P γ ψBar h (a + b) ψ₀ - discreteCost P γ ψBar h a ψ₀ u ≤
        optimalValue P γ ψBar h b (eulerTrajectory P h ψ₀ u a) by
    linarith
  nth_rw 2 [optimalValue_def]
  refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨w, rfl⟩
  let uConcat : ℕ → AgentState d N := fun t ↦ if t < a then u t else w (t - a)
  have hPrefix : ∀ t < a, uConcat t = u t := fun t ht ↦
    ite_eq_left_iff.mpr fun hnt ↦ absurd ht hnt
  have hTrajA : eulerTrajectory P h ψ₀ uConcat a = eulerTrajectory P h ψ₀ u a :=
    eulerTrajectory_congr_control P h ψ₀ hPrefix
  have hCostA : discreteCost P γ ψBar h a ψ₀ uConcat = discreteCost P γ ψBar h a ψ₀ u := by
    rw [discreteCost_def, discreteCost_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiLt : i < a := Finset.mem_range.mp hi
    have hTrajI : eulerTrajectory P h ψ₀ uConcat i = eulerTrajectory P h ψ₀ u i :=
      eulerTrajectory_congr_control P h ψ₀ fun t ht ↦ hPrefix t (lt_trans ht hiLt)
    rw [hTrajI, hPrefix i hiLt]
  have hSuffix : (fun k ↦ uConcat (a + k)) = w := by
    ext k
    simp [uConcat]
  have hLe :
      optimalValue P γ ψBar h (a + b) ψ₀ ≤
        discreteCost P γ ψBar h (a + b) ψ₀ uConcat :=
    optimalValue_le_discreteCost hN hh hγ
  rw [discreteCost_add, hCostA, hTrajA, hSuffix] at hLe
  linarith

/-- Bellman's principle of optimality: any tail `k ↦ uOpt (a + k)` of an optimal control `uOpt`
on horizon `L ≥ a` is optimal for the remaining horizon `L - a` starting from `ψ^a`. -/
theorem isOptimalControl_shift {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ} {ψBar : EuclideanSpace ℝ (Fin d)} {h : ℝ}
    (hN : 0 < N) (hh : 0 ≤ h) (hγ : 0 ≤ γ)
    {L a : ℕ} {ψ₀ : AgentState d N} {uOpt : ℕ → AgentState d N}
    (ha : a ≤ L) (hOpt : IsOptimalControl P γ ψBar h L ψ₀ uOpt) :
    IsOptimalControl P γ ψBar h (L - a) (eulerTrajectory P h ψ₀ uOpt a)
      (fun k ↦ uOpt (a + k)) := by
  apply le_antisymm _ (optimalValue_le_discreteCost hN hh hγ)
  have hSplit : a + (L - a) = L := Nat.add_sub_of_le ha
  have hBellman := optimalValue_le_add (P := P) (γ := γ) (ψBar := ψBar) (h := h)
    hN hh hγ a (L - a) ψ₀ uOpt
  have hCostSplit := discreteCost_add (P := P) (γ := γ) (ψBar := ψBar) (h := h)
    a (L - a) ψ₀ uOpt
  rw [hSplit] at hBellman hCostSplit
  rw [isOptimalControl_iff] at hOpt
  linarith

/-- Dynamic programming principle indexed by grid times `t₀ < t_a < t_L` with
`t_a - t₀ = a * h` and `t_L - t₀ = L * h`. -/
theorem isOptimalControl_shift_of_times {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ} {ψBar : EuclideanSpace ℝ (Fin d)} {h t₀ t_a t_L : ℝ}
    (hN : 0 < N) (hh : 0 < h) (hγ : 0 ≤ γ)
    {L a : ℕ} {ψ₀ : AgentState d N} {uOpt : ℕ → AgentState d N}
    (hta : t₀ < t_a) (haL : t_a < t_L)
    (ha : t_a - t₀ = (a : ℝ) * h) (hL : t_L - t₀ = (L : ℝ) * h)
    (hOpt : IsOptimalControl P γ ψBar h L ψ₀ uOpt) :
    0 < a ∧ t_L - t_a = ((L - a : ℕ) : ℝ) * h ∧
      IsOptimalControl P γ ψBar h (L - a) (eulerTrajectory P h ψ₀ uOpt a)
        (fun k ↦ uOpt (a + k)) := by
  have hposA : (0 : ℝ) < (a : ℝ) * h := ha ▸ sub_pos.mpr hta
  have haPos : 0 < a := Nat.cast_pos.mp (pos_of_mul_pos_left hposA hh.le)
  have hposAL : (0 : ℝ) < ((L : ℝ) - (a : ℝ)) * h := by
    have hdiff : t_L - t_a = ((L : ℝ) - (a : ℝ)) * h := by linarith
    exact hdiff ▸ sub_pos.mpr haL
  have haLe : a ≤ L := by
    have hdiffPos : (0 : ℝ) < (L : ℝ) - (a : ℝ) := pos_of_mul_pos_left hposAL hh.le
    exact (Nat.cast_lt.mp (sub_pos.mp hdiffPos)).le
  refine ⟨haPos, ?_, isOptimalControl_shift hN hh.le hγ haLe hOpt⟩
  rw [Nat.cast_sub haLe]
  linarith

end DynamicProgrammingPrinciple

/-! ### 4. Existence of finite-horizon optimal controls -/

section ExistenceOfOptimalControl

private def extendControl {d N M : ℕ} (v : Fin M → AgentState d N) (i : ℕ) : AgentState d N :=
  if hi : i < M then v ⟨i, hi⟩ else 0

private def truncateControl {d N : ℕ} (M : ℕ) (u : ℕ → AgentState d N) : Fin M → AgentState d N :=
  fun i ↦ u i

private lemma extendControl_truncateControl {d N : ℕ} (M : ℕ) (u : ℕ → AgentState d N)
    {t : ℕ} (ht : t < M) :
    extendControl (truncateControl M u) t = u t := by
  simp [extendControl, truncateControl, ht]

private lemma discreteCost_extendControl_truncateControl {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d)) (h : ℝ) (M : ℕ)
    (ψ₀ : AgentState d N) (u : ℕ → AgentState d N) :
    discreteCost P γ ψBar h M ψ₀ (extendControl (truncateControl M u)) =
      discreteCost P γ ψBar h M ψ₀ u := by
  rw [discreteCost_def, discreteCost_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiLt : i < M := Finset.mem_range.mp hi
  have hTraj :
      eulerTrajectory P h ψ₀ (extendControl (truncateControl M u)) i =
        eulerTrajectory P h ψ₀ u i :=
    eulerTrajectory_congr_control P h ψ₀ fun t ht ↦
      extendControl_truncateControl M u (lt_trans ht hiLt)
  rw [hTraj, extendControl_truncateControl M u hiLt]

private lemma continuous_finset_sum' {α ι M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) (f : ι → α → M)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_eulerStep {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : Continuous (Function.uncurry P)) (h : ℝ) :
    Continuous (fun p : AgentState d N × AgentState d N ↦ eulerStep P h p.1 p.2) := by
  refine continuous_pi fun k ↦ ?_
  simp only [eulerStep_apply, agentDrift_apply]
  refine ((continuous_apply k).comp continuous_fst).add (Continuous.const_smul ?_ h)
  refine (Continuous.const_smul
    (continuous_finset_sum' Finset.univ
      (fun (l : Fin N) (p : AgentState d N × AgentState d N) ↦
        P (p.1 k) (p.1 l) • (p.1 l - p.1 k))
      fun l _ ↦ ?_) (1 / (N : ℝ))).add
    ((continuous_apply k).comp continuous_snd)
  have hPkl : Continuous (fun p : AgentState d N × AgentState d N ↦ P (p.1 k) (p.1 l)) :=
    hP.comp (f := fun p : AgentState d N × AgentState d N ↦ (p.1 k, p.1 l))
      (((continuous_apply k).comp continuous_fst).prodMk
        ((continuous_apply l).comp continuous_fst))
  exact hPkl.smul (((continuous_apply l).comp continuous_fst).sub
    ((continuous_apply k).comp continuous_fst))

private lemma continuous_extendControl_eval {d N M : ℕ} (i : ℕ) :
    Continuous (fun v : Fin M → AgentState d N ↦ extendControl v i) := by
  by_cases hi : i < M
  · simpa [extendControl, hi] using continuous_apply (⟨i, hi⟩ : Fin M)
  · simpa [extendControl, hi] using continuous_const

private lemma continuous_eulerTrajectory_eval {d N : ℕ} {α : Type*} [TopologicalSpace α]
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : Continuous (Function.uncurry P)) (h : ℝ) (ψ₀ : AgentState d N)
    (u : α → ℕ → AgentState d N) (hu : ∀ i : ℕ, Continuous (fun a ↦ u a i)) :
    ∀ i : ℕ, Continuous (fun a ↦ eulerTrajectory P h ψ₀ (u a) i)
  | 0 => by
    simpa using continuous_const
  | i + 1 => by
    simp only [eulerTrajectory_succ]
    exact (continuous_eulerStep hP h).comp
      ((continuous_eulerTrajectory_eval hP h ψ₀ u hu i).prodMk (hu i))

private lemma continuous_runningCost_pair {d N : ℕ} (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun p : AgentState d N × AgentState d N ↦ runningCost γ ψBar p.1 p.2) := by
  simp only [runningCost_def, agentNormSq_def]
  refine Continuous.const_smul (Continuous.add ?_ (Continuous.const_smul ?_ γ)) (1 / (N : ℝ))
  · refine continuous_finset_sum' Finset.univ
      (fun (k : Fin N) (p : AgentState d N × AgentState d N) ↦
        ‖(p.1 - constAgentState N ψBar) k‖ ^ 2) fun k _ ↦ ?_
    exact (((continuous_apply k).comp continuous_fst).sub continuous_const).norm.pow 2
  · refine continuous_finset_sum' Finset.univ
      (fun (k : Fin N) (p : AgentState d N × AgentState d N) ↦ ‖p.2 k‖ ^ 2) fun k _ ↦ ?_
    exact ((continuous_apply k).comp continuous_snd).norm.pow 2

private lemma continuous_discreteCost_eval {d N : ℕ} {α : Type*} [TopologicalSpace α]
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : Continuous (Function.uncurry P)) (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d))
    (h : ℝ) (M : ℕ) (ψ₀ : AgentState d N)
    (u : α → ℕ → AgentState d N) (hu : ∀ i : ℕ, Continuous (fun a ↦ u a i)) :
    Continuous (fun a ↦ discreteCost P γ ψBar h M ψ₀ (u a)) := by
  simp only [discreteCost_def]
  refine continuous_finset_sum' (Finset.range M)
    (fun (i : ℕ) (a : α) ↦
      h * runningCost γ ψBar (eulerTrajectory P h ψ₀ (u a) i) (u a i))
    fun i _ ↦ Continuous.const_smul ?_ h
  exact (continuous_runningCost_pair γ ψBar).comp
    (g := fun p : AgentState d N × AgentState d N ↦ runningCost γ ψBar p.1 p.2)
    (f := fun a : α ↦ (eulerTrajectory P h ψ₀ (u a) i, u a i))
    ((continuous_eulerTrajectory_eval hP h ψ₀ u hu i).prodMk (hu i))

private lemma continuous_discreteCost_extendControl {d N M : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : Continuous (Function.uncurry P)) (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d))
    (h : ℝ) (ψ₀ : AgentState d N) :
    Continuous (fun v : Fin M → AgentState d N ↦
      discreteCost P γ ψBar h M ψ₀ (extendControl v)) :=
  continuous_discreteCost_eval hP γ ψBar h M ψ₀ extendControl continuous_extendControl_eval

private lemma discreteCost_extendControl_ge {d N M : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ} {ψBar : EuclideanSpace ℝ (Fin d)} {h : ℝ}
    (hh : 0 ≤ h) (_ : 0 ≤ γ) (ψ₀ : AgentState d N) (v : Fin M → AgentState d N) :
    (h * γ / (N : ℝ)) * ∑ i : Fin M, ∑ k : Fin N, ‖v i k‖ ^ 2 ≤
      discreteCost P γ ψBar h M ψ₀ (extendControl v) := by
  rw [discreteCost_def, ← Fin.sum_univ_eq_sum_range]
  have hFactor :
      (h * γ / (N : ℝ)) * ∑ i : Fin M, ∑ k : Fin N, ‖v i k‖ ^ 2 =
        ∑ i : Fin M, h * ((1 / (N : ℝ)) * (γ * ∑ k : Fin N, ‖v i k‖ ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hFactor]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ hh
  rw [runningCost_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hv : extendControl v i = v i := by simp [extendControl, i.isLt]
  rw [hv, agentNormSq_def]
  exact le_add_of_nonneg_of_le (agentNormSq_nonneg _) le_rfl

private lemma exists_entry_gt_of_norm_gt {d N M : ℕ}
    {v : Fin M → AgentState d N} {R : ℝ} (hR : 0 ≤ R) (hv : R < ‖v‖) :
    ∃ (i : Fin M) (k : Fin N), R < ‖v i k‖ := by
  by_contra hAll
  push Not at hAll
  have hNorm : ‖v‖ ≤ R := by
    rw [pi_norm_le_iff_of_nonneg hR]
    intro i
    rw [pi_norm_le_iff_of_nonneg hR]
    intro k
    exact hAll i k
  exact not_lt_of_ge hNorm hv

/-- Existence of an optimal control sequence `uOpt : ℕ → AgentState d N` for any continuous
interaction kernel `P`, positive agent count `N > 0`, positive step size `h > 0`, and positive
control penalty `γ > 0`. -/
theorem exists_isOptimalControl {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ} {ψBar : EuclideanSpace ℝ (Fin d)} {h : ℝ}
    (hP : Continuous (Function.uncurry P))
    (hN : 0 < N) (hh : 0 < h) (hγ : 0 < γ)
    (M : ℕ) (ψ₀ : AgentState d N) :
    ∃ uOpt : ℕ → AgentState d N, IsOptimalControl P γ ψBar h M ψ₀ uOpt := by
  let J : (Fin M → AgentState d N) → ℝ := fun v ↦ discreteCost P γ ψBar h M ψ₀ (extendControl v)
  have hJCont : Continuous J := continuous_discreteCost_extendControl hP γ ψBar h ψ₀
  let c : ℝ := h * γ / (N : ℝ)
  have hc : 0 < c := by positivity
  have hJ0 : 0 ≤ J 0 := discreteCost_nonneg hN hh.le hγ.le
  let R : ℝ := Real.sqrt (J 0 / c) + 1
  have hR : 0 < R := by positivity
  have hR2 : J 0 < c * R ^ 2 := by
    have hlt : Real.sqrt (J 0 / c) < R := by simp [R]
    have hsq : J 0 / c < R ^ 2 := by
      calc
        J 0 / c = Real.sqrt (J 0 / c) ^ 2 := (Real.sq_sqrt (div_nonneg hJ0 hc.le)).symm
        _ < R ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hR])
    exact ((div_lt_iff₀ hc).mp hsq).trans_eq (mul_comm _ _)
  have hCompact : IsCompact (Metric.closedBall (0 : Fin M → AgentState d N) R) :=
    isCompact_closedBall 0 R
  have hNonempty : (Metric.closedBall (0 : Fin M → AgentState d N) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨vOpt, hvOptMem, hvOptMin⟩ :=
    hCompact.exists_isMinOn hNonempty hJCont.continuousOn
  have hvOptLe0 : J vOpt ≤ J 0 := hvOptMin (Metric.mem_closedBall_self hR.le)
  have hvOptAll : ∀ v : Fin M → AgentState d N, J vOpt ≤ J v := by
    intro v
    by_cases hv : v ∈ Metric.closedBall (0 : Fin M → AgentState d N) R
    · exact hvOptMin hv
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
      obtain ⟨i₀, k₀, hik₀⟩ := exists_entry_gt_of_norm_gt hR.le hv
      have hSqLe : R ^ 2 ≤ ∑ i : Fin M, ∑ k : Fin N, ‖v i k‖ ^ 2 := by
        calc
          R ^ 2 ≤ ‖v i₀ k₀‖ ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg hR.le, abs_of_nonneg (norm_nonneg _)]
            exact hik₀.le)
          _ ≤ ∑ k : Fin N, ‖v i₀ k‖ ^ 2 :=
            Finset.single_le_sum (f := fun k : Fin N ↦ ‖v i₀ k‖ ^ 2)
              (fun k _ ↦ sq_nonneg _) (Finset.mem_univ k₀)
          _ ≤ ∑ i : Fin M, ∑ k : Fin N, ‖v i k‖ ^ 2 :=
            Finset.single_le_sum (f := fun i : Fin M ↦ ∑ k : Fin N, ‖v i k‖ ^ 2)
              (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
      have hCoercive : J 0 ≤ J v := by
        calc
          J 0 ≤ c * R ^ 2 := hR2.le
          _ ≤ c * ∑ i : Fin M, ∑ k : Fin N, ‖v i k‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hSqLe hc.le
          _ ≤ J v := discreteCost_extendControl_ge hh.le hγ.le ψ₀ v
      exact hvOptLe0.trans hCoercive
  refine ⟨extendControl vOpt, isOptimalControl_of_forall_le fun u ↦ ?_⟩
  calc
    discreteCost P γ ψBar h M ψ₀ (extendControl vOpt) = J vOpt := rfl
    _ ≤ J (truncateControl M u) := hvOptAll (truncateControl M u)
    _ = discreteCost P γ ψBar h M ψ₀ u :=
      discreteCost_extendControl_truncateControl P γ ψBar h M ψ₀ u

end ExistenceOfOptimalControl

end Papers.arxiv_2404_06134
