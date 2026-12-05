module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdoulaye Ndiaye, "Parallel Execution Fee
   Mechanisms", arXiv:2410.09555 (v1), https://arxiv.org/abs/2410.09555. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Parallel Execution Blockchain Fee Model

Formalization of the $N$-queue capacity-constrained parallel execution blockchain market model
(Section 3) and the revenue and social welfare maximization objectives and equilibrium concepts
(Section 4) from Abdoulaye Ndiaye, *Parallel Execution Fee Mechanisms* (`arXiv:2410.09555v1`),
under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_09555

open scoped BigOperators

/-- An $N$-queue blockchain execution market with exogenous Poisson arrival rates, gross and
marginal value functions, and expected delay discount and cost functions. -/
@[ext]
structure ParallelQueueMarket (N : ℕ) where
  /-- Exogenous Poisson arrival rate (market size) $\Lambda_i$ in queue $i$. -/
  marketSize : Fin N → ℝ
  /-- Expected aggregate gross value $V_i(\lambda_i)$ per unit time without delay. -/
  grossValue : Fin N → ℝ → ℝ
  /-- Marginal valuation (inverse gross demand) $V_i'(\lambda_i)$. -/
  marginalValue : Fin N → ℝ → ℝ
  /-- Expected multiplicative delay discount factor $\overline{D}_i(\lambda_i)$. -/
  delayDiscount : Fin N → ℝ → ℝ
  /-- Expected additive delay cost $\overline{C}_i(\lambda_i)$. -/
  delayCost : Fin N → ℝ → ℝ

variable {N : ℕ}

/-- Realized user utility $u(v, t, p, i) = v \cdot D_i(t) - C_i(t) - p$ for a user with
valuation $v$ paying price $p$ and experiencing delay $t$. -/
def realizedUtility (D C : ℝ → ℝ) (v t p : ℝ) : ℝ :=
  v * D t - C t - p

theorem realizedUtility_def :
    realizedUtility = fun D C v t p ↦ v * D t - C t - p := by
  rfl

@[simp]
theorem realizedUtility_apply (D C : ℝ → ℝ) (v t p : ℝ) :
    realizedUtility D C v t p = v * D t - C t - p := by
  rfl

/-- Expected user utility $u(v \mid p_i, \lambda_i) = v \cdot \overline{D}_i(\lambda_i) -
\overline{C}_i(\lambda_i) - p_i$ in queue $i$ at demand rate $\lambda_i$ and posted price $p_i$. -/
def expectedUtility (M : ParallelQueueMarket N) (i : Fin N) (v p lam : ℝ) : ℝ :=
  v * M.delayDiscount i lam - M.delayCost i lam - p

theorem expectedUtility_def :
    expectedUtility = fun (M : ParallelQueueMarket N) i v p lam ↦
      v * M.delayDiscount i lam - M.delayCost i lam - p := by
  rfl

@[simp]
theorem expectedUtility_apply (M : ParallelQueueMarket N) (i : Fin N) (v p lam : ℝ) :
    expectedUtility M i v p lam = v * M.delayDiscount i lam - M.delayCost i lam - p := by
  rfl

/-- Inverse demand / equilibrium price $p_i(\lambda_i) = V_i'(\lambda_i)\overline{D}_i(\lambda_i) -
\overline{C}_i(\lambda_i)$ solving $u(V_i'(\lambda_i) \mid p_i, \lambda_i) = 0$. -/
def equilibriumPrice (M : ParallelQueueMarket N) (i : Fin N) (lam : ℝ) : ℝ :=
  M.marginalValue i lam * M.delayDiscount i lam - M.delayCost i lam

theorem equilibriumPrice_def :
    equilibriumPrice = fun (M : ParallelQueueMarket N) i lam ↦
      M.marginalValue i lam * M.delayDiscount i lam - M.delayCost i lam := by
  rfl

@[simp]
theorem equilibriumPrice_apply (M : ParallelQueueMarket N) (i : Fin N) (lam : ℝ) :
    equilibriumPrice M i lam =
      M.marginalValue i lam * M.delayDiscount i lam - M.delayCost i lam := by
  rfl

theorem expectedUtility_marginal_eq_zero_iff (M : ParallelQueueMarket N) (i : Fin N)
    (p lam : ℝ) :
    expectedUtility M i (M.marginalValue i lam) p lam = 0 ↔ equilibriumPrice M i lam = p := by
  simp only [expectedUtility_apply, equilibriumPrice_apply, sub_eq_zero]

/-- Queue $i$ is active at posted price $p$ when the highest-value user obtains positive
expected utility when served immediately: $V_i'(0)\overline{D}_i(0) - \overline{C}_i(0) > p$. -/
def IsQueueActive (M : ParallelQueueMarket N) (i : Fin N) (p : ℝ) : Prop :=
  p < equilibriumPrice M i 0

theorem isQueueActive_def :
    IsQueueActive = fun (M : ParallelQueueMarket N) i p ↦ p < equilibriumPrice M i 0 := by
  rfl

theorem isQueueActive_iff (M : ParallelQueueMarket N) (i : Fin N) (p : ℝ) :
    IsQueueActive M i p ↔ p < equilibriumPrice M i 0 := by
  rfl

/-- Local Nash equilibrium demand condition in queue $i$ at posted price $p$: either queue $i$
is active with $\lambda_i > 0$ and $p_i(\lambda_i) = p$, or queue $i$ is inactive with
$\lambda_i = 0$ and $p_i(0) \le p$. -/
def IsLocalEqmDemand (M : ParallelQueueMarket N) (i : Fin N) (p lam : ℝ) : Prop :=
  (0 < lam ∧ equilibriumPrice M i lam = p) ∨ (lam = 0 ∧ equilibriumPrice M i 0 ≤ p)

theorem isLocalEqmDemand_def :
    IsLocalEqmDemand = fun (M : ParallelQueueMarket N) i p lam ↦
      (0 < lam ∧ equilibriumPrice M i lam = p) ∨ (lam = 0 ∧ equilibriumPrice M i 0 ≤ p) := by
  rfl

theorem isLocalEqmDemand_iff (M : ParallelQueueMarket N) (i : Fin N) (p lam : ℝ) :
    IsLocalEqmDemand M i p lam ↔
      (0 < lam ∧ equilibriumPrice M i lam = p) ∨ (lam = 0 ∧ equilibriumPrice M i 0 ≤ p) := by
  rfl

theorem isLocalEqmDemand_of_pos {M : ParallelQueueMarket N} {i : Fin N} {p lam : ℝ}
    (hlam : 0 < lam) (hp : equilibriumPrice M i lam = p) :
    IsLocalEqmDemand M i p lam :=
  Or.inl ⟨hlam, hp⟩

theorem isLocalEqmDemand_zero_of_le {M : ParallelQueueMarket N} {i : Fin N} {p : ℝ}
    (hp : equilibriumPrice M i 0 ≤ p) :
    IsLocalEqmDemand M i p 0 :=
  Or.inr ⟨rfl, hp⟩

theorem isLocalEqmDemand_zero_of_not_isQueueActive {M : ParallelQueueMarket N} {i : Fin N} {p : ℝ}
    (h : ¬IsQueueActive M i p) :
    IsLocalEqmDemand M i p 0 :=
  Or.inr ⟨rfl, not_lt.mp h⟩

/-- The set $\mathcal{S} = \{i \in \{1, \dots, N\} \mid \lambda_i > 0\}$ of served queues receiving
positive capacity allocation. -/
def servedQueues (lam : Fin N → ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ 0 < lam i

theorem servedQueues_def :
    servedQueues = fun (lam : Fin N → ℝ) ↦ Finset.univ.filter fun i ↦ 0 < lam i := by
  rfl

theorem servedQueues_apply (lam : Fin N → ℝ) :
    servedQueues lam = Finset.univ.filter fun i ↦ 0 < lam i := by
  rfl

@[simp]
theorem mem_servedQueues_iff {lam : Fin N → ℝ} {i : Fin N} :
    i ∈ servedQueues lam ↔ 0 < lam i := by
  simp [servedQueues_apply]

theorem servedQueues_eq_singleton_iff {lam : Fin N → ℝ} (hlam : ∀ i, 0 ≤ lam i) (i₀ : Fin N) :
    servedQueues lam = {i₀} ↔ 0 < lam i₀ ∧ ∀ i, i ≠ i₀ → lam i = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hi₀ : i₀ ∈ servedQueues lam := by simp [h]
      exact mem_servedQueues_iff.mp hi₀
    · intro i hi
      have hnot : i ∉ servedQueues lam := by simp [h, hi]
      rw [mem_servedQueues_iff, not_lt] at hnot
      exact le_antisymm hnot (hlam i)
  · rintro ⟨hi₀, hrest⟩
    ext i
    simp only [mem_servedQueues_iff, Finset.mem_singleton]
    by_cases hi : i = i₀
    · subst hi
      simp [hi₀]
    · simp [hi, hrest i hi]

theorem servedQueues_eq_univ_iff {lam : Fin N → ℝ} :
    servedQueues lam = Finset.univ ↔ ∀ i, 0 < lam i := by
  simp [Finset.ext_iff]

/-- Aggregate demand rate $\sum_{i=1}^N \lambda_i$ across all queues. -/
def totalDemand (lam : Fin N → ℝ) : ℝ :=
  ∑ i, lam i

theorem totalDemand_def :
    totalDemand = fun (lam : Fin N → ℝ) ↦ ∑ i, lam i := by
  rfl

@[simp]
theorem totalDemand_apply (lam : Fin N → ℝ) :
    totalDemand lam = ∑ i, lam i := by
  rfl

theorem totalDemand_nonneg {lam : Fin N → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    0 ≤ totalDemand lam :=
  Finset.sum_nonneg fun i _ ↦ hlam i

/-- Nonnegative demand allocation satisfying the global inclusion capacity constraint
$\sum_{i=1}^N \lambda_i \le \kappa$. -/
def IsCapacityFeasible (κ : ℝ) (lam : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ totalDemand lam ≤ κ

theorem isCapacityFeasible_def :
    IsCapacityFeasible = fun (κ : ℝ) (lam : Fin N → ℝ) ↦
      (∀ i, 0 ≤ lam i) ∧ totalDemand lam ≤ κ := by
  rfl

theorem isCapacityFeasible_iff (κ : ℝ) (lam : Fin N → ℝ) :
    IsCapacityFeasible κ lam ↔ (∀ i, 0 ≤ lam i) ∧ totalDemand lam ≤ κ := by
  rfl

theorem isCapacityFeasible_zero {κ : ℝ} (hκ : 0 ≤ κ) :
    IsCapacityFeasible κ (fun _ : Fin N ↦ 0) := by
  refine ⟨fun _ ↦ le_rfl, ?_⟩
  simp [hκ]

/-- Equilibrium fee revenue $\lambda_i p_i(\lambda_i)$ collected from queue $i$. -/
def queueRevenue (M : ParallelQueueMarket N) (i : Fin N) (lam : ℝ) : ℝ :=
  lam * equilibriumPrice M i lam

theorem queueRevenue_def :
    queueRevenue = fun (M : ParallelQueueMarket N) i lam ↦ lam * equilibriumPrice M i lam := by
  rfl

@[simp]
theorem queueRevenue_apply (M : ParallelQueueMarket N) (i : Fin N) (lam : ℝ) :
    queueRevenue M i lam = lam * equilibriumPrice M i lam := by
  rfl

/-- Total equilibrium fee revenue $\sum_{i=1}^N \lambda_i p_i(\lambda_i)$ across all queues. -/
def totalRevenue (M : ParallelQueueMarket N) (lam : Fin N → ℝ) : ℝ :=
  ∑ i, queueRevenue M i (lam i)

theorem totalRevenue_def :
    totalRevenue = fun (M : ParallelQueueMarket N) (lam : Fin N → ℝ) ↦
      ∑ i, queueRevenue M i (lam i) := by
  rfl

theorem totalRevenue_apply (M : ParallelQueueMarket N) (lam : Fin N → ℝ) :
    totalRevenue M lam = ∑ i, queueRevenue M i (lam i) := by
  rfl

theorem totalRevenue_eq_sum_servedQueues (M : ParallelQueueMarket N) {lam : Fin N → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) :
    totalRevenue M lam = ∑ i ∈ servedQueues lam, queueRevenue M i (lam i) := by
  rw [totalRevenue_apply, servedQueues_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rfl
  · have hzero : lam i = 0 := le_antisymm (not_lt.mp hi) (hlam i)
    simp [hzero]

/-- Expected net social welfare $W_i(\lambda_i) = V_i(\lambda_i)\overline{D}_i(\lambda_i) -
\lambda_i \overline{C}_i(\lambda_i)$ generated by queue $i$. -/
def queueWelfare (M : ParallelQueueMarket N) (i : Fin N) (lam : ℝ) : ℝ :=
  M.grossValue i lam * M.delayDiscount i lam - lam * M.delayCost i lam

theorem queueWelfare_def :
    queueWelfare = fun (M : ParallelQueueMarket N) i lam ↦
      M.grossValue i lam * M.delayDiscount i lam - lam * M.delayCost i lam := by
  rfl

@[simp]
theorem queueWelfare_apply (M : ParallelQueueMarket N) (i : Fin N) (lam : ℝ) :
    queueWelfare M i lam =
      M.grossValue i lam * M.delayDiscount i lam - lam * M.delayCost i lam := by
  rfl

/-- Total social welfare $\sum_{i=1}^N (V_i(\lambda_i)\overline{D}_i(\lambda_i) -
\lambda_i \overline{C}_i(\lambda_i))$ across all queues. -/
def totalWelfare (M : ParallelQueueMarket N) (lam : Fin N → ℝ) : ℝ :=
  ∑ i, queueWelfare M i (lam i)

theorem totalWelfare_def :
    totalWelfare = fun (M : ParallelQueueMarket N) (lam : Fin N → ℝ) ↦
      ∑ i, queueWelfare M i (lam i) := by
  rfl

theorem totalWelfare_apply (M : ParallelQueueMarket N) (lam : Fin N → ℝ) :
    totalWelfare M lam = ∑ i, queueWelfare M i (lam i) := by
  rfl

theorem totalWelfare_eq_sum_servedQueues (M : ParallelQueueMarket N) {lam : Fin N → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hV0 : ∀ i, M.grossValue i 0 = 0) :
    totalWelfare M lam = ∑ i ∈ servedQueues lam, queueWelfare M i (lam i) := by
  rw [totalWelfare_apply, servedQueues_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rfl
  · have hzero : lam i = 0 := le_antisymm (not_lt.mp hi) (hlam i)
    simp [hzero, hV0 i]

/-- Uniform-price equilibrium $(p, \boldsymbol{\lambda})$ with $p \in \mathbb{R}_+$ satisfying
the local Nash equilibrium condition in every queue. -/
def IsUniformPriceEqm (M : ParallelQueueMarket N) (p : ℝ) (lam : Fin N → ℝ) : Prop :=
  0 ≤ p ∧ ∀ i, IsLocalEqmDemand M i p (lam i)

theorem isUniformPriceEqm_def :
    IsUniformPriceEqm = fun (M : ParallelQueueMarket N) p (lam : Fin N → ℝ) ↦
      0 ≤ p ∧ ∀ i, IsLocalEqmDemand M i p (lam i) := by
  rfl

theorem isUniformPriceEqm_iff (M : ParallelQueueMarket N) (p : ℝ) (lam : Fin N → ℝ) :
    IsUniformPriceEqm M p lam ↔ 0 ≤ p ∧ ∀ i, IsLocalEqmDemand M i p (lam i) := by
  rfl

/-- Relative-price equilibrium $(\mathbf{p}, \boldsymbol{\lambda})$ with
$\mathbf{p} \in \mathbb{R}_+^N$ satisfying the local Nash equilibrium condition in every queue. -/
def IsRelativePriceEqm (M : ParallelQueueMarket N) (p lam : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∀ i, IsLocalEqmDemand M i (p i) (lam i)

theorem isRelativePriceEqm_def :
    IsRelativePriceEqm = fun (M : ParallelQueueMarket N) (p lam : Fin N → ℝ) ↦
      (∀ i, 0 ≤ p i) ∧ ∀ i, IsLocalEqmDemand M i (p i) (lam i) := by
  rfl

theorem isRelativePriceEqm_iff (M : ParallelQueueMarket N) (p lam : Fin N → ℝ) :
    IsRelativePriceEqm M p lam ↔ (∀ i, 0 ≤ p i) ∧ ∀ i, IsLocalEqmDemand M i (p i) (lam i) := by
  rfl

theorem isRelativePriceEqm_of_nonneg_equilibriumPrice (M : ParallelQueueMarket N) {lam : Fin N → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hp : ∀ i, 0 ≤ equilibriumPrice M i (lam i)) :
    IsRelativePriceEqm M (fun i ↦ equilibriumPrice M i (lam i)) lam := by
  refine ⟨hp, fun i ↦ ?_⟩
  rcases lt_or_eq_of_le (hlam i) with hpos | hzero
  · exact Or.inl ⟨hpos, rfl⟩
  · exact Or.inr ⟨hzero.symm, by simp [← hzero]⟩

end Papers.arxiv_2410_09555
