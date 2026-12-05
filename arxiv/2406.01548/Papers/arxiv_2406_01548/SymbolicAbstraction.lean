module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadek Belamfedel Alaoui, Adnane Saoud, "How
   to discretize continuous state-action spaces in Q-learning: A symbolic control approach",
   arXiv:2406.01548 (v1), https://arxiv.org/abs/2406.01548. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01548.Preliminaries
public import PaperLib.Logic.TransitionSystem.AlternatingSimulation
public import PaperLib.Probability.Control.NondeterministicMDP.Basic
public import PaperLib.Probability.Control.NondeterministicMDP.OptimalBellman
public import PaperLib.Probability.Control.NondeterministicMDP.QLearning
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Basic.Rel
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Compact

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Pi
import Mathlib.Probability.Notation
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Symbolic Model Construction, Alternating Simulation, and Symbolic Q-Learning

Formalization of the finite nondeterministic symbolic abstraction $\Sigma_{\mathrm{D}}$,
alternating simulation guarantees, and classical and interval Q-learning convergence from
`main.tex` (`arXiv:2406.01548v1`, Sections III-C, IV, V, and VI)
under standard Lean axioms:

1. **Symbolic abstraction $\Sigma_{\mathrm{D}}$ (Section IV, Eqs. (5), (9)–(10))**:
   reachable ball `reachBall`, finite nondeterministic transition map `symTrans` and relation
   `symTransRel`, enabled input finset `symEnabled` and set `symEnabledSet`, nonemptiness
   lemmas (`symEnabled_nonempty_of_invariant`, `symTrans_nonempty_of_enabled`), and upper/lower
   stage rewards `symRewardMax`, `symRewardMin` with attainment, bracketing, and spread bounds.
2. **Alternating simulation (Section IV, Proposition 1)**: cell-membership relation `symAltRel`,
   input-enabling preservation `mem_enabledInputs_of_mem_symEnabled`, and full alternating
   simulation `prop1_altSimulation` from $\Sigma_{\mathrm{D}}$ to $\Sigma$.
3. **Classical Watkins–Dayan Q-learning (Section III-C, Theorem 1)**: almost-sure convergence
   `watkins_theorem1` and `watkins_theorem1_stochastic` for finite discounted MDPs.
4. **Symbolic value functions, Bellman equations, and Q-learning (Section V, Eqs. (3)–(6),
   (18)–(20), Propositions 2–3, Corollary 1, Theorem 2, Corollary 2, Algorithm 3)**:
   returns `symMaxReturn`, `symMinReturn`, policy values `symMaxPolicyValue`,
   `symMinPolicyValue` (`prop2_symPolicyBellmanEq`, `cor1_symPolicyValue_unique`), policy
   $Q$-values (`prop3_symPolicyQConsistency`, `symPolicyQBellmanEq`), optimal value/$Q$-value
   functions (`thm2_symOptimalValues`), greedy optimal policies (`cor2_symGreedyPolicies`),
   $Q$-value iteration (`symMaxQIter`, `symMinQIter`, `symMaxQIter_tendsto`, `symMinQIter_tendsto`),
   and asynchronous Q-learning (`alg3_symQLearning_ae_tendsto`, `alg3_symQLearning_det_tendsto`).

## Main declarations

* Abstraction & rewards: `reachBall`, `symTrans`, `symTransRel`, `symEnabled`, `symEnabledSet`,
  `symEnabled_nonempty_of_invariant`, `symTrans_nonempty_of_enabled`, `symRewardMax`,
  `symRewardMin`, `exists_mem_attains_symRewardMax`, `exists_mem_attains_symRewardMin`,
  `symRewardMin_le_reward_le_symRewardMax`, `symRewardMax_sub_symRewardMin_le`.
* Alternating simulation & Watkins Q-learning: `symAltRel`, `mem_enabledInputs_of_mem_symEnabled`,
  `prop1_altSimulation`, `watkins_theorem1`, `watkins_theorem1_stochastic`.
* Symbolic dynamic programming & Q-learning: `symMaxReturn`, `symMinReturn`, `symMaxReturn_succ`,
  `symMinReturn_succ`, `symMaxPolicyValue`, `symMinPolicyValue`, `prop2_symPolicyBellmanEq`,
  `cor1_symPolicyValue_unique`, `symMaxPolicyQValue`, `symMinPolicyQValue`,
  `prop3_symPolicyQConsistency`, `symPolicyQBellmanEq`, `symMaxOptValue`, `symMinOptValue`,
  `symMaxOptQValue`, `symMinOptQValue`, `thm2_symOptimalValues`, `symMaxGreedyPolicy`,
  `symMinGreedyPolicy`, `cor2_symGreedyPolicies`, `symMaxQIter`, `symMinQIter`,
  `symMaxQIter_tendsto`, `symMinQIter_tendsto`, `alg3_symQLearning_det_tendsto`,
  `alg3_symQLearning_ae_tendsto`.

## Source correspondence

* Section III-C, Theorem 1: `watkins_theorem1`,
  `watkins_theorem1_stochastic`.
* Section IV, Eqs. (5), (9)–(10):
  `reachBall`, `symTrans`, `symTransRel`, `symEnabled`, `symEnabledSet`, `symRewardMax`,
  `symRewardMin`.
* Section IV, Proposition 1: `symAltRel`,
  `mem_enabledInputs_of_mem_symEnabled`, `prop1_altSimulation`.
* Section V, Eq. (3): `symMaxReturn`, `symMinReturn`, `symMaxReturn_succ`,
  `symMinReturn_succ`.
* Section V-A, Proposition 2 & Corollary 1: `symMaxPolicyValue`,
  `symMinPolicyValue`, `prop2_symPolicyBellmanEq`, `cor1_symPolicyValue_unique`.
* Section V-B, Proposition 3 & Eq. (6): `symMaxPolicyQValue`,
  `symMinPolicyQValue`, `prop3_symPolicyQConsistency`, `symPolicyQBellmanEq`.
* Section V-C, Theorem 2 & Corollary 2: `symMaxOptValue`, `symMinOptValue`, `symMaxOptQValue`,
  `symMinOptQValue`, `thm2_symOptimalValues`, `symMaxGreedyPolicy`, `symMinGreedyPolicy`,
  `cor2_symGreedyPolicies`.
* Section VI, Eq. (14) & Algorithm 3: `symMaxQIter`,
  `symMinQIter`, `symMaxQIter_tendsto`, `symMinQIter_tendsto`, `alg3_symQLearning_det_tendsto`,
  `alg3_symQLearning_ae_tendsto`.

## Formalization Notes

* Section IV & Section VI: `arXiv:2406.01548v1` writes
  $\|\xi - s_c\| \le \eta$ and $\|v - a_c\| \le \mu$ for cell radii around centers $(s_c, a_c)$,
  while later writing $\|\xi - \bar{\xi}\| \le \eta$ for arbitrary $\xi, \bar{\xi} \in s$; the
  triangle inequality gives $\|\xi - \bar{\xi}\| \le 2\eta$ and $\|v - \bar{v}\| \le 2\mu$,
  yielding $\overline{g}(s, a) - \underline{g}(s, a) \le 2(L_{g\xi}\eta + L_{gv}\mu)$ in
  `symRewardMax_sub_symRewardMin_le`.
* Section V-B (Proposition 3, Eq. (6)): `arXiv:2406.01548v1` prints $\overline{g}(s, \pi(s))$
  and $\underline{g}(s, \pi(s))$ in the $\overline{q}_\pi(s, a)$ and $\underline{q}_\pi(s, a)$
  equations; because $(s, a)$ is the initial pair before following $\pi$, the exact stage rewards
  are $\overline{g}(s, a)$ and $\underline{g}(s, a)$ in `prop3_symPolicyQConsistency`.
* Section VI (Algorithm 3): lines 11–12 omit the
  $(1 - \alpha)$ decay factor on $\underline{q}(s, a), \overline{q}(s, a)$ and print
  $\underline{g}$ in the $\overline{q}$ update; the convex-combination updates with
  $\underline{g}$ and $\overline{g}$ converge in `alg3_symQLearning_det_tendsto` and
  `alg3_symQLearning_ae_tendsto`.
-/

@[expose] public section
noncomputable section

open Filter Finset MeasureTheory PaperLib
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2406_01548

/-! ### Section IV: Symbolic Abstraction $\Sigma_{\mathrm{D}}$ and Reward Bounds -/

section SymbolicAbstractionDefs

variable {n m : ℕ} {ιS ιA : Type*}

/-- Over-approximated reachable ball `f (centerState i) (centerAction j) + (Lfξ * η + Lfv * μ) B`
in `Fin n → ℝ` with respect to the supremum norm. -/
def reachBall (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (Lfξ Lfv η μ : ℝ)
    (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ) (i : ιS) (j : ιA) :
    Set (Fin n → ℝ) :=
  Metric.closedBall (f (centerState i) (centerAction j)) (Lfξ * η + Lfv * μ)

/-- Definitional unfolding of `reachBall`. -/
theorem reachBall_def (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (Lfξ Lfv η μ : ℝ)
    (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ) (i : ιS) (j : ιA) :
    reachBall f Lfξ Lfv η μ centerState centerAction i j =
      Metric.closedBall (f (centerState i) (centerAction j)) (Lfξ * η + Lfv * μ) := rfl

/-- Distance characterization of membership in `reachBall`. -/
@[simp, grind =]
theorem mem_reachBall_iff {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ} {i : ιS} {j : ιA}
    {ξ' : Fin n → ℝ} :
    ξ' ∈ reachBall f Lfξ Lfv η μ centerState centerAction i j ↔
      dist ξ' (f (centerState i) (centerAction j)) ≤ Lfξ * η + Lfv * μ :=
  Metric.mem_closedBall

/-- Norm characterization of membership in `reachBall`. -/
theorem mem_reachBall_iff_norm {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ} {i : ιS} {j : ιA}
    {ξ' : Fin n → ℝ} :
    ξ' ∈ reachBall f Lfξ Lfv η μ centerState centerAction i j ↔
      ‖ξ' - f (centerState i) (centerAction j)‖ ≤ Lfξ * η + Lfv * μ := by
  rw [mem_reachBall_iff, dist_eq_norm]

/-- Any concrete state-action transition `(ξ, v)` within cell radii `(η, μ)` of
`(centerState i, centerAction j)` lands inside `reachBall`. -/
theorem f_mem_reachBall {S : Set (Fin n → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) {i : ιS} {j : ιA} {ξ : Fin n → ℝ}
    {v : Fin m → ℝ} (hξ : ξ ∈ S) (hcenterS : centerState i ∈ S) (hv : v ∈ A_adm ξ)
    (hcenterA : centerAction j ∈ A_adm (centerState i)) (hdistξ : ‖ξ - centerState i‖ ≤ η)
    (hdistv : ‖v - centerAction j‖ ≤ μ) :
    f ξ v ∈ reachBall f Lfξ Lfv η μ centerState centerAction i j := by
  rw [mem_reachBall_iff_norm]
  have hlip := hf.bound hξ hcenterS hv hcenterA
  have h1 := mul_le_mul_of_nonneg_left hdistξ hf.nonneg_state
  have h2 := mul_le_mul_of_nonneg_left hdistv hf.nonneg_action; linarith

/-- Symbolic transition finset consisting of all symbolic states `i'` whose cell intersects
`reachBall f Lfξ Lfv η μ centerState centerAction i j`. -/
def symTrans [Fintype ιS] (cellState : ιS → Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (Lfξ Lfv η μ : ℝ)
    (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ) (i : ιS) (j : ιA) :
    Finset ιS :=
  @Finset.filter ιS
    (fun i' ↦ (cellState i' ∩ reachBall f Lfξ Lfv η μ centerState centerAction i j).Nonempty)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `symTrans`. -/
theorem symTrans_def [Fintype ιS] (cellState : ιS → Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (Lfξ Lfv η μ : ℝ)
    (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ) (i : ιS) (j : ιA) :
    symTrans cellState f Lfξ Lfv η μ centerState centerAction i j = @Finset.filter ιS
      (fun i' ↦ (cellState i' ∩ reachBall f Lfξ Lfv η μ centerState centerAction i j).Nonempty)
      (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `symTrans`. -/
@[simp, grind =]
theorem mem_symTrans_iff [Fintype ιS] {cellState : ιS → Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ} {i i' : ιS} {j : ιA} :
    i' ∈ symTrans cellState f Lfξ Lfv η μ centerState centerAction i j ↔
      (cellState i' ∩ reachBall f Lfξ Lfv η μ centerState centerAction i j).Nonempty := by
  rw [symTrans_def, @Finset.mem_filter _ _ (Classical.decPred _) Finset.univ i']; simp

/-- Symbolic transition relation `ιA → SetRel ιS ιS` associated with `symTrans`. -/
def symTransRel [Fintype ιS] (cellState : ιS → Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (Lfξ Lfv η μ : ℝ)
    (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ) (j : ιA) :
    SetRel ιS ιS :=
  {p : ιS × ιS | p.2 ∈ symTrans cellState f Lfξ Lfv η μ centerState centerAction p.1 j}

/-- Definitional unfolding of `symTransRel`. -/
theorem symTransRel_def [Fintype ιS] (cellState : ιS → Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (Lfξ Lfv η μ : ℝ)
    (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ) (j : ιA) :
    symTransRel cellState f Lfξ Lfv η μ centerState centerAction j =
      {p : ιS × ιS | p.2 ∈ symTrans cellState f Lfξ Lfv η μ centerState centerAction p.1 j} := rfl

/-- Membership characterization for `symTransRel`. -/
@[simp, grind =]
theorem mem_symTransRel_iff [Fintype ιS] {cellState : ιS → Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ} {j : ιA} {i i' : ιS} :
    (i, i') ∈ symTransRel cellState f Lfξ Lfv η μ centerState centerAction j ↔
      i' ∈ symTrans cellState f Lfξ Lfv η μ centerState centerAction i j := Iff.rfl

/-- Symbolic enabled-input finset consisting of all symbolic actions `j` whose reachable ball
`reachBall f Lfξ Lfv η μ centerState centerAction i j` is contained in `S`. -/
def symEnabled [Fintype ιA] (S : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (Lfξ Lfv η μ : ℝ)
    (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ) (i : ιS) : Finset ιA :=
  @Finset.filter ιA (fun j ↦ reachBall f Lfξ Lfv η μ centerState centerAction i j ⊆ S)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `symEnabled`. -/
theorem symEnabled_def [Fintype ιA] (S : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (Lfξ Lfv η μ : ℝ)
    (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ) (i : ιS) :
    symEnabled S f Lfξ Lfv η μ centerState centerAction i = @Finset.filter ιA
      (fun j ↦ reachBall f Lfξ Lfv η μ centerState centerAction i j ⊆ S)
      (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `symEnabled`. -/
@[simp, grind =]
theorem mem_symEnabled_iff [Fintype ιA] {S : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ} {i : ιS} {j : ιA} :
    j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i ↔
      reachBall f Lfξ Lfv η μ centerState centerAction i j ⊆ S := by
  rw [symEnabled_def, @Finset.mem_filter _ _ (Classical.decPred _) Finset.univ j]; simp

/-- Set-valued view `ιS → Set ιA` of `symEnabled` for transition-system interfaces. -/
def symEnabledSet [Fintype ιA] (S : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (Lfξ Lfv η μ : ℝ)
    (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ) (i : ιS) : Set ιA :=
  (symEnabled S f Lfξ Lfv η μ centerState centerAction i : Set ιA)

/-- Definitional unfolding of `symEnabledSet`. -/
theorem symEnabledSet_def [Fintype ιA] (S : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (Lfξ Lfv η μ : ℝ)
    (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ) (i : ιS) :
    symEnabledSet S f Lfξ Lfv η μ centerState centerAction i =
      (symEnabled S f Lfξ Lfv η μ centerState centerAction i : Set ιA) := rfl

/-- Membership characterization for `symEnabledSet`. -/
@[simp, grind =]
theorem mem_symEnabledSet_iff [Fintype ιA] {S : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ} {i : ιS} {j : ιA} :
    j ∈ symEnabledSet S f Lfξ Lfv η μ centerState centerAction i ↔
      j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i :=
  Finset.mem_coe

/-- When every over-approximated reachable ball `reachBall ... i j` lies inside `S`, every
symbolic action is enabled at every symbolic state (`symEnabled ... i = Finset.univ`). -/
theorem symEnabled_eq_univ_of_invariant [Fintype ιA] {S : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hinv : ∀ i j, reachBall f Lfξ Lfv η μ centerState centerAction i j ⊆ S) (i : ιS) :
    symEnabled S f Lfξ Lfv η μ centerState centerAction i = Finset.univ := by
  ext j; simp [hinv i j]

/-- When `ιA` is nonempty and every reachable ball lies inside `S`, the enabled symbolic action
finset `symEnabled ... i` is nonempty at every symbolic state `i`. -/
theorem symEnabled_nonempty_of_invariant [Fintype ιA] [Nonempty ιA] {S : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hinv : ∀ i j, reachBall f Lfξ Lfv η μ centerState centerAction i j ⊆ S) (i : ιS) :
    (symEnabled S f Lfξ Lfv η μ centerState centerAction i).Nonempty := by
  rw [symEnabled_eq_univ_of_invariant hinv i]; exact Finset.univ_nonempty

/-- Whenever `j ∈ symEnabled ... i`, the radius `Lfξ * η + Lfv * μ` is nonnegative, and `S` is
covered by `⋃ i', cellState i'`, the symbolic successor set `symTrans ... i j` is nonempty. -/
theorem symTrans_nonempty_of_enabled [Fintype ιS] [Fintype ιA] {S : Set (Fin n → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {Lfξ Lfv η μ : ℝ} {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hrad : 0 ≤ Lfξ * η + Lfv * μ) (hcov : S = ⋃ i', cellState i')
    {i : ιS} {j : ιA} (hj : j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i) :
    (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty := by
  have hcenter : f (centerState i) (centerAction j) ∈
      reachBall f Lfξ Lfv η μ centerState centerAction i j := Metric.mem_closedBall_self hrad
  obtain ⟨i', hi'⟩ := Set.mem_iUnion.mp (hcov ▸ (mem_symEnabled_iff.mp hj) hcenter)
  exact ⟨i', mem_symTrans_iff.mpr ⟨f (centerState i) (centerAction j), hi', hcenter⟩⟩

/-- Upper symbolic stage reward $\overline{g}(i, j) = \sup_{\xi \in s_i, v \in a_j} g(\xi, v)$. -/
def symRewardMax (cellState : ιS → Set (Fin n → ℝ)) (cellAction : ιA → Set (Fin m → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (i : ιS) (j : ιA) : ℝ :=
  sSup ((fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ g p.1 p.2) '' (cellState i ×ˢ cellAction j))

/-- Definitional unfolding of `symRewardMax`. -/
theorem symRewardMax_def (cellState : ιS → Set (Fin n → ℝ)) (cellAction : ιA → Set (Fin m → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (i : ιS) (j : ιA) :
    symRewardMax cellState cellAction g i j = sSup
      ((fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ g p.1 p.2) '' (cellState i ×ˢ cellAction j)) := rfl

/-- Lower symbolic stage reward $\underline{g}(i, j) = \inf_{\xi \in s_i, v \in a_j} g(\xi, v)$. -/
def symRewardMin (cellState : ιS → Set (Fin n → ℝ)) (cellAction : ιA → Set (Fin m → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (i : ιS) (j : ιA) : ℝ :=
  sInf ((fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ g p.1 p.2) '' (cellState i ×ˢ cellAction j))

/-- Definitional unfolding of `symRewardMin`. -/
theorem symRewardMin_def (cellState : ιS → Set (Fin n → ℝ)) (cellAction : ιA → Set (Fin m → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (i : ιS) (j : ιA) :
    symRewardMin cellState cellAction g i j = sInf
      ((fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ g p.1 p.2) '' (cellState i ×ˢ cellAction j)) := rfl

private lemma continuousOn_prod_of_isRewardLipschitz {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {Lgξ Lgv : ℝ}
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) {C : Set (Fin n → ℝ)} {D : Set (Fin m → ℝ)}
    (hC : C ⊆ S) (hD : ∀ ξ ∈ C, D ⊆ A_adm ξ) :
    ContinuousOn (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ g p.1 p.2) (C ×ˢ D) := by
  refine Metric.continuousOn_iff.mpr fun p hp ε hε ↦ ?_
  let L : ℝ := Lgξ + Lgv + 1
  have hL : 0 < L := by positivity [hg.nonneg_state, hg.nonneg_action]
  refine ⟨ε / L, div_pos hε hL, fun q hq hdist ↦ ?_⟩
  rw [Real.dist_eq]; rw [dist_eq_norm] at hdist
  have h1 : ‖q.1 - p.1‖ ≤ ‖q - p‖ := norm_fst_le (q - p)
  have h2 : ‖q.2 - p.2‖ ≤ ‖q - p‖ := norm_snd_le (q - p)
  have hlip := hg.bound (hC hq.1) (hC hp.1) (hD q.1 hq.1 hq.2) (hD p.1 hp.1 hp.2)
  have hle1 := mul_le_mul_of_nonneg_left h1 hg.nonneg_state
  have hle2 := mul_le_mul_of_nonneg_left h2 hg.nonneg_action
  have hlt : (Lgξ + Lgv) * ‖q - p‖ < ε := by
    have hmul := mul_lt_mul_of_pos_right hdist hL
    have hdiv : (ε / L) * L = ε := div_mul_cancel₀ ε hL.ne'
    have hleL := mul_le_mul_of_nonneg_right (show Lgξ + Lgv ≤ L by linarith) (norm_nonneg (q - p))
    linarith
  linarith

/-- Extreme-value attainment for `symRewardMax` under `IsRewardLipschitz` on compact nonempty
cells `cellState i` and `cellAction j`. -/
theorem exists_mem_attains_symRewardMax
    {S : Set (Fin n → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {Lgξ Lgv : ℝ}
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) {i : ιS} {j : ιA}
    (hneS : (cellState i).Nonempty) (hcompS : IsCompact (cellState i))
    (hneA : (cellAction j).Nonempty) (hcompA : IsCompact (cellAction j))
    (hsubS : cellState i ⊆ S) (hsubA : ∀ ξ ∈ cellState i, cellAction j ⊆ A_adm ξ) :
    ∃ ξ ∈ cellState i, ∃ v ∈ cellAction j, symRewardMax cellState cellAction g i j = g ξ v := by
  have hcont := continuousOn_prod_of_isRewardLipschitz hg hsubS hsubA
  obtain ⟨⟨ξ, v⟩, hp, hmax⟩ := (hcompS.prod hcompA).exists_isMaxOn (hneS.prod hneA) hcont
  exact ⟨ξ, hp.1, v, hp.2, le_antisymm
    (csSup_le ((hneS.prod hneA).image _) (by rintro _ ⟨q, hq, rfl⟩; exact hmax hq))
    (le_csSup ((hcompS.prod hcompA).bddAbove_image hcont) ⟨(ξ, v), hp, rfl⟩)⟩

/-- Extreme-value attainment for `symRewardMin` under `IsRewardLipschitz` on compact nonempty
cells `cellState i` and `cellAction j`. -/
theorem exists_mem_attains_symRewardMin
    {S : Set (Fin n → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {Lgξ Lgv : ℝ}
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) {i : ιS} {j : ιA}
    (hneS : (cellState i).Nonempty) (hcompS : IsCompact (cellState i))
    (hneA : (cellAction j).Nonempty) (hcompA : IsCompact (cellAction j))
    (hsubS : cellState i ⊆ S) (hsubA : ∀ ξ ∈ cellState i, cellAction j ⊆ A_adm ξ) :
    ∃ ξ ∈ cellState i, ∃ v ∈ cellAction j, symRewardMin cellState cellAction g i j = g ξ v := by
  have hcont := continuousOn_prod_of_isRewardLipschitz hg hsubS hsubA
  obtain ⟨⟨ξ, v⟩, hp, hmin⟩ := (hcompS.prod hcompA).exists_isMinOn (hneS.prod hneA) hcont
  exact ⟨ξ, hp.1, v, hp.2, le_antisymm
    (csInf_le ((hcompS.prod hcompA).bddBelow_image hcont) ⟨(ξ, v), hp, rfl⟩)
    (le_csInf ((hneS.prod hneA).image _) (by rintro _ ⟨q, hq, rfl⟩; exact hmin hq))⟩

/-- Bracketing inequality $\underline{g}(i, j) \le g(\xi, v) \le \overline{g}(i, j)$ for
$(\xi, v) \in s_i \times a_j$ on compact cells with `IsRewardLipschitz`. -/
theorem symRewardMin_le_reward_le_symRewardMax
    {S : Set (Fin n → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {Lgξ Lgv : ℝ}
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) {i : ιS} {j : ιA}
    (hcompS : IsCompact (cellState i)) (hcompA : IsCompact (cellAction j))
    (hsubS : cellState i ⊆ S) (hsubA : ∀ ξ ∈ cellState i, cellAction j ⊆ A_adm ξ)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ cellState i) {v : Fin m → ℝ} (hv : v ∈ cellAction j) :
    symRewardMin cellState cellAction g i j ≤ g ξ v ∧
      g ξ v ≤ symRewardMax cellState cellAction g i j := by
  have hcont := continuousOn_prod_of_isRewardLipschitz hg hsubS hsubA
  have hprod : IsCompact (cellState i ×ˢ cellAction j) := hcompS.prod hcompA
  exact ⟨csInf_le (hprod.bddBelow_image hcont) ⟨(ξ, v), ⟨hξ, hv⟩, rfl⟩,
    le_csSup (hprod.bddAbove_image hcont) ⟨(ξ, v), ⟨hξ, hv⟩, rfl⟩⟩

/-- Cell-diameter spread bound $\overline{g}(i, j) - \underline{g}(i, j) \le 2(L_{g\xi}\eta +
L_{gv}\mu)$ when `cellState i` has radius $\eta$ around `centerState i` and `cellAction j` has
radius $\mu$ around `centerAction j`. -/
theorem symRewardMax_sub_symRewardMin_le
    {S : Set (Fin n → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {Lgξ Lgv η μ : ℝ}
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) {i : ιS} {j : ιA}
    (hneS : (cellState i).Nonempty) (hcompS : IsCompact (cellState i))
    (hneA : (cellAction j).Nonempty) (hcompA : IsCompact (cellAction j))
    (hsubS : cellState i ⊆ S) (hsubA : ∀ ξ ∈ cellState i, cellAction j ⊆ A_adm ξ)
    (hradS : ∀ ξ ∈ cellState i, ‖ξ - centerState i‖ ≤ η)
    (hradA : ∀ v ∈ cellAction j, ‖v - centerAction j‖ ≤ μ) :
    symRewardMax cellState cellAction g i j - symRewardMin cellState cellAction g i j ≤
      2 * (Lgξ * η + Lgv * μ) := by
  obtain ⟨ξ₁, hξ₁, v₁, hv₁, hmax⟩ :=
    exists_mem_attains_symRewardMax hg hneS hcompS hneA hcompA hsubS hsubA
  obtain ⟨ξ₂, hξ₂, v₂, hv₂, hmin⟩ :=
    exists_mem_attains_symRewardMin hg hneS hcompS hneA hcompA hsubS hsubA
  rw [hmax, hmin]
  have hlip := (le_abs_self _).trans
    (hg.bound (hsubS hξ₁) (hsubS hξ₂) (hsubA ξ₁ hξ₁ hv₁) (hsubA ξ₂ hξ₂ hv₂))
  have hξ_dist : ‖ξ₁ - ξ₂‖ ≤ 2 * η := by
    have htri := norm_add_le (ξ₁ - centerState i) (centerState i - ξ₂)
    rw [sub_add_sub_cancel] at htri
    have h2 : ‖centerState i - ξ₂‖ ≤ η := by rw [norm_sub_rev]; exact hradS ξ₂ hξ₂
    linarith [hradS ξ₁ hξ₁]
  have hv_dist : ‖v₁ - v₂‖ ≤ 2 * μ := by
    have htri := norm_add_le (v₁ - centerAction j) (centerAction j - v₂)
    rw [sub_add_sub_cancel] at htri
    have h2 : ‖centerAction j - v₂‖ ≤ μ := by rw [norm_sub_rev]; exact hradA v₂ hv₂
    linarith [hradA v₁ hv₁]
  have h1 := mul_le_mul_of_nonneg_left hξ_dist hg.nonneg_state
  have h2 := mul_le_mul_of_nonneg_left hv_dist hg.nonneg_action
  linarith

end SymbolicAbstractionDefs

/-! ### Alternating Simulation Relation -/

section AlternatingSimulation

variable {n m : ℕ} {ιS ιA : Type*}

/-- Cell-membership alternating simulation relation
$\mathcal{R} = \{(i, \xi) \in \iota_S \times \mathcal{S} \mid \xi \in s_i\}$. -/
def symAltRel (S : Set (Fin n → ℝ)) (cellState : ιS → Set (Fin n → ℝ)) :
    SetRel ιS (Fin n → ℝ) :=
  {p : ιS × (Fin n → ℝ) | p.2 ∈ S ∧ p.2 ∈ cellState p.1}

/-- Definitional unfolding of `symAltRel`. -/
theorem symAltRel_def (S : Set (Fin n → ℝ)) (cellState : ιS → Set (Fin n → ℝ)) :
    symAltRel S cellState = {p : ιS × (Fin n → ℝ) | p.2 ∈ S ∧ p.2 ∈ cellState p.1} := rfl

/-- Membership characterization for `symAltRel`. -/
@[simp, grind =]
theorem mem_symAltRel_iff {S : Set (Fin n → ℝ)} {cellState : ιS → Set (Fin n → ℝ)}
    {i : ιS} {ξ : Fin n → ℝ} :
    (i, ξ) ∈ symAltRel S cellState ↔ ξ ∈ S ∧ ξ ∈ cellState i := Iff.rfl

/-- If symbolic action `j` is enabled at `i` (`j ∈ symEnabled ... i`), then `centerAction j` is
enabled in the concrete plant at every `ξ ∈ cellState i` and maps `ξ` into `reachBall ... i j`. -/
theorem mem_enabledInputs_of_mem_symEnabled [Fintype ιA]
    {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hf : IsDynamicsLipschitz S (fun _ ↦ A) f Lfξ Lfv) {i : ιS} {j : ιA}
    (hsubS : cellState i ⊆ S) (hcenterS : centerState i ∈ cellState i)
    (hcenterA : centerAction j ∈ cellAction j) (hsubA : cellAction j ⊆ A)
    (hradS : ∀ x ∈ cellState i, ‖x - centerState i‖ ≤ η)
    (hradA : ∀ v ∈ cellAction j, ‖v - centerAction j‖ ≤ μ)
    (hj : j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ cellState i) :
    centerAction j ∈ enabledInputs S A f ξ ∧
      f ξ (centerAction j) ∈ reachBall f Lfξ Lfv η μ centerState centerAction i j := by
  have hcA : centerAction j ∈ A := hsubA hcenterA
  have hμ : 0 ≤ μ := by simpa using hradA (centerAction j) hcenterA
  have hreach := f_mem_reachBall hf (hsubS hξ) (hsubS hcenterS) hcA hcA (hradS ξ hξ)
    (by simpa only [sub_self, norm_zero] using hμ)
  exact ⟨mem_enabledInputs_iff.mpr ⟨hcA, (mem_symEnabled_iff.mp hj) hreach⟩, hreach⟩

/-- `symAltRel S cellState` is a full alternating simulation from the symbolic abstraction
`(symTransRel, symEnabledSet)` to `(concreteTransRel S A f, enabledInputs S A f)`. -/
theorem prop1_altSimulation [Fintype ιS] [Fintype ιA]
    {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hf : IsDynamicsLipschitz S (fun _ ↦ A) f Lfξ Lfv) (hcov : S = ⋃ i, cellState i)
    (hcenterS : ∀ i, centerState i ∈ cellState i) (hcenterA : ∀ j, centerAction j ∈ cellAction j)
    (hsubA : ∀ j, cellAction j ⊆ A) (hradS : ∀ i, ∀ ξ ∈ cellState i, ‖ξ - centerState i‖ ≤ η)
    (hradA : ∀ j, ∀ v ∈ cellAction j, ‖v - centerAction j‖ ≤ μ) :
    SetRel.IsFullAltSimulation
      (symTransRel cellState f Lfξ Lfv η μ centerState centerAction)
      (symEnabledSet S f Lfξ Lfv η μ centerState centerAction)
      (concreteTransRel S A f) (enabledInputs S A f) (symAltRel S cellState) := by
  have hsubS : ∀ i, cellState i ⊆ S := fun i ξ hξ ↦ hcov ▸ Set.mem_iUnion.mpr ⟨i, hξ⟩
  refine ⟨fun i ↦ ⟨centerState i, hsubS i (hcenterS i), hcenterS i⟩, ?_⟩
  intro i ξ hrel j hj
  obtain ⟨hv_en, hreach⟩ := mem_enabledInputs_of_mem_symEnabled hf (hsubS i) (hcenterS i)
    (hcenterA j) (hsubA j) (hradS i) (hradA j) (mem_symEnabledSet_iff.mp hj)
    (mem_symAltRel_iff.mp hrel).2
  refine ⟨centerAction j, hv_en, fun ξ' htrans ↦ ?_⟩
  obtain ⟨_, _, rfl⟩ := mem_concreteTransRel_iff.mp htrans
  have hmemS : f ξ (centerAction j) ∈ S := (mem_symEnabled_iff.mp hj) hreach
  obtain ⟨i', hi'⟩ := Set.mem_iUnion.mp (hcov ▸ hmemS)
  exact ⟨i', mem_symTransRel_iff.mpr (mem_symTrans_iff.mpr
    ⟨f ξ (centerAction j), hi', hreach⟩), mem_symAltRel_iff.mpr ⟨hmemS, hi'⟩⟩

end AlternatingSimulation

/-! ### Watkins–Dayan Q-Learning Convergence -/

section WatkinsTheorem

/-- On a finite discounted MDP with bounded rewards `|g s a| ≤ R_max`, discount factor
`0 ≤ γ < 1`, and Robbins–Monro learning rates `0 ≤ α n ω sa ≤ 1` satisfying `∑ n, α n ω sa = ∞`
and `∑ n, α n ω sa ^ 2 < ∞` almost surely, asynchronous Q-learning converges almost surely to
`mdpOptQValue P g hγ₀ hγ₁` at every state-action pair `sa`. -/
theorem watkins_theorem1
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : S → A → PMF S) (g : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Q : ℕ → Ω → S × A → ℝ} {α : ℕ → Ω → S × A → ℝ} {nextState : ℕ → S → A → Ω → S}
    (hQ_meas : StronglyAdapted ℱ Q) (hα_meas : StronglyAdapted ℱ α)
    (hS'_meas : ∀ n s a, Measurable[ℱ (n + 1)] (nextState n s a))
    (hQ_upd : ∀ n ω (sa : S × A), Q (n + 1) ω sa = (1 - α n ω sa) * Q n ω sa +
      α n ω sa * (g sa.1 sa.2 + γ * Finset.univ.sup' Finset.univ_nonempty
        (fun a' ↦ Q n ω (nextState n sa.1 sa.2 ω, a'))))
    (hα₀ : ∀ n ω sa, 0 ≤ α n ω sa) (hα₁ : ∀ n ω sa, α n ω sa ≤ 1)
    {Q_max R_max : ℝ} (hQ₀ : ∀ ω sa, |Q 0 ω sa| ≤ Q_max) (hg_bdd : ∀ s a, |g s a| ≤ R_max)
    (hP_law : ∀ n s a s',
      μ[Set.indicator {ω | nextState n s a ω = s'} (fun _ ↦ (1 : ℝ)) | ℱ n] =ᵐ[μ]
        fun _ ↦ (P s a s').toReal)
    (hα_ns : ∀ sa, ∀ᵐ ω ∂μ, ¬ Summable (fun n ↦ α n ω sa))
    (hα_sq : ∀ sa, ∀ᵐ ω ∂μ, Summable (fun n ↦ α n ω sa ^ 2)) :
    ∀ᵐ ω ∂μ, ∀ sa : S × A,
      Tendsto (fun n ↦ Q n ω sa) atTop (𝓝 (ProbabilityTheory.mdpOptQValue P g hγ₀ hγ₁ sa)) := by
  filter_upwards [ProbabilityTheory.watkins_qLearning_ae_tendsto P g hγ₀ hγ₁ hQ_meas hα_meas
    hS'_meas (fun _ _ _ ↦ stronglyMeasurable_const) hQ_upd hα₀ hα₁ hQ₀
    (fun _ s a _ ↦ hg_bdd s a) (fun n s a ↦ by rw [condExp_const (ℱ.le n)])
    hP_law hα_ns hα_sq] with ω hω sa
  exact (tendsto_pi_nhds.mp hω) sa

/-- Stochastic-reward variant of asynchronous Q-learning convergence in supremum norm. -/
theorem watkins_theorem1_stochastic
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Q : ℕ → Ω → S × A → ℝ} {α : ℕ → Ω → S × A → ℝ}
    {nextState : ℕ → S → A → Ω → S} {rewardSample : ℕ → S → A → Ω → ℝ}
    (hQ_meas : StronglyAdapted ℱ Q) (hα_meas : StronglyAdapted ℱ α)
    (hS'_meas : ∀ n s a, Measurable[ℱ (n + 1)] (nextState n s a))
    (hR_meas : ∀ n s a, StronglyMeasurable[ℱ (n + 1)] (rewardSample n s a))
    (hQ_upd : ∀ n ω (sa : S × A), Q (n + 1) ω sa = (1 - α n ω sa) * Q n ω sa +
      α n ω sa * (rewardSample n sa.1 sa.2 ω + γ * Finset.univ.sup' Finset.univ_nonempty
        (fun a' ↦ Q n ω (nextState n sa.1 sa.2 ω, a'))))
    (hα₀ : ∀ n ω sa, 0 ≤ α n ω sa) (hα₁ : ∀ n ω sa, α n ω sa ≤ 1)
    {Q_max R_max : ℝ} (hQ₀ : ∀ ω sa, |Q 0 ω sa| ≤ Q_max)
    (hR_bdd : ∀ n s a ω, |rewardSample n s a ω| ≤ R_max)
    (hR_mean : ∀ n s a, μ[rewardSample n s a | ℱ n] =ᵐ[μ] fun _ ↦ r s a)
    (hP_law : ∀ n s a s',
      μ[Set.indicator {ω | nextState n s a ω = s'} (fun _ ↦ (1 : ℝ)) | ℱ n] =ᵐ[μ]
        fun _ ↦ (P s a s').toReal)
    (hα_ns : ∀ sa, ∀ᵐ ω ∂μ, ¬ Summable (fun n ↦ α n ω sa))
    (hα_sq : ∀ sa, ∀ᵐ ω ∂μ, Summable (fun n ↦ α n ω sa ^ 2)) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ Q n ω) atTop (𝓝 (ProbabilityTheory.mdpOptQValue P r hγ₀ hγ₁)) :=
  ProbabilityTheory.watkins_qLearning_ae_tendsto P r hγ₀ hγ₁ hQ_meas hα_meas hS'_meas hR_meas
    hQ_upd hα₀ hα₁ hQ₀ hR_bdd hR_mean hP_law hα_ns hα_sq

end WatkinsTheorem

/-! ### Symbolic Returns, Bellman Equations, Greedy Policies, and Q-Learning -/

section SymbolicReturns

variable {n m : ℕ} {ιS ιA : Type*}

/-- Upper infinite-horizon discounted symbolic return
$\overline{G}_k = \sum_{i=0}^\infty \gamma^i \overline{g}(s_{k+i+1}, a_{k+i+1})$. -/
def symMaxReturn (cellState : ιS → Set (Fin n → ℝ)) (cellAction : ιA → Set (Fin m → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (γ : ℝ) (s : ℕ → ιS) (a : ℕ → ιA) (k : ℕ) : ℝ :=
  ∑' i : ℕ, γ ^ i * symRewardMax cellState cellAction g (s (k + i + 1)) (a (k + i + 1))

/-- Definitional unfolding of `symMaxReturn`. -/
theorem symMaxReturn_def (cellState : ιS → Set (Fin n → ℝ)) (cellAction : ιA → Set (Fin m → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (γ : ℝ) (s : ℕ → ιS) (a : ℕ → ιA) (k : ℕ) :
    symMaxReturn cellState cellAction g γ s a k = ∑' i : ℕ,
      γ ^ i * symRewardMax cellState cellAction g (s (k + i + 1)) (a (k + i + 1)) := rfl

/-- Equivalence between `symMaxReturn` and `ProbabilityTheory.ndReturn` on the shifted run. -/
theorem symMaxReturn_eq_ndReturn (cellState : ιS → Set (Fin n → ℝ))
    (cellAction : ιA → Set (Fin m → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (γ : ℝ) (s : ℕ → ιS) (a : ℕ → ιA) (k : ℕ) :
    symMaxReturn cellState cellAction g γ s a k = ProbabilityTheory.ndReturn
      (symRewardMax cellState cellAction g) γ (fun t ↦ s (t + 1)) (fun t ↦ a (t + 1)) k := by
  rw [symMaxReturn_def, ProbabilityTheory.ndReturn_def]

/-- Lower infinite-horizon discounted symbolic return
$\underline{G}_k = \sum_{i=0}^\infty \gamma^i \underline{g}(s_{k+i+1}, a_{k+i+1})$. -/
def symMinReturn (cellState : ιS → Set (Fin n → ℝ)) (cellAction : ιA → Set (Fin m → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (γ : ℝ) (s : ℕ → ιS) (a : ℕ → ιA) (k : ℕ) : ℝ :=
  ∑' i : ℕ, γ ^ i * symRewardMin cellState cellAction g (s (k + i + 1)) (a (k + i + 1))

/-- Definitional unfolding of `symMinReturn`. -/
theorem symMinReturn_def (cellState : ιS → Set (Fin n → ℝ)) (cellAction : ιA → Set (Fin m → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (γ : ℝ) (s : ℕ → ιS) (a : ℕ → ιA) (k : ℕ) :
    symMinReturn cellState cellAction g γ s a k = ∑' i : ℕ,
      γ ^ i * symRewardMin cellState cellAction g (s (k + i + 1)) (a (k + i + 1)) := rfl

/-- Equivalence between `symMinReturn` and `ProbabilityTheory.ndReturn` on the shifted run. -/
theorem symMinReturn_eq_ndReturn (cellState : ιS → Set (Fin n → ℝ))
    (cellAction : ιA → Set (Fin m → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (γ : ℝ) (s : ℕ → ιS) (a : ℕ → ιA) (k : ℕ) :
    symMinReturn cellState cellAction g γ s a k = ProbabilityTheory.ndReturn
      (symRewardMin cellState cellAction g) γ (fun t ↦ s (t + 1)) (fun t ↦ a (t + 1)) k := by
  rw [symMinReturn_def, ProbabilityTheory.ndReturn_def]

/-- One-step consistency relation
$\overline{G}_k = \overline{g}(s_{k+1}, a_{k+1}) + \gamma \overline{G}_{k+1}$. -/
theorem symMaxReturn_succ [Finite ιS] [Finite ιA]
    (cellState : ιS → Set (Fin n → ℝ)) (cellAction : ιA → Set (Fin m → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) {γ : ℝ} (hγ : |γ| < 1)
    (s : ℕ → ιS) (a : ℕ → ιA) (k : ℕ) :
    symMaxReturn cellState cellAction g γ s a k = symRewardMax cellState cellAction g
      (s (k + 1)) (a (k + 1)) + γ * symMaxReturn cellState cellAction g γ s a (k + 1) := by
  rw [symMaxReturn_eq_ndReturn, symMaxReturn_eq_ndReturn]
  exact ProbabilityTheory.ndReturn_succ _ hγ _ _ k

/-- One-step consistency relation
$\underline{G}_k = \underline{g}(s_{k+1}, a_{k+1}) + \gamma \underline{G}_{k+1}$. -/
theorem symMinReturn_succ [Finite ιS] [Finite ιA]
    (cellState : ιS → Set (Fin n → ℝ)) (cellAction : ιA → Set (Fin m → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) {γ : ℝ} (hγ : |γ| < 1)
    (s : ℕ → ιS) (a : ℕ → ιA) (k : ℕ) :
    symMinReturn cellState cellAction g γ s a k = symRewardMin cellState cellAction g
      (s (k + 1)) (a (k + 1)) + γ * symMinReturn cellState cellAction g γ s a (k + 1) := by
  rw [symMinReturn_eq_ndReturn, symMinReturn_eq_ndReturn]
  exact ProbabilityTheory.ndReturn_succ _ hγ _ _ k

/-- Order comparison $\underline{G}_k \le \overline{G}_k$ between lower and upper symbolic
returns for $0 \le \gamma < 1$ on compact nonempty cells. -/
theorem symMinReturn_le_symMaxReturn [Finite ιS] [Finite ιA]
    {S : Set (Fin n → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {Lgξ Lgv : ℝ}
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv)
    (hneS : ∀ i, (cellState i).Nonempty) (hcompS : ∀ i, IsCompact (cellState i))
    (hneA : ∀ j, (cellAction j).Nonempty) (hcompA : ∀ j, IsCompact (cellAction j))
    (hsubS : ∀ i, cellState i ⊆ S) (hsubA : ∀ i j, ∀ ξ ∈ cellState i, cellAction j ⊆ A_adm ξ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : ℕ → ιS) (a : ℕ → ιA) (k : ℕ) :
    symMinReturn cellState cellAction g γ s a k ≤ symMaxReturn cellState cellAction g γ s a k := by
  rw [symMinReturn_eq_ndReturn, symMaxReturn_eq_ndReturn]
  refine ProbabilityTheory.ndReturn_mono (fun i j ↦ ?_) hγ₀ hγ₁ _ _ k
  obtain ⟨ξ, hξ⟩ := hneS i; obtain ⟨v, hv⟩ := hneA j
  have h := symRewardMin_le_reward_le_symRewardMax hg (hcompS i) (hcompA j)
    (hsubS i) (hsubA i j) hξ hv
  exact h.1.trans h.2

end SymbolicReturns

section SymbolicValueAndQLearning

variable {n m : ℕ} {ιS ιA : Type*} [Fintype ιS] [Fintype ιA]
  (S : Set (Fin n → ℝ)) (cellState : ιS → Set (Fin n → ℝ)) (cellAction : ιA → Set (Fin m → ℝ))
  (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
  (Lfξ Lfv η μ : ℝ) (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ)

section PolicyValues

variable (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
  (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty)

/-- Maximal state value function $\overline{v}_\pi : \iota_S \to \mathbb{R}$ under a stationary
symbolic policy $\pi$. -/
def symMaxPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) :
    ιS → ℝ :=
  ProbabilityTheory.ndMaxPolicyValue (symEnabled S f Lfξ Lfv η μ centerState centerAction)
    (symTrans cellState f Lfξ Lfv η μ centerState centerAction)
    hΔ (symRewardMax cellState cellAction g) hγ₀ hγ₁ π

/-- Definitional unfolding of `symMaxPolicyValue`. -/
theorem symMaxPolicyValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) :
    symMaxPolicyValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hΔ hγ₀ hγ₁ π =
      ProbabilityTheory.ndMaxPolicyValue (symEnabled S f Lfξ Lfv η μ centerState centerAction)
        (symTrans cellState f Lfξ Lfv η μ centerState centerAction)
        hΔ (symRewardMax cellState cellAction g) hγ₀ hγ₁ π := rfl

/-- Minimal state value function $\underline{v}_\pi : \iota_S \to \mathbb{R}$ under a stationary
symbolic policy $\pi$. -/
def symMinPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) :
    ιS → ℝ :=
  ProbabilityTheory.ndMinPolicyValue (symEnabled S f Lfξ Lfv η μ centerState centerAction)
    (symTrans cellState f Lfξ Lfv η μ centerState centerAction)
    hΔ (symRewardMin cellState cellAction g) hγ₀ hγ₁ π

/-- Definitional unfolding of `symMinPolicyValue`. -/
theorem symMinPolicyValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) :
    symMinPolicyValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hΔ hγ₀ hγ₁ π =
      ProbabilityTheory.ndMinPolicyValue (symEnabled S f Lfξ Lfv η μ centerState centerAction)
        (symTrans cellState f Lfξ Lfv η μ centerState centerAction)
        hΔ (symRewardMin cellState cellAction g) hγ₀ hγ₁ π := rfl

/-- `symMaxPolicyValue` and `symMinPolicyValue` satisfy the upper and lower symbolic policy
Bellman equations. -/
theorem prop2_symPolicyBellmanEq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) (i : ιS) :
    symMaxPolicyValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hΔ hγ₀ hγ₁ π i =
      symRewardMax cellState cellAction g i (π i).1 +
        γ * (symTrans cellState f Lfξ Lfv η μ centerState centerAction i (π i).1).sup'
          (hΔ i (π i).1 (π i).2)
          (symMaxPolicyValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
            hΔ hγ₀ hγ₁ π) ∧
    symMinPolicyValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hΔ hγ₀ hγ₁ π i =
      symRewardMin cellState cellAction g i (π i).1 +
        γ * (symTrans cellState f Lfξ Lfv η μ centerState centerAction i (π i).1).inf'
          (hΔ i (π i).1 (π i).2)
          (symMinPolicyValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
            hΔ hγ₀ hγ₁ π) :=
  ⟨by simpa only [symMaxPolicyValue_def, ProbabilityTheory.ndMaxPolicyBellmanOp_apply] using
      (congr_fun (ProbabilityTheory.ndMaxPolicyBellmanOp_ndMaxPolicyValue _ _ hΔ _ hγ₀ hγ₁ π)
        i).symm,
    by simpa only [symMinPolicyValue_def, ProbabilityTheory.ndMinPolicyBellmanOp_apply] using
      (congr_fun (ProbabilityTheory.ndMinPolicyBellmanOp_ndMinPolicyValue _ _ hΔ _ hγ₀ hγ₁ π)
        i).symm⟩

/-- For `0 ≤ γ < 1`, `symMaxPolicyValue` and `symMinPolicyValue` are the unique solutions to the
upper and lower symbolic policy Bellman equations. -/
theorem cor1_symPolicyValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) :
    (∀ vMax : ιS → ℝ, (∀ i, vMax i = symRewardMax cellState cellAction g i (π i).1 +
        γ * (symTrans cellState f Lfξ Lfv η μ centerState centerAction i (π i).1).sup'
          (hΔ i (π i).1 (π i).2) vMax) →
      vMax = symMaxPolicyValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hΔ hγ₀ hγ₁ π) ∧
    (∀ vMin : ιS → ℝ, (∀ i, vMin i = symRewardMin cellState cellAction g i (π i).1 +
        γ * (symTrans cellState f Lfξ Lfv η μ centerState centerAction i (π i).1).inf'
          (hΔ i (π i).1 (π i).2) vMin) →
      vMin = symMinPolicyValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hΔ hγ₀ hγ₁ π) :=
  ⟨fun _ h ↦ ProbabilityTheory.ndMaxPolicyValue_unique _ _ hΔ _ hγ₀ hγ₁ π
      (funext fun i ↦ by rw [ProbabilityTheory.ndMaxPolicyBellmanOp_apply]; exact (h i).symm),
    fun _ h ↦ ProbabilityTheory.ndMinPolicyValue_unique _ _ hΔ _ hγ₀ hγ₁ π
      (funext fun i ↦ by rw [ProbabilityTheory.ndMinPolicyBellmanOp_apply]; exact (h i).symm)⟩

/-- Maximal policy $Q$-value function $\overline{q}_\pi$ on enabled symbolic state-action
pairs. -/
def symMaxPolicyQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) :
    (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ :=
  ProbabilityTheory.ndMaxPolicyQValue (symEnabled S f Lfξ Lfv η μ centerState centerAction)
    (symTrans cellState f Lfξ Lfv η μ centerState centerAction)
    hΔ (symRewardMax cellState cellAction g) hγ₀ hγ₁ π

/-- Definitional unfolding of `symMaxPolicyQValue`. -/
theorem symMaxPolicyQValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) :
    symMaxPolicyQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hΔ
        hγ₀ hγ₁ π =
      ProbabilityTheory.ndMaxPolicyQValue (symEnabled S f Lfξ Lfv η μ centerState centerAction)
        (symTrans cellState f Lfξ Lfv η μ centerState centerAction)
        hΔ (symRewardMax cellState cellAction g) hγ₀ hγ₁ π := rfl

/-- Minimal policy $Q$-value function $\underline{q}_\pi$ on enabled symbolic state-action
pairs. -/
def symMinPolicyQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) :
    (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ :=
  ProbabilityTheory.ndMinPolicyQValue (symEnabled S f Lfξ Lfv η μ centerState centerAction)
    (symTrans cellState f Lfξ Lfv η μ centerState centerAction)
    hΔ (symRewardMin cellState cellAction g) hγ₀ hγ₁ π

/-- Definitional unfolding of `symMinPolicyQValue`. -/
theorem symMinPolicyQValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) :
    symMinPolicyQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hΔ
        hγ₀ hγ₁ π =
      ProbabilityTheory.ndMinPolicyQValue (symEnabled S f Lfξ Lfv η μ centerState centerAction)
        (symTrans cellState f Lfξ Lfv η μ centerState centerAction)
        hΔ (symRewardMin cellState cellAction g) hγ₀ hγ₁ π := rfl

/-- Consistency and fixed-point equations linking `symMaxPolicyQValue`, `symMinPolicyQValue`,
`symMaxPolicyValue`, and `symMinPolicyValue`. -/
theorem prop3_symPolicyQConsistency {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) :
    (∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
      symMaxPolicyQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
          hΔ hγ₀ hγ₁ π ⟨i, j⟩ =
        symRewardMax cellState cellAction g i j.1 +
          γ * (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j.1).sup'
            (hΔ i j.1 j.2) (symMaxPolicyValue S cellState cellAction f g Lfξ Lfv η μ
              centerState centerAction hΔ hγ₀ hγ₁ π)) ∧
    (∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
      symMinPolicyQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
          hΔ hγ₀ hγ₁ π ⟨i, j⟩ =
        symRewardMin cellState cellAction g i j.1 +
          γ * (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j.1).inf'
            (hΔ i j.1 j.2) (symMinPolicyValue S cellState cellAction f g Lfξ Lfv η μ
              centerState centerAction hΔ hγ₀ hγ₁ π)) ∧
    (∀ i, symMaxPolicyValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hΔ hγ₀ hγ₁ π i =
      symMaxPolicyQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hΔ hγ₀ hγ₁ π ⟨i, π i⟩) ∧
    (∀ i, symMinPolicyValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hΔ hγ₀ hγ₁ π i =
      symMinPolicyQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hΔ hγ₀ hγ₁ π ⟨i, π i⟩) :=
  ⟨ProbabilityTheory.ndMaxPolicyQValue_apply_eq _ _ hΔ _ hγ₀ hγ₁ π,
    ProbabilityTheory.ndMinPolicyQValue_apply_eq _ _ hΔ _ hγ₀ hγ₁ π,
    ProbabilityTheory.ndMaxPolicyValue_eq_ndMaxPolicyQValue _ _ hΔ _ hγ₀ hγ₁ π,
    ProbabilityTheory.ndMinPolicyValue_eq_ndMinPolicyQValue _ _ hΔ _ hγ₀ hγ₁ π⟩

/-- Bellman equations for the policy $Q$-value functions `symMaxPolicyQValue` and
`symMinPolicyQValue` under a deterministic symbolic policy `π` (Section V-B, Eq. (6)). -/
theorem symPolicyQBellmanEq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) :
    (∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
      symMaxPolicyQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
          hΔ hγ₀ hγ₁ π ⟨i, j⟩ =
        symRewardMax cellState cellAction g i j.1 +
          γ * (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j.1).sup'
            (hΔ i j.1 j.2) (fun i' ↦ symMaxPolicyQValue S cellState cellAction f g Lfξ Lfv η μ
              centerState centerAction hΔ hγ₀ hγ₁ π ⟨i', π i'⟩)) ∧
    (∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
      symMinPolicyQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
          hΔ hγ₀ hγ₁ π ⟨i, j⟩ =
        symRewardMin cellState cellAction g i j.1 +
          γ * (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j.1).inf'
            (hΔ i j.1 j.2) (fun i' ↦ symMinPolicyQValue S cellState cellAction f g Lfξ Lfv η μ
              centerState centerAction hΔ hγ₀ hγ₁ π ⟨i', π i'⟩)) := by
  obtain ⟨hqMax, hqMin, hvMax, hvMin⟩ :=
    prop3_symPolicyQConsistency S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
      hΔ hγ₀ hγ₁ π
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [hqMax i j]
    congr 2
    exact Finset.sup'_congr (hΔ i j.1 j.2) rfl fun i' _ ↦ hvMax i'
  · rw [hqMin i j]
    congr 2
    exact Finset.inf'_congr (hΔ i j.1 j.2) rfl fun i' _ ↦ hvMin i'

end PolicyValues

section OptimalValuesAndQLearning

variable (hE : ∀ i, (symEnabled S f Lfξ Lfv η μ centerState centerAction i).Nonempty)
  (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
    (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty)

/-- Maximal optimal state value function $\overline{v}^\star : \iota_S \to \mathbb{R}$. -/
def symMaxOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : ιS → ℝ :=
  ProbabilityTheory.ndMaxOptValue (symEnabled S f Lfξ Lfv η μ centerState centerAction) hE
    (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
    (symRewardMax cellState cellAction g) hγ₀ hγ₁

/-- Definitional unfolding of `symMaxOptValue`. -/
theorem symMaxOptValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    symMaxOptValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ hγ₀ hγ₁ =
      ProbabilityTheory.ndMaxOptValue (symEnabled S f Lfξ Lfv η μ centerState centerAction) hE
        (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
        (symRewardMax cellState cellAction g) hγ₀ hγ₁ := rfl

/-- Minimal optimal state value function $\underline{v}^\star : \iota_S \to \mathbb{R}$. -/
def symMinOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : ιS → ℝ :=
  ProbabilityTheory.ndMinOptValue (symEnabled S f Lfξ Lfv η μ centerState centerAction) hE
    (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
    (symRewardMin cellState cellAction g) hγ₀ hγ₁

/-- Definitional unfolding of `symMinOptValue`. -/
theorem symMinOptValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    symMinOptValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ hγ₀ hγ₁ =
      ProbabilityTheory.ndMinOptValue (symEnabled S f Lfξ Lfv η μ centerState centerAction) hE
        (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
        (symRewardMin cellState cellAction g) hγ₀ hγ₁ := rfl

/-- Maximal optimal $Q$-value function $\overline{q}^\star$ on enabled symbolic state-action
pairs. -/
def symMaxOptQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ :=
  ProbabilityTheory.ndMaxOptQValue (symEnabled S f Lfξ Lfv η μ centerState centerAction) hE
    (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
    (symRewardMax cellState cellAction g) hγ₀ hγ₁

/-- Definitional unfolding of `symMaxOptQValue`. -/
theorem symMaxOptQValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    symMaxOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ hγ₀ hγ₁ =
      ProbabilityTheory.ndMaxOptQValue (symEnabled S f Lfξ Lfv η μ centerState centerAction) hE
        (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
        (symRewardMax cellState cellAction g) hγ₀ hγ₁ := rfl

/-- Minimal optimal $Q$-value function $\underline{q}^\star$ on enabled symbolic state-action
pairs. -/
def symMinOptQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ :=
  ProbabilityTheory.ndMinOptQValue (symEnabled S f Lfξ Lfv η μ centerState centerAction) hE
    (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
    (symRewardMin cellState cellAction g) hγ₀ hγ₁

/-- Definitional unfolding of `symMinOptQValue`. -/
theorem symMinOptQValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    symMinOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ hγ₀ hγ₁ =
      ProbabilityTheory.ndMinOptQValue (symEnabled S f Lfξ Lfv η μ centerState centerAction) hE
        (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
        (symRewardMin cellState cellAction g) hγ₀ hγ₁ := rfl

/-- For `0 ≤ γ < 1`, `symMaxOptValue`, `symMinOptValue`, `symMaxOptQValue`, and `symMinOptQValue`
exist, uniquely solve the symbolic Bellman optimality equations, and satisfy the state-action
cross-equations. -/
theorem thm2_symOptimalValues {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    let E := symEnabled S f Lfξ Lfv η μ centerState centerAction
    let Δ := symTrans cellState f Lfξ Lfv η μ centerState centerAction
    let rMax := symRewardMax cellState cellAction g
    let rMin := symRewardMin cellState cellAction g
    let vMax := symMaxOptValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
      hE hΔ hγ₀ hγ₁
    let vMin := symMinOptValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
      hE hΔ hγ₀ hγ₁
    let qMax := symMaxOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
      hE hΔ hγ₀ hγ₁
    let qMin := symMinOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
      hE hΔ hγ₀ hγ₁
    ProbabilityTheory.ndMaxOptBellmanOp E hE Δ hΔ rMax γ vMax = vMax ∧
    ProbabilityTheory.ndMinOptBellmanOp E hE Δ hΔ rMin γ vMin = vMin ∧
    ProbabilityTheory.ndMaxOptQBellmanOp E hE Δ hΔ rMax γ qMax = qMax ∧
    ProbabilityTheory.ndMinOptQBellmanOp E hE Δ hΔ rMin γ qMin = qMin ∧
    (∀ v : ιS → ℝ, ProbabilityTheory.ndMaxOptBellmanOp E hE Δ hΔ rMax γ v = v → v = vMax) ∧
    (∀ v : ιS → ℝ, ProbabilityTheory.ndMinOptBellmanOp E hE Δ hΔ rMin γ v = v → v = vMin) ∧
    (∀ i, vMax i = (E i).attach.sup' (hE i).attach (fun j ↦ qMax ⟨i, j⟩)) ∧
    (∀ i, vMin i = (E i).attach.sup' (hE i).attach (fun j ↦ qMin ⟨i, j⟩)) :=
  ⟨ProbabilityTheory.ndMaxOptBellmanOp_ndMaxOptValue _ hE _ hΔ _ hγ₀ hγ₁,
    ProbabilityTheory.ndMinOptBellmanOp_ndMinOptValue _ hE _ hΔ _ hγ₀ hγ₁,
    ProbabilityTheory.ndMaxOptQBellmanOp_ndMaxOptQValue _ hE _ hΔ _ hγ₀ hγ₁,
    ProbabilityTheory.ndMinOptQBellmanOp_ndMinOptQValue _ hE _ hΔ _ hγ₀ hγ₁,
    fun _ hv ↦ ProbabilityTheory.ndMaxOptValue_unique _ hE _ hΔ _ hγ₀ hγ₁ hv,
    fun _ hv ↦ ProbabilityTheory.ndMinOptValue_unique _ hE _ hΔ _ hγ₀ hγ₁ hv,
    ProbabilityTheory.ndMaxOptValue_eq_sup'_ndMaxOptQValue _ hE _ hΔ _ hγ₀ hγ₁,
    ProbabilityTheory.ndMinOptValue_eq_sup'_ndMinOptQValue _ hE _ hΔ _ hγ₀ hγ₁⟩

/-- Canonical deterministic maximally optimal symbolic policy $\overline{\pi}^\star$. -/
def symMaxGreedyPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∀ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i} :=
  ProbabilityTheory.ndMaxGreedyPolicy (symEnabled S f Lfξ Lfv η μ centerState centerAction) hE
    (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
    (symRewardMax cellState cellAction g) γ
    (symMaxOptValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ hγ₀ hγ₁)

/-- Canonical deterministic minimally optimal symbolic policy $\underline{\pi}^\star$. -/
def symMinGreedyPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∀ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i} :=
  ProbabilityTheory.ndMinGreedyPolicy (symEnabled S f Lfξ Lfv η μ centerState centerAction) hE
    (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
    (symRewardMin cellState cellAction g) γ
    (symMinOptValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ hγ₀ hγ₁)

/-- `symMaxGreedyPolicy` and `symMinGreedyPolicy` attain the optimal symbolic value functions,
dominate every stationary deterministic symbolic policy, and satisfy the `argmax` optimality
property over enabled actions. -/
theorem cor2_symGreedyPolicies {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    let E := symEnabled S f Lfξ Lfv η μ centerState centerAction
    let piMax := symMaxGreedyPolicy S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
      hE hΔ hγ₀ hγ₁
    let piMin := symMinGreedyPolicy S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
      hE hΔ hγ₀ hγ₁
    let vMax := symMaxOptValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
      hE hΔ hγ₀ hγ₁
    let vMin := symMinOptValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
      hE hΔ hγ₀ hγ₁
    let qMax := symMaxOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
      hE hΔ hγ₀ hγ₁
    let qMin := symMinOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
      hE hΔ hγ₀ hγ₁
    symMaxPolicyValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hΔ hγ₀ hγ₁ piMax = vMax ∧
    symMinPolicyValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hΔ hγ₀ hγ₁ piMin = vMin ∧
    (∀ π, symMaxPolicyValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hΔ hγ₀ hγ₁ π ≤ vMax) ∧
    (∀ π, symMinPolicyValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hΔ hγ₀ hγ₁ π ≤ vMin) ∧
    (∀ i (j : {j : ιA // j ∈ E i}), qMax ⟨i, j⟩ ≤ qMax ⟨i, piMax i⟩) ∧
    (∀ i (j : {j : ιA // j ∈ E i}), qMin ⟨i, j⟩ ≤ qMin ⟨i, piMin i⟩) :=
  ⟨ProbabilityTheory.ndMaxPolicyValue_ndMaxGreedyPolicy _ hE _ hΔ _ hγ₀ hγ₁,
    ProbabilityTheory.ndMinPolicyValue_ndMinGreedyPolicy _ hE _ hΔ _ hγ₀ hγ₁,
    ProbabilityTheory.ndMaxPolicyValue_le_ndMaxOptValue _ hE _ hΔ _ hγ₀ hγ₁,
    ProbabilityTheory.ndMinPolicyValue_le_ndMinOptValue _ hE _ hΔ _ hγ₀ hγ₁,
    (ProbabilityTheory.isNdMaxGreedyPolicy_iff_optQValue _ hE _ hΔ _ hγ₀ hγ₁).mp
      (ProbabilityTheory.isNdMaxGreedyPolicy_ndMaxGreedyPolicy _ hE _ hΔ _ γ _),
    (ProbabilityTheory.isNdMinGreedyPolicy_iff_optQValue _ hE _ hΔ _ hγ₀ hγ₁).mp
      (ProbabilityTheory.isNdMinGreedyPolicy_ndMinGreedyPolicy _ hE _ hΔ _ γ _)⟩

/-- Finite-horizon upper symbolic $Q$-value iteration $\overline{q}^{(k)}$ from `q₀`. -/
def symMaxQIter (γ : ℝ)
    (q₀ : (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ)
    (k : ℕ) :
    (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ :=
  (ProbabilityTheory.ndMaxOptQBellmanOp (symEnabled S f Lfξ Lfv η μ centerState centerAction) hE
    (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
    (symRewardMax cellState cellAction g) γ)^[k] q₀

/-- Base case `k = 0` of `symMaxQIter`. -/
@[simp, grind =]
theorem symMaxQIter_zero (γ : ℝ)
    (q₀ : (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ) :
    symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ γ q₀ 0 =
      q₀ := rfl

/-- Step recurrence `k + 1` of `symMaxQIter`. -/
@[simp, grind =]
theorem symMaxQIter_succ (γ : ℝ)
    (q₀ : (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ)
    (k : ℕ) (ij : Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) :
    symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ γ q₀
        (k + 1) ij =
      symRewardMax cellState cellAction g ij.1 ij.2.1 +
        γ * (symTrans cellState f Lfξ Lfv η μ centerState centerAction ij.1 ij.2.1).sup'
          (hΔ ij.1 ij.2.1 ij.2.2) (fun i' ↦
            (symEnabled S f Lfξ Lfv η μ centerState centerAction i').attach.sup' (hE i').attach
              (fun j' ↦ symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState
                centerAction hE hΔ γ q₀ k ⟨i', j'⟩)) := by
  rw [symMaxQIter, Function.iterate_succ_apply', ProbabilityTheory.ndMaxOptQBellmanOp_apply]; rfl

/-- Finite-horizon lower symbolic $Q$-value iteration $\underline{q}^{(k)}$ from `q₀`. -/
def symMinQIter (γ : ℝ)
    (q₀ : (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ)
    (k : ℕ) :
    (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ :=
  (ProbabilityTheory.ndMinOptQBellmanOp (symEnabled S f Lfξ Lfv η μ centerState centerAction) hE
    (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
    (symRewardMin cellState cellAction g) γ)^[k] q₀

/-- Base case `k = 0` of `symMinQIter`. -/
@[simp, grind =]
theorem symMinQIter_zero (γ : ℝ)
    (q₀ : (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ) :
    symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ γ q₀ 0 =
      q₀ := rfl

/-- Step recurrence `k + 1` of `symMinQIter`. -/
@[simp, grind =]
theorem symMinQIter_succ (γ : ℝ)
    (q₀ : (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ)
    (k : ℕ) (ij : Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) :
    symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ γ q₀
        (k + 1) ij =
      symRewardMin cellState cellAction g ij.1 ij.2.1 +
        γ * (symTrans cellState f Lfξ Lfv η μ centerState centerAction ij.1 ij.2.1).inf'
          (hΔ ij.1 ij.2.1 ij.2.2) (fun i' ↦
            (symEnabled S f Lfξ Lfv η μ centerState centerAction i').attach.sup' (hE i').attach
              (fun j' ↦ symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState
                centerAction hE hΔ γ q₀ k ⟨i', j'⟩)) := by
  rw [symMinQIter, Function.iterate_succ_apply', ProbabilityTheory.ndMinOptQBellmanOp_apply]; rfl

/-- Geometric error bound for `symMaxQIter` relative to `symMaxOptQValue`. -/
theorem symMaxQIter_dist_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (q₀ : (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ)
    (k : ℕ) :
    ‖symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ γ q₀ k -
        symMaxOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
          hE hΔ hγ₀ hγ₁‖ ≤
      γ ^ k / (1 - γ) * ‖ProbabilityTheory.ndMaxOptQBellmanOp
        (symEnabled S f Lfξ Lfv η μ centerState centerAction) hE
        (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
        (symRewardMax cellState cellAction g) γ q₀ - q₀‖ :=
  ProbabilityTheory.norm_iterate_ndMaxOptQBellmanOp_sub_ndMaxOptQValue_le _ hE _ hΔ _ hγ₀ hγ₁ q₀ k

/-- Geometric error bound for `symMinQIter` relative to `symMinOptQValue`. -/
theorem symMinQIter_dist_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (q₀ : (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ)
    (k : ℕ) :
    ‖symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ γ q₀ k -
        symMinOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
          hE hΔ hγ₀ hγ₁‖ ≤
      γ ^ k / (1 - γ) * ‖ProbabilityTheory.ndMinOptQBellmanOp
        (symEnabled S f Lfξ Lfv η μ centerState centerAction) hE
        (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
        (symRewardMin cellState cellAction g) γ q₀ - q₀‖ :=
  ProbabilityTheory.norm_iterate_ndMinOptQBellmanOp_sub_ndMinOptQValue_le _ hE _ hΔ _ hγ₀ hγ₁ q₀ k

/-- Geometric convergence of `symMaxQIter` to `symMaxOptQValue` in supremum norm as
`k → ∞` for `0 ≤ γ < 1`. -/
theorem symMaxQIter_tendsto {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (q₀ : (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ) :
    Tendsto (symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ γ q₀)
      atTop (𝓝 (symMaxOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hE hΔ hγ₀ hγ₁)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (symMaxQIter_dist_le S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
      hE hΔ hγ₀ hγ₁ q₀)
    (by simpa only [zero_div, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).div_const (1 - γ)).mul_const _))

/-- Geometric convergence of `symMinQIter` to `symMinOptQValue` in supremum norm as
`k → ∞` for `0 ≤ γ < 1`. -/
theorem symMinQIter_tendsto {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (q₀ : (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ) :
    Tendsto (symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ γ q₀)
      atTop (𝓝 (symMinOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hE hΔ hγ₀ hγ₁)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (symMinQIter_dist_le S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
      hE hΔ hγ₀ hγ₁ q₀)
    (by simpa only [zero_div, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).div_const (1 - γ)).mul_const _))

/-- Deterministic asynchronous symbolic Q-learning convergence: for `0 ≤ γ < 1`, asynchronous
upper and lower Q-learning updates with step sizes `0 ≤ α n ij ≤ 1`, `∑ n, α n ij = ∞`, and
vanishing perturbations `w n ij → 0` converge in supremum norm to `symMaxOptQValue` and
`symMinOptQValue`. -/
theorem alg3_symQLearning_det_tendsto {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {qMax qMin αMax αMin wMax wMin :
      ℕ → (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ}
    (hqMax : ∀ k ij, qMax (k + 1) ij = (1 - αMax k ij) * qMax k ij +
      αMax k ij * (ProbabilityTheory.ndMaxOptQBellmanOp
        (symEnabled S f Lfξ Lfv η μ centerState centerAction) hE
        (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
        (symRewardMax cellState cellAction g) γ (qMax k) ij + wMax k ij))
    (hqMin : ∀ k ij, qMin (k + 1) ij = (1 - αMin k ij) * qMin k ij +
      αMin k ij * (ProbabilityTheory.ndMinOptQBellmanOp
        (symEnabled S f Lfξ Lfv η μ centerState centerAction) hE
        (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
        (symRewardMin cellState cellAction g) γ (qMin k) ij + wMin k ij))
    (hαMax₀ : ∀ k ij, 0 ≤ αMax k ij) (hαMax₁ : ∀ k ij, αMax k ij ≤ 1)
    (hαMin₀ : ∀ k ij, 0 ≤ αMin k ij) (hαMin₁ : ∀ k ij, αMin k ij ≤ 1)
    (hαMax_ns : ∀ ij, ¬ Summable (fun k ↦ αMax k ij))
    (hαMin_ns : ∀ ij, ¬ Summable (fun k ↦ αMin k ij))
    (hwMax : ∀ ij, Tendsto (fun k ↦ wMax k ij) atTop (𝓝 0))
    (hwMin : ∀ ij, Tendsto (fun k ↦ wMin k ij) atTop (𝓝 0)) :
    Tendsto qMax atTop (𝓝 (symMaxOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState
      centerAction hE hΔ hγ₀ hγ₁)) ∧
    Tendsto qMin atTop (𝓝 (symMinOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState
      centerAction hE hΔ hγ₀ hγ₁)) :=
  ⟨ProbabilityTheory.ndMaxQLearning_det_tendsto _ hE _ hΔ _ hγ₀ hγ₁
      hqMax hαMax₀ hαMax₁ hαMax_ns hwMax,
    ProbabilityTheory.ndMinQLearning_det_tendsto _ hE _ hΔ _ hγ₀ hγ₁
      hqMin hαMin₀ hαMin₁ hαMin_ns hwMin⟩

/-- Stochastic asynchronous symbolic Q-learning convergence: on a filtered probability space,
asynchronous upper and lower symbolic Q-learning updates with bounded zero-conditional-mean
noise and Robbins–Monro learning rates converge almost surely in supremum norm to
`symMaxOptQValue` and `symMinOptQValue`. -/
theorem alg3_symQLearning_ae_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μΩ : Measure Ω} [IsProbabilityMeasure μΩ]
    {ℱ : Filtration ℕ mΩ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {QMax QMin αMax αMin wMax wMin :
      ℕ → Ω → (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ}
    (hαMax_meas : StronglyAdapted ℱ αMax) (hαMin_meas : StronglyAdapted ℱ αMin)
    (hwMax_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (wMax k))
    (hwMin_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (wMin k))
    (hQMax : ∀ k ω ij, QMax (k + 1) ω ij = (1 - αMax k ω ij) * QMax k ω ij +
      αMax k ω ij * (ProbabilityTheory.ndMaxOptQBellmanOp
        (symEnabled S f Lfξ Lfv η μ centerState centerAction) hE
        (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
        (symRewardMax cellState cellAction g) γ (QMax k ω) ij + wMax k ω ij))
    (hQMin : ∀ k ω ij, QMin (k + 1) ω ij = (1 - αMin k ω ij) * QMin k ω ij +
      αMin k ω ij * (ProbabilityTheory.ndMinOptQBellmanOp
        (symEnabled S f Lfξ Lfv η μ centerState centerAction) hE
        (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
        (symRewardMin cellState cellAction g) γ (QMin k ω) ij + wMin k ω ij))
    (hαMax₀ : ∀ k ω ij, 0 ≤ αMax k ω ij) (hαMax₁ : ∀ k ω ij, αMax k ω ij ≤ 1)
    (hαMin₀ : ∀ k ω ij, 0 ≤ αMin k ω ij) (hαMin₁ : ∀ k ω ij, αMin k ω ij ≤ 1)
    {MwMax MwMin : ℝ}
    (hwMax_bdd : ∀ k ω ij, |wMax k ω ij| ≤ MwMax) (hwMin_bdd : ∀ k ω ij, |wMin k ω ij| ≤ MwMin)
    (hwMax_mean : ∀ k ij, μΩ[(fun ω ↦ wMax k ω ij) | ℱ k] =ᵐ[μΩ] 0)
    (hwMin_mean : ∀ k ij, μΩ[(fun ω ↦ wMin k ω ij) | ℱ k] =ᵐ[μΩ] 0)
    (hαMax_ns : ∀ ij, ∀ᵐ ω ∂μΩ, ¬ Summable (fun k ↦ αMax k ω ij))
    (hαMin_ns : ∀ ij, ∀ᵐ ω ∂μΩ, ¬ Summable (fun k ↦ αMin k ω ij))
    (hαMax_sq : ∀ ij, ∀ᵐ ω ∂μΩ, Summable (fun k ↦ αMax k ω ij ^ 2))
    (hαMin_sq : ∀ ij, ∀ᵐ ω ∂μΩ, Summable (fun k ↦ αMin k ω ij ^ 2)) :
    ∀ᵐ ω ∂μΩ,
      Tendsto (fun k ↦ QMax k ω) atTop (𝓝 (symMaxOptQValue S cellState cellAction f g Lfξ Lfv η μ
        centerState centerAction hE hΔ hγ₀ hγ₁)) ∧
      Tendsto (fun k ↦ QMin k ω) atTop (𝓝 (symMinOptQValue S cellState cellAction f g Lfξ Lfv η μ
        centerState centerAction hE hΔ hγ₀ hγ₁)) :=
  (ProbabilityTheory.ndMaxQLearning_ae_tendsto _ hE _ hΔ _ hγ₀ hγ₁
      hαMax_meas hwMax_meas hQMax hαMax₀ hαMax₁ hwMax_bdd hwMax_mean hαMax_ns hαMax_sq).and
    (ProbabilityTheory.ndMinQLearning_ae_tendsto _ hE _ hΔ _ hγ₀ hγ₁
      hαMin_meas hwMin_meas hQMin hαMin₀ hαMin₁ hwMin_bdd hwMin_mean hαMin_ns hαMin_sq)

end OptimalValuesAndQLearning

end SymbolicValueAndQLearning

section SymbolicOrderComparison

/-- Order comparison $\underline{v}^\star \le \overline{v}^\star$ and
$\underline{q}^\star \le \overline{q}^\star$ between minimal and maximal optimal symbolic
value functions on compact nonempty cells. -/
theorem symMinOptValue_le_symMaxOptValue {n m : ℕ} {ιS ιA : Type*} [Fintype ιS] [Fintype ιA]
    {S : Set (Fin n → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {Lgξ Lgv Lfξ Lfv η μ : ℝ} {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv)
    (hneS : ∀ i, (cellState i).Nonempty) (hcompS : ∀ i, IsCompact (cellState i))
    (hneA : ∀ j, (cellAction j).Nonempty) (hcompA : ∀ j, IsCompact (cellAction j))
    (hsubS : ∀ i, cellState i ⊆ S) (hsubA : ∀ i j, ∀ ξ ∈ cellState i, cellAction j ⊆ A_adm ξ)
    (hE : ∀ i, (symEnabled S f Lfξ Lfv η μ centerState centerAction i).Nonempty)
    (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
      (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    symMinOptValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ hγ₀ hγ₁ ≤
      symMaxOptValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hE hΔ hγ₀ hγ₁ ∧
    symMinOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hE hΔ hγ₀ hγ₁ ≤
      symMaxOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hE hΔ hγ₀ hγ₁ := by
  have hr : symRewardMin cellState cellAction g ≤ symRewardMax cellState cellAction g := by
    intro i j; obtain ⟨ξ, hξ⟩ := hneS i; obtain ⟨v, hv⟩ := hneA j
    have h := symRewardMin_le_reward_le_symRewardMax hg (hcompS i) (hcompA j)
      (hsubS i) (hsubA i j) hξ hv
    exact h.1.trans h.2
  exact ⟨ProbabilityTheory.ndMinOptValue_le_ndMaxOptValue _ hE _ hΔ hr hγ₀ hγ₁,
    ProbabilityTheory.ndMinOptQValue_le_ndMaxOptQValue _ hE _ hΔ hr hγ₀ hγ₁⟩

end SymbolicOrderComparison

end Papers.arxiv_2406_01548

end
end
