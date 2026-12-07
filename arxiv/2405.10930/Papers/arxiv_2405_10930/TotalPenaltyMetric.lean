module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanth Bhargav, Mahsa Ghasemi, Shreyas
   Sundaram, "Submodular Information Selection for Hypothesis Testing with Misclassification
   Penalties", arXiv:2405.10930 (v1), https://arxiv.org/abs/2405.10930. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10930.BayesianConvergence
public import Papers.arxiv_2405_10930.WeakSubmodularity
public import PaperLib.Optimization.SubmodularityRatio.WeightedGreedy

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total Misclassification Penalty Metric, Exact Submodularity, and Modified Greedy Guarantees

Formalizes the total misclassification penalty $\rho_{\theta_p}(\mathcal{I})$, Modified Minimum
Cost Information Set Selection (M-MCIS), Modified Minimum Penalty Information Set Selection
(M-MPIS), exact submodularity of $g_{\theta_p} = 1 - \rho_{\theta_p}$, $\gamma = 1$ greedy and
Bayesian classification guarantees, and the equal-penalty zero-submodularity-ratio witness from
Bhargav, Ghasemi, and Sundaram, *"Submodular Information Selection for Hypothesis Testing with
Misclassification Penalties"* (`arXiv:2405.10930v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_10930.totalMisclassPenalty`, `Papers.arxiv_2405_10930.totalPenaltyUtility`,
  `Papers.arxiv_2405_10930.maxMisclassPenalty_le_totalMisclassPenalty`.
* `Papers.arxiv_2405_10930.IsMMCISFeasible`, `Papers.arxiv_2405_10930.IsMMCISOptimal`,
  `Papers.arxiv_2405_10930.mmcisCoverObj`, `Papers.arxiv_2405_10930.mmpisPenaltySum`,
  `Papers.arxiv_2405_10930.mmpisUtility`, `Papers.arxiv_2405_10930.IsMMPISOptimal`.
* `Papers.arxiv_2405_10930.marginalReturn_totalPenaltyUtility_eq_sum_sdiff`,
  `Papers.arxiv_2405_10930.totalPenaltyUtility_isSubmodular`,
  `Papers.arxiv_2405_10930.mmcisCoverObj_isSubmodular`,
  `Papers.arxiv_2405_10930.mmpisUtility_isSubmodular`.
* `Papers.arxiv_2405_10930.mmcisGreedySet`, `Papers.arxiv_2405_10930.mmcisGreedySet_cost_le`,
  `Papers.arxiv_2405_10930.mmcisGreedySet_highProb_guarantee`,
  `Papers.arxiv_2405_10930.mmcisGreedySet_asymptotic_guarantee`,
  `Papers.arxiv_2405_10930.mmpisGreedySet`, `Papers.arxiv_2405_10930.mmpisKnapsackEnumSet`,
  `Papers.arxiv_2405_10930.mmpisBudgetAugSet`,
  `Papers.arxiv_2405_10930.mmpisKnapsackEnumSet_highProb_guarantee`,
  `Papers.arxiv_2405_10930.mmpisKnapsackEnumSet_asymptotic_guarantee`.
* `Papers.arxiv_2405_10930.example1Matrix`, `Papers.arxiv_2405_10930.example1Likelihood`,
  `Papers.arxiv_2405_10930.example1_submodularityRatio_eq_zero`,
  `Papers.arxiv_2405_10930.example1_totalPenaltyUtility_isSubmodular`.

## Source correspondence

* `main.tex` (`arXiv:2405.10930v3`):
  - Section 4 (`\label{sec:alt_form}`, `main.tex:389-434`): $\rho_{\theta_p}$ (`\label{eq:tot_pen}`,
    `main.tex:392-395`), Problem 3 / M-MCIS (`\label{prob:mmcis}`,
    `main.tex:399-409`), Problem 4 / M-MPIS (`\label{prob:mmpis}`,
    `main.tex:411-421`), Lemma 3 (`\label{lma:surr}`, `main.tex:423-426, 658-687`), Corollary 4
    (`\label{coro:submod_greedy}`, `main.tex:429-432, 690-712`).
  - Appendix B (`\label{app:limit}`, `main.tex:713-737`): Example 1 (`main.tex:723-736`), showing
    `submodularityRatio = 0` for maximum-penalty utility under equal off-diagonal penalties while
    total-penalty utility remains submodular.

## Formalization Notes

* Corollary 4 inherits `0 < δ` (`beliefSampleThreshold`) and
  `0 < mmcisGreedyTime` for the M-MCIS log ratio (`mmcisGreedySet_cost_eq_zero_of_time_zero` covers
  `T = 0`). For M-MPIS, both Algorithm 2's one-step overshooting greedy (`mmpisGreedySet`) and
  strictly budget-feasible submodular knapsack greedy algorithms (`mmpisKnapsackEnumSet` achieving
  `1 - e^{-1}` and `mmpisBudgetAugSet` achieving `(1/2)(1 - e^{-1})` for `0 < c_i` and `0 ≤ K`)
  hold with `γ = 1` without Assumption 2 (`HasDistinctRowPenalties`), and for M-MCIS
  `weightedGreedyCoverSet_cost_le_submodular` requires no `1 / γ` factor for arbitrary `0 < c_i`.
-/

public section
namespace Papers.arxiv_2405_10930

open Filter MeasureTheory Optimization ProbabilityTheory
open scoped ENNReal Topology

/-! ### Total Misclassification Penalty and Surrogate Utility -/

section TotalPenaltyUtility
variable {Θ D : Type*} [Fintype Θ] {O : D → Type*} [∀ i, MeasurableSpace (O i)]

section
variable (ℓ : (i : D) → Θ → PMF (O i))
/-- Total misclassification penalty $\rho_{\theta_p}(\mathcal{I}) = \sum_{\theta_i \in
F_{\theta_p}(\mathcal{I})} \xi_{pi}$ for true hypothesis `θ_p` under selected sources `I`. -/
noncomputable def totalMisclassPenalty (Ξ : Matrix Θ Θ ℝ) (θ_p : Θ) (I : Finset D) : ℝ :=
  ∑ θ_i ∈ obsEquivSet ℓ θ_p I, Ξ θ_p θ_i
/-- Definitional formula for `totalMisclassPenalty`. -/
theorem totalMisclassPenalty_def (Ξ : Matrix Θ Θ ℝ) (θ_p : Θ) (I : Finset D) :
    totalMisclassPenalty ℓ Ξ θ_p I = ∑ θ_i ∈ obsEquivSet ℓ θ_p I, Ξ θ_p θ_i := by rfl
/-- Complementary total-penalty surrogate utility $g_{\theta_p} = 1 - \rho_{\theta_p}$. -/
noncomputable def totalPenaltyUtility (Ξ : Matrix Θ Θ ℝ) (θ_p : Θ) (I : Finset D) : ℝ :=
  1 - totalMisclassPenalty ℓ Ξ θ_p I
/-- Definitional formula for `totalPenaltyUtility`. -/
theorem totalPenaltyUtility_def (Ξ : Matrix Θ Θ ℝ) (θ_p : Θ) (I : Finset D) :
    totalPenaltyUtility ℓ Ξ θ_p I = 1 - totalMisclassPenalty ℓ Ξ θ_p I := by rfl
end

/-- Under nonnegative row entries, every `θ_i ∈ obsEquivSet ℓ θ_p I` has penalty at most
`totalMisclassPenalty ℓ Ξ θ_p I`. -/
theorem le_totalMisclassPenalty_of_mem {ℓ : (i : D) → Θ → PMF (O i)} {Ξ : Matrix Θ Θ ℝ}
    {θ_p θ_i : Θ} {I : Finset D} (hΞ_nonneg : ∀ θ_j, 0 ≤ Ξ θ_p θ_j)
    (hθ : θ_i ∈ obsEquivSet ℓ θ_p I) : Ξ θ_p θ_i ≤ totalMisclassPenalty ℓ Ξ θ_p I := by
  rw [totalMisclassPenalty_def]; exact Finset.single_le_sum (fun θ_j _ ↦ hΞ_nonneg θ_j) hθ

section
variable (ℓ : (i : D) → Θ → PMF (O i))
/-- Under nonnegative row entries, `maxMisclassPenalty ≤ totalMisclassPenalty`. -/
theorem maxMisclassPenalty_le_totalMisclassPenalty {Ξ : Matrix Θ Θ ℝ} {θ_p : Θ}
    (hΞ_nonneg : ∀ θ_i, 0 ≤ Ξ θ_p θ_i) (I : Finset D) :
    maxMisclassPenalty ℓ Ξ θ_p I ≤ totalMisclassPenalty ℓ Ξ θ_p I :=
  maxMisclassPenalty_le_iff.mpr fun _ hmem ↦ le_totalMisclassPenalty_of_mem hΞ_nonneg hmem
/-- For any penalty matrix `Ξ`, `totalMisclassPenalty ℓ Ξ θ_p I` is nonnegative. -/
theorem totalMisclassPenalty_nonneg {Ξ : Matrix Θ Θ ℝ} (hΞ : IsPenaltyMatrix Ξ) (θ_p : Θ)
    (I : Finset D) : 0 ≤ totalMisclassPenalty ℓ Ξ θ_p I := by
  rw [totalMisclassPenalty_def]
  exact Finset.sum_nonneg fun θ_i _ ↦ ((isPenaltyMatrix_iff.mp hΞ).1 θ_p θ_i).1
/-- For any penalty matrix `Ξ`, `totalMisclassPenalty ℓ Ξ θ_p I ≤ 1`. -/
theorem totalMisclassPenalty_le_one {Ξ : Matrix Θ Θ ℝ} (hΞ : IsPenaltyMatrix Ξ) (θ_p : Θ)
    (I : Finset D) : totalMisclassPenalty ℓ Ξ θ_p I ≤ 1 := by
  rw [totalMisclassPenalty_def, ← (isPenaltyMatrix_iff.mp hΞ).2.1 θ_p]
  exact Finset.sum_le_univ_sum_of_nonneg fun θ_i ↦ ((isPenaltyMatrix_iff.mp hΞ).1 θ_p θ_i).1
/-- For any penalty matrix `Ξ`, `totalPenaltyUtility ℓ Ξ θ_p I` is nonnegative. -/
theorem totalPenaltyUtility_nonneg {Ξ : Matrix Θ Θ ℝ} (hΞ : IsPenaltyMatrix Ξ) (θ_p : Θ)
    (I : Finset D) : 0 ≤ totalPenaltyUtility ℓ Ξ θ_p I := by
  rw [totalPenaltyUtility_def]; exact sub_nonneg.mpr (totalMisclassPenalty_le_one ℓ hΞ θ_p I)
/-- For any penalty matrix `Ξ`, `totalPenaltyUtility ℓ Ξ θ_p I ≤ 1`. -/
theorem totalPenaltyUtility_le_one {Ξ : Matrix Θ Θ ℝ} (hΞ : IsPenaltyMatrix Ξ) (θ_p : Θ)
    (I : Finset D) : totalPenaltyUtility ℓ Ξ θ_p I ≤ 1 := by
  rw [totalPenaltyUtility_def]; exact sub_le_self 1 (totalMisclassPenalty_nonneg ℓ hΞ θ_p I)
/-- On `∅`, `totalMisclassPenalty ℓ Ξ θ_p ∅ = 1` for any penalty matrix `Ξ`. -/
theorem totalMisclassPenalty_empty [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    {Ξ : Matrix Θ Θ ℝ} (hΞ : IsPenaltyMatrix Ξ) (θ_p : Θ) : totalMisclassPenalty ℓ Ξ θ_p ∅ = 1 := by
  rw [totalMisclassPenalty_def, obsEquivSet_empty]; exact (isPenaltyMatrix_iff.mp hΞ).2.1 θ_p
/-- On `∅`, `totalPenaltyUtility ℓ Ξ θ_p ∅ = 0` for any penalty matrix `Ξ`. -/
theorem totalPenaltyUtility_empty [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    {Ξ : Matrix Θ Θ ℝ} (hΞ : IsPenaltyMatrix Ξ) (θ_p : Θ) : totalPenaltyUtility ℓ Ξ θ_p ∅ = 0 := by
  rw [totalPenaltyUtility_def, totalMisclassPenalty_empty ℓ hΞ θ_p, sub_self]
end

/-- Under positive likelihoods and nonnegative row entries, `totalMisclassPenalty` is antitone. -/
theorem totalMisclassPenalty_anti [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    {Ξ : Matrix Θ Θ ℝ} {θ_p : Θ} (hΞ_nonneg : ∀ θ_i, 0 ≤ Ξ θ_p θ_i) :
    Antitone (totalMisclassPenalty ℓ Ξ θ_p) := fun _ _ hIJ ↦ by
  rw [totalMisclassPenalty_def, totalMisclassPenalty_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (obsEquivSet_anti hℓ θ_p hIJ) fun i _ _ ↦ hΞ_nonneg i
/-- Under positive likelihoods and nonnegative row entries, `totalPenaltyUtility` is monotone. -/
theorem totalPenaltyUtility_mono [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    {Ξ : Matrix Θ Θ ℝ} {θ_p : Θ} (hΞ_nonneg : ∀ θ_i, 0 ≤ Ξ θ_p θ_i) :
    Monotone (totalPenaltyUtility ℓ Ξ θ_p) := fun _ _ hIJ ↦ by
  rw [totalPenaltyUtility_def, totalPenaltyUtility_def]
  exact sub_le_sub_left (totalMisclassPenalty_anti hℓ hΞ_nonneg hIJ) 1
end TotalPenaltyUtility

/-! ### Modified Minimum-Cost and Modified Budgeted Formulations -/

section MMCISAndMMPIS
variable {Θ D : Type*} [Fintype Θ] {O : D → Type*} [∀ i, MeasurableSpace (O i)]

section
variable (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ)
/-- Feasibility predicate for M-MCIS: `totalMisclassPenalty ℓ Ξ θ_p I ≤ R' θ_p` for all `θ_p`. -/
def IsMMCISFeasible (R' : Θ → ℝ) (I : Finset D) : Prop :=
  ∀ θ_p : Θ, totalMisclassPenalty ℓ Ξ θ_p I ≤ R' θ_p
/-- Definitional equality for `IsMMCISFeasible`. -/
theorem isMMCISFeasible_def (R' : Θ → ℝ) (I : Finset D) :
    IsMMCISFeasible ℓ Ξ R' I = (∀ θ_p : Θ, totalMisclassPenalty ℓ Ξ θ_p I ≤ R' θ_p) := by rfl
/-- Surrogate-utility characterization of M-MCIS feasibility: `1 - R' θ_p ≤ totalPenaltyUtility`. -/
theorem isMMCISFeasible_iff_le_utility (R' : Θ → ℝ) (I : Finset D) :
    IsMMCISFeasible ℓ Ξ R' I ↔ ∀ θ_p : Θ, 1 - R' θ_p ≤ totalPenaltyUtility ℓ Ξ θ_p I :=
  forall_congr' fun _ ↦ by rw [totalPenaltyUtility_def]; constructor <;> intro h <;> linarith
/-- Optimality predicate for M-MCIS: `I` satisfies `R'` and minimizes `sourceCost c`. -/
def IsMMCISOptimal (R' : Θ → ℝ) (c : D → ℝ) (I : Finset D) : Prop :=
  IsMMCISFeasible ℓ Ξ R' I ∧
    ∀ J : Finset D, IsMMCISFeasible ℓ Ξ R' J → sourceCost c I ≤ sourceCost c J
/-- Definitional equality for `IsMMCISOptimal`. -/
theorem isMMCISOptimal_def (R' : Θ → ℝ) (c : D → ℝ) (I : Finset D) :
    IsMMCISOptimal ℓ Ξ R' c I = (IsMMCISFeasible ℓ Ξ R' I ∧
      ∀ J : Finset D, IsMMCISFeasible ℓ Ξ R' J → sourceCost c I ≤ sourceCost c J) := by rfl
/-- Truncated surrogate utility $\min\{g_{\theta_p}(\mathcal{I}), 1 - R'_{\theta_p}\}$. -/
noncomputable def mmcisTruncatedUtility (R' : Θ → ℝ) (θ_p : Θ) (I : Finset D) : ℝ :=
  min (totalPenaltyUtility ℓ Ξ θ_p I) (1 - R' θ_p)
/-- Definitional formula for `mmcisTruncatedUtility`. -/
theorem mmcisTruncatedUtility_def (R' : Θ → ℝ) (θ_p : Θ) (I : Finset D) :
    mmcisTruncatedUtility ℓ Ξ R' θ_p I = min (totalPenaltyUtility ℓ Ξ θ_p I) (1 - R' θ_p) := by rfl
/-- M-MCIS cover objective $z(\mathcal{I}) = \sum_{\theta_p} \min\{g_{\theta_p}(\mathcal{I}),
1 - R'_{\theta_p}\}$. -/
noncomputable def mmcisCoverObj (R' : Θ → ℝ) (I : Finset D) : ℝ :=
  ∑ θ_p : Θ, mmcisTruncatedUtility ℓ Ξ R' θ_p I
/-- Definitional formula for `mmcisCoverObj`. -/
theorem mmcisCoverObj_def (R' : Θ → ℝ) (I : Finset D) :
    mmcisCoverObj ℓ Ξ R' I = ∑ θ_p : Θ, mmcisTruncatedUtility ℓ Ξ R' θ_p I := by rfl
/-- M-MPIS penalty objective $\sum_{\theta_p \in \Theta} \rho_{\theta_p}(\mathcal{I})$. -/
noncomputable def mmpisPenaltySum (I : Finset D) : ℝ := ∑ θ_p : Θ, totalMisclassPenalty ℓ Ξ θ_p I
/-- Definitional formula for `mmpisPenaltySum`. -/
theorem mmpisPenaltySum_def (I : Finset D) :
    mmpisPenaltySum ℓ Ξ I = ∑ θ_p : Θ, totalMisclassPenalty ℓ Ξ θ_p I := by rfl
/-- Equivalent M-MPIS maximization utility $\sum_{\theta_p} g_{\theta_p}(\mathcal{I})$. -/
noncomputable def mmpisUtility (I : Finset D) : ℝ := ∑ θ_p : Θ, totalPenaltyUtility ℓ Ξ θ_p I
/-- Definitional formula for `mmpisUtility`. -/
theorem mmpisUtility_def (I : Finset D) :
    mmpisUtility ℓ Ξ I = ∑ θ_p : Θ, totalPenaltyUtility ℓ Ξ θ_p I := by rfl
/-- Complement identity `mmpisUtility ℓ Ξ I = |Θ| - mmpisPenaltySum ℓ Ξ I`. -/
theorem mmpisUtility_eq_card_sub_mmpisPenaltySum (I : Finset D) :
    mmpisUtility ℓ Ξ I = (Fintype.card Θ : ℝ) - mmpisPenaltySum ℓ Ξ I := by
  rw [mmpisUtility_def, mmpisPenaltySum_def]; simp_rw [totalPenaltyUtility_def]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
/-- Optimality predicate for M-MPIS: `I` satisfies `IsMPISFeasible c K I` and minimizes
`mmpisPenaltySum ℓ Ξ` among budget-feasible subsets. -/
def IsMMPISOptimal (c : D → ℝ) (K : ℝ) (I : Finset D) : Prop :=
  IsMPISFeasible c K I ∧
    ∀ J : Finset D, IsMPISFeasible c K J → mmpisPenaltySum ℓ Ξ I ≤ mmpisPenaltySum ℓ Ξ J
/-- Definitional equality for `IsMMPISOptimal`. -/
theorem isMMPISOptimal_def (c : D → ℝ) (K : ℝ) (I : Finset D) : IsMMPISOptimal ℓ Ξ c K I =
    (IsMPISFeasible c K I ∧ ∀ J : Finset D, IsMPISFeasible c K J →
      mmpisPenaltySum ℓ Ξ I ≤ mmpisPenaltySum ℓ Ξ J) := by rfl
end

section
variable {ℓ : (i : D) → Θ → PMF (O i)} {Ξ : Matrix Θ Θ ℝ}
/-- Characterization of `IsMMCISFeasible`. -/
@[simp, grind =] theorem isMMCISFeasible_iff {R' : Θ → ℝ} {I : Finset D} :
    IsMMCISFeasible ℓ Ξ R' I ↔ ∀ θ_p : Θ, totalMisclassPenalty ℓ Ξ θ_p I ≤ R' θ_p := by rfl
/-- Characterization of `IsMMCISOptimal`. -/
@[simp, grind =] theorem isMMCISOptimal_iff {R' : Θ → ℝ} {c : D → ℝ} {I : Finset D} :
    IsMMCISOptimal ℓ Ξ R' c I ↔ IsMMCISFeasible ℓ Ξ R' I ∧
      ∀ J : Finset D, IsMMCISFeasible ℓ Ξ R' J → sourceCost c I ≤ sourceCost c J := by rfl
/-- Characterization of `IsMMPISOptimal`. -/
@[simp, grind =] theorem isMMPISOptimal_iff {c : D → ℝ} {K : ℝ} {I : Finset D} :
    IsMMPISOptimal ℓ Ξ c K I ↔ IsMPISFeasible c K I ∧
      ∀ J : Finset D, IsMPISFeasible c K J → mmpisPenaltySum ℓ Ξ I ≤ mmpisPenaltySum ℓ Ξ J := by rfl
/-- On finite `D`, if `Finset.univ` is M-MCIS-feasible then an optimal M-MCIS solution exists. -/
theorem exists_mmcisOptimal_of_feasible [Fintype D] {R' : Θ → ℝ} (c : D → ℝ)
    (huniv : IsMMCISFeasible ℓ Ξ R' Finset.univ) :
    ∃ I_opt : Finset D, IsMMCISOptimal ℓ Ξ R' c I_opt := by
  classical
  obtain ⟨I_opt, hmem, hmin⟩ := Finset.exists_min_image
    ((Finset.univ : Finset D).powerset.filter (IsMMCISFeasible ℓ Ξ R')) (sourceCost c)
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), huniv⟩⟩
  exact ⟨I_opt, (Finset.mem_filter.mp hmem).2, fun J hJ ↦
    hmin J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ J), hJ⟩)⟩
/-- Under positive likelihoods and nonnegative row entries, `mmcisTruncatedUtility` is monotone. -/
theorem mmcisTruncatedUtility_mono [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {θ_p : Θ} (hΞ_nonneg : ∀ θ_i, 0 ≤ Ξ θ_p θ_i)
    (R' : Θ → ℝ) : Monotone (mmcisTruncatedUtility ℓ Ξ R' θ_p) := by
  rw [funext (mmcisTruncatedUtility_def ℓ Ξ R' θ_p)]
  exact (totalPenaltyUtility_mono hℓ hΞ_nonneg).min_const (1 - R' θ_p)
/-- Under positive likelihoods and nonnegative entries of `Ξ`, `mmcisCoverObj` is monotone. -/
theorem mmcisCoverObj_mono [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) (hΞ_nonneg : ∀ θ_p θ_i, 0 ≤ Ξ θ_p θ_i) (R' : Θ → ℝ) :
    Monotone (mmcisCoverObj ℓ Ξ R') := fun _ _ hIJ ↦ by
  rw [mmcisCoverObj_def, mmcisCoverObj_def]
  exact Finset.sum_le_sum fun θ_p _ ↦ mmcisTruncatedUtility_mono hℓ (hΞ_nonneg θ_p) R' hIJ
/-- Set-cover characterization of M-MCIS feasibility when `Finset.univ` is M-MCIS-feasible. -/
theorem isMMCISFeasible_iff_mmcisCoverObj_eq [Fintype D] {R' : Θ → ℝ}
    (huniv : IsMMCISFeasible ℓ Ξ R' Finset.univ) (I : Finset D) :
    IsMMCISFeasible ℓ Ξ R' I ↔ mmcisCoverObj ℓ Ξ R' I = mmcisCoverObj ℓ Ξ R' Finset.univ := by
  have huniv_u := (isMMCISFeasible_iff_le_utility ℓ Ξ R' Finset.univ).mp huniv
  have hcover_u : mmcisCoverObj ℓ Ξ R' Finset.univ = ∑ θ_p : Θ, (1 - R' θ_p) := by
    rw [mmcisCoverObj_def]; exact Finset.sum_congr rfl fun θ_p _ ↦ by
      rw [mmcisTruncatedUtility_def, min_eq_right (huniv_u θ_p)]
  rw [hcover_u, isMMCISFeasible_iff_le_utility, mmcisCoverObj_def]
  refine ⟨fun hI ↦ Finset.sum_congr rfl fun θ_p _ ↦ by
    rw [mmcisTruncatedUtility_def, min_eq_right (hI θ_p)], fun heq θ_p ↦ ?_⟩
  have hle : ∀ ψ ∈ (Finset.univ : Finset Θ), mmcisTruncatedUtility ℓ Ξ R' ψ I ≤ 1 - R' ψ :=
    fun ψ _ ↦ by rw [mmcisTruncatedUtility_def]; exact min_le_right _ _
  have hall := (Finset.sum_eq_sum_iff_of_le hle).mp heq θ_p (Finset.mem_univ θ_p)
  rw [mmcisTruncatedUtility_def] at hall; exact hall ▸ min_le_left _ _
/-- Under positive likelihoods and nonnegative entries of `Ξ`, `mmpisUtility ℓ Ξ` is monotone. -/
theorem mmpisUtility_mono [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) (hΞ_nonneg : ∀ θ_p θ_i, 0 ≤ Ξ θ_p θ_i) :
    Monotone (mmpisUtility ℓ Ξ) := fun _ _ hIJ ↦ by
  rw [mmpisUtility_def, mmpisUtility_def]
  exact Finset.sum_le_sum fun θ_p _ ↦ totalPenaltyUtility_mono hℓ (hΞ_nonneg θ_p) hIJ
end

/-- On `∅`, `mmcisCoverObj ℓ Ξ R' ∅ = 0` when `IsPenaltyMatrix Ξ` and `∀ θ_p, R' θ_p ≤ 1`. -/
theorem mmcisCoverObj_empty [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    (ℓ : (i : D) → Θ → PMF (O i)) {Ξ : Matrix Θ Θ ℝ} (hΞ : IsPenaltyMatrix Ξ)
    {R' : Θ → ℝ} (hR' : ∀ θ_p, R' θ_p ≤ 1) : mmcisCoverObj ℓ Ξ R' ∅ = 0 := by
  rw [mmcisCoverObj_def]; refine Finset.sum_eq_zero fun θ_p _ ↦ ?_
  rw [mmcisTruncatedUtility_def, totalPenaltyUtility_empty ℓ hΞ θ_p]
  exact min_eq_left (sub_nonneg.mpr (hR' θ_p))
/-- On `∅`, `mmpisUtility ℓ Ξ ∅ = 0` for any penalty matrix `Ξ`. -/
theorem mmpisUtility_empty [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    (ℓ : (i : D) → Θ → PMF (O i)) {Ξ : Matrix Θ Θ ℝ} (hΞ : IsPenaltyMatrix Ξ) :
    mmpisUtility ℓ Ξ ∅ = 0 := by
  rw [mmpisUtility_def]; exact Finset.sum_eq_zero fun θ_p _ ↦ totalPenaltyUtility_empty ℓ hΞ θ_p
/-- Equivalence between minimizing `mmpisPenaltySum` and maximizing `mmpisUtility` under `K`. -/
theorem isMMPISOptimal_iff_max_mmpisUtility (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ)
    (c : D → ℝ) (K : ℝ) (I : Finset D) : IsMMPISOptimal ℓ Ξ c K I ↔ IsMPISFeasible c K I ∧
      ∀ J : Finset D, IsMPISFeasible c K J → mmpisUtility ℓ Ξ J ≤ mmpisUtility ℓ Ξ I := by
  rw [isMMPISOptimal_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun J ↦ imp_congr_right fun _ ↦ ?_
  rw [mmpisUtility_eq_card_sub_mmpisPenaltySum, mmpisUtility_eq_card_sub_mmpisPenaltySum]
  constructor <;> intro h <;> linarith
/-- On finite `D`, whenever `0 ≤ K`, an optimal M-MPIS solution exists. -/
theorem exists_mmpisOptimal_of_nonneg_budget [Finite D] (ℓ : (i : D) → Θ → PMF (O i))
    (Ξ : Matrix Θ Θ ℝ) (c : D → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ I_opt : Finset D, IsMMPISOptimal ℓ Ξ c K I_opt := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  have h0 : IsMPISFeasible c K ∅ := by rw [isMPISFeasible_iff, sourceCost_empty]; exact hK
  obtain ⟨I_opt, hmem, hmin⟩ := Finset.exists_min_image
    ((Finset.univ : Finset D).powerset.filter (IsMPISFeasible c K)) (mmpisPenaltySum ℓ Ξ)
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), h0⟩⟩
  exact ⟨I_opt, (Finset.mem_filter.mp hmem).2, fun J hJ ↦
    hmin J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ J), hJ⟩)⟩
end MMCISAndMMPIS

/-! ### Exact Submodularity Without Distinct-Row-Penalty Conditions -/

section ExactSubmodularity
private lemma isSubmodular_sum {ι L : Type*} [Lattice L] (s : Finset ι) (f : ι → L → ℝ)
    (hf : ∀ i ∈ s, TauCeti.IsSubmodular (f i)) : TauCeti.IsSubmodular (fun a ↦ ∑ i ∈ s, f i a) := by
  rw [TauCeti.isSubmodular_def]; intro a b; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ (hf i hi).apply a b

variable {Θ D : Type*} [Fintype Θ] {O : D → Type*} [∀ i, MeasurableSpace (O i)]
  [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)] {ℓ : (i : D) → Θ → PMF (O i)}

/-- Marginal return identity `marginalReturn (totalPenaltyUtility ℓ Ξ θ_p) j I =
∑ θ_i ∈ obsEquivSet ℓ θ_p I \ obsEquivSet ℓ θ_p {j}, Ξ θ_p θ_i` under positive likelihoods. -/
theorem marginalReturn_totalPenaltyUtility_eq_sum_sdiff [DecidableEq Θ] [DecidableEq D]
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) (Ξ : Matrix Θ Θ ℝ) (θ_p : Θ) (j : D) (I : Finset D) :
    marginalReturn (totalPenaltyUtility ℓ Ξ θ_p) j I =
      ∑ θ_i ∈ obsEquivSet ℓ θ_p I \ obsEquivSet ℓ θ_p {j}, Ξ θ_p θ_i := by
  rw [marginalReturn_def, totalPenaltyUtility_def, totalPenaltyUtility_def,
    sub_sub_sub_cancel_left, totalMisclassPenalty_def, totalMisclassPenalty_def,
    obsEquivSet_insert hℓ θ_p j I, Finset.inter_comm,
    ← Finset.sum_sdiff_eq_sub Finset.inter_subset_left, Finset.sdiff_inter_self_left]
/-- Under positive likelihoods and nonnegative row entries `0 ≤ Ξ θ_p θ_i` (with no distinct-row
condition), `totalPenaltyUtility ℓ Ξ θ_p` is globally submodular. -/
theorem totalPenaltyUtility_isSubmodular [DecidableEq D] (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    {Ξ : Matrix Θ Θ ℝ} {θ_p : Θ} (hΞ_nonneg : ∀ θ_i, 0 ≤ Ξ θ_p θ_i) :
    TauCeti.IsSubmodular (totalPenaltyUtility ℓ Ξ θ_p) := by
  classical
  refine isSubmodular_iff_marginalReturn_antitone.mpr fun I₁ I₂ hI j _ ↦ ?_
  rw [marginalReturn_totalPenaltyUtility_eq_sum_sdiff hℓ,
    marginalReturn_totalPenaltyUtility_eq_sum_sdiff hℓ]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.sdiff_subset_sdiff (obsEquivSet_anti hℓ θ_p hI) subset_rfl) fun i _ _ ↦ hΞ_nonneg i
/-- Truncation closure: `mmcisTruncatedUtility` is submodular under nonnegative row entries. -/
theorem mmcisTruncatedUtility_isSubmodular [DecidableEq D] (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    {Ξ : Matrix Θ Θ ℝ} {θ_p : Θ} (hΞ_nonneg : ∀ θ_i, 0 ≤ Ξ θ_p θ_i) (R' : Θ → ℝ) :
    TauCeti.IsSubmodular (mmcisTruncatedUtility ℓ Ξ R' θ_p) := by
  rw [funext (mmcisTruncatedUtility_def ℓ Ξ R' θ_p)]
  exact (totalPenaltyUtility_isSubmodular hℓ hΞ_nonneg).min_const
    (totalPenaltyUtility_mono hℓ hΞ_nonneg) (1 - R' θ_p)
/-- `mmcisCoverObj ℓ Ξ R'` is submodular under positive likelihoods and nonnegative `Ξ`. -/
theorem mmcisCoverObj_isSubmodular [DecidableEq D] (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    {Ξ : Matrix Θ Θ ℝ} (hΞ_nonneg : ∀ θ_p θ_i, 0 ≤ Ξ θ_p θ_i) (R' : Θ → ℝ) :
    TauCeti.IsSubmodular (mmcisCoverObj ℓ Ξ R') := by
  rw [funext (mmcisCoverObj_def ℓ Ξ R')]
  exact isSubmodular_sum Finset.univ (fun θ_p S ↦ mmcisTruncatedUtility ℓ Ξ R' θ_p S)
    fun θ_p _ ↦ mmcisTruncatedUtility_isSubmodular hℓ (hΞ_nonneg θ_p) R'
/-- `mmpisUtility ℓ Ξ` is submodular under positive likelihoods and nonnegative entries of `Ξ`. -/
theorem mmpisUtility_isSubmodular [DecidableEq D] (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    {Ξ : Matrix Θ Θ ℝ} (hΞ_nonneg : ∀ θ_p θ_i, 0 ≤ Ξ θ_p θ_i) :
    TauCeti.IsSubmodular (mmpisUtility ℓ Ξ) := by
  rw [funext (mmpisUtility_def ℓ Ξ)]
  exact isSubmodular_sum Finset.univ (fun θ_p S ↦ totalPenaltyUtility ℓ Ξ θ_p S)
    fun θ_p _ ↦ totalPenaltyUtility_isSubmodular hℓ (hΞ_nonneg θ_p)
/-- For every `U` and cardinality cap `k`, `1 ≤ submodularityRatio (mmcisCoverObj ℓ Ξ R') U k`. -/
theorem one_le_submodularityRatio_mmcisCoverObj [Fintype D] [DecidableEq D]
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {Ξ : Matrix Θ Θ ℝ}
    (hΞ_nonneg : ∀ θ_p θ_i, 0 ≤ Ξ θ_p θ_i) (R' : Θ → ℝ) (U : Finset D) (k : ℕ) :
    1 ≤ submodularityRatio (mmcisCoverObj ℓ Ξ R') U k :=
  (mmcisCoverObj_isSubmodular hℓ hΞ_nonneg R').one_le_submodularityRatio_of_monotone
    (mmcisCoverObj_mono hℓ hΞ_nonneg R') U k
/-- For every `U` and cardinality cap `k`, `1 ≤ submodularityRatio (mmpisUtility ℓ Ξ) U k`. -/
theorem one_le_submodularityRatio_mmpisUtility [Fintype D] [DecidableEq D]
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {Ξ : Matrix Θ Θ ℝ}
    (hΞ_nonneg : ∀ θ_p θ_i, 0 ≤ Ξ θ_p θ_i) (U : Finset D) (k : ℕ) :
    1 ≤ submodularityRatio (mmpisUtility ℓ Ξ) U k :=
  (mmpisUtility_isSubmodular hℓ hΞ_nonneg).one_le_submodularityRatio_of_monotone
    (mmpisUtility_mono hℓ hΞ_nonneg) U k
end ExactSubmodularity

/-! ### Submodular Greedy Approximation and Bayesian Classification Guarantees -/

section SubmodularGreedyGuarantees
variable {Θ D : Type*} [Fintype Θ] [Fintype D] [DecidableEq D]
  {O : D → Type*} [∀ i, MeasurableSpace (O i)]

omit [DecidableEq D] in
private lemma obsMeasure_real_eventually_and (ℓ : (i : D) → Θ → PMF (O i)) (θ_p : Θ)
    (I : Finset D) (N : ℕ) (μ_th : ℝ) {Q : Θ → Prop} (hQ : ∀ θ_hat ∈ obsEquivSet ℓ θ_p I, Q θ_hat) :
    (obsMeasure ℓ θ_p).real {ω | ∀ t > N,
      (∀ θ_q ∉ obsEquivSet ℓ θ_p I, bayesBelief (uniformPrior Θ) ℓ I t ω θ_q ≤ μ_th) ∧
      ∀ θ_hat : Θ, μ_th < bayesBelief (uniformPrior Θ) ℓ I t ω θ_hat → Q θ_hat} =
    (obsMeasure ℓ θ_p).real {ω | ∀ t > N, ∀ θ_q ∉ obsEquivSet ℓ θ_p I,
      bayesBelief (uniformPrior Θ) ℓ I t ω θ_q ≤ μ_th} := by
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  exact ⟨fun h t ht ↦ (h t ht).1, fun h t ht ↦
    ⟨h t ht, fun _ hgt ↦ hQ _ (mem_obsEquivSet_of_gt_threshold (h t ht) hgt)⟩⟩

omit [DecidableEq D] in
private lemma ae_eventually_isMax_mem_obsEquivSet [∀ i, Finite (O i)]
    [∀ i, MeasurableSingletonClass (O i)] {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) (I : Finset D) (θ_p : Θ) :
    ∀ᵐ ω ∂(obsMeasure ℓ θ_p), ∀ᶠ t : ℕ in atTop, ∀ θ_hat : Θ,
      (∀ θ' : Θ, bayesBelief (uniformPrior Θ) ℓ I t ω θ' ≤
        bayesBelief (uniformPrior Θ) ℓ I t ω θ_hat) → θ_hat ∈ obsEquivSet ℓ θ_p I := by
  classical
  have : Nonempty Θ := ⟨θ_p⟩
  let S_bad : Finset Θ := Finset.univ.filter fun θ_q ↦ θ_q ∉ obsEquivSet ℓ θ_p I
  have hm_pos : (0 : ℝ) < (Fintype.card Θ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let μ_th : ℝ := (2 * (Fintype.card Θ : ℝ))⁻¹
  have hμ_lt : μ_th < (Fintype.card Θ : ℝ)⁻¹ := by
    dsimp [μ_th]; rw [inv_lt_inv₀ (by positivity) hm_pos]; linarith
  filter_upwards [(ae_ball_iff S_bad.countable_toSet).mpr fun θ_q hθ_q ↦
    tendsto_bayesBelief_of_not_mem_obsEquivSet hℓ (Finset.mem_filter.mp hθ_q).2] with ω hω
  filter_upwards [S_bad.finite_toSet.eventually_all.mpr fun θ_q hθ_q ↦
    (hω θ_q hθ_q).eventually (Iic_mem_nhds (by positivity : 0 < μ_th))] with t ht θ_hat hmax
  exact mem_obsEquivSet_of_isMax_bayesBelief hℓ hμ_lt
    (fun θ_q hnot ↦ ht θ_q (Finset.mem_filter.mpr ⟨Finset.mem_univ θ_q, hnot⟩)) hmax

section
variable (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ)
/-- Single step of weighted greedy set cover for M-MCIS over `Finset.univ`. -/
noncomputable def mmcisGreedyStep (R' : Θ → ℝ) (c : D → ℝ) (S : Finset D) : Finset D :=
  weightedGreedyCoverStep (mmcisCoverObj ℓ Ξ R') c Finset.univ S
/-- Definitional formula for `mmcisGreedyStep`. -/
theorem mmcisGreedyStep_def (R' : Θ → ℝ) (c : D → ℝ) (S : Finset D) :
    mmcisGreedyStep ℓ Ξ R' c S =
      weightedGreedyCoverStep (mmcisCoverObj ℓ Ξ R') c Finset.univ S := by rfl
/-- Iterated greedy source-selection sequence for M-MCIS starting from `∅`. -/
noncomputable def mmcisGreedySeq (R' : Θ → ℝ) (c : D → ℝ) (t : ℕ) : Finset D :=
  weightedGreedyCoverSeq (mmcisCoverObj ℓ Ξ R') c Finset.univ t
/-- Definitional formula for `mmcisGreedySeq`. -/
theorem mmcisGreedySeq_def (R' : Θ → ℝ) (c : D → ℝ) (t : ℕ) :
    mmcisGreedySeq ℓ Ξ R' c t =
      weightedGreedyCoverSeq (mmcisCoverObj ℓ Ξ R') c Finset.univ t := by rfl
/-- Termination step count of the M-MCIS weighted greedy set-cover trajectory. -/
noncomputable def mmcisGreedyTime (R' : Θ → ℝ) (c : D → ℝ) : ℕ :=
  weightedGreedyCoverTime (mmcisCoverObj ℓ Ξ R') c Finset.univ
/-- Definitional formula for `mmcisGreedyTime`. -/
theorem mmcisGreedyTime_def (R' : Θ → ℝ) (c : D → ℝ) :
    mmcisGreedyTime ℓ Ξ R' c =
      weightedGreedyCoverTime (mmcisCoverObj ℓ Ξ R') c Finset.univ := by rfl
/-- Selected source set returned by the M-MCIS weighted greedy set-cover procedure. -/
noncomputable def mmcisGreedySet (R' : Θ → ℝ) (c : D → ℝ) : Finset D :=
  weightedGreedyCoverSet (mmcisCoverObj ℓ Ξ R') c Finset.univ
/-- Definitional formula for `mmcisGreedySet`. -/
theorem mmcisGreedySet_def (R' : Θ → ℝ) (c : D → ℝ) :
    mmcisGreedySet ℓ Ξ R' c =
      weightedGreedyCoverSet (mmcisCoverObj ℓ Ξ R') c Finset.univ := by rfl
/-- When `mmcisGreedyTime ℓ Ξ R' c = 0`, the greedy M-MCIS output is `∅` and has zero cost. -/
theorem mmcisGreedySet_cost_eq_zero_of_time_zero (R' : Θ → ℝ) (c : D → ℝ)
    (hT : mmcisGreedyTime ℓ Ξ R' c = 0) :
    mmcisGreedySet ℓ Ξ R' c = ∅ ∧ sourceCost c (mmcisGreedySet ℓ Ξ R' c) = 0 := by
  rw [mmcisGreedySet_def, sourceCost_def]
  exact weightedGreedyCoverSet_cost_eq_zero_of_time_zero (mmcisCoverObj ℓ Ξ R') c Finset.univ hT
/-- One-step overshooting threshold density-greedy output for M-MPIS with budget `K`. -/
noncomputable def mmpisGreedySet (c : D → ℝ) (K : ℝ) : Finset D :=
  greedyThresholdSet (mmpisUtility ℓ Ξ) c Finset.univ K
/-- Definitional formula for `mmpisGreedySet`. -/
theorem mmpisGreedySet_def (c : D → ℝ) (K : ℝ) :
    mmpisGreedySet ℓ Ξ c K = greedyThresholdSet (mmpisUtility ℓ Ξ) c Finset.univ K := by rfl
/-- Strictly budget-feasible 3-subset partial-enumeration knapsack greedy output for M-MPIS. -/
noncomputable def mmpisKnapsackEnumSet (c : D → ℝ) (K : ℝ) : Finset D :=
  greedyKnapsackEnumSet (mmpisUtility ℓ Ξ) c Finset.univ K
/-- Definitional formula for `mmpisKnapsackEnumSet`. -/
theorem mmpisKnapsackEnumSet_def (c : D → ℝ) (K : ℝ) : mmpisKnapsackEnumSet ℓ Ξ c K =
    greedyKnapsackEnumSet (mmpisUtility ℓ Ξ) c Finset.univ K := by rfl
/-- Whenever `0 ≤ K`, `mmpisKnapsackEnumSet ℓ Ξ c K` satisfies `IsMPISFeasible c K`. -/
theorem mmpisKnapsackEnumSet_feasible (c : D → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    IsMPISFeasible c K (mmpisKnapsackEnumSet ℓ Ξ c K) := by
  rw [isMPISFeasible_iff, sourceCost_def, mmpisKnapsackEnumSet_def]
  exact greedyKnapsackEnumSet_feasible (mmpisUtility ℓ Ξ) c Finset.univ hK
/-- Strictly budget-feasible singleton-augmented greedy output for M-MPIS. -/
noncomputable def mmpisBudgetAugSet (c : D → ℝ) (K : ℝ) : Finset D :=
  greedyBudgetAugSet (mmpisUtility ℓ Ξ) c Finset.univ K
/-- Definitional formula for `mmpisBudgetAugSet`. -/
theorem mmpisBudgetAugSet_def (c : D → ℝ) (K : ℝ) :
    mmpisBudgetAugSet ℓ Ξ c K = greedyBudgetAugSet (mmpisUtility ℓ Ξ) c Finset.univ K := by rfl
/-- Whenever `0 ≤ K`, `mmpisBudgetAugSet ℓ Ξ c K` satisfies `IsMPISFeasible c K`. -/
theorem mmpisBudgetAugSet_feasible (c : D → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    IsMPISFeasible c K (mmpisBudgetAugSet ℓ Ξ c K) := by
  rw [isMPISFeasible_iff, sourceCost_def, mmpisBudgetAugSet_def]
  exact greedyBudgetAugSet_feasible (mmpisUtility ℓ Ξ) c Finset.univ hK
end

section WithFiniteObs
variable [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)] {ℓ : (i : D) → Θ → PMF (O i)}

/-- Under positive likelihoods, a penalty matrix `Ξ`, and `Finset.univ` M-MCIS feasibility,
`mmcisGreedySet ℓ Ξ R' c` is M-MCIS-feasible. -/
theorem mmcisGreedySet_isMMCISFeasible (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {Ξ : Matrix Θ Θ ℝ}
    (hΞ : IsPenaltyMatrix Ξ) {R' : Θ → ℝ} (huniv : IsMMCISFeasible ℓ Ξ R' Finset.univ)
    (c : D → ℝ) : IsMMCISFeasible ℓ Ξ R' (mmcisGreedySet ℓ Ξ R' c) := by
  rw [isMMCISFeasible_iff_mmcisCoverObj_eq huniv, mmcisGreedySet_def]
  exact weightedGreedyCoverSet_spec
    (mmcisCoverObj_mono hℓ (fun θ_p θ_i ↦ ((isPenaltyMatrix_iff.mp hΞ).1 θ_p θ_i).1) R') c _
/-- Submodular (`γ = 1`) cost-approximation bound for M-MCIS under positive costs `0 < c i`. -/
theorem mmcisGreedySet_cost_le (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {Ξ : Matrix Θ Θ ℝ}
    (hΞ : IsPenaltyMatrix Ξ) {R' : Θ → ℝ} (huniv : IsMMCISFeasible ℓ Ξ R' Finset.univ)
    {c : D → ℝ} (hc : ∀ i, 0 < c i) (hT : 0 < mmcisGreedyTime ℓ Ξ R' c)
    {I_opt : Finset D} (hopt : IsMMCISFeasible ℓ Ξ R' I_opt) :
    sourceCost c (mmcisGreedySet ℓ Ξ R' c) ≤
      (1 + Real.log ((mmcisCoverObj ℓ Ξ R' Finset.univ - mmcisCoverObj ℓ Ξ R' ∅) /
        (mmcisCoverObj ℓ Ξ R' Finset.univ -
          mmcisCoverObj ℓ Ξ R' (mmcisGreedySeq ℓ Ξ R' c (mmcisGreedyTime ℓ Ξ R' c - 1))))) *
        sourceCost c I_opt := by
  have hΞ_nn := fun θ_p θ_i ↦ ((isPenaltyMatrix_iff.mp hΞ).1 θ_p θ_i).1
  rw [sourceCost_def, sourceCost_def, mmcisGreedySet_def, mmcisGreedySeq_def, mmcisGreedyTime_def]
  exact weightedGreedyCoverSet_cost_le_submodular (mmcisCoverObj_mono hℓ hΞ_nn R')
    (mmcisCoverObj_isSubmodular hℓ hΞ_nn R') (fun i _ ↦ hc i) hT (Finset.subset_univ I_opt)
    ((isMMCISFeasible_iff_mmcisCoverObj_eq huniv I_opt).mp hopt)
/-- Joint finite-sample high-probability M-MCIS guarantee (`γ = 1`) with probability `≥ 1 - δ`. -/
theorem mmcisGreedySet_highProb_guarantee (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {L : ℝ}
    (hL : ∀ i θ₁ θ₂ x, |Real.log ((ℓ i θ₁ x).toReal / (ℓ i θ₂ x).toReal)| ≤ L) {Ξ : Matrix Θ Θ ℝ}
    (hΞ : IsPenaltyMatrix Ξ) {R' : Θ → ℝ} (huniv : IsMMCISFeasible ℓ Ξ R' Finset.univ)
    {c : D → ℝ} (hc : ∀ i, 0 < c i) (hT : 0 < mmcisGreedyTime ℓ Ξ R' c)
    {I_opt : Finset D} (hopt : IsMMCISOptimal ℓ Ξ R' c I_opt) (θ_p : Θ)
    {δ μ_th : ℝ} (hδ : 0 < δ) (hμ : μ_th ∈ Set.Ioo 0 1) :
    let I_g := mmcisGreedySet ℓ Ξ R' c
    let N_tilde := beliefSampleThreshold ℓ I_g L δ μ_th
    IsMMCISFeasible ℓ Ξ R' I_g ∧
      sourceCost c I_g ≤
        (1 + Real.log ((mmcisCoverObj ℓ Ξ R' Finset.univ - mmcisCoverObj ℓ Ξ R' ∅) /
          (mmcisCoverObj ℓ Ξ R' Finset.univ -
            mmcisCoverObj ℓ Ξ R' (mmcisGreedySeq ℓ Ξ R' c (mmcisGreedyTime ℓ Ξ R' c - 1))))) *
          sourceCost c I_opt ∧
      1 - δ ≤ (obsMeasure ℓ θ_p).real {ω | ∀ t > N_tilde,
        (∀ θ_q ∉ obsEquivSet ℓ θ_p I_g, bayesBelief (uniformPrior Θ) ℓ I_g t ω θ_q ≤ μ_th) ∧
        ∀ θ_hat : Θ, μ_th < bayesBelief (uniformPrior Θ) ℓ I_g t ω θ_hat →
          Ξ θ_p θ_hat ≤ totalMisclassPenalty ℓ Ξ θ_p I_g ∧ Ξ θ_p θ_hat ≤ R' θ_p} := by
  intro I_g N_tilde; have hfeas := mmcisGreedySet_isMMCISFeasible hℓ hΞ huniv c
  refine ⟨hfeas, mmcisGreedySet_cost_le hℓ hΞ huniv hc hT (isMMCISOptimal_iff.mp hopt).1, ?_⟩
  rw [obsMeasure_real_eventually_and ℓ θ_p I_g N_tilde μ_th fun θ_hat hmem ↦ by
    have hp := le_totalMisclassPenalty_of_mem (fun j ↦ ((isPenaltyMatrix_iff.mp hΞ).1 θ_p j).1) hmem
    exact ⟨hp, hp.trans (isMMCISFeasible_iff.mp hfeas θ_p)⟩]
  exact bayesBelief_eventually_le_threshold hℓ hL θ_p I_g hδ hμ
/-- Asymptotic almost-sure M-MCIS guarantee (`γ = 1`) for `mmcisGreedySet`. -/
theorem mmcisGreedySet_asymptotic_guarantee (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    {Ξ : Matrix Θ Θ ℝ} (hΞ : IsPenaltyMatrix Ξ) {R' : Θ → ℝ}
    (huniv : IsMMCISFeasible ℓ Ξ R' Finset.univ) {c : D → ℝ} (hc : ∀ i, 0 < c i)
    (hT : 0 < mmcisGreedyTime ℓ Ξ R' c) {I_opt : Finset D} (hopt : IsMMCISOptimal ℓ Ξ R' c I_opt)
    (θ_p : Θ) :
    let I_g := mmcisGreedySet ℓ Ξ R' c
    IsMMCISFeasible ℓ Ξ R' I_g ∧
      sourceCost c I_g ≤
        (1 + Real.log ((mmcisCoverObj ℓ Ξ R' Finset.univ - mmcisCoverObj ℓ Ξ R' ∅) /
          (mmcisCoverObj ℓ Ξ R' Finset.univ -
            mmcisCoverObj ℓ Ξ R' (mmcisGreedySeq ℓ Ξ R' c (mmcisGreedyTime ℓ Ξ R' c - 1))))) *
          sourceCost c I_opt ∧
      (∀ θ_q ∉ obsEquivSet ℓ θ_p I_g, ∀ᵐ ω ∂(obsMeasure ℓ θ_p),
        Tendsto (fun t : ℕ ↦ bayesBelief (uniformPrior Θ) ℓ I_g t ω θ_q) atTop (𝓝 0)) ∧
      (∀ θ_q ∈ obsEquivSet ℓ θ_p I_g, ∀ᵐ ω ∂(obsMeasure ℓ θ_p),
        Tendsto (fun t : ℕ ↦ bayesBelief (uniformPrior Θ) ℓ I_g t ω θ_q) atTop
          (𝓝 ((obsEquivSet ℓ θ_p I_g).card : ℝ)⁻¹)) ∧
      (∀ᵐ ω ∂(obsMeasure ℓ θ_p), ∀ᶠ t : ℕ in atTop, ∀ θ_hat : Θ,
        (∀ θ' : Θ, bayesBelief (uniformPrior Θ) ℓ I_g t ω θ' ≤
          bayesBelief (uniformPrior Θ) ℓ I_g t ω θ_hat) →
        θ_hat ∈ obsEquivSet ℓ θ_p I_g ∧
          Ξ θ_p θ_hat ≤ totalMisclassPenalty ℓ Ξ θ_p I_g ∧ Ξ θ_p θ_hat ≤ R' θ_p) := by
  intro I_g; have hfeas := mmcisGreedySet_isMMCISFeasible hℓ hΞ huniv c
  refine ⟨hfeas, mmcisGreedySet_cost_le hℓ hΞ huniv hc hT (isMMCISOptimal_iff.mp hopt).1,
    fun _ hnot ↦ tendsto_bayesBelief_of_not_mem_obsEquivSet hℓ hnot,
    fun _ hmem ↦ tendsto_bayesBelief_of_mem_obsEquivSet hℓ hmem, ?_⟩
  filter_upwards [ae_eventually_isMax_mem_obsEquivSet hℓ I_g θ_p] with ω hω
  filter_upwards [hω] with t ht θ_hat hmax
  have hp := le_totalMisclassPenalty_of_mem (fun j ↦ ((isPenaltyMatrix_iff.mp hΞ).1 θ_p j).1)
    (ht θ_hat hmax)
  exact ⟨ht θ_hat hmax, hp, hp.trans (isMMCISFeasible_iff.mp hfeas θ_p)⟩
/-- Submodular (`γ = 1`) utility approximation bound for `mmpisGreedySet` under `0 < c i`. -/
theorem mmpisGreedySet_utility_approx (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    {Ξ : Matrix Θ Θ ℝ} (hΞ_nn : ∀ θ_p θ_i, 0 ≤ Ξ θ_p θ_i) {c : D → ℝ} (hc : ∀ i, 0 < c i)
    {K : ℝ} {I_opt : Finset D} (hfeas : IsMPISFeasible c K I_opt) :
    (1 - Real.exp (-1)) * mmpisUtility ℓ Ξ I_opt + Real.exp (-1) * mmpisUtility ℓ Ξ ∅ ≤
      mmpisUtility ℓ Ξ (mmpisGreedySet ℓ Ξ c K) := by
  rw [mmpisGreedySet_def]
  exact greedyThresholdSet_approx (mmpisUtility_mono hℓ hΞ_nn) zero_le_one
    (hasSubmodularityRatio_iff.mp (mmpisUtility_isSubmodular hℓ hΞ_nn).hasSubmodularityRatio_one)
    (fun i _ ↦ hc i) (Finset.subset_univ I_opt) (by rwa [← sourceCost_def, ← isMPISFeasible_iff])
/-- Strictly budget-feasible `(1 - e^{-1})` M-MPIS approximation via `mmpisKnapsackEnumSet`. -/
theorem mmpisKnapsackEnumSet_approx (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    {Ξ : Matrix Θ Θ ℝ} (hΞ : IsPenaltyMatrix Ξ) {c : D → ℝ} (hc : ∀ i, 0 < c i)
    {K : ℝ} (hK : 0 ≤ K) {I_opt : Finset D} (hfeas : IsMPISFeasible c K I_opt) :
    (1 - Real.exp (-1)) * mmpisUtility ℓ Ξ I_opt ≤
      mmpisUtility ℓ Ξ (mmpisKnapsackEnumSet ℓ Ξ c K) := by
  have hΞ_nn := fun θ_p θ_i ↦ ((isPenaltyMatrix_iff.mp hΞ).1 θ_p θ_i).1
  have hb := greedyKnapsackEnumSet_approx (mmpisUtility_mono hℓ hΞ_nn)
    (mmpisUtility_isSubmodular hℓ hΞ_nn) (D := Finset.univ) (fun i _ ↦ hc i) hK
    (Finset.subset_univ I_opt) (by rwa [← sourceCost_def, ← isMPISFeasible_iff])
  rwa [mmpisUtility_empty ℓ hΞ, mul_zero, add_zero, ← mmpisKnapsackEnumSet_def] at hb
/-- Strictly budget-feasible `(1/2)(1 - e^{-1})` M-MPIS approximation via `mmpisBudgetAugSet`. -/
theorem mmpisBudgetAugSet_approx (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    {Ξ : Matrix Θ Θ ℝ} (hΞ : IsPenaltyMatrix Ξ) {c : D → ℝ} {K : ℝ} (hc : ∀ i, 0 < c i ∧ c i ≤ K)
    (hK : 0 ≤ K) {I_opt : Finset D} (hfeas : IsMPISFeasible c K I_opt) :
    (1 / 2) * (1 - Real.exp (-1)) * mmpisUtility ℓ Ξ I_opt ≤
      mmpisUtility ℓ Ξ (mmpisBudgetAugSet ℓ Ξ c K) := by
  have hΞ_nn := fun θ_p θ_i ↦ ((isPenaltyMatrix_iff.mp hΞ).1 θ_p θ_i).1
  have hb := greedyBudgetAugSet_approx (mmpisUtility_mono hℓ hΞ_nn)
    (mmpisUtility_isSubmodular hℓ hΞ_nn) (D := Finset.univ) (fun i _ ↦ hc i) hK
    (Finset.subset_univ I_opt) (by rwa [← sourceCost_def, ← isMPISFeasible_iff])
  rwa [mmpisUtility_empty ℓ hΞ, sub_zero, sub_zero, ← mmpisBudgetAugSet_def] at hb

/-- Joint finite-sample high-probability M-MPIS guarantee (`γ = 1`) for `mmpisKnapsackEnumSet`. -/
theorem mmpisKnapsackEnumSet_highProb_guarantee (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {L : ℝ}
    (hL : ∀ i θ₁ θ₂ x, |Real.log ((ℓ i θ₁ x).toReal / (ℓ i θ₂ x).toReal)| ≤ L)
    {Ξ : Matrix Θ Θ ℝ} (hΞ : IsPenaltyMatrix Ξ) {c : D → ℝ} (hc : ∀ i, 0 < c i)
    {K : ℝ} (hK : 0 ≤ K) {I_opt : Finset D} (hopt : IsMMPISOptimal ℓ Ξ c K I_opt) (θ_p : Θ)
    {δ μ_th : ℝ} (hδ : 0 < δ) (hμ : μ_th ∈ Set.Ioo 0 1) :
    let I_K := mmpisKnapsackEnumSet ℓ Ξ c K
    let N_tilde := beliefSampleThreshold ℓ I_K L δ μ_th
    IsMPISFeasible c K I_K ∧
      (1 - Real.exp (-1)) * mmpisUtility ℓ Ξ I_opt ≤ mmpisUtility ℓ Ξ I_K ∧
      1 - δ ≤ (obsMeasure ℓ θ_p).real {ω | ∀ t > N_tilde,
        (∀ θ_q ∉ obsEquivSet ℓ θ_p I_K, bayesBelief (uniformPrior Θ) ℓ I_K t ω θ_q ≤ μ_th) ∧
        ∀ θ_hat : Θ, μ_th < bayesBelief (uniformPrior Θ) ℓ I_K t ω θ_hat →
          θ_hat ∈ obsEquivSet ℓ θ_p I_K ∧ Ξ θ_p θ_hat ≤ totalMisclassPenalty ℓ Ξ θ_p I_K} := by
  intro I_K N_tilde
  refine ⟨mmpisKnapsackEnumSet_feasible ℓ Ξ c hK,
    mmpisKnapsackEnumSet_approx hℓ hΞ hc hK (isMMPISOptimal_iff.mp hopt).1, ?_⟩
  rw [obsMeasure_real_eventually_and ℓ θ_p I_K N_tilde μ_th fun θ_hat hm ↦
    ⟨hm, le_totalMisclassPenalty_of_mem (fun j ↦ ((isPenaltyMatrix_iff.mp hΞ).1 θ_p j).1) hm⟩]
  exact bayesBelief_eventually_le_threshold hℓ hL θ_p I_K hδ hμ

/-- Asymptotic almost-sure M-MPIS guarantee (`γ = 1`) for `mmpisKnapsackEnumSet`. -/
theorem mmpisKnapsackEnumSet_asymptotic_guarantee (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    {Ξ : Matrix Θ Θ ℝ} (hΞ : IsPenaltyMatrix Ξ) {c : D → ℝ} (hc : ∀ i, 0 < c i)
    {K : ℝ} (hK : 0 ≤ K) {I_opt : Finset D} (hopt : IsMMPISOptimal ℓ Ξ c K I_opt) (θ_p : Θ) :
    let I_K := mmpisKnapsackEnumSet ℓ Ξ c K
    IsMPISFeasible c K I_K ∧
      (1 - Real.exp (-1)) * mmpisUtility ℓ Ξ I_opt ≤ mmpisUtility ℓ Ξ I_K ∧
      (∀ θ_q ∉ obsEquivSet ℓ θ_p I_K, ∀ᵐ ω ∂(obsMeasure ℓ θ_p),
        Tendsto (fun t : ℕ ↦ bayesBelief (uniformPrior Θ) ℓ I_K t ω θ_q) atTop (𝓝 0)) ∧
      (∀ θ_q ∈ obsEquivSet ℓ θ_p I_K, ∀ᵐ ω ∂(obsMeasure ℓ θ_p),
        Tendsto (fun t : ℕ ↦ bayesBelief (uniformPrior Θ) ℓ I_K t ω θ_q) atTop
          (𝓝 ((obsEquivSet ℓ θ_p I_K).card : ℝ)⁻¹)) ∧
      (∀ᵐ ω ∂(obsMeasure ℓ θ_p), ∀ᶠ t : ℕ in atTop, ∀ θ_hat : Θ,
        (∀ θ' : Θ, bayesBelief (uniformPrior Θ) ℓ I_K t ω θ' ≤
          bayesBelief (uniformPrior Θ) ℓ I_K t ω θ_hat) →
        θ_hat ∈ obsEquivSet ℓ θ_p I_K ∧ Ξ θ_p θ_hat ≤ totalMisclassPenalty ℓ Ξ θ_p I_K) := by
  intro I_K
  refine ⟨mmpisKnapsackEnumSet_feasible ℓ Ξ c hK,
    mmpisKnapsackEnumSet_approx hℓ hΞ hc hK (isMMPISOptimal_iff.mp hopt).1,
    fun _ hnot ↦ tendsto_bayesBelief_of_not_mem_obsEquivSet hℓ hnot,
    fun _ hmem ↦ tendsto_bayesBelief_of_mem_obsEquivSet hℓ hmem, ?_⟩
  filter_upwards [ae_eventually_isMax_mem_obsEquivSet hℓ I_K θ_p] with ω hω
  filter_upwards [hω] with t ht θ_hat hmax
  exact ⟨ht θ_hat hmax, le_totalMisclassPenalty_of_mem
    (fun j ↦ ((isPenaltyMatrix_iff.mp hΞ).1 θ_p j).1) (ht θ_hat hmax)⟩
end WithFiniteObs
end SubmodularGreedyGuarantees

/-! ### Equal-Penalty Instance With Vanishing Submodularity Ratio -/

section EqualPenaltyCounterinstance
private noncomputable def twoPointPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin 2) :=
  ⟨fun x ↦ if x = 0 then .ofReal p else .ofReal (1 - p), by
    have hsum : ∑ x : Fin 2, (if x = 0 then ENNReal.ofReal p else .ofReal (1 - p)) = 1 := by
      rw [Fin.sum_univ_two]; simp [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
    simpa [hsum] using
      hasSum_fintype (fun x : Fin 2 ↦ if x = 0 then ENNReal.ofReal p else .ofReal (1 - p))⟩
private lemma twoPointPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin 2) :
    twoPointPMF p hp0 hp1 x = if x = 0 then .ofReal p else .ofReal (1 - p) := rfl

/-- Symmetric `3 × 3` penalty matrix with `0` on the diagonal and `1 / 2` off the diagonal. -/
noncomputable def example1Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1 / 2
/-- Definitional formula for the symmetric `3 × 3` equal-off-diagonal penalty matrix. -/
theorem example1Matrix_def :
    example1Matrix = Matrix.of (fun i j : Fin 3 ↦ if i = j then (0 : ℝ) else 1 / 2) := by rfl
private lemma example1Matrix_apply (i j : Fin 3) :
    example1Matrix i j = if i = j then 0 else 1 / 2 := rfl
/-- Two-source binary observation likelihood model on `Fin 3` where source `0` assigns
`(2 / 3, 1 / 3)` to `{0, 1}` and `(1 / 3, 2 / 3)` to `2`, while source `1` assigns
`(2 / 3, 1 / 3)` to `{0, 2}` and `(1 / 3, 2 / 3)` to `1`. -/
noncomputable def example1Likelihood : (i : Fin 2) → Fin 3 → PMF (Fin 2)
  | 0, θ => if θ = 2 then twoPointPMF (1 / 3) (by norm_num) (by norm_num)
    else twoPointPMF (2 / 3) (by norm_num) (by norm_num)
  | 1, θ => if θ = 1 then twoPointPMF (1 / 3) (by norm_num) (by norm_num)
    else twoPointPMF (2 / 3) (by norm_num) (by norm_num)
/-- Every outcome probability in the two-source three-state binary model is strictly positive. -/
theorem example1Likelihood_pos (i : Fin 2) (θ : Fin 3) (x : Fin 2) :
    0 < (example1Likelihood i θ x).toReal := by
  fin_cases i <;> fin_cases θ <;> fin_cases x <;>
    simp [example1Likelihood, twoPointPMF_apply] <;> norm_num
/-- The symmetric `3 × 3` equal-off-diagonal matrix is a valid row-stochastic penalty matrix. -/
theorem example1_isPenaltyMatrix : IsPenaltyMatrix example1Matrix := by
  rw [isPenaltyMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ by simp [example1Matrix_apply]⟩
  · rw [example1Matrix_apply]; split_ifs <;> norm_num
  · rw [Fin.sum_univ_three]; fin_cases i <;> simp [example1Matrix_apply] <;> norm_num
/-- Equal off-diagonal entries `1 / 2` violate row-wise penalty distinctness. -/
theorem example1_not_hasDistinctRowPenalties : ¬ HasDistinctRowPenalties example1Matrix := by
  rw [hasDistinctRowPenalties_iff]
  exact fun h ↦ h 0 1 2 (by decide) (by simp [example1Matrix_apply])

private lemma mem_obsEquivSet_singleton_iff (i : Fin 2) (θ : Fin 3) :
    θ ∈ obsEquivSet example1Likelihood 0 {i} ↔
      ∀ x : Fin 2, (example1Likelihood i θ x).toReal = (example1Likelihood i 0 x).toReal := by
  rw [mem_obsEquivSet_iff_forall_likelihood_eq]; refine ⟨fun h x ↦ ?_, fun h o ↦ ?_⟩
  · have hx := h (fun _ ↦ x)
    rwa [jointLikelihood_def, jointLikelihood_def,
      Finset.prod_coe_sort {i} (fun j : Fin 2 ↦ (example1Likelihood j θ x).toReal),
      Finset.prod_coe_sort {i} (fun j : Fin 2 ↦ (example1Likelihood j 0 x).toReal),
      Finset.prod_singleton, Finset.prod_singleton] at hx
  · rw [jointLikelihood_def, jointLikelihood_def]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Finset.mem_singleton.mp j.2]; exact h (o j)
/-- Under source `{0}`, state `0` is observationally equivalent to `{0, 1}`. -/
theorem example1_obsEquivSet_zero :
    obsEquivSet example1Likelihood 0 ({0} : Finset (Fin 2)) = {0, 1} := by
  ext θ; rw [mem_obsEquivSet_singleton_iff]
  fin_cases θ <;> simp [Fin.forall_fin_two, example1Likelihood, twoPointPMF_apply]; norm_num
/-- Under source `{1}`, state `0` is observationally equivalent to `{0, 2}`. -/
theorem example1_obsEquivSet_one :
    obsEquivSet example1Likelihood 0 ({1} : Finset (Fin 2)) = {0, 2} := by
  ext θ; rw [mem_obsEquivSet_singleton_iff]
  fin_cases θ <;> simp [Fin.forall_fin_two, example1Likelihood, twoPointPMF_apply]; norm_num
/-- Combining both sources `{0, 1} = Finset.univ` uniquely identifies state `0`. -/
theorem example1_obsEquivSet_univ :
    obsEquivSet example1Likelihood 0 (Finset.univ : Finset (Fin 2)) = {0} := by
  have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  rw [huniv, obsEquivSet_insert example1Likelihood_pos 0 0 {1},
    example1_obsEquivSet_zero, example1_obsEquivSet_one]; decide

private lemma example1_maxPenaltyUtility_of_mem_ne_zero {I : Finset (Fin 2)} {θ_q : Fin 3}
    (hmem : θ_q ∈ obsEquivSet example1Likelihood 0 I) (hne : θ_q ≠ 0) :
    maxPenaltyUtility example1Likelihood example1Matrix 0 I = 1 / 2 := by
  have hmax : maxMisclassPenalty example1Likelihood example1Matrix 0 I = 1 / 2 := by
    refine le_antisymm (maxMisclassPenalty_le_iff.mpr fun θ_i _ ↦ ?_) ?_
    · rw [example1Matrix_apply]; split_ifs <;> norm_num
    · have hval : example1Matrix 0 θ_q = 1 / 2 := by
        rw [example1Matrix_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm hne]
      exact hval ▸ le_maxMisclassPenalty_of_mem hmem
  rw [maxPenaltyUtility_def, hmax]; norm_num
private lemma example1_maxPenaltyUtility_empty :
    maxPenaltyUtility example1Likelihood example1Matrix 0 ∅ = 1 / 2 :=
  example1_maxPenaltyUtility_of_mem_ne_zero (by simp : (1 : Fin 3) ∈ _) (by decide)
private lemma example1_maxPenaltyUtility_univ :
    maxPenaltyUtility example1Likelihood example1Matrix 0 Finset.univ = 1 := by
  have h0 : maxMisclassPenalty example1Likelihood example1Matrix 0 Finset.univ = 0 := by
    rw [maxMisclassPenalty_def, Finset.sup'_congr (obsEquivSet_nonempty _ _ _)
      example1_obsEquivSet_univ (fun _ _ ↦ rfl), Finset.sup'_singleton, example1Matrix_apply]; simp
  rw [maxPenaltyUtility_def, h0, sub_zero]
/-- Neither singleton source reduces the worst-case penalty from `1 / 2`, so the sum of singleton
marginal returns of `maxPenaltyUtility` at `∅` vanishes. -/
theorem example1_sum_marginalReturn_eq_zero :
    ∑ a ∈ (Finset.univ : Finset (Fin 2)),
      marginalReturn (maxPenaltyUtility example1Likelihood example1Matrix 0) a ∅ = 0 := by
  have h0 : maxPenaltyUtility example1Likelihood example1Matrix 0 {0} = 1 / 2 :=
    example1_maxPenaltyUtility_of_mem_ne_zero
      (by rw [example1_obsEquivSet_zero]; decide : (1 : Fin 3) ∈ _) (by decide)
  have h1 : maxPenaltyUtility example1Likelihood example1Matrix 0 {1} = 1 / 2 :=
    example1_maxPenaltyUtility_of_mem_ne_zero
      (by rw [example1_obsEquivSet_one]; decide : (2 : Fin 3) ∈ _) (by decide)
  rw [Fin.sum_univ_two, marginalReturn_empty, marginalReturn_empty, h0, h1,
    example1_maxPenaltyUtility_empty]; norm_num
/-- Selecting both sources increases `maxPenaltyUtility` from `1 / 2` to `1` (gain `1 / 2`). -/
theorem example1_contractSetFn_eq_half :
    contractSetFn (maxPenaltyUtility example1Likelihood example1Matrix 0) ∅ Finset.univ =
      1 / 2 := by
  rw [contractSetFn_empty_left, example1_maxPenaltyUtility_univ, example1_maxPenaltyUtility_empty]
  norm_num
/-- On the equal-off-diagonal-penalty instance, `submodularityRatio ... Finset.univ 2 = 0`. -/
theorem example1_submodularityRatio_eq_zero :
    submodularityRatio (maxPenaltyUtility example1Likelihood example1Matrix 0) Finset.univ 2 =
      0 := by
  let f := maxPenaltyUtility example1Likelihood example1Matrix 0
  have hmem : ((∅ : Finset (Fin 2)), (Finset.univ : Finset (Fin 2))) ∈
      activeSubmodularPairs f Finset.univ 2 := by
    rw [mem_activeSubmodularPairs_iff]
    refine ⟨Finset.empty_subset _, by simp, Finset.disjoint_empty_left _, ?_⟩
    dsimp [f]; rw [example1_contractSetFn_eq_half]; norm_num
  have hle := submodularityRatio_le_div_of_mem hmem; dsimp [f] at hle
  rw [example1_sum_marginalReturn_eq_zero, example1_contractSetFn_eq_half, zero_div] at hle
  have hnn :=
    (maxPenaltyUtility_mono example1Likelihood_pos example1Matrix 0).submodularityRatio_nonneg
      Finset.univ 2
  linarith
/-- On the equal-off-diagonal-penalty instance, `totalPenaltyUtility` is globally submodular for
every hypothesis `θ_p : Fin 3`. -/
theorem example1_totalPenaltyUtility_isSubmodular :
    ∀ θ_p : Fin 3, TauCeti.IsSubmodular
      (totalPenaltyUtility example1Likelihood example1Matrix θ_p) :=
  fun θ_p ↦ totalPenaltyUtility_isSubmodular example1Likelihood_pos
    (fun θ_i ↦ ((isPenaltyMatrix_iff.mp example1_isPenaltyMatrix).1 θ_p θ_i).1)
end EqualPenaltyCounterinstance

end Papers.arxiv_2405_10930
