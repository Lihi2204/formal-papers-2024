module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, Amira
   Alloum, Touraj Soleymani, "Optimal Denial-of-Service Attacks Against Partially-Observable
   Real-Time Monitoring Systems", arXiv:2409.16794 (v2), https://arxiv.org/abs/2409.16794.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16794.BellmanThreshold
public import Papers.arxiv_2409_16794.SingleSourceOptimal
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Multi-Source RMAB Formulation, Lagrangian Relaxation, and Subsystem Decomposition

This module formalizes the $N$-source orthogonal-channel restless multi-armed bandit (RMAB) model,
budget-feasible causal jamming policies, the relaxed-budget optimization problem, the Lagrangian
reward function, weak duality for both hard-budget and average-budget policies, and the exact
$N$-subsystem Lagrangian dual decomposition under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_16794.multiJammingKernel`,
  `Papers.arxiv_2409_16794.integral_multiJammingKernel_eval`: product transition kernel of
  $N$ independent controlled EAoII channels and its coordinate marginal expectation identity.
* `Papers.arxiv_2409_16794.MultiCausalJammingPolicy`,
  `Papers.arxiv_2409_16794.activeJamCount`,
  `Papers.arxiv_2409_16794.IsBudgetFeasiblePolicy`,
  `Papers.arxiv_2409_16794.multiCausalPolicyLaw`,
  `Papers.arxiv_2409_16794.prodStationaryPolicy`,
  `Papers.arxiv_2409_16794.multiStationaryCausalPolicy`: multi-source causal policies, per-slot
  jamming-budget feasibility, trajectory laws, and product stationary policies.
* `Papers.arxiv_2409_16794.multiFiniteHorizonEAoII`,
  `Papers.arxiv_2409_16794.multiAvgEAoII`,
  `Papers.arxiv_2409_16794.multiFiniteHorizonActiveTime`,
  `Papers.arxiv_2409_16794.multiAvgActiveTime`: finite-horizon and long-run average multi-source
  EAoII and active-attacking-time objectives.
* `Papers.arxiv_2409_16794.lagrangianFiniteHorizonAvg`,
  `Papers.arxiv_2409_16794.lagrangianReward`: finite-horizon and long-run Lagrangian reward
  functions.
* `Papers.arxiv_2409_16794.multiAvgEAoII_le_lagrangianReward_of_budgetFeasible`,
  `Papers.arxiv_2409_16794.multiAvgEAoII_le_lagrangianReward_of_limsup_le`: weak duality under
  per-slot hard budgets and asymptotic upper-average budgets.
* `Papers.arxiv_2409_16794.lagrangianReward_le_sum_bellmanGain`,
  `Papers.arxiv_2409_16794.lagrangianReward_prodThreshold_eq`,
  `Papers.arxiv_2409_16794.dual_decomposition_optimal`,
  `Papers.arxiv_2409_16794.multiAvgEAoII_le_dual_bound_of_budgetFeasible`: exact
  $N$-subsystem decomposition of the Lagrangian dual problem and attainment by the decoupled
  product threshold policy.

## Source correspondence

* `main.tex` (`arXiv:2409.16794v2`):
  * Section 3.1:
    `multiJammingKernel`, `MultiCausalJammingPolicy`, `activeJamCount`, `IsBudgetFeasiblePolicy`,
    `multiCausalPolicyLaw`, `multiAvgEAoII`.
  * Section 3.2: `multiAvgActiveTime`, `lagrangianReward`,
    `multiAvgEAoII_le_lagrangianReward_of_budgetFeasible`,
    `multiAvgEAoII_le_lagrangianReward_of_limsup_le`, `lagrangianReward_le_sum_bellmanGain`,
    `lagrangianReward_prodThreshold_eq`, `dual_decomposition_optimal`,
    `multiAvgEAoII_le_dual_bound_of_budgetFeasible`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2409_16794

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

section MultiSourceModel

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Product transition kernel on `Fin N → ℕ` for `N` independent orthogonal channels under
jamming vector `d : Fin N → Bool`. -/
noncomputable def multiJammingKernel {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (d : Fin N → Bool) : Kernel (Fin N → ℕ) (Fin N → ℕ) :=
  Kernel.ofFunOfCountable fun s ↦
    Measure.pi fun i ↦ jammingKernel (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (d i) (s i)

lemma multiJammingKernel_def {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (d : Fin N → Bool) :
    multiJammingKernel hp₀ hp₁ hq₀ hq₁ d =
      Kernel.ofFunOfCountable fun s ↦
        Measure.pi fun i ↦ jammingKernel (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (d i) (s i) := by
  rfl

@[simp, grind =]
lemma multiJammingKernel_apply {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (d : Fin N → Bool) (s : Fin N → ℕ) :
    multiJammingKernel hp₀ hp₁ hq₀ hq₁ d s =
      Measure.pi fun i ↦ jammingKernel (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (d i) (s i) := by
  rfl

instance instIsMarkovKernelMultiJammingKernel {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (d : Fin N → Bool) : IsMarkovKernel (multiJammingKernel hp₀ hp₁ hq₀ hq₁ d) := by
  refine ⟨fun s ↦ ?_⟩
  rw [multiJammingKernel_apply]
  infer_instance

private lemma integrable_jammingKernel_coord {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (d : Bool) (k : ℕ) (f : ℕ → ℝ) :
    Integrable f (jammingKernel hp₀ hp₁ hq₀ hq₁ d k) := by
  cases d
  · rw [jammingKernel_apply_false]; exact integrable_bernoulliMeasure 0 (k + 1) _ f
  · rw [jammingKernel_apply_true]; exact integrable_bernoulliMeasure 0 (k + 1) _ f

/-- Coordinate-`i` functions are integrable under `multiJammingKernel`. -/
lemma integrable_multiJammingKernel_eval {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (d : Fin N → Bool) (s : Fin N → ℕ) (i : Fin N) (f : ℕ → ℝ) :
    Integrable (fun s' : Fin N → ℕ ↦ f (s' i)) (multiJammingKernel hp₀ hp₁ hq₀ hq₁ d s) := by
  rw [multiJammingKernel_apply]
  have hmp : MeasurePreserving (Function.eval i)
      (Measure.pi fun j ↦ jammingKernel (hp₀ j) (hp₁ j) (hq₀ j) (hq₁ j) (d j) (s j))
      (jammingKernel (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (d i) (s i)) :=
    MeasureTheory.measurePreserving_eval _ i
  exact hmp.integrable_comp_of_integrable
    (integrable_jammingKernel_coord (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (d i) (s i) f)

/-- Coordinate marginal expectation identity for `multiJammingKernel`. -/
theorem integral_multiJammingKernel_eval {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (d : Fin N → Bool) (s : Fin N → ℕ) (i : Fin N) (f : ℕ → ℝ) :
    ∫ s', f (s' i) ∂(multiJammingKernel hp₀ hp₁ hq₀ hq₁ d s) =
      jammingExpOp (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (d i) f (s i) := by
  rw [multiJammingKernel_apply, jammingExpOp_def]
  dsimp only
  have hmp : MeasurePreserving (Function.eval i)
      (Measure.pi fun j ↦ jammingKernel (hp₀ j) (hp₁ j) (hq₀ j) (hq₁ j) (d j) (s j))
      (jammingKernel (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (d i) (s i)) :=
    MeasureTheory.measurePreserving_eval _ i
  rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]

/-- Summed coordinate expectation identity for `multiJammingKernel`. -/
theorem integral_multiJammingKernel_sum {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (d : Fin N → Bool) (s : Fin N → ℕ) (f : Fin N → ℕ → ℝ) :
    ∫ s', (∑ i : Fin N, f i (s' i)) ∂(multiJammingKernel hp₀ hp₁ hq₀ hq₁ d s) =
      ∑ i : Fin N, jammingExpOp (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (d i) (f i) (s i) := by
  rw [integral_finset_sum_real Finset.univ fun i _ ↦
    integrable_multiJammingKernel_eval hp₀ hp₁ hq₀ hq₁ d s i (f i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact integral_multiJammingKernel_eval hp₀ hp₁ hq₀ hq₁ d s i (f i)

/-- Multi-source causal (possibly randomized, history-dependent) jamming policy: at each slot `n`,
a Markov kernel selecting the action vector `Fin N → Bool` given the state history. -/
abbrev MultiCausalJammingPolicy (N : ℕ) : Type :=
  (n : ℕ) → Kernel (Π _ : Finset.Iic n, Fin N → ℕ) (Fin N → Bool)

/-- Number of channels actively jammed by action vector `d : Fin N → Bool`. -/
def activeJamCount {N : ℕ} (d : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ d i = true).card

lemma activeJamCount_def {N : ℕ} (d : Fin N → Bool) :
    activeJamCount d = (Finset.univ.filter fun i ↦ d i = true).card := by rfl

lemma activeJamCount_le {N : ℕ} (d : Fin N → Bool) : activeJamCount d ≤ N := by
  rw [activeJamCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin N)

/-- Sum of per-channel active-jamming indicators equals `activeJamCount d`. -/
lemma sum_activeJam_indicator {N : ℕ} (d : Fin N → Bool) :
    (∑ i : Fin N, if d i then (1 : ℝ) else 0) = (activeJamCount d : ℝ) := by
  rw [activeJamCount_def]
  simp [Finset.sum_boole]

/-- Per-slot hard jamming-budget constraint (`≤ M` channels jammed with probability `1` at every
slot and state history). -/
def IsBudgetFeasiblePolicy {N : ℕ} (M : ℕ) (φ : MultiCausalJammingPolicy N) : Prop :=
  ∀ (n : ℕ) (h : Π _ : Finset.Iic n, Fin N → ℕ),
    (φ n h) {d : Fin N → Bool | activeJamCount d ≤ M} = 1

@[simp, grind =]
lemma isBudgetFeasiblePolicy_iff {N : ℕ} (M : ℕ) (φ : MultiCausalJammingPolicy N) :
    IsBudgetFeasiblePolicy M φ ↔
      ∀ (n : ℕ) (h : Π _ : Finset.Iic n, Fin N → ℕ),
        (φ n h) {d : Fin N → Bool | activeJamCount d ≤ M} = 1 :=
  Iff.rfl

/-- Extract the multi-source state history from a state-action history and append next state `s'`.
-/
def multiAppendStateHistory {N : ℕ} (n : ℕ)
    (h : Π _ : Finset.Iic n, (Fin N → ℕ) × (Fin N → Bool)) (s' : Fin N → ℕ) :
    Π _ : Finset.Iic (n + 1), Fin N → ℕ :=
  fun k ↦ if hk : k.1 ≤ n then (h ⟨k.1, Finset.mem_Iic.mpr hk⟩).1 else s'

/-- Single-step state-action transition kernel on multi-source histories for causal policy `φ`. -/
noncomputable def multiCausalStepKernel {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (φ : MultiCausalJammingPolicy N) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, (Fin N → ℕ) × (Fin N → Bool))
      ((Fin N → ℕ) × (Fin N → Bool)) :=
  Kernel.compProd
    (Kernel.ofFunOfCountable fun h : Π _ : Finset.Iic n, (Fin N → ℕ) × (Fin N → Bool) ↦
      multiJammingKernel hp₀ hp₁ hq₀ hq₁ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
        (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1)
    (Kernel.comap (φ (n + 1)) (fun hs ↦ multiAppendStateHistory n hs.1 hs.2) .of_discrete)

lemma multiCausalStepKernel_def {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (φ : MultiCausalJammingPolicy N) (n : ℕ) :
    multiCausalStepKernel hp₀ hp₁ hq₀ hq₁ φ n =
      Kernel.compProd
        (Kernel.ofFunOfCountable fun h : Π _ : Finset.Iic n, (Fin N → ℕ) × (Fin N → Bool) ↦
          multiJammingKernel hp₀ hp₁ hq₀ hq₁ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
            (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1)
        (Kernel.comap (φ (n + 1)) (fun hs ↦ multiAppendStateHistory n hs.1 hs.2)
          .of_discrete) := by
  rfl

instance instIsMarkovKernelMultiCausalStepKernel {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)] (n : ℕ) :
    IsMarkovKernel (multiCausalStepKernel hp₀ hp₁ hq₀ hq₁ φ n) := by
  rw [multiCausalStepKernel_def]
  have hfst : IsMarkovKernel
      (Kernel.ofFunOfCountable fun h : Π _ : Finset.Iic n, (Fin N → ℕ) × (Fin N → Bool) ↦
        multiJammingKernel hp₀ hp₁ hq₀ hq₁ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
          (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1) :=
    ⟨fun h ↦ (instIsMarkovKernelMultiJammingKernel hp₀ hp₁ hq₀ hq₁
      (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2).isProbabilityMeasure _⟩
  exact ProbabilityTheory.Kernel.IsMarkovKernel.compProd _ _

/-- Initial distribution on `(Fin N → ℕ) × (Fin N → Bool)` starting at state `s₀` under `φ 0`. -/
noncomputable def multiCausalInitLaw {N : ℕ} (φ : MultiCausalJammingPolicy N)
    (s₀ : Fin N → ℕ) : Measure ((Fin N → ℕ) × (Fin N → Bool)) :=
  Measure.dirac s₀ ⊗ₘ (φ 0).comap (fun s (_ : Finset.Iic 0) ↦ s) .of_discrete

lemma multiCausalInitLaw_def {N : ℕ} (φ : MultiCausalJammingPolicy N) (s₀ : Fin N → ℕ) :
    multiCausalInitLaw φ s₀ =
      Measure.dirac s₀ ⊗ₘ (φ 0).comap (fun s (_ : Finset.Iic 0) ↦ s) .of_discrete := by rfl

instance instIsProbabilityMeasureMultiCausalInitLaw {N : ℕ} (φ : MultiCausalJammingPolicy N)
    [∀ n, IsMarkovKernel (φ n)] (s₀ : Fin N → ℕ) :
    IsProbabilityMeasure (multiCausalInitLaw φ s₀) := by
  rw [multiCausalInitLaw_def]
  infer_instance

/-- Trajectory probability measure on `ℕ → (Fin N → ℕ) × (Fin N → Bool)` induced by a
multi-source causal jamming policy `φ` starting from initial state vector `s₀`. -/
noncomputable def multiCausalPolicyLaw {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)] (s₀ : Fin N → ℕ) :
    Measure (ℕ → (Fin N → ℕ) × (Fin N → Bool)) :=
  Kernel.trajMeasure (X := fun _ ↦ (Fin N → ℕ) × (Fin N → Bool))
    (multiCausalInitLaw φ s₀) (multiCausalStepKernel hp₀ hp₁ hq₀ hq₁ φ)

lemma multiCausalPolicyLaw_def {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)] (s₀ : Fin N → ℕ) :
    multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀ =
      Kernel.trajMeasure (X := fun _ ↦ (Fin N → ℕ) × (Fin N → Bool))
        (multiCausalInitLaw φ s₀) (multiCausalStepKernel hp₀ hp₁ hq₀ hq₁ φ) := by rfl

instance instIsProbabilityMeasureMultiCausalPolicyLaw {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)] (s₀ : Fin N → ℕ) :
    IsProbabilityMeasure (multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀) := by
  rw [multiCausalPolicyLaw_def]
  infer_instance

/-- Product stationary deterministic policy assembled from coordinatewise policies
`π : (i : Fin N) → ℕ → Bool`. -/
def prodStationaryPolicy {N : ℕ} (π : (i : Fin N) → ℕ → Bool) :
    (Fin N → ℕ) → (Fin N → Bool) :=
  fun s i ↦ π i (s i)

lemma prodStationaryPolicy_def {N : ℕ} (π : (i : Fin N) → ℕ → Bool) :
    prodStationaryPolicy π = fun s i ↦ π i (s i) := by rfl

@[simp, grind =]
lemma prodStationaryPolicy_apply {N : ℕ} (π : (i : Fin N) → ℕ → Bool) (s : Fin N → ℕ)
    (i : Fin N) : prodStationaryPolicy π s i = π i (s i) := by rfl

/-- Multi-source causal jamming policy associated to any stationary deterministic state-feedback
policy `π : (Fin N → ℕ) → (Fin N → Bool)`. -/
noncomputable def multiStationaryCausalPolicy {N : ℕ} (π : (Fin N → ℕ) → (Fin N → Bool)) :
    MultiCausalJammingPolicy N :=
  fun n ↦ Kernel.deterministic (fun h ↦ π (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)) .of_discrete

lemma multiStationaryCausalPolicy_def {N : ℕ} (π : (Fin N → ℕ) → (Fin N → Bool)) (n : ℕ) :
    multiStationaryCausalPolicy π n =
      Kernel.deterministic (fun h ↦ π (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)) .of_discrete := by rfl

instance instIsMarkovKernelMultiStationaryCausalPolicy {N : ℕ}
    (π : (Fin N → ℕ) → (Fin N → Bool)) (n : ℕ) :
    IsMarkovKernel (multiStationaryCausalPolicy π n) := by
  rw [multiStationaryCausalPolicy_def]
  infer_instance

private lemma multiCausalPolicyLaw_map_zero {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)] (s₀ : Fin N → ℕ) :
    (multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀).map (fun ω ↦ ω 0) = multiCausalInitLaw φ s₀ := by
  have hev : (fun ω : ℕ → (Fin N → ℕ) × (Fin N → Bool) ↦ ω 0) =
      (fun w : Π _ : Finset.Iic 0, (Fin N → ℕ) × (Fin N → Bool) ↦
        w ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘ Preorder.frestrictLe 0 := rfl
  have hfrestrict :
      (multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀).map (Preorder.frestrictLe 0) =
        (multiCausalInitLaw φ s₀).map
          (MeasurableEquiv.piUnique
            (fun _ : Finset.Iic 0 ↦ (Fin N → ℕ) × (Fin N → Bool))).symm := by
    rw [multiCausalPolicyLaw_def, Kernel.trajMeasure,
      Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have hcoord : Measurable
      (fun w : Π _ : Finset.Iic 0, (Fin N → ℕ) × (Fin N → Bool) ↦
        w ⟨0, Finset.mem_Iic.mpr le_rfl⟩) :=
    measurable_pi_apply (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 0)
  rw [hev, ← Measure.map_map hcoord (Preorder.measurable_frestrictLe 0), hfrestrict,
    Measure.map_map hcoord (MeasurableEquiv.piUnique _).symm.measurable]
  have hcomp_id :
      ((fun w : Π _ : Finset.Iic 0, (Fin N → ℕ) × (Fin N → Bool) ↦
          w ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
        ⇑(MeasurableEquiv.piUnique
          (fun _ : Finset.Iic 0 ↦ (Fin N → ℕ) × (Fin N → Bool))).symm) = id := by
    ext x <;> rfl
  rw [hcomp_id, Measure.map_id]

private lemma integral_multiCausalPolicyLaw_succ_gen {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)] (s₀ : Fin N → ℕ) (n : ℕ)
    (g : (Fin N → ℕ) → (Fin N → Bool) → ℝ) (hg_bdd : ∃ B : ℝ, ∀ s d, |g s d| ≤ B) :
    ∫ ω, g (ω (n + 1)).1 (ω (n + 1)).2 ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀) =
      ∫ ω, (∫ s', (∫ d', g s' d' ∂((φ (n + 1)) (multiAppendStateHistory n
          (Preorder.frestrictLe n ω) s')))
          ∂(multiJammingKernel hp₀ hp₁ hq₀ hq₁ (ω n).2 (ω n).1))
        ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀) := by
  obtain ⟨B, hB⟩ := hg_bdd
  let μ := multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀
  have hprob : IsProbabilityMeasure μ :=
    instIsProbabilityMeasureMultiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀
  have hmap := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ ↦ (Fin N → ℕ) × (Fin N → Bool)) (μ₀ := multiCausalInitLaw φ s₀)
    (κ := multiCausalStepKernel hp₀ hp₁ hq₀ hq₁ φ) (a := n)
  have hg_pair : Integrable (fun z :
      (Π _ : Finset.Iic n, (Fin N → ℕ) × (Fin N → Bool)) × ((Fin N → ℕ) × (Fin N → Bool)) ↦
        g z.2.1 z.2.2)
      (μ.map (Preorder.frestrictLe n) ⊗ₘ multiCausalStepKernel hp₀ hp₁ hq₀ hq₁ φ n) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable B
      (Eventually.of_forall fun z ↦ by simpa using hB z.2.1 z.2.2)
  have h1 : ∫ ω, g (ω (n + 1)).1 (ω (n + 1)).2 ∂μ =
      ∫ z : (Π _ : Finset.Iic n, (Fin N → ℕ) × (Fin N → Bool)) ×
          ((Fin N → ℕ) × (Fin N → Bool)), g z.2.1 z.2.2
        ∂(μ.map (fun x ↦ (Preorder.frestrictLe n x, x (n + 1)))) := by
    rw [integral_map ((Preorder.measurable_frestrictLe n).prodMk
      (measurable_pi_apply (n + 1))).aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rw [h1]
  change ∫ z, g z.2.1 z.2.2 ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀).map
      (fun x ↦ (Preorder.frestrictLe n x, x (n + 1))) = _
  rw [multiCausalPolicyLaw_def, ← hmap, Measure.integral_compProd (by
    rw [← multiCausalPolicyLaw_def]; exact hg_pair)]
  have hinner : ∀ h : Π _ : Finset.Iic n, (Fin N → ℕ) × (Fin N → Bool),
      ∫ y : (Fin N → ℕ) × (Fin N → Bool), g y.1 y.2
          ∂(multiCausalStepKernel hp₀ hp₁ hq₀ hq₁ φ n h) =
        ∫ s', (∫ d', g s' d' ∂((φ (n + 1)) (multiAppendStateHistory n h s')))
          ∂(multiJammingKernel hp₀ hp₁ hq₀ hq₁
            (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1) := by
    intro h
    rw [multiCausalStepKernel_def]
    have hfst : IsMarkovKernel
        (Kernel.ofFunOfCountable fun h' : Π _ : Finset.Iic n, (Fin N → ℕ) × (Fin N → Bool) ↦
          multiJammingKernel hp₀ hp₁ hq₀ hq₁ (h' ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
            (h' ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1) :=
      ⟨fun h' ↦ (instIsMarkovKernelMultiJammingKernel hp₀ hp₁ hq₀ hq₁
        (h' ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2).isProbabilityMeasure _⟩
    have hg_k : Integrable (fun y : (Fin N → ℕ) × (Fin N → Bool) ↦ g y.1 y.2)
        ((Kernel.compProd
          (Kernel.ofFunOfCountable fun h' : Π _ : Finset.Iic n, (Fin N → ℕ) × (Fin N → Bool) ↦
            multiJammingKernel hp₀ hp₁ hq₀ hq₁ (h' ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
              (h' ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1)
          (Kernel.comap (φ (n + 1)) (fun hs ↦ multiAppendStateHistory n hs.1 hs.2)
            .of_discrete)) h) :=
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable B
        (Eventually.of_forall fun y ↦ by simpa using hB y.1 y.2)
    rw [ProbabilityTheory.integral_compProd hg_k]
    simp_rw [Kernel.comap_apply]
    rfl
  simp_rw [hinner]
  rw [← multiCausalPolicyLaw_def, integral_map (Preorder.measurable_frestrictLe n).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]
  simp [Preorder.frestrictLe_apply]

/-- One-step causal trajectory expectation law for any bounded multi-source state function `V`. -/
theorem integral_multiCausalPolicyLaw_succ_state {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)] (s₀ : Fin N → ℕ) (n : ℕ)
    (V : (Fin N → ℕ) → ℝ) (hV_bdd : ∃ B : ℝ, ∀ s, |V s| ≤ B) :
    ∫ ω, V (ω (n + 1)).1 ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀) =
      ∫ ω, (∫ s', V s' ∂(multiJammingKernel hp₀ hp₁ hq₀ hq₁ (ω n).2 (ω n).1))
        ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀) := by
  obtain ⟨B, hB⟩ := hV_bdd
  rw [integral_multiCausalPolicyLaw_succ_gen hp₀ hp₁ hq₀ hq₁ φ s₀ n (fun s _ ↦ V s)
    ⟨B, fun s _ ↦ hB s⟩]
  simp_rw [integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- Coordinate-`i` one-step causal trajectory expectation law for any bounded `V : ℕ → ℝ`. -/
theorem integral_multiCausalPolicyLaw_succ_coord {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)] (s₀ : Fin N → ℕ) (n : ℕ)
    (i : Fin N) (V : ℕ → ℝ) (hV_bdd : ∃ B : ℝ, ∀ k, |V k| ≤ B) :
    ∫ ω, V ((ω (n + 1)).1 i) ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀) =
      ∫ ω, jammingExpOp (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) ((ω n).2 i) V ((ω n).1 i)
        ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀) := by
  rw [integral_multiCausalPolicyLaw_succ_state hp₀ hp₁ hq₀ hq₁ φ s₀ n (fun s ↦ V (s i))
    (let ⟨B, hB⟩ := hV_bdd; ⟨B, fun s ↦ hB (s i)⟩)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact integral_multiJammingKernel_eval hp₀ hp₁ hq₀ hq₁ (ω n).2 (ω n).1 i V

/-- Expected state at time `0` under `multiCausalPolicyLaw` equals `V s₀`. -/
theorem integral_multiCausalPolicyLaw_zero_state {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)] (s₀ : Fin N → ℕ)
    (V : (Fin N → ℕ) → ℝ) :
    ∫ ω, V (ω 0).1 ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀) = V s₀ := by
  have h1 : ∫ ω, V (ω 0).1 ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀) =
      ∫ z : (Fin N → ℕ) × (Fin N → Bool), V z.1 ∂(multiCausalInitLaw φ s₀) := by
    rw [← multiCausalPolicyLaw_map_zero hp₀ hp₁ hq₀ hq₁ φ s₀,
      integral_map (measurable_pi_apply 0).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
  rw [h1, multiCausalInitLaw_def]
  have hV_int : Integrable (fun z : (Fin N → ℕ) × (Fin N → Bool) ↦ V z.1)
      (Measure.dirac s₀ ⊗ₘ (φ 0).comap (fun s (_ : Finset.Iic 0) ↦ s) .of_discrete) := by
    rw [Measure.integrable_compProd_iff Measurable.of_discrete.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x ↦ integrable_const (V x), integrable_dirac eNorm_lt_top⟩
  rw [Measure.integral_compProd hV_int]
  simp_rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  rw [integral_dirac]

/-- Finite-horizon multi-source expected average EAoII over `T` slots under causal policy `φ`. -/
noncomputable def multiFiniteHorizonEAoII {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (r : Fin N → ℝ) (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)]
    (s₀ : Fin N → ℕ) (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) *
    ∫ ω, (∑ t ∈ Finset.range T, ∑ i : Fin N, eaoii (r i) ((ω t).1 i))
      ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀)

lemma multiFiniteHorizonEAoII_def {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (r : Fin N → ℝ) (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)]
    (s₀ : Fin N → ℕ) (T : ℕ) :
    multiFiniteHorizonEAoII hp₀ hp₁ hq₀ hq₁ r φ s₀ T =
      (1 / (T : ℝ)) *
        ∫ ω, (∑ t ∈ Finset.range T, ∑ i : Fin N, eaoii (r i) ((ω t).1 i))
          ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀) := by rfl

/-- Long-run expected average multi-source EAoII (`eq:original_problem`) under policy `φ`. -/
noncomputable def multiAvgEAoII {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (r : Fin N → ℝ) (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)]
    (s₀ : Fin N → ℕ) : ℝ :=
  Filter.liminf (multiFiniteHorizonEAoII hp₀ hp₁ hq₀ hq₁ r φ s₀) atTop

lemma multiAvgEAoII_def {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (r : Fin N → ℝ) (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)]
    (s₀ : Fin N → ℕ) :
    multiAvgEAoII hp₀ hp₁ hq₀ hq₁ r φ s₀ =
      Filter.liminf (multiFiniteHorizonEAoII hp₀ hp₁ hq₀ hq₁ r φ s₀) atTop := by rfl

/-- Finite-horizon expected average active jamming time across `N` channels over `T` slots. -/
noncomputable def multiFiniteHorizonActiveTime {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)] (s₀ : Fin N → ℕ) (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) *
    ∫ ω, (∑ t ∈ Finset.range T, ∑ i : Fin N, if (ω t).2 i then (1 : ℝ) else 0)
      ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀)

lemma multiFiniteHorizonActiveTime_def {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)] (s₀ : Fin N → ℕ) (T : ℕ) :
    multiFiniteHorizonActiveTime hp₀ hp₁ hq₀ hq₁ φ s₀ T =
      (1 / (T : ℝ)) *
        ∫ ω, (∑ t ∈ Finset.range T, ∑ i : Fin N, if (ω t).2 i then (1 : ℝ) else 0)
          ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀) := by rfl

/-- Long-run expected average active jamming time (`eq:relaxed_problem`) under policy `φ`. -/
noncomputable def multiAvgActiveTime {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)] (s₀ : Fin N → ℕ) : ℝ :=
  Filter.liminf (multiFiniteHorizonActiveTime hp₀ hp₁ hq₀ hq₁ φ s₀) atTop

lemma multiAvgActiveTime_def {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)] (s₀ : Fin N → ℕ) :
    multiAvgActiveTime hp₀ hp₁ hq₀ hq₁ φ s₀ =
      Filter.liminf (multiFiniteHorizonActiveTime hp₀ hp₁ hq₀ hq₁ φ s₀) atTop := by rfl

end MultiSourceModel

section LagrangianAndDuality

private lemma integrable_multiTraj_coord {N : ℕ}
    {μ : Measure (ℕ → (Fin N → ℕ) × (Fin N → Bool))} [IsProbabilityMeasure μ]
    {f : (Fin N → ℕ) × (Fin N → Bool) → ℝ} {B : ℝ} (hf : ∀ z, |f z| ≤ B) (t : ℕ) :
    Integrable (fun ω : ℕ → (Fin N → ℕ) × (Fin N → Bool) ↦ f (ω t)) μ :=
  Integrable.of_bound
    ((Measurable.of_discrete (f := f)).comp (measurable_pi_apply t)).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hf (ω t))

private lemma abs_sum_eaoii_le {N : ℕ} {r : Fin N → ℝ} (hr₀ : ∀ i, 0 < r i)
    (hr₁ : ∀ i, r i ≤ 1 / 2) (s : Fin N → ℕ) :
    |∑ i : Fin N, eaoii (r i) (s i)| ≤ ∑ i : Fin N, 1 / (2 * r i) := by
  have hnonneg : 0 ≤ ∑ i : Fin N, eaoii (r i) (s i) :=
    Finset.sum_nonneg fun i _ ↦ eaoii_nonneg (hr₀ i) (hr₁ i) (s i)
  rw [abs_of_nonneg hnonneg]
  exact Finset.sum_le_sum fun i _ ↦ eaoii_le (hr₀ i) (hr₁ i) (s i)

private lemma abs_sum_active_le {N : ℕ} (d : Fin N → Bool) :
    |∑ i : Fin N, if d i then (1 : ℝ) else 0| ≤ (N : ℝ) := by
  rw [sum_activeJam_indicator, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (activeJamCount_le d)

private lemma abs_sum_singleStepReward_le {N : ℕ} {r : Fin N → ℝ} (hr₀ : ∀ i, 0 < r i)
    (hr₁ : ∀ i, r i ≤ 1 / 2) (W : ℝ) (s : Fin N → ℕ) (d : Fin N → Bool) :
    |∑ i : Fin N, singleStepReward (r i) W (s i) (d i)| ≤
      ∑ i : Fin N, (1 / (2 * r i) + |W|) :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ abs_singleStepReward_le (hr₀ i) (hr₁ i) W (s i) (d i))

/-- Finite-horizon Lagrangian average reward with penalty `W` and budget coefficient `alpha`. -/
noncomputable def lagrangianFiniteHorizonAvg {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (r : Fin N → ℝ) (alpha W : ℝ) (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)]
    (s₀ : Fin N → ℕ) (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) *
      ∫ ω, (∑ t ∈ Finset.range T, ∑ i : Fin N,
        singleStepReward (r i) W ((ω t).1 i) ((ω t).2 i))
        ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀) +
    W * alpha * (N : ℝ)

lemma lagrangianFiniteHorizonAvg_def {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (r : Fin N → ℝ) (alpha W : ℝ) (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)]
    (s₀ : Fin N → ℕ) (T : ℕ) :
    lagrangianFiniteHorizonAvg hp₀ hp₁ hq₀ hq₁ r alpha W φ s₀ T =
      (1 / (T : ℝ)) *
          ∫ ω, (∑ t ∈ Finset.range T, ∑ i : Fin N,
            singleStepReward (r i) W ((ω t).1 i) ((ω t).2 i))
            ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀) +
        W * alpha * (N : ℝ) := by rfl

/-- Decomposition of `lagrangianFiniteHorizonAvg` into multi-source EAoII minus `W` times active
jamming time plus `W * alpha * N`. -/
theorem lagrangianFiniteHorizonAvg_eq {N : ℕ} {p q r : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1 / 2)
    (alpha W : ℝ) (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)]
    (s₀ : Fin N → ℕ) (T : ℕ) :
    lagrangianFiniteHorizonAvg hp₀ hp₁ hq₀ hq₁ r alpha W φ s₀ T =
      multiFiniteHorizonEAoII hp₀ hp₁ hq₀ hq₁ r φ s₀ T -
        W * multiFiniteHorizonActiveTime hp₀ hp₁ hq₀ hq₁ φ s₀ T +
        W * alpha * (N : ℝ) := by
  let μ := multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀
  have hprob : IsProbabilityMeasure μ :=
    instIsProbabilityMeasureMultiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀
  have hint_s : Integrable
      (fun ω : ℕ → (Fin N → ℕ) × (Fin N → Bool) ↦
        ∑ t ∈ Finset.range T, ∑ i : Fin N, eaoii (r i) ((ω t).1 i)) μ :=
    integrable_finset_sum_real (Finset.range T) fun t _ ↦
      integrable_multiTraj_coord (fun z ↦ abs_sum_eaoii_le hr₀ hr₁ z.1) t
  have hint_d : Integrable
      (fun ω : ℕ → (Fin N → ℕ) × (Fin N → Bool) ↦
        ∑ t ∈ Finset.range T, ∑ i : Fin N, if (ω t).2 i then (1 : ℝ) else 0) μ :=
    integrable_finset_sum_real (Finset.range T) fun t _ ↦
      integrable_multiTraj_coord (fun z ↦ abs_sum_active_le z.2) t
  have hfun :
      (fun ω : ℕ → (Fin N → ℕ) × (Fin N → Bool) ↦
        ∑ t ∈ Finset.range T, ∑ i : Fin N, singleStepReward (r i) W ((ω t).1 i) ((ω t).2 i)) =
      (fun ω ↦
        (∑ t ∈ Finset.range T, ∑ i : Fin N, eaoii (r i) ((ω t).1 i)) -
          W * (∑ t ∈ Finset.range T, ∑ i : Fin N, if (ω t).2 i then (1 : ℝ) else 0)) := by
    ext ω
    simp only [singleStepReward_apply, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [lagrangianFiniteHorizonAvg_def, multiFiniteHorizonEAoII_def,
    multiFiniteHorizonActiveTime_def]
  change (1 / (T : ℝ)) * ∫ ω, (∑ t ∈ Finset.range T, ∑ i : Fin N,
      singleStepReward (r i) W ((ω t).1 i) ((ω t).2 i)) ∂μ + W * alpha * (N : ℝ) = _
  rw [hfun, integral_sub hint_s (hint_d.const_mul W), integral_const_mul]
  ring

/-- Infinite-horizon Lagrangian reward function `f(W, φ)` (`eq:lag-func`). -/
noncomputable def lagrangianReward {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (r : Fin N → ℝ) (alpha W : ℝ) (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)]
    (s₀ : Fin N → ℕ) : ℝ :=
  Filter.liminf (fun T : ℕ ↦
    (1 / (T : ℝ)) *
      ∫ ω, (∑ t ∈ Finset.range T, ∑ i : Fin N,
        singleStepReward (r i) W ((ω t).1 i) ((ω t).2 i))
        ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀)) atTop +
    W * alpha * (N : ℝ)

lemma lagrangianReward_def {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (r : Fin N → ℝ) (alpha W : ℝ) (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)]
    (s₀ : Fin N → ℕ) :
    lagrangianReward hp₀ hp₁ hq₀ hq₁ r alpha W φ s₀ =
      Filter.liminf (fun T : ℕ ↦
        (1 / (T : ℝ)) *
          ∫ ω, (∑ t ∈ Finset.range T, ∑ i : Fin N,
            singleStepReward (r i) W ((ω t).1 i) ((ω t).2 i))
            ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀)) atTop +
        W * alpha * (N : ℝ) := by rfl

private lemma abs_cesaro_avg_le {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)] (s₀ : Fin N → ℕ)
    {f : (Fin N → ℕ) × (Fin N → Bool) → ℝ} {B : ℝ} (hf : ∀ z, |f z| ≤ B)
    {T : ℕ} (hT : 0 < T) :
    |(1 / (T : ℝ)) * ∫ ω, (∑ t ∈ Finset.range T, f (ω t))
        ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀)| ≤ B := by
  let μ := multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀
  have hprob : IsProbabilityMeasure μ :=
    instIsProbabilityMeasureMultiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum (ω : ℕ → (Fin N → ℕ) × (Fin N → Bool)) :
      ‖∑ t ∈ Finset.range T, f (ω t)‖ ≤ (T : ℝ) * B :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun t _ ↦ Real.norm_eq_abs _ ▸ hf (ω t)).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul]))
  have hint := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hsum)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at hint
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hT_pos)]
  exact (mul_le_mul_of_nonneg_left hint (one_div_nonneg.mpr hT_pos.le)).trans_eq
    (by rw [← mul_assoc, one_div_mul_cancel hT_pos.ne', one_mul])

private lemma eventually_mem_Icc_lagrangianCore {N : ℕ} {p q r : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1 / 2)
    (W : ℝ) (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)] (s₀ : Fin N → ℕ) :
    ∀ᶠ T : ℕ in atTop,
      (1 / (T : ℝ)) *
          ∫ ω, (∑ t ∈ Finset.range T, ∑ i : Fin N,
            singleStepReward (r i) W ((ω t).1 i) ((ω t).2 i))
            ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀) ∈
        Set.Icc (-(∑ i : Fin N, (1 / (2 * r i) + |W|)))
          (∑ i : Fin N, (1 / (2 * r i) + |W|)) := by
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [Set.mem_Icc, ← abs_le]
  exact abs_cesaro_avg_le hp₀ hp₁ hq₀ hq₁ φ s₀
    (fun z ↦ abs_sum_singleStepReward_le hr₀ hr₁ W z.1 z.2) hT

private lemma eventually_mem_Icc_multiEAoII {N : ℕ} {p q r : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1 / 2)
    (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)] (s₀ : Fin N → ℕ) :
    ∀ᶠ T : ℕ in atTop,
      multiFiniteHorizonEAoII hp₀ hp₁ hq₀ hq₁ r φ s₀ T ∈
        Set.Icc 0 (∑ i : Fin N, 1 / (2 * r i)) := by
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hnonneg : 0 ≤ multiFiniteHorizonEAoII hp₀ hp₁ hq₀ hq₁ r φ s₀ T := by
    rw [multiFiniteHorizonEAoII_def]
    exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg T)) (integral_nonneg fun ω ↦
      Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦
        eaoii_nonneg (hr₀ i) (hr₁ i) ((ω t).1 i))
  have hle := (le_abs_self _).trans (abs_cesaro_avg_le hp₀ hp₁ hq₀ hq₁ φ s₀
    (fun z ↦ abs_sum_eaoii_le hr₀ hr₁ z.1) hT)
  exact ⟨hnonneg, hle⟩

private lemma eventually_mem_Icc_multiActiveTime {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)] (s₀ : Fin N → ℕ) :
    ∀ᶠ T : ℕ in atTop,
      multiFiniteHorizonActiveTime hp₀ hp₁ hq₀ hq₁ φ s₀ T ∈ Set.Icc (0 : ℝ) (N : ℝ) := by
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hnonneg : 0 ≤ multiFiniteHorizonActiveTime hp₀ hp₁ hq₀ hq₁ φ s₀ T := by
    rw [multiFiniteHorizonActiveTime_def]
    exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg T)) (integral_nonneg fun ω ↦
      Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num)
  have hle := (le_abs_self _).trans (abs_cesaro_avg_le hp₀ hp₁ hq₀ hq₁ φ s₀
    (fun z ↦ abs_sum_active_le z.2) hT)
  exact ⟨hnonneg, hle⟩

private lemma eventually_mem_Icc_lagrangianFiniteHorizonAvg {N : ℕ} {p q r : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1 / 2)
    (alpha W : ℝ) (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)] (s₀ : Fin N → ℕ) :
    ∀ᶠ T : ℕ in atTop,
      lagrangianFiniteHorizonAvg hp₀ hp₁ hq₀ hq₁ r alpha W φ s₀ T ∈
        Set.Icc (-(∑ i : Fin N, (1 / (2 * r i) + |W|)) + W * alpha * (N : ℝ))
          ((∑ i : Fin N, (1 / (2 * r i) + |W|)) + W * alpha * (N : ℝ)) := by
  filter_upwards [eventually_mem_Icc_lagrangianCore hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W φ s₀] with T hT
  rw [lagrangianFiniteHorizonAvg_def, Set.mem_Icc]
  exact ⟨by linarith [hT.1], by linarith [hT.2]⟩

/-- Equivalence between `lagrangianReward` (constant added outside `liminf`) and `liminf` of
`lagrangianFiniteHorizonAvg`. -/
theorem lagrangianReward_eq_liminf {N : ℕ} {p q r : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1 / 2)
    (alpha W : ℝ) (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)]
    (s₀ : Fin N → ℕ) :
    lagrangianReward hp₀ hp₁ hq₀ hq₁ r alpha W φ s₀ =
      Filter.liminf (lagrangianFiniteHorizonAvg hp₀ hp₁ hq₀ hq₁ r alpha W φ s₀) atTop := by
  have hev := eventually_mem_Icc_lagrangianCore hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W φ s₀
  rw [lagrangianReward_def]
  exact (liminf_add_const atTop _ (W * alpha * (N : ℝ))
    (Filter.isCoboundedUnder_ge_of_eventually_mem_Icc hev)
    (Filter.isBoundedUnder_ge_of_eventually_mem_Icc hev)).symm

private lemma ae_activeJamCount_le_of_isBudgetFeasible {N M : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    {φ : MultiCausalJammingPolicy N} [∀ n, IsMarkovKernel (φ n)]
    (hfeas : IsBudgetFeasiblePolicy M φ) (s₀ : Fin N → ℕ) (t : ℕ) :
    ∀ᵐ ω ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀), activeJamCount (ω t).2 ≤ M := by
  let μ := multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀
  have hprob : IsProbabilityMeasure μ :=
    instIsProbabilityMeasureMultiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀
  let S : Set ((Fin N → ℕ) × (Fin N → Bool)) := {z | activeJamCount z.2 ≤ M}
  have hS_meas : MeasurableSet S := .of_discrete
  have hpre_meas : MeasurableSet
      {ω : ℕ → (Fin N → ℕ) × (Fin N → Bool) | activeJamCount (ω t).2 ≤ M} :=
    hS_meas.preimage (measurable_pi_apply t)
  have hmeas : μ {ω : ℕ → (Fin N → ℕ) × (Fin N → Bool) | activeJamCount (ω t).2 ≤ M} = 1 := by
    cases t with
    | zero =>
      have heq : {ω : ℕ → (Fin N → ℕ) × (Fin N → Bool) | activeJamCount (ω 0).2 ≤ M} =
          (fun ω ↦ ω 0) ⁻¹' S := rfl
      rw [heq, ← Measure.map_apply (measurable_pi_apply 0) hS_meas,
        multiCausalPolicyLaw_map_zero, multiCausalInitLaw_def, Measure.compProd_apply hS_meas]
      have hconst : ∀ s : Fin N → ℕ,
          ((φ 0).comap (fun s (_ : Finset.Iic 0) ↦ s) .of_discrete s) (Prod.mk s ⁻¹' S) = 1 :=
        fun s ↦ by rw [Kernel.comap_apply]; exact hfeas 0 _
      simp_rw [hconst, lintegral_const, measure_univ, mul_one]
    | succ n =>
      have hmap := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ ↦ (Fin N → ℕ) × (Fin N → Bool)) (μ₀ := multiCausalInitLaw φ s₀)
        (κ := multiCausalStepKernel hp₀ hp₁ hq₀ hq₁ φ) (a := n)
      have heq :
          {ω : ℕ → (Fin N → ℕ) × (Fin N → Bool) | activeJamCount (ω (n + 1)).2 ≤ M} =
            (fun x ↦ (Preorder.frestrictLe n x, x (n + 1))) ⁻¹' (Set.univ ×ˢ S) := by
        ext ω; simp [S]
      rw [heq, ← Measure.map_apply
        ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))
        (MeasurableSet.univ.prod hS_meas)]
      change (multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀).map
          (fun x ↦ (Preorder.frestrictLe n x, x (n + 1))) (Set.univ ×ˢ S) = 1
      rw [multiCausalPolicyLaw_def, ← hmap,
        Measure.compProd_apply (MeasurableSet.univ.prod hS_meas)]
      have hstep : ∀ h : Π _ : Finset.Iic n, (Fin N → ℕ) × (Fin N → Bool),
          (multiCausalStepKernel hp₀ hp₁ hq₀ hq₁ φ n h) (Prod.mk h ⁻¹' (Set.univ ×ˢ S)) = 1 := by
        intro h
        have hpre : Prod.mk h ⁻¹' (Set.univ ×ˢ S) = S := by ext y; simp
        rw [hpre, multiCausalStepKernel_def]
        have hfst : IsMarkovKernel
            (Kernel.ofFunOfCountable fun h' : Π _ : Finset.Iic n, (Fin N → ℕ) × (Fin N → Bool) ↦
              multiJammingKernel hp₀ hp₁ hq₀ hq₁ (h' ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
                (h' ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1) :=
          ⟨fun h' ↦ (instIsMarkovKernelMultiJammingKernel hp₀ hp₁ hq₀ hq₁
            (h' ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2).isProbabilityMeasure _⟩
        rw [ProbabilityTheory.Kernel.compProd_apply hS_meas]
        have hinner : ∀ s' : Fin N → ℕ,
            ((Kernel.comap (φ (n + 1)) (fun hs ↦ multiAppendStateHistory n hs.1 hs.2)
              .of_discrete) (h, s')) (Prod.mk s' ⁻¹' S) = 1 := fun s' ↦ by
          rw [Kernel.comap_apply]; exact hfeas (n + 1) _
        simp_rw [hinner, lintegral_const, measure_univ, mul_one]
      simp_rw [hstep, lintegral_const, measure_univ, mul_one]
  rw [ae_iff]
  have hc : {ω : ℕ → (Fin N → ℕ) × (Fin N → Bool) | ¬ activeJamCount (ω t).2 ≤ M} =
      {ω : ℕ → (Fin N → ℕ) × (Fin N → Bool) | activeJamCount (ω t).2 ≤ M}ᶜ := rfl
  rw [hc, measure_compl hpre_meas (measure_ne_top _ _), measure_univ, hmeas, tsub_self]

/-- Weak duality for hard-budget policies (`eq:original_problem` -> `eq:lag-func`): any causal
policy jamming at most `M ≤ alpha * N` channels per slot satisfies
`multiAvgEAoII ... φ s₀ ≤ lagrangianReward ... alpha W φ s₀` for `0 ≤ W`. -/
theorem multiAvgEAoII_le_lagrangianReward_of_budgetFeasible {N M : ℕ} {p q r : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1 / 2)
    {alpha W : ℝ} (hM : (M : ℝ) ≤ alpha * (N : ℝ)) (hW : 0 ≤ W)
    {φ : MultiCausalJammingPolicy N} [∀ n, IsMarkovKernel (φ n)]
    (hfeas : IsBudgetFeasiblePolicy M φ) (s₀ : Fin N → ℕ) :
    multiAvgEAoII hp₀ hp₁ hq₀ hq₁ r φ s₀ ≤
      lagrangianReward hp₀ hp₁ hq₀ hq₁ r alpha W φ s₀ := by
  let μ := multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀
  have hprob : IsProbabilityMeasure μ :=
    instIsProbabilityMeasureMultiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀
  have hact_le : ∀ᶠ T : ℕ in atTop,
      multiFiniteHorizonActiveTime hp₀ hp₁ hq₀ hq₁ φ s₀ T ≤ alpha * (N : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    rw [multiFiniteHorizonActiveTime_def]
    have hint_t (t : ℕ) : Integrable (fun ω : ℕ → (Fin N → ℕ) × (Fin N → Bool) ↦
        ∑ i : Fin N, if (ω t).2 i then (1 : ℝ) else 0) μ :=
      integrable_multiTraj_coord (fun z ↦ abs_sum_active_le z.2) t
    have hslot : ∀ t ∈ Finset.range T,
        ∫ ω, (∑ i : Fin N, if (ω t).2 i then (1 : ℝ) else 0) ∂μ ≤ alpha * (N : ℝ) := by
      intro t _
      refine (integral_mono_ae (hint_t t) (integrable_const (alpha * (N : ℝ))) ?_).trans_eq ?_
      · filter_upwards [ae_activeJamCount_le_of_isBudgetFeasible hp₀ hp₁ hq₀ hq₁ hfeas s₀ t]
          with ω hω
        rw [sum_activeJam_indicator]
        exact (Nat.cast_le.mpr hω).trans hM
      · rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hsum_le :
        ∫ ω, (∑ t ∈ Finset.range T, ∑ i : Fin N, if (ω t).2 i then (1 : ℝ) else 0) ∂μ ≤
          (T : ℝ) * (alpha * (N : ℝ)) := by
      rw [integral_finset_sum_real (Finset.range T) fun t _ ↦ hint_t t]
      exact (Finset.sum_le_sum hslot).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hT_pos.le)).trans_eq
      (by field_simp [hT_pos.ne'])
  have hle : multiFiniteHorizonEAoII hp₀ hp₁ hq₀ hq₁ r φ s₀ ≤ᶠ[atTop]
      lagrangianFiniteHorizonAvg hp₀ hp₁ hq₀ hq₁ r alpha W φ s₀ := by
    filter_upwards [hact_le] with T hT
    rw [lagrangianFiniteHorizonAvg_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁]
    nlinarith
  rw [multiAvgEAoII_def, lagrangianReward_eq_liminf hp₀ hp₁ hq₀ hq₁ hr₀ hr₁]
  exact Filter.liminf_le_liminf_of_eventually_le_of_mem_Icc
    (eventually_mem_Icc_multiEAoII hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ φ s₀)
    (eventually_mem_Icc_lagrangianFiniteHorizonAvg hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ alpha W φ s₀) hle

/-- Weak duality for average-budget policies (`eq:relaxed_problem` -> `eq:lag-func`): if
`0 ≤ W` and `limsup` expected average active time is at most `alpha * N`, then
`multiAvgEAoII ... φ s₀ ≤ lagrangianReward ... alpha W φ s₀`. -/
theorem multiAvgEAoII_le_lagrangianReward_of_limsup_le {N : ℕ} {p q r : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1 / 2)
    {alpha W : ℝ} (hW : 0 ≤ W)
    {φ : MultiCausalJammingPolicy N} [∀ n, IsMarkovKernel (φ n)] (s₀ : Fin N → ℕ)
    (hlim : Filter.limsup (multiFiniteHorizonActiveTime hp₀ hp₁ hq₀ hq₁ φ s₀) atTop ≤
      alpha * (N : ℝ)) :
    multiAvgEAoII hp₀ hp₁ hq₀ hq₁ r φ s₀ ≤
      lagrangianReward hp₀ hp₁ hq₀ hq₁ r alpha W φ s₀ := by
  let f : ℕ → ℝ := fun T ↦
    (1 / (T : ℝ)) *
      ∫ ω, (∑ t ∈ Finset.range T, ∑ i : Fin N,
        singleStepReward (r i) W ((ω t).1 i) ((ω t).2 i))
        ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀)
  let g : ℕ → ℝ := fun T ↦ W * multiFiniteHorizonActiveTime hp₀ hp₁ hq₀ hq₁ φ s₀ T
  have heq : multiFiniteHorizonEAoII hp₀ hp₁ hq₀ hq₁ r φ s₀ = fun T ↦ f T + g T := by
    ext T
    have hT := lagrangianFiniteHorizonAvg_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ alpha W φ s₀ T
    rw [lagrangianFiniteHorizonAvg_def] at hT
    dsimp only [f, g]
    linarith
  have hf_icc := eventually_mem_Icc_lagrangianCore hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W φ s₀
  have hact_icc := eventually_mem_Icc_multiActiveTime hp₀ hp₁ hq₀ hq₁ φ s₀
  have hg_icc : ∀ᶠ T : ℕ in atTop, g T ∈ Set.Icc (0 : ℝ) (W * (N : ℝ)) := by
    filter_upwards [hact_icc] with T hT
    exact ⟨mul_nonneg hW hT.1, mul_le_mul_of_nonneg_left hT.2 hW⟩
  have hsum := Filter.liminf_add_le_liminf_add_limsup_of_eventually_mem_Icc hf_icc hg_icc
  have hsup : Filter.limsup g atTop =
      W * Filter.limsup (multiFiniteHorizonActiveTime hp₀ hp₁ hq₀ hq₁ φ s₀) atTop :=
    Filter.limsup_const_mul_of_nonneg hW
      (Filter.isBoundedUnder_le_of_eventually_mem_Icc hact_icc)
      (Filter.isCoboundedUnder_le_of_eventually_mem_Icc hact_icc)
  have hmul : W * Filter.limsup (multiFiniteHorizonActiveTime hp₀ hp₁ hq₀ hq₁ φ s₀) atTop ≤
      W * alpha * (N : ℝ) :=
    (mul_le_mul_of_nonneg_left hlim hW).trans_eq (by ring)
  rw [multiAvgEAoII_def, heq, lagrangianReward_def]
  exact hsum.trans (add_le_add_right (hsup.le.trans hmul) _)

/-- Universal multi-source Lagrangian upper bound (`eq:dual_problem` ->
`eq:individual_dual_problem`): for any causal policy `φ` (possibly correlated across channels),
`lagrangianReward ... φ s₀ ≤ W * alpha * N + ∑ i, bellmanGain_i W`. -/
theorem lagrangianReward_le_sum_bellmanGain {N : ℕ} {p q r : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1 / 2)
    (alpha W : ℝ) (φ : MultiCausalJammingPolicy N) [∀ n, IsMarkovKernel (φ n)]
    (s₀ : Fin N → ℕ) :
    lagrangianReward hp₀ hp₁ hq₀ hq₁ r alpha W φ s₀ ≤
      W * alpha * (N : ℝ) +
        ∑ i : Fin N, bellmanGain (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (hr₀ i) (hr₁ i) W := by
  let μ := multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀
  let V : Fin N → ℕ → ℝ :=
    fun i k ↦ bellmanPotential (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (hr₀ i) (hr₁ i) W k
  let Vtot : (Fin N → ℕ) → ℝ := fun s ↦ ∑ i : Fin N, V i (s i)
  let θ : Fin N → ℝ :=
    fun i ↦ bellmanGain (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (hr₀ i) (hr₁ i) W
  let BV : ℝ := ∑ i : Fin N,
    ‖bellmanPotential (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (hr₀ i) (hr₁ i) W‖
  have hprob : IsProbabilityMeasure μ :=
    instIsProbabilityMeasureMultiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ s₀
  have hV_le (i : Fin N) (k : ℕ) :
      |V i k| ≤ ‖bellmanPotential (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (hr₀ i) (hr₁ i) W‖ :=
    Real.norm_eq_abs _ ▸
      (bellmanPotential (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (hr₀ i) (hr₁ i) W).norm_coe_le_norm k
  have hVtot_le (s : Fin N → ℕ) : |Vtot s| ≤ BV :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hV_le i (s i))
  have hint_R (t : ℕ) :
      Integrable (fun ω : ℕ → (Fin N → ℕ) × (Fin N → Bool) ↦
        ∑ i : Fin N, singleStepReward (r i) W ((ω t).1 i) ((ω t).2 i)) μ :=
    integrable_multiTraj_coord (fun z ↦ abs_sum_singleStepReward_le hr₀ hr₁ W z.1 z.2) t
  have hint_V (t : ℕ) : Integrable (fun ω ↦ Vtot (ω t).1) μ :=
    integrable_multiTraj_coord (fun z ↦ hVtot_le z.1) t
  have hint_KV (t : ℕ) :
      Integrable (fun ω ↦ ∫ s', Vtot s' ∂(multiJammingKernel hp₀ hp₁ hq₀ hq₁ (ω t).2 (ω t).1))
        μ := by
    refine integrable_multiTraj_coord (f := fun z ↦
      ∫ s', Vtot s' ∂(multiJammingKernel hp₀ hp₁ hq₀ hq₁ z.2 z.1)) (B := BV) (fun z ↦ ?_) t
    have hnorm := norm_integral_le_of_norm_le_const
      (μ := multiJammingKernel hp₀ hp₁ hq₀ hq₁ z.2 z.1) (C := BV)
      (Filter.Eventually.of_forall fun s' ↦ Real.norm_eq_abs (Vtot s') ▸ hVtot_le s')
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at hnorm
  have htel (T : ℕ) :
      ∫ ω, (∑ t ∈ Finset.range T, ∑ i : Fin N, singleStepReward (r i) W ((ω t).1 i) ((ω t).2 i))
          ∂μ ≤
        (T : ℝ) * (∑ i : Fin N, θ i) + 2 * BV := by
    have hbase :
        ∫ ω, (∑ t ∈ Finset.range T, ∑ i : Fin N, singleStepReward (r i) W ((ω t).1 i) ((ω t).2 i))
            ∂μ ≤
          (T : ℝ) * (∑ i : Fin N, θ i) + Vtot s₀ - ∫ ω, Vtot (ω T).1 ∂μ := by
      induction T with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, integral_zero, Nat.cast_zero, zero_mul,
          zero_add]
        rw [integral_multiCausalPolicyLaw_zero_state hp₀ hp₁ hq₀ hq₁ φ s₀ Vtot, sub_self]
      | succ T ih =>
        have hint_sum : Integrable (fun ω ↦
            ∑ t ∈ Finset.range T,
              ∑ i : Fin N, singleStepReward (r i) W ((ω t).1 i) ((ω t).2 i)) μ :=
          integrable_finset_sum_real (Finset.range T) fun t _ ↦ hint_R t
        simp_rw [Finset.sum_range_succ]; rw [integral_add hint_sum (hint_R T)]
        have hpt_coord (ω : ℕ → (Fin N → ℕ) × (Fin N → Bool)) (i : Fin N) :
            singleStepReward (r i) W ((ω T).1 i) ((ω T).2 i) ≤
              θ i + V i ((ω T).1 i) -
                jammingExpOp (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) ((ω T).2 i) (V i) ((ω T).1 i) := by
          have hle := (le_csSup (bddAbove_range_averageQValue_of_finite _ _ _ _ _ _)
            (Set.mem_range_self ((ω T).2 i))).trans_eq
            (satisfiesACOE_bellman (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (hr₀ i) (hr₁ i) W
              ((ω T).1 i)).symm
          have hrew := netReward_eaoii_eq_singleStepReward (r i) W ((ω T).1 i) ((ω T).2 i)
          rw [averageQValue_apply] at hle; rw [netReward_apply] at hrew; linarith
        have hpt (ω : ℕ → (Fin N → ℕ) × (Fin N → Bool)) :
            (∑ i : Fin N, singleStepReward (r i) W ((ω T).1 i) ((ω T).2 i)) ≤
              (∑ i : Fin N, θ i) + Vtot (ω T).1 -
                ∫ s', Vtot s' ∂(multiJammingKernel hp₀ hp₁ hq₀ hq₁ (ω T).2 (ω T).1) := by
          have hsum_le :
              (∑ i : Fin N, singleStepReward (r i) W ((ω T).1 i) ((ω T).2 i)) ≤
                ∑ i : Fin N, (θ i + V i ((ω T).1 i) -
                  jammingExpOp (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) ((ω T).2 i) (V i) ((ω T).1 i)) :=
            Finset.sum_le_sum fun i _ ↦ hpt_coord ω i
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_le
          refine hsum_le.trans_eq ?_
          congr 1
          exact (integral_multiJammingKernel_sum hp₀ hp₁ hq₀ hq₁ (ω T).2 (ω T).1 V).symm
        have hint1 : Integrable (fun ω ↦ (∑ i : Fin N, θ i) + Vtot (ω T).1) μ :=
          (integrable_const _).add (hint_V T)
        have hint2 : Integrable (fun ω ↦
            (∑ i : Fin N, θ i) + Vtot (ω T).1 -
              ∫ s', Vtot s' ∂(multiJammingKernel hp₀ hp₁ hq₀ hq₁ (ω T).2 (ω T).1)) μ :=
          hint1.sub (hint_KV T)
        have hstep := (integral_mono (hint_R T) hint2 hpt).trans_eq <| by
          rw [integral_sub hint1 (hint_KV T), integral_add (integrable_const _) (hint_V T),
            integral_const, smul_eq_mul, probReal_univ, one_mul,
            ← integral_multiCausalPolicyLaw_succ_state hp₀ hp₁ hq₀ hq₁ φ s₀ T Vtot ⟨BV, hVtot_le⟩]
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith
    have hnorm := norm_integral_le_of_norm_le_const (μ := μ) (C := BV)
      (Filter.Eventually.of_forall fun ω : ℕ → (Fin N → ℕ) × (Fin N → Bool) ↦
        Real.norm_eq_abs _ ▸ hVtot_le (ω T).1)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at hnorm
    linarith [hbase, (le_abs_self _).trans (hVtot_le s₀), neg_le_of_abs_le hnorm]
  let f : ℕ → ℝ := fun T ↦
    (1 / (T : ℝ)) *
      ∫ ω, (∑ t ∈ Finset.range T, ∑ i : Fin N,
        singleStepReward (r i) W ((ω t).1 i) ((ω t).2 i)) ∂μ
  have hBV0 : 0 ≤ BV := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hf_icc := eventually_mem_Icc_lagrangianCore hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W φ s₀
  have hg_icc : ∀ᶠ T : ℕ in atTop,
      (∑ i : Fin N, θ i) + 2 * BV / (T : ℝ) ∈
        Set.Icc (∑ i : Fin N, θ i) ((∑ i : Fin N, θ i) + 2 * BV) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
    exact ⟨by linarith [div_nonneg (by positivity : 0 ≤ 2 * BV) (by linarith : (0 : ℝ) ≤ T)],
      by linarith [div_le_self (by positivity : 0 ≤ 2 * BV) hT1]⟩
  have hfg : f ≤ᶠ[atTop] fun T : ℕ ↦ (∑ i : Fin N, θ i) + 2 * BV / (T : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    dsimp only [f]
    exact (mul_le_mul_of_nonneg_left (htel T) (one_div_nonneg.mpr hT_pos.le)).trans_eq
      (by field_simp [hT_pos.ne'])
  have hg_lim : Tendsto (fun T : ℕ ↦ (∑ i : Fin N, θ i) + 2 * BV / (T : ℝ)) atTop
      (𝓝 (∑ i : Fin N, θ i)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := ∑ i : Fin N, θ i)).add
      ((tendsto_const_nhds (x := (2 * BV : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hlim_core : Filter.liminf f atTop ≤ ∑ i : Fin N, θ i := by
    rw [← hg_lim.liminf_eq]
    exact Filter.liminf_le_liminf_of_eventually_le_of_mem_Icc hf_icc hg_icc hfg
  rw [lagrangianReward_def]
  change Filter.liminf f atTop + W * alpha * (N : ℝ) ≤ W * alpha * (N : ℝ) + ∑ i : Fin N, θ i
  linarith

section ProductThresholdAttainment

/-- Expected joint state-action payoff at time `0` under a multi-source stationary deterministic
policy `ψ`. -/
theorem integral_multiCausalPolicyLaw_stationary_zero {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (ψ : (Fin N → ℕ) → (Fin N → Bool)) (s₀ : Fin N → ℕ)
    (g : (Fin N → ℕ) → (Fin N → Bool) → ℝ) :
    ∫ ω, g (ω 0).1 (ω 0).2
        ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ (multiStationaryCausalPolicy ψ) s₀) =
      g s₀ (ψ s₀) := by
  have h1 :
      ∫ ω, g (ω 0).1 (ω 0).2
          ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ (multiStationaryCausalPolicy ψ) s₀) =
        ∫ z : (Fin N → ℕ) × (Fin N → Bool), g z.1 z.2
          ∂(multiCausalInitLaw (multiStationaryCausalPolicy ψ) s₀) := by
    rw [← multiCausalPolicyLaw_map_zero hp₀ hp₁ hq₀ hq₁ (multiStationaryCausalPolicy ψ) s₀,
      integral_map (measurable_pi_apply 0).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
  rw [h1, multiCausalInitLaw_def]
  have hg_int : Integrable (fun z : (Fin N → ℕ) × (Fin N → Bool) ↦ g z.1 z.2)
      (Measure.dirac s₀ ⊗ₘ
        (multiStationaryCausalPolicy ψ 0).comap (fun s (_ : Finset.Iic 0) ↦ s) .of_discrete) := by
    rw [Measure.integrable_compProd_iff Measurable.of_discrete.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x ↦ ?_, integrable_dirac eNorm_lt_top⟩
    rw [Kernel.comap_apply, multiStationaryCausalPolicy_def, Kernel.deterministic_apply]
    exact integrable_dirac eNorm_lt_top
  rw [Measure.integral_compProd hg_int]
  have hinner : ∀ x : Fin N → ℕ,
      ∫ d : Fin N → Bool, g x d ∂(((multiStationaryCausalPolicy ψ 0).comap
        (fun s (_ : Finset.Iic 0) ↦ s) .of_discrete) x) = g x (ψ x) := fun x ↦ by
    rw [Kernel.comap_apply, multiStationaryCausalPolicy_def, Kernel.deterministic_apply,
      integral_dirac]
  simp_rw [hinner]
  rw [integral_dirac]

/-- One-step trajectory expectation law for joint state-action payoffs under a multi-source
stationary deterministic policy `ψ`. -/
theorem integral_multiCausalPolicyLaw_stationary_succ {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (ψ : (Fin N → ℕ) → (Fin N → Bool)) (s₀ : Fin N → ℕ) (n : ℕ)
    (g : (Fin N → ℕ) → (Fin N → Bool) → ℝ) (hg_bdd : ∃ B : ℝ, ∀ s d, |g s d| ≤ B) :
    ∫ ω, g (ω (n + 1)).1 (ω (n + 1)).2
        ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ (multiStationaryCausalPolicy ψ) s₀) =
      ∫ ω, (∫ s', g s' (ψ s') ∂(multiJammingKernel hp₀ hp₁ hq₀ hq₁ (ω n).2 (ω n).1))
        ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ (multiStationaryCausalPolicy ψ) s₀) := by
  rw [integral_multiCausalPolicyLaw_succ_gen hp₀ hp₁ hq₀ hq₁ (multiStationaryCausalPolicy ψ)
    s₀ n g hg_bdd]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun s' ↦ ?_)
  dsimp only
  rw [multiStationaryCausalPolicy_def, Kernel.deterministic_apply, integral_dirac]
  simp [multiAppendStateHistory]

/-- Coordinate-`i` time-`t` expected payoff under a decoupled product stationary policy
`prodStationaryPolicy π` equals the `t`-th single-source `policyTransitionOp` iterate at `π i`. -/
theorem integral_multiCausalPolicyLaw_prodStationary_iter {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (π : (i : Fin N) → ℕ → Bool) (i : Fin N) (s₀ : Fin N → ℕ) (t : ℕ) (g : ℕ → Bool → ℝ)
    (hg_bdd : ∃ B : ℝ, ∀ k b, |g k b| ≤ B) :
    ∫ ω, g ((ω t).1 i) ((ω t).2 i)
        ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁
          (multiStationaryCausalPolicy (prodStationaryPolicy π)) s₀) =
      ((policyTransitionOp (jammingExpOp (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i)) (π i))^[t]
        (fun k ↦ g k (π i k))) (s₀ i) := by
  induction t generalizing g with
  | zero =>
    rw [integral_multiCausalPolicyLaw_stationary_zero hp₀ hp₁ hq₀ hq₁
      (prodStationaryPolicy π) s₀ (fun s d ↦ g (s i) (d i))]
    simp [prodStationaryPolicy_apply]
  | succ t ih =>
    obtain ⟨B, hB⟩ := hg_bdd
    let g' : ℕ → Bool → ℝ := fun k b ↦
      jammingExpOp (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) b (fun s' ↦ g s' (π i s')) k
    have hg'_bdd : ∃ B' : ℝ, ∀ k b, |g' k b| ≤ B' := ⟨B, fun k b ↦
      (isMarkovExpectationOp_jammingExpOp (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) b).abs_apply_le
        (fun s' ↦ hB s' (π i s')) k⟩
    rw [integral_multiCausalPolicyLaw_stationary_succ hp₀ hp₁ hq₀ hq₁
      (prodStationaryPolicy π) s₀ t (fun s d ↦ g (s i) (d i))
      ⟨B, fun s d ↦ hB (s i) (d i)⟩]
    have hcongr :
        ∫ ω, (∫ s', g (s' i) (prodStationaryPolicy π s' i)
            ∂(multiJammingKernel hp₀ hp₁ hq₀ hq₁ (ω t).2 (ω t).1))
            ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁
              (multiStationaryCausalPolicy (prodStationaryPolicy π)) s₀) =
          ∫ ω, g' ((ω t).1 i) ((ω t).2 i)
            ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁
              (multiStationaryCausalPolicy (prodStationaryPolicy π)) s₀) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp_rw [prodStationaryPolicy_apply]
      exact integral_multiJammingKernel_eval hp₀ hp₁ hq₀ hq₁ (ω t).2 (ω t).1 i
        (fun s' ↦ g s' (π i s'))
    rw [hcongr, ih g' hg'_bdd, Function.iterate_succ_apply]
    rfl

/-- Coordinatewise finite-horizon decomposition of any separable payoff under a decoupled product
stationary policy `prodStationaryPolicy π`. -/
theorem finiteHorizon_prodStationary_sum {N : ℕ} {p q : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (π : (i : Fin N) → ℕ → Bool) (s₀ : Fin N → ℕ) (T : ℕ) (g : Fin N → ℕ → Bool → ℝ)
    (hg_bdd : ∀ i, ∃ B : ℝ, ∀ k b, |g i k b| ≤ B) :
    (1 / (T : ℝ)) *
        ∫ ω, (∑ t ∈ Finset.range T, ∑ i : Fin N, g i ((ω t).1 i) ((ω t).2 i))
          ∂(multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁
            (multiStationaryCausalPolicy (prodStationaryPolicy π)) s₀) =
      ∑ i : Fin N,
        (1 / (T : ℝ)) *
          ∫ ω, (∑ t ∈ Finset.range T, g i (ω t).1 (ω t).2)
            ∂(causalPolicyLaw (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i)
              (stationaryCausalPolicy (π i)) (s₀ i)) := by
  let μ := multiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁
    (multiStationaryCausalPolicy (prodStationaryPolicy π)) s₀
  have hprob : IsProbabilityMeasure μ :=
    instIsProbabilityMeasureMultiCausalPolicyLaw hp₀ hp₁ hq₀ hq₁
      (multiStationaryCausalPolicy (prodStationaryPolicy π)) s₀
  choose B hB using hg_bdd
  have hint_ti (i : Fin N) (t : ℕ) :
      Integrable (fun ω : ℕ → (Fin N → ℕ) × (Fin N → Bool) ↦ g i ((ω t).1 i) ((ω t).2 i)) μ :=
    integrable_multiTraj_coord (fun z ↦ hB i (z.1 i) (z.2 i)) t
  have hint_i (i : Fin N) :
      Integrable (fun ω : ℕ → (Fin N → ℕ) × (Fin N → Bool) ↦
        ∑ t ∈ Finset.range T, g i ((ω t).1 i) ((ω t).2 i)) μ :=
    integrable_finset_sum_real (Finset.range T) fun t _ ↦ hint_ti i t
  have hcomm :
      (fun ω : ℕ → (Fin N → ℕ) × (Fin N → Bool) ↦
        ∑ t ∈ Finset.range T, ∑ i : Fin N, g i ((ω t).1 i) ((ω t).2 i)) =
      fun ω ↦ ∑ i : Fin N, ∑ t ∈ Finset.range T, g i ((ω t).1 i) ((ω t).2 i) := by
    ext ω; exact Finset.sum_comm
  rw [hcomm, integral_finset_sum_real Finset.univ fun i _ ↦ hint_i i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finiteHorizonCausal_stationary_sum (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (π i) (s₀ i) T (g i)
    ⟨B i, hB i⟩, integral_finset_sum_real (Finset.range T) fun t _ ↦ hint_ti i t]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact integral_multiCausalPolicyLaw_prodStationary_iter hp₀ hp₁ hq₀ hq₁ π i s₀ t (g i)
    ⟨B i, hB i⟩

/-- Finite-horizon decomposition of `lagrangianFiniteHorizonAvg` under `prodStationaryPolicy π`.
-/
theorem lagrangianFiniteHorizonAvg_prodStationary {N : ℕ} {p q r : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1 / 2)
    (alpha W : ℝ) (π : (i : Fin N) → ℕ → Bool) (s₀ : Fin N → ℕ) (T : ℕ) :
    lagrangianFiniteHorizonAvg hp₀ hp₁ hq₀ hq₁ r alpha W
        (multiStationaryCausalPolicy (prodStationaryPolicy π)) s₀ T =
      W * alpha * (N : ℝ) +
        ∑ i : Fin N,
          finiteHorizonCausalAvg (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (r i) W
            (stationaryCausalPolicy (π i)) (s₀ i) T := by
  rw [lagrangianFiniteHorizonAvg_def, add_comm]
  congr 1
  simp_rw [finiteHorizonCausalAvg_def]
  exact finiteHorizon_prodStationary_sum hp₀ hp₁ hq₀ hq₁ π s₀ T
    (fun i ↦ singleStepReward (r i) W)
    (fun i ↦ ⟨1 / (2 * r i) + |W|, abs_singleStepReward_le (hr₀ i) (hr₁ i) W⟩)

/-- Long-run Lagrangian reward of any product threshold policy `prodStationaryPolicy (fun i ↦
thresholdPolicy (n i))` equals `W * alpha * N + ∑ i, thresholdSteadyReward ... (n i)`. -/
theorem lagrangianReward_prodThreshold_of_thresholds {N : ℕ} {p q r : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1 / 2)
    (alpha W : ℝ) (n : Fin N → ℕ∞) (s₀ : Fin N → ℕ) :
    lagrangianReward hp₀ hp₁ hq₀ hq₁ r alpha W
        (multiStationaryCausalPolicy (prodStationaryPolicy fun i ↦ thresholdPolicy (n i))) s₀ =
      W * alpha * (N : ℝ) +
        ∑ i : Fin N, thresholdSteadyReward (p i) (q i) (r i) W (n i) := by
  have hlim_sum :
      Tendsto (fun T : ℕ ↦
          W * alpha * (N : ℝ) + ∑ i : Fin N,
            finiteHorizonCausalAvg (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (r i) W
              (stationaryCausalPolicy (thresholdPolicy (n i))) (s₀ i) T)
        atTop (𝓝 (W * alpha * (N : ℝ) +
          ∑ i : Fin N, thresholdSteadyReward (p i) (q i) (r i) W (n i))) := by
    refine tendsto_const_nhds.add (tendsto_finset_sum_real Finset.univ fun i _ ↦ ?_)
    rw [thresholdSteadyReward_apply]
    exact tendsto_finiteHorizonCausalAvg_threshold (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i)
      (hr₀ i) (hr₁ i) W (n i) (s₀ i)
  have hlim : Tendsto
      (lagrangianFiniteHorizonAvg hp₀ hp₁ hq₀ hq₁ r alpha W
        (multiStationaryCausalPolicy (prodStationaryPolicy fun i ↦ thresholdPolicy (n i))) s₀)
      atTop (𝓝 (W * alpha * (N : ℝ) +
        ∑ i : Fin N, thresholdSteadyReward (p i) (q i) (r i) W (n i))) :=
    hlim_sum.congr fun T ↦
      (lagrangianFiniteHorizonAvg_prodStationary hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ alpha W
        (fun i ↦ thresholdPolicy (n i)) s₀ T).symm
  rw [lagrangianReward_eq_liminf hp₀ hp₁ hq₀ hq₁ hr₀ hr₁]
  exact hlim.liminf_eq

private lemma bellmanGain_eq_thresholdSteady_optimal {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (W : ℝ) :
    bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W =
      thresholdSteadyReward p q r W (optimalThreshold p q r W) := by
  have h1 := bellmanGain_eq_thresholdSteady hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W
  rw [← thresholdSteadyReward_apply] at h1
  have h2 := steadyReward_le_optimalThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W
    (bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W)
  have h3 := thresholdSteady_le_bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W (optimalThreshold p q r W)
  rw [← thresholdSteadyReward_apply] at h3
  linarith

/-- Exact attainment of the `N`-subsystem steady-state threshold dual value by the decoupled
product optimal-threshold policy (`eq:dual_problem` -> `eq:individual_dual_problem`). -/
theorem lagrangianReward_prodThreshold_eq_steady {N : ℕ} {p q r : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1 / 2) (alpha W : ℝ) (s₀ : Fin N → ℕ) :
    lagrangianReward hp₀ hp₁ hq₀ hq₁ r alpha W
        (multiStationaryCausalPolicy
          (prodStationaryPolicy fun i ↦ thresholdPolicy (optimalThreshold (p i) (q i) (r i) W)))
        s₀ =
      W * alpha * (N : ℝ) +
        ∑ i : Fin N,
          thresholdSteadyReward (p i) (q i) (r i) W (optimalThreshold (p i) (q i) (r i) W) :=
  lagrangianReward_prodThreshold_of_thresholds hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ alpha W
    (fun i ↦ optimalThreshold (p i) (q i) (r i) W) s₀

/-- Exact attainment of the `N`-subsystem Bellman dual bound by the decoupled product optimal
threshold policy. -/
theorem lagrangianReward_prodThreshold_eq {N : ℕ} {p q r : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1 / 2) (alpha W : ℝ) (s₀ : Fin N → ℕ) :
    lagrangianReward hp₀ hp₁ hq₀ hq₁ r alpha W
        (multiStationaryCausalPolicy
          (prodStationaryPolicy fun i ↦ thresholdPolicy (optimalThreshold (p i) (q i) (r i) W)))
        s₀ =
      W * alpha * (N : ℝ) +
        ∑ i : Fin N, bellmanGain (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (hr₀ i) (hr₁ i) W := by
  rw [lagrangianReward_prodThreshold_eq_steady hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ alpha W s₀]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (bellmanGain_eq_thresholdSteady_optimal (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i)
    (hr₀ i) (hr₁ i) W).symm

/-- Optimality of the decoupled product threshold policy for the multi-source Lagrangian dual
problem (`eq:dual_problem`) over all causal jamming policies `φ : MultiCausalJammingPolicy N`. -/
theorem dual_decomposition_optimal {N : ℕ} {p q r : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1 / 2) (alpha W : ℝ)
    (φ : MultiCausalJammingPolicy N) [∀ t, IsMarkovKernel (φ t)] (s₀ : Fin N → ℕ) :
    lagrangianReward hp₀ hp₁ hq₀ hq₁ r alpha W φ s₀ ≤
        lagrangianReward hp₀ hp₁ hq₀ hq₁ r alpha W
          (multiStationaryCausalPolicy
            (prodStationaryPolicy fun i ↦ thresholdPolicy (optimalThreshold (p i) (q i) (r i) W)))
          s₀ ∧
      lagrangianReward hp₀ hp₁ hq₀ hq₁ r alpha W
          (multiStationaryCausalPolicy
            (prodStationaryPolicy fun i ↦ thresholdPolicy (optimalThreshold (p i) (q i) (r i) W)))
          s₀ =
        W * alpha * (N : ℝ) +
          ∑ i : Fin N,
            thresholdSteadyReward (p i) (q i) (r i) W (optimalThreshold (p i) (q i) (r i) W) := by
  refine ⟨?_, lagrangianReward_prodThreshold_eq_steady hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ alpha W s₀⟩
  rw [lagrangianReward_prodThreshold_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ alpha W s₀]
  exact lagrangianReward_le_sum_bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ alpha W φ s₀

/-- Weak-duality upper bound for any budget-feasible causal policy in terms of the decomposed
single-source Bellman gains. -/
theorem multiAvgEAoII_le_dual_bound_of_budgetFeasible {N M : ℕ} {p q r : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1 / 2)
    {alpha W : ℝ} (hM : (M : ℝ) ≤ alpha * (N : ℝ)) (hW : 0 ≤ W)
    {φ : MultiCausalJammingPolicy N} [∀ t, IsMarkovKernel (φ t)]
    (hfeas : IsBudgetFeasiblePolicy M φ) (s₀ : Fin N → ℕ) :
    multiAvgEAoII hp₀ hp₁ hq₀ hq₁ r φ s₀ ≤
      W * alpha * (N : ℝ) +
        ∑ i : Fin N, bellmanGain (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (hr₀ i) (hr₁ i) W :=
  (multiAvgEAoII_le_lagrangianReward_of_budgetFeasible hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hM hW hfeas
    s₀).trans (lagrangianReward_le_sum_bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ alpha W φ s₀)

end ProductThresholdAttainment

end LagrangianAndDuality

end Papers.arxiv_2409_16794

end
