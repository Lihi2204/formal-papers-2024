module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stef Baas, Aleida Braaksma, Richard J.
   Boucherie, "Constrained Markov decision processes for response-adaptive procedures in
   clinical trials with binary outcomes", arXiv:2401.15694 (v1),
   https://arxiv.org/abs/2401.15694. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15694.OperatingCharacteristics
public import Papers.arxiv_2401_15694.LinearProgram
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Markov Policy Dominance, Bounded Randomization Support, and DRA Contrast (Theorem 6)

This module formalizes Theorem 6 of `arXiv:2401.15694v1` (Section 3.2),
together with the deterministic-vs-randomized contrast at $p = 1$ in the accompanying remark.
All results are proved unconditionally from standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_15694.historyExpectedTotalReward`,
  `Papers.arxiv_2401_15694.IsFeasibleHistoryCMDP`,
  `Papers.arxiv_2401_15694.priorHistoryExpectedTotalReward`,
  `Papers.arxiv_2401_15694.IsFeasibleMeasureHistoryCMDP`: History-dependent CMDP expected
  rewards and feasibility predicates (marginal-likelihood and measure-level).
* `Papers.arxiv_2401_15694.marginalHistoryDen`,
  `Papers.arxiv_2401_15694.marginalHistoryNum`,
  `Papers.arxiv_2401_15694.marginalMarkovPolicy`: Conditional state-marginalized Markov policy
  induced by any history-dependent RA procedure.
* `Papers.arxiv_2401_15694.isAdmissiblePolicy_marginalMarkovPolicy`,
  `Papers.arxiv_2401_15694.pathWeight_marginalMarkovPolicy_eq`,
  `Papers.arxiv_2401_15694.expectedTotalReward_marginalMarkovPolicy_eq_historyExpected`,
  `Papers.arxiv_2401_15694.exists_feasible_markovPolicy_eq_of_historyPolicy`,
  `Papers.arxiv_2401_15694.exists_feasible_measure_markovPolicy_eq_of_historyPolicy`:
  Theorem 6 Part 1 — Markov dominance over history-dependent policies by direct marginalization.
* `Papers.arxiv_2401_15694.exists_optimal_markovPolicy_card_randomized_le`,
  `Papers.arxiv_2401_15694.exists_isOptimalMeasureCMDP_card_randomized_le`,
  `Papers.arxiv_2401_15694.exists_optimal_deterministic_of_empty_constraints`:
  Theorem 6 Part 2 — existence of an optimal Markov policy randomizing strictly inside
  $(1 - p, p)$ at no more than $|\mathcal{C}|$ non-terminal states (and deterministic everywhere
  when $\mathcal{C} = \emptyset$).
* `Papers.arxiv_2401_15694.exists_p_one_optimal_strictly_randomized`:
  Beta-prior witness at $n = 1, p = 1$ where every optimal CMDP policy is strictly randomized at
  the initial state while every unconstrained optimal policy is deterministic.

## Source correspondence

* Section 3.2 (`CMDP_for_RA_binary_arxiv.tex`, lines 494–506):
  `exists_feasible_markovPolicy_eq_of_historyPolicy`,
  `exists_feasible_measure_markovPolicy_eq_of_historyPolicy`,
  `exists_optimal_markovPolicy_card_randomized_le`,
  `exists_isOptimalMeasureCMDP_card_randomized_le`,
  `exists_optimal_deterministic_of_empty_constraints`,
  `exists_p_one_optimal_strictly_randomized`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2401_15694

open scoped Matrix

/-! ### 1. History-Dependent CMDP and Marginal Markov Policy (Theorem 6 Part 1) -/

/-- Total expected reward over horizon $n$ under marginal likelihood $q$, step reward $r$, and
history-dependent policy $\pi_{\mathrm{hist}}$. -/
def historyExpectedTotalReward (n : ℕ) (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ)
    (π_hist : HistoryPolicy) : ℝ :=
  ∑ t ∈ Finset.range (n + 1), ∑ h ∈ historySpaceAt t,
    historyPolicyWeight π_hist h * q (historyToCounts h) * r (historyToCounts h) (π_hist h)

theorem historyExpectedTotalReward_def (n : ℕ) (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ)
    (π_hist : HistoryPolicy) :
    historyExpectedTotalReward n q r π_hist =
      ∑ t ∈ Finset.range (n + 1), ∑ h ∈ historySpaceAt t,
        historyPolicyWeight π_hist h * q (historyToCounts h) *
          r (historyToCounts h) (π_hist h) := by rfl

/-- Feasibility of a history-dependent policy $\pi_{\mathrm{hist}}$ for the multi-prior CMDP
problem with marginal likelihoods $q_c$, constraint step rewards $r_c$, and bounds $V_c$. -/
def IsFeasibleHistoryCMDP {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (qc : C → ArmCounts → ℝ) (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ)
    (π_hist : HistoryPolicy) : Prop :=
  IsAdmissibleHistoryPolicy p π_hist ∧
    ∀ c ∈ Cset, historyExpectedTotalReward n (qc c) (rc c) π_hist ≤ Vc c

theorem isFeasibleHistoryCMDP_def {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (qc : C → ArmCounts → ℝ) (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ)
    (π_hist : HistoryPolicy) :
    IsFeasibleHistoryCMDP Cset n p qc rc Vc π_hist ↔
      IsAdmissibleHistoryPolicy p π_hist ∧
        ∀ c ∈ Cset, historyExpectedTotalReward n (qc c) (rc c) π_hist ≤ Vc c := by rfl

/-- Measure-level total expected reward over horizon $n$ under prior measure $\mu$ on `Param`,
step reward $r$, and history-dependent policy $\pi_{\mathrm{hist}}$. -/
noncomputable def priorHistoryExpectedTotalReward (n : ℕ) (μ : MeasureTheory.Measure Param)
    (r : ArmCounts → ℝ → ℝ) (π_hist : HistoryPolicy) : ℝ :=
  ∑ t ∈ Finset.range (n + 1), ∑ h ∈ historySpaceAt t,
    (∫ θ, historyProb θ π_hist h ∂μ) * r (historyToCounts h) (π_hist h)

theorem priorHistoryExpectedTotalReward_def (n : ℕ) (μ : MeasureTheory.Measure Param)
    (r : ArmCounts → ℝ → ℝ) (π_hist : HistoryPolicy) :
    priorHistoryExpectedTotalReward n μ r π_hist =
      ∑ t ∈ Finset.range (n + 1), ∑ h ∈ historySpaceAt t,
        (∫ θ, historyProb θ π_hist h ∂μ) * r (historyToCounts h) (π_hist h) := by rfl

/-- By marginal likelihood factorization, `priorHistoryExpectedTotalReward` under $\mu$
coincides with `historyExpectedTotalReward` under `priorMarginalLikelihood μ`. -/
theorem priorHistoryExpectedTotalReward_eq_historyExpectedTotalReward (n : ℕ)
    (μ : MeasureTheory.Measure Param) (r : ArmCounts → ℝ → ℝ) (π_hist : HistoryPolicy) :
    priorHistoryExpectedTotalReward n μ r π_hist =
      historyExpectedTotalReward n (priorMarginalLikelihood μ) r π_hist := by
  rw [priorHistoryExpectedTotalReward_def, historyExpectedTotalReward_def]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  have hint : ∫ θ, historyProb θ π_hist h ∂μ =
      historyPolicyWeight π_hist h * priorMarginalLikelihood μ (historyToCounts h) := by
    simp_rw [historyProb_def]
    rw [MeasureTheory.integral_const_mul, priorMarginalLikelihood_def]
  rw [hint]

/-- Feasibility of a history-dependent policy $\pi_{\mathrm{hist}}$ for the measure-level
multi-prior CMDP problem with constraint priors $\mu_c$, constraint step rewards $r_c$, and bounds
$V_c$. -/
def IsFeasibleMeasureHistoryCMDP {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (μc : C → MeasureTheory.Measure Param) (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ)
    (π_hist : HistoryPolicy) : Prop :=
  IsAdmissibleHistoryPolicy p π_hist ∧
    ∀ c ∈ Cset, priorHistoryExpectedTotalReward n (μc c) (rc c) π_hist ≤ Vc c

theorem isFeasibleMeasureHistoryCMDP_def {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (μc : C → MeasureTheory.Measure Param) (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ)
    (π_hist : HistoryPolicy) :
    IsFeasibleMeasureHistoryCMDP Cset n p μc rc Vc π_hist ↔
      IsAdmissibleHistoryPolicy p π_hist ∧
        ∀ c ∈ Cset, priorHistoryExpectedTotalReward n (μc c) (rc c) π_hist ≤ Vc c := by rfl

/-- Equivalence between measure-level and marginal-likelihood history CMDP feasibility. -/
theorem isFeasibleMeasureHistoryCMDP_iff_isFeasibleHistoryCMDP {C : Type*} (Cset : Finset C)
    (n : ℕ) (p : ℝ) (μc : C → MeasureTheory.Measure Param) (rc : C → ArmCounts → ℝ → ℝ)
    (Vc : C → ℝ) (π_hist : HistoryPolicy) :
    IsFeasibleMeasureHistoryCMDP Cset n p μc rc Vc π_hist ↔
      IsFeasibleHistoryCMDP Cset n p (fun c ↦ priorMarginalLikelihood (μc c)) rc Vc π_hist := by
  rw [isFeasibleMeasureHistoryCMDP_def, isFeasibleHistoryCMDP_def]
  simp_rw [priorHistoryExpectedTotalReward_eq_historyExpectedTotalReward]

/-- Total sequential policy weight reaching summary state $\boldsymbol{x}$ at epoch
$n(\boldsymbol{x})$. -/
def marginalHistoryDen (π_hist : HistoryPolicy) (x : ArmCounts) : ℝ :=
  ∑ h ∈ (historySpaceAt x.totalAllocations).filter (fun h ↦ historyToCounts h = x),
    historyPolicyWeight π_hist h

theorem marginalHistoryDen_def (π_hist : HistoryPolicy) (x : ArmCounts) :
    marginalHistoryDen π_hist x =
      ∑ h ∈ (historySpaceAt x.totalAllocations).filter (fun h ↦ historyToCounts h = x),
        historyPolicyWeight π_hist h := by rfl

/-- Total weighted control-arm allocation probability over trial histories reaching summary state
$\boldsymbol{x}$ at epoch $n(\boldsymbol{x})$. -/
def marginalHistoryNum (π_hist : HistoryPolicy) (x : ArmCounts) : ℝ :=
  ∑ h ∈ (historySpaceAt x.totalAllocations).filter (fun h ↦ historyToCounts h = x),
    historyPolicyWeight π_hist h * π_hist h

theorem marginalHistoryNum_def (π_hist : HistoryPolicy) (x : ArmCounts) :
    marginalHistoryNum π_hist x =
      ∑ h ∈ (historySpaceAt x.totalAllocations).filter (fun h ↦ historyToCounts h = x),
        historyPolicyWeight π_hist h * π_hist h := by rfl

/-- Marginalized Markov policy $\pi'(\boldsymbol{x})$ extracted from a history-dependent policy
$\pi_{\mathrm{hist}}$ by conditioning on the summary count $\boldsymbol{X}_t = \boldsymbol{x}$. -/
noncomputable def marginalMarkovPolicy (π_hist : HistoryPolicy) (x : ArmCounts) : ℝ :=
  if 0 < marginalHistoryDen π_hist x then
    marginalHistoryNum π_hist x / marginalHistoryDen π_hist x
  else 1 / 2

theorem marginalMarkovPolicy_def (π_hist : HistoryPolicy) :
    marginalMarkovPolicy π_hist = fun x ↦
      if 0 < marginalHistoryDen π_hist x then
        marginalHistoryNum π_hist x / marginalHistoryDen π_hist x
      else 1 / 2 := by rfl

@[simp]
theorem marginalMarkovPolicy_apply (π_hist : HistoryPolicy) (x : ArmCounts) :
    marginalMarkovPolicy π_hist x =
      if 0 < marginalHistoryDen π_hist x then
        marginalHistoryNum π_hist x / marginalHistoryDen π_hist x
      else 1 / 2 := by rfl

private lemma marginalHistoryDen_nonneg {p : ℝ} (hp1 : p ≤ 1) {π_hist : HistoryPolicy}
    (hπ : IsAdmissibleHistoryPolicy p π_hist) (x : ArmCounts) :
    0 ≤ marginalHistoryDen π_hist x := by
  rw [marginalHistoryDen_def]
  exact Finset.sum_nonneg fun h _ ↦ historyPolicyWeight_nonneg hp1 hπ h

private lemma marginalHistoryDen_mul_marginalMarkovPolicy {p : ℝ} (hp1 : p ≤ 1)
    {π_hist : HistoryPolicy} (hπ : IsAdmissibleHistoryPolicy p π_hist) (x : ArmCounts) :
    marginalHistoryDen π_hist x * marginalMarkovPolicy π_hist x =
      marginalHistoryNum π_hist x := by
  rw [marginalMarkovPolicy_apply]
  by_cases hpos : 0 < marginalHistoryDen π_hist x
  · simp only [hpos, ↓reduceIte]
    exact mul_div_cancel₀ _ (ne_of_gt hpos)
  · have hden0 : marginalHistoryDen π_hist x = 0 :=
      le_antisymm (le_of_not_gt hpos) (marginalHistoryDen_nonneg hp1 hπ x)
    have hzero : ∀ h ∈ (historySpaceAt x.totalAllocations).filter (fun h ↦ historyToCounts h = x),
        historyPolicyWeight π_hist h = 0 := by
      rw [← Finset.sum_eq_zero_iff_of_nonneg (fun h _ ↦ historyPolicyWeight_nonneg hp1 hπ h)]
      exact hden0
    have hnum0 : marginalHistoryNum π_hist x = 0 := by
      rw [marginalHistoryNum_def]
      exact Finset.sum_eq_zero fun h hh ↦ by rw [hzero h hh, zero_mul]
    rw [ite_eq_right hpos, hden0, zero_mul, hnum0]

/-- Marginalizing an admissible history-dependent policy yields an admissible Markov policy. -/
theorem isAdmissiblePolicy_marginalMarkovPolicy {p : ℝ} (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1)
    {π_hist : HistoryPolicy} (hπ : IsAdmissibleHistoryPolicy p π_hist) :
    IsAdmissiblePolicy p (marginalMarkovPolicy π_hist) := by
  rw [isAdmissiblePolicy_iff]
  intro x
  rw [marginalMarkovPolicy_apply]
  split_ifs with hpos
  · have hlo : (1 - p) * marginalHistoryDen π_hist x ≤ marginalHistoryNum π_hist x := by
      rw [marginalHistoryNum_def, marginalHistoryDen_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ ↦ ?_
      have hw := historyPolicyWeight_nonneg hp1 hπ h
      have hact := (isAdmissibleHistoryPolicy_iff p π_hist |>.mp hπ h).1
      nlinarith
    have hhi : marginalHistoryNum π_hist x ≤ p * marginalHistoryDen π_hist x := by
      rw [marginalHistoryNum_def, marginalHistoryDen_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ ↦ ?_
      have hw := historyPolicyWeight_nonneg hp1 hπ h
      have hact := (isAdmissibleHistoryPolicy_iff p π_hist |>.mp hπ h).2
      nlinarith
    exact ⟨(le_div_iff₀ hpos).mpr hlo, (div_le_iff₀ hpos).mpr hhi⟩
  · constructor <;> linarith

private lemma sum_bool_local {M : Type*} [AddCommMonoid M] (g : Bool → M) :
    ∑ b : Bool, g b = g true + g false := by
  change ∑ b ∈ ({true, false} : Finset Bool), g b = g true + g false
  simp

private lemma sum_historySpaceAt_succ_local {M : Type*} [AddCommMonoid M] (t : ℕ)
    (f : History → M) :
    ∑ h ∈ historySpaceAt (t + 1), f h =
      ∑ h ∈ historySpaceAt t, ∑ s : TrialStep, f (s :: h) := by
  rw [historySpaceAt_succ, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_image fun _ _ _ _ heq ↦
      (List.cons.inj heq).1
  · intro h₁ _ h₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
    exact hne (List.cons.inj heq).2.symm

/-- Exact path-weight preservation under marginalization: at every epoch $t$ and state
$\boldsymbol{x} \in \mathcal{X}_t$, the Markov path weight of `marginalMarkovPolicy π_hist`
equals `marginalHistoryDen π_hist x`. -/
theorem pathWeight_marginalMarkovPolicy_eq {p : ℝ} (hp1 : p ≤ 1) {π_hist : HistoryPolicy}
    (hπ : IsAdmissibleHistoryPolicy p π_hist) {t : ℕ} {x : ArmCounts} (hx : x ∈ stateSpaceAt t) :
    pathWeight (marginalMarkovPolicy π_hist) t x = marginalHistoryDen π_hist x := by
  induction t generalizing x with
  | zero =>
    rw [stateSpaceAt_zero, Finset.mem_singleton] at hx
    subst hx
    have htot0 : initialCounts.totalAllocations = 0 := by simp [ArmCounts.totalAllocations_def]
    simp only [pathWeight_zero, ↓reduceIte, marginalHistoryDen_def, htot0,
      historySpaceAt_zero, Finset.filter_singleton, historyToCounts_nil, Finset.sum_singleton,
      historyPolicyWeight_nil]
  | succ t ih =>
    have hxtot : x.totalAllocations = t + 1 := ArmCounts.totalAllocations_eq_of_mem_stateSpaceAt hx
    symm
    rw [marginalHistoryDen_def, hxtot, Finset.sum_filter, sum_historySpaceAt_succ_local]
    have hmaps : ∀ h ∈ historySpaceAt t, historyToCounts h ∈ stateSpaceAt t := fun h hh ↦ by
      rw [← mem_historySpaceAt.mp hh]
      exact historyToCounts_mem_stateSpaceAt h
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, pathWeight_succ]
    refine Finset.sum_congr rfl fun xPrev hxPrev ↦ ?_
    have hxtotPrev : xPrev.totalAllocations = t :=
      ArmCounts.totalAllocations_eq_of_mem_stateSpaceAt hxPrev
    have hinner : ∀ h ∈ (historySpaceAt t).filter (fun h ↦ historyToCounts h = xPrev),
        (∑ s : TrialStep,
          if historyToCounts (s :: h) = x then historyPolicyWeight π_hist (s :: h) else 0) =
        historyPolicyWeight π_hist h *
          ((if x = xPrev + deltaSuccess .C ∨ x = xPrev + deltaFailure .C then π_hist h else 0) +
           (if x = xPrev + deltaSuccess .D ∨ x = xPrev + deltaFailure .D then
              1 - π_hist h else 0)) := by
      intro h hh
      have hxPrev_eq : historyToCounts h = xPrev := (Finset.mem_filter.mp hh).2
      rw [Fintype.sum_prod_type, sum_arm]
      have hC_term : (∑ r : Bool,
          if historyToCounts ((.C, r) :: h) = x then
            historyPolicyWeight π_hist ((.C, r) :: h) else 0) =
          historyPolicyWeight π_hist h *
            (if x = xPrev + deltaSuccess .C ∨ x = xPrev + deltaFailure .C then
              π_hist h else 0) := by
        rw [sum_bool_local]
        simp only [historyToCounts_cons, hxPrev_eq, stepIncrement_true, stepIncrement_false,
          historyPolicyWeight_cons, armIndicator_C, pow_one, Nat.sub_self, pow_zero, mul_one]
        have hne := add_deltaSuccess_ne_add_deltaFailure xPrev .C
        by_cases hs : x = xPrev + deltaSuccess .C
        · subst hs; simp
        · by_cases hf : x = xPrev + deltaFailure .C
          · subst hf; simp
          · have hs' : xPrev + deltaSuccess .C ≠ x := Ne.symm hs
            have hf' : xPrev + deltaFailure .C ≠ x := Ne.symm hf
            rw [ite_eq_right hs', ite_eq_right hf', ite_eq_right (not_or.mpr ⟨hs, hf⟩),
              add_zero, mul_zero]
      have hD_term : (∑ r : Bool,
          if historyToCounts ((.D, r) :: h) = x then
            historyPolicyWeight π_hist ((.D, r) :: h) else 0) =
          historyPolicyWeight π_hist h *
            (if x = xPrev + deltaSuccess .D ∨ x = xPrev + deltaFailure .D then
              1 - π_hist h else 0) := by
        rw [sum_bool_local]
        simp only [historyToCounts_cons, hxPrev_eq, stepIncrement_true, stepIncrement_false,
          historyPolicyWeight_cons, armIndicator_D, pow_zero, Nat.sub_zero, pow_one, one_mul]
        have hne := add_deltaSuccess_ne_add_deltaFailure xPrev .D
        by_cases hs : x = xPrev + deltaSuccess .D
        · subst hs; simp
        · by_cases hf : x = xPrev + deltaFailure .D
          · subst hf; simp
          · have hs' : xPrev + deltaSuccess .D ≠ x := Ne.symm hs
            have hf' : xPrev + deltaFailure .D ≠ x := Ne.symm hf
            rw [ite_eq_right hs', ite_eq_right hf', ite_eq_right (not_or.mpr ⟨hs, hf⟩),
              add_zero, mul_zero]
      rw [hC_term, hD_term, ← mul_add]
    rw [Finset.sum_congr rfl hinner]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hmulC : (∑ h ∈ (historySpaceAt t).filter (fun h ↦ historyToCounts h = xPrev),
        historyPolicyWeight π_hist h *
          (if x = xPrev + deltaSuccess .C ∨ x = xPrev + deltaFailure .C then π_hist h else 0)) =
        if x = xPrev + deltaSuccess .C ∨ x = xPrev + deltaFailure .C then
          pathWeight (marginalMarkovPolicy π_hist) t xPrev *
            actionAllocationProb (marginalMarkovPolicy π_hist) xPrev .C
        else 0 := by
      by_cases hC : x = xPrev + deltaSuccess .C ∨ x = xPrev + deltaFailure .C
      · simp only [hC, ↓reduceIte, actionAllocationProb_C, ih hxPrev]
        rw [marginalHistoryDen_mul_marginalMarkovPolicy hp1 hπ xPrev,
          marginalHistoryNum_def, hxtotPrev]
      · rw [ite_eq_right hC]
        exact Finset.sum_eq_zero fun h _ ↦ by rw [ite_eq_right hC, mul_zero]
    have hmulD : (∑ h ∈ (historySpaceAt t).filter (fun h ↦ historyToCounts h = xPrev),
        historyPolicyWeight π_hist h *
          (if x = xPrev + deltaSuccess .D ∨ x = xPrev + deltaFailure .D then
            1 - π_hist h else 0)) =
        if x = xPrev + deltaSuccess .D ∨ x = xPrev + deltaFailure .D then
          pathWeight (marginalMarkovPolicy π_hist) t xPrev *
            actionAllocationProb (marginalMarkovPolicy π_hist) xPrev .D
        else 0 := by
      by_cases hD : x = xPrev + deltaSuccess .D ∨ x = xPrev + deltaFailure .D
      · simp only [hD, ↓reduceIte, actionAllocationProb_D, ih hxPrev]
        have hsumD : ∑ h ∈ (historySpaceAt t).filter (fun h ↦ historyToCounts h = xPrev),
            historyPolicyWeight π_hist h * (1 - π_hist h) =
            marginalHistoryDen π_hist xPrev - marginalHistoryNum π_hist xPrev := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
          rw [marginalHistoryDen_def, marginalHistoryNum_def, hxtotPrev]
        rw [hsumD, ← marginalHistoryDen_mul_marginalMarkovPolicy hp1 hπ xPrev]
        ring
      · rw [ite_eq_right hD]
        exact Finset.sum_eq_zero fun h _ ↦ by rw [ite_eq_right hD, mul_zero]
    rw [hmulC, hmulD, sum_arm]

/-- For every marginal likelihood `q` and action-affine step reward `r`, the marginalized Markov
policy achieves the exact same expected total reward as the original history-dependent policy. -/
theorem expectedTotalReward_marginalMarkovPolicy_eq_historyExpectedTotalReward (n : ℕ)
    (q : ArmCounts → ℝ) {p : ℝ} (hp1 : p ≤ 1) {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r)
    {π_hist : HistoryPolicy} (hπ : IsAdmissibleHistoryPolicy p π_hist) :
    expectedTotalReward n q r (marginalMarkovPolicy π_hist) =
      historyExpectedTotalReward n q r π_hist := by
  rw [expectedTotalReward_def, historyExpectedTotalReward_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hmaps : ∀ h ∈ historySpaceAt t, historyToCounts h ∈ stateSpaceAt t := fun h hh ↦ by
    rw [← mem_historySpaceAt.mp hh]
    exact historyToCounts_mem_stateSpaceAt h
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxtot : x.totalAllocations = t := ArmCounts.totalAllocations_eq_of_mem_stateSpaceAt hx
  rcases (isActionAffine_def n r |>.mp hr).1 x with ⟨a, b, hab⟩
  have hcongr : ∀ h ∈ (historySpaceAt t).filter (fun h ↦ historyToCounts h = x),
      historyPolicyWeight π_hist h * q (historyToCounts h) * r (historyToCounts h) (π_hist h) =
        q x * (a * (historyPolicyWeight π_hist h * π_hist h) +
          b * historyPolicyWeight π_hist h) := fun h hh ↦ by
    rw [(Finset.mem_filter.mp hh).2, hab (π_hist h)]
    ring
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← hxtot, ← marginalHistoryNum_def, ← marginalHistoryDen_def,
    ← marginalHistoryDen_mul_marginalMarkovPolicy hp1 hπ x,
    hxtot, pathWeight_marginalMarkovPolicy_eq hp1 hπ hx, hab]
  ring

/-- Theorem 6 (Part 1, marginal-likelihood form): every feasible history-dependent CMDP policy
admits a feasible Markov policy (`marginalMarkovPolicy`) achieving the exact same objective and
constraint values. -/
theorem exists_feasible_markovPolicy_eq_of_historyPolicy {C : Type*} (Cset : Finset C) (n : ℕ)
    {p : ℝ} (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) (q : ArmCounts → ℝ)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r)
    (qc : C → ArmCounts → ℝ) {rc : C → ArmCounts → ℝ → ℝ}
    (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) (Vc : C → ℝ)
    {π_hist : HistoryPolicy} (hπ : IsFeasibleHistoryCMDP Cset n p qc rc Vc π_hist) :
    ∃ π' : MarkovPolicy,
      IsFeasibleCMDP Cset n p qc rc Vc π' ∧
      expectedTotalReward n q r π' = historyExpectedTotalReward n q r π_hist ∧
      ∀ c ∈ Cset,
        expectedTotalReward n (qc c) (rc c) π' =
          historyExpectedTotalReward n (qc c) (rc c) π_hist := by
  have hπ_adm : IsAdmissibleHistoryPolicy p π_hist :=
    (isFeasibleHistoryCMDP_def ..).mp hπ |>.1
  have hπ_le := (isFeasibleHistoryCMDP_def ..).mp hπ |>.2
  refine ⟨marginalMarkovPolicy π_hist, (isFeasibleCMDP_def ..).mpr
    ⟨isAdmissiblePolicy_marginalMarkovPolicy hp12 hp1 hπ_adm, fun c hc ↦ ?_⟩,
    expectedTotalReward_marginalMarkovPolicy_eq_historyExpectedTotalReward n q hp1 hr hπ_adm,
    fun c hc ↦ expectedTotalReward_marginalMarkovPolicy_eq_historyExpectedTotalReward n (qc c)
      hp1 (hrc c hc) hπ_adm⟩
  rw [expectedTotalReward_marginalMarkovPolicy_eq_historyExpectedTotalReward n (qc c) hp1
    (hrc c hc) hπ_adm]
  exact hπ_le c hc

/-- Theorem 6 (Part 1, measure-level form): every feasible history-dependent policy for the
measure-level multi-prior CMDP admits a feasible Markov policy achieving the exact same objective
and constraint expectations. -/
theorem exists_feasible_measure_markovPolicy_eq_of_historyPolicy {C : Type*} (Cset : Finset C)
    (n : ℕ) {p : ℝ} (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1)
    (μ : MeasureTheory.Measure Param) {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r)
    (μc : C → MeasureTheory.Measure Param) {rc : C → ArmCounts → ℝ → ℝ}
    (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) (Vc : C → ℝ)
    {π_hist : HistoryPolicy} (hπ : IsFeasibleMeasureHistoryCMDP Cset n p μc rc Vc π_hist) :
    ∃ π' : MarkovPolicy,
      IsFeasibleMeasureCMDP Cset n p μc rc Vc π' ∧
      priorExpectedTotalReward n μ r π' = priorHistoryExpectedTotalReward n μ r π_hist ∧
      ∀ c ∈ Cset,
        priorExpectedTotalReward n (μc c) (rc c) π' =
          priorHistoryExpectedTotalReward n (μc c) (rc c) π_hist := by
  have hπ' := (isFeasibleMeasureHistoryCMDP_iff_isFeasibleHistoryCMDP Cset n p μc rc Vc
    π_hist).mp hπ
  obtain ⟨π', hfeas, hobj, hcon⟩ := exists_feasible_markovPolicy_eq_of_historyPolicy Cset n hp12 hp1
    (priorMarginalLikelihood μ) hr (fun c ↦ priorMarginalLikelihood (μc c)) hrc Vc hπ'
  refine ⟨π', (isFeasibleMeasureCMDP_iff_isFeasibleCMDP Cset n p μc rc Vc π').mpr hfeas, ?_, ?_⟩
  · rw [priorExpectedTotalReward_eq_expectedTotalReward,
      priorHistoryExpectedTotalReward_eq_historyExpectedTotalReward]
    exact hobj
  · intro c hc
    rw [priorExpectedTotalReward_eq_expectedTotalReward,
      priorHistoryExpectedTotalReward_eq_historyExpectedTotalReward]
    exact hcon c hc

/-! ### 2. Bounded Randomization Support and Empty-Constraint Determinism (Theorem 6 Part 2) -/

private noncomputable def lpSupport (n : ℕ) (μ : Fin (numLPCols n) → ℝ) :
    Finset (Fin (numLPCols n)) :=
  Finset.univ.filter (fun j ↦ 0 < μ j)

private lemma mem_lpSupport_iff {n : ℕ} {μ : Fin (numLPCols n) → ℝ} {j : Fin (numLPCols n)} :
    j ∈ lpSupport n μ ↔ 0 < μ j := by
  simp [lpSupport]

private lemma sum_lpCols_eq_zero_of_mulVec_eq_zero (n : ℕ) (idx : StorageMap n)
    {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q) {p : ℝ} {w : Fin (numLPCols n) → ℝ}
    (hw : lpConservationMatrix n idx q p *ᵥ w = 0) :
    ∑ j : Fin (numLPCols n), w j = 0 := by
  let wOcc : ArmCounts → ℝ := fun x ↦
    if hx : x ∈ stateSpace n then stateRowOccupancy n w (idx.toEquiv ⟨x, hx⟩) else 0
  have h0 : wOcc initialCounts = 0 := by
    have hx0 := initialCounts_mem_stateSpace n
    let r0 := idx.toEquiv ⟨initialCounts, hx0⟩
    have hr0 : idx.stateOf r0 = initialCounts := idx.stateOf_toEquiv _
    have hrow := congrFun hw r0
    rw [lpConservationMatrix_mulVec_apply, Pi.zero_apply] at hrow
    have hzero : ∑ k : Fin (numNonTerminalStates n),
        (lpTransitionMatrix n idx q p r0 k * w (lpColP n (nonTerminalToStateFin n k)) +
         lpTransitionMatrix n idx q (1 - p) r0 k * w (lpColD n (nonTerminalToStateFin n k))) =
        0 := Finset.sum_eq_zero fun k _ ↦ by
      have hx'at := mem_stateSpaceAt_totalAllocations (idx.stateOf_mem (nonTerminalToStateFin n k))
      have hnot : initialCounts ∉
          stateSpaceAt ((idx.stateOf (nonTerminalToStateFin n k)).totalAllocations + 1) := by
        rw [mem_stateSpaceAt]; simp
      simp [lpTransitionMatrix_apply, hr0,
        marginalPredictiveTransition_eq_zero_of_not_mem q hx'at hnot]
    rw [hzero, sub_zero] at hrow
    simpa [wOcc, hx0, r0] using hrow
  have hsucc : ∀ {t : ℕ}, t < n → ∀ {y : ArmCounts}, y ∈ stateSpaceAt (t + 1) →
      wOcc y = ∑ x ∈ stateSpaceAt t,
        if hx : x ∈ stateSpace n then
          marginalPredictiveTransition q y x p * w (lpColP n (idx.toEquiv ⟨x, hx⟩)) +
          marginalPredictiveTransition q y x (1 - p) * w (lpColD n (idx.toEquiv ⟨x, hx⟩))
        else 0 := by
    intro t ht y hy
    have hys : y ∈ stateSpace n := by
      rw [mem_stateSpace]; rcases mem_stateSpaceAt.mp hy with ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
    let r := idx.toEquiv ⟨y, hys⟩
    have hr_eq : idx.stateOf r = y := idx.stateOf_toEquiv _
    have hrow := congrFun hw r
    rw [lpConservationMatrix_mulVec_apply, Pi.zero_apply] at hrow
    have hinc : ∑ k : Fin (numNonTerminalStates n),
        (lpTransitionMatrix n idx q p r k * w (lpColP n (nonTerminalToStateFin n k)) +
         lpTransitionMatrix n idx q (1 - p) r k * w (lpColD n (nonTerminalToStateFin n k))) =
        ∑ x ∈ stateSpaceAt t,
          if hx : x ∈ stateSpace n then
            marginalPredictiveTransition q y x p * w (lpColP n (idx.toEquiv ⟨x, hx⟩)) +
            marginalPredictiveTransition q y x (1 - p) * w (lpColD n (idx.toEquiv ⟨x, hx⟩))
          else 0 := by
      have hterm : ∀ k : Fin (numNonTerminalStates n),
          lpTransitionMatrix n idx q p r k * w (lpColP n (nonTerminalToStateFin n k)) +
          lpTransitionMatrix n idx q (1 - p) r k * w (lpColD n (nonTerminalToStateFin n k)) =
          if hx : idx.stateOf (nonTerminalToStateFin n k) ∈ stateSpace n then
            marginalPredictiveTransition q y (idx.stateOf (nonTerminalToStateFin n k)) p *
              w (lpColP n (idx.toEquiv ⟨idx.stateOf (nonTerminalToStateFin n k), hx⟩)) +
            marginalPredictiveTransition q y (idx.stateOf (nonTerminalToStateFin n k)) (1 - p) *
              w (lpColD n (idx.toEquiv ⟨idx.stateOf (nonTerminalToStateFin n k), hx⟩))
          else 0 := fun k ↦ by
        simp only [lpTransitionMatrix_apply, hr_eq,
          idx.stateOf_mem (nonTerminalToStateFin n k), ↓reduceDIte, idx.toEquiv_stateOf]
      simp_rw [hterm]
      rw [sum_nonTerminalToStateFin n idx (fun x ↦ if hx : x ∈ stateSpace n then
        marginalPredictiveTransition q y x p * w (lpColP n (idx.toEquiv ⟨x, hx⟩)) +
        marginalPredictiveTransition q y x (1 - p) * w (lpColD n (idx.toEquiv ⟨x, hx⟩)) else 0),
        sum_nonTerminalStateSpace]
      refine Finset.sum_eq_single t (fun s _ hne ↦ Finset.sum_eq_zero fun x hx ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_range.mpr ht) hnot)
      have hynot : y ∉ stateSpaceAt (s + 1) :=
        Finset.disjoint_left.mp (disjoint_stateSpaceAt (by omega)) hy
      split_ifs <;> simp [marginalPredictiveTransition_eq_zero_of_not_mem q hx hynot]
    dsimp only [wOcc]
    rw [dite_eq_left hys]
    have hr_def : r = idx.toEquiv ⟨y, hys⟩ := rfl
    rw [← hr_def]
    linarith
  have hsumAt : ∀ t ≤ n, ∑ x ∈ stateSpaceAt t, wOcc x = 0 := by
    intro t ht
    induction t with
    | zero => simp [stateSpaceAt_zero, h0]
    | succ t ih =>
      have htlt : t < n := by omega
      rw [Finset.sum_congr rfl (fun y hy ↦ hsucc htlt hy), Finset.sum_comm]
      have hinner : ∀ x ∈ stateSpaceAt t,
          (∑ y ∈ stateSpaceAt (t + 1),
            if hx : x ∈ stateSpace n then
              marginalPredictiveTransition q y x p * w (lpColP n (idx.toEquiv ⟨x, hx⟩)) +
              marginalPredictiveTransition q y x (1 - p) * w (lpColD n (idx.toEquiv ⟨x, hx⟩))
            else 0) = wOcc x := fun x hx ↦ by
        have hnt : x ∈ nonTerminalStateSpace n := by
          rw [mem_nonTerminalStateSpace]; rcases mem_stateSpaceAt.mp hx with ⟨h1, h2, h3⟩
          exact ⟨h1, h2, by omega⟩
        have hxs := mem_stateSpace_of_mem_nonTerminalStateSpace hnt
        have hlt := (idx.mem_nonTerminal_iff x hxs).mpr hnt
        simp only [hxs, ↓reduceDIte, Finset.sum_add_distrib, ← Finset.sum_mul,
          sum_marginalPredictiveTransition_eq_one hq htlt hx, one_mul, wOcc,
          stateRowOccupancy_def, hlt, ↓reduceIte]
      rw [Finset.sum_congr rfl hinner, ih (by omega)]
  have h1 : ∑ j : Fin (numLPCols n), w j = ∑ r : Fin (numStates n), stateRowOccupancy n w r := by
    rw [sum_fin_numLPCols]
    let emb : Fin (numNonTerminalStates n) ↪ Fin (numStates n) :=
      ⟨nonTerminalToStateFin n, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hsub : ∑ k : Fin (numNonTerminalStates n), w (lpColP n (nonTerminalToStateFin n k)) =
        ∑ r : Fin (numStates n), if r.val < numNonTerminalStates n then w (lpColP n r) else 0 := by
      have hmap : ∑ r : Fin (numStates n),
          (if r.val < numNonTerminalStates n then w (lpColP n r) else 0) =
          ∑ r ∈ Finset.univ.map emb,
            (if r.val < numNonTerminalStates n then w (lpColP n r) else 0) := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hrnot ↦ ?_
        have hrge : ¬ r.val < numNonTerminalStates n := fun hrlt ↦
          hrnot (Finset.mem_map.mpr ⟨⟨r.val, hrlt⟩, Finset.mem_univ _,
            Fin.ext (val_nonTerminalToStateFin n ⟨r.val, hrlt⟩)⟩)
        simp [hrge]
      rw [hmap, Finset.sum_map]
      exact Finset.sum_congr rfl fun k _ ↦ by
        have hemb : emb k = nonTerminalToStateFin n k := rfl; simp [hemb, k.isLt]
    rw [hsub, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [stateRowOccupancy_def]; split_ifs <;> ring
  have h2 : ∑ r : Fin (numStates n), stateRowOccupancy n w r =
      ∑ x ∈ stateSpace n, wOcc x := by
    rw [← sum_stateOf n idx wOcc]
    exact Finset.sum_congr rfl fun r _ ↦ by
      have hr := idx.stateOf_mem r
      dsimp only [wOcc]
      simp [hr, idx.toEquiv_stateOf]
  rw [h1, h2, sum_stateSpace]
  exact Finset.sum_eq_zero fun t ht ↦ hsumAt t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))

private lemma lpConservationMatrix_eq_zero_of_stateRowOccupancy_eq_zero {n : ℕ}
    {idx : StorageMap n} {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q) {p : ℝ}
    (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) {μ : Fin (numLPCols n) → ℝ}
    (hcons : lpConservationMatrix n idx q p *ᵥ μ = lpInitialVec n idx) (hμ : ∀ j, 0 ≤ μ j)
    {row : Fin (numStates n)} (hrow : ¬ 0 < stateRowOccupancy n μ row)
    {j : Fin (numLPCols n)} (hj : 0 < μ j) :
    lpConservationMatrix n idx q p row j = 0 := by
  have hocc_nonneg : 0 ≤ stateRowOccupancy n μ row := by
    rw [stateRowOccupancy_def]; split_ifs
    · exact add_nonneg (hμ _) (hμ _)
    · exact hμ _
  have hocc0 : stateRowOccupancy n μ row = 0 := le_antisymm (le_of_not_gt hrow) hocc_nonneg
  have hcons_row := congrFun hcons row
  rw [lpConservationMatrix_mulVec_apply, hocc0, zero_sub] at hcons_row
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hp1⟩
  have h1p_mem : 1 - p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hterm_nonneg : ∀ k : Fin (numNonTerminalStates n),
      0 ≤ lpTransitionMatrix n idx q p row k * μ (lpColP n (nonTerminalToStateFin n k)) +
        lpTransitionMatrix n idx q (1 - p) row k * μ (lpColD n (nonTerminalToStateFin n k)) :=
    fun k ↦ by
      have hxnt : idx.stateOf (nonTerminalToStateFin n k) ∈ nonTerminalStateSpace n :=
        (idx.stateOf_mem_nonTerminal_iff _).mpr (by rw [val_nonTerminalToStateFin]; exact k.isLt)
      rw [lpTransitionMatrix_apply, lpTransitionMatrix_apply]
      exact add_nonneg
        (mul_nonneg (marginalPredictiveTransition_nonneg hq hxnt _ hp_mem) (hμ _))
        (mul_nonneg (marginalPredictiveTransition_nonneg hq hxnt _ h1p_mem) (hμ _))
  have hsum_nonpos : ∑ k : Fin (numNonTerminalStates n),
      (lpTransitionMatrix n idx q p row k * μ (lpColP n (nonTerminalToStateFin n k)) +
       lpTransitionMatrix n idx q (1 - p) row k *
         μ (lpColD n (nonTerminalToStateFin n k))) ≤ 0 := by
    linarith [lpInitialVec_nonneg n idx row]
  have hsum_zero : ∑ k : Fin (numNonTerminalStates n),
      (lpTransitionMatrix n idx q p row k * μ (lpColP n (nonTerminalToStateFin n k)) +
       lpTransitionMatrix n idx q (1 - p) row k *
         μ (lpColD n (nonTerminalToStateFin n k))) = 0 :=
    le_antisymm hsum_nonpos (Finset.sum_nonneg fun k _ ↦ hterm_nonneg k)
  have hterm_zero : ∀ k : Fin (numNonTerminalStates n),
      lpTransitionMatrix n idx q p row k * μ (lpColP n (nonTerminalToStateFin n k)) +
      lpTransitionMatrix n idx q (1 - p) row k * μ (lpColD n (nonTerminalToStateFin n k)) = 0 :=
    fun k ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ ↦ hterm_nonneg k')).mp hsum_zero k
      (Finset.mem_univ k)
  rw [lpConservationMatrix_apply]
  by_cases h1 : j.val < numNonTerminalStates n
  · simp only [h1, ↓reduceDIte]
    let k : Fin (numNonTerminalStates n) := ⟨j.val, h1⟩
    have hxnt : idx.stateOf (nonTerminalToStateFin n k) ∈ nonTerminalStateSpace n :=
      (idx.stateOf_mem_nonTerminal_iff _).mpr (by rw [val_nonTerminalToStateFin]; exact k.isLt)
    have hp1_nonneg : 0 ≤ lpTransitionMatrix n idx q p row k * μ j := by
      rw [lpTransitionMatrix_apply]
      exact mul_nonneg (marginalPredictiveTransition_nonneg hq hxnt _ hp_mem) (hμ j)
    have hD_nonneg : 0 ≤ lpTransitionMatrix n idx q (1 - p) row k *
        μ (lpColD n (nonTerminalToStateFin n k)) := by
      rw [lpTransitionMatrix_apply]
      exact mul_nonneg (marginalPredictiveTransition_nonneg hq hxnt _ h1p_mem) (hμ _)
    have hP_zero : lpTransitionMatrix n idx q p row k * μ j = 0 := by
      have hk := hterm_zero k
      have hcol : lpColP n (nonTerminalToStateFin n k) = j :=
        Fin.ext (by rw [val_lpColP, val_nonTerminalToStateFin])
      rw [hcol] at hk
      linarith
    have htrans0 : lpTransitionMatrix n idx q p row k = 0 :=
      (mul_eq_zero.mp hP_zero).resolve_right (ne_of_gt hj)
    have hne : row.val ≠ j.val := by
      intro heq
      have hrlt : row.val < numNonTerminalStates n := by omega
      have hcol : lpColP n row = j := Fin.ext (by rw [val_lpColP, heq])
      rw [stateRowOccupancy_def, ite_eq_left hrlt, hcol] at hocc0
      linarith [hμ (lpColD n row)]
    change (if row.val = j.val then (1 : ℝ) else 0) - lpTransitionMatrix n idx q p row k = 0
    rw [ite_eq_right hne, htrans0, zero_sub, neg_zero]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : j.val < 2 * numNonTerminalStates n
    · simp only [h2, ↓reduceDIte]
      let k : Fin (numNonTerminalStates n) := ⟨j.val - numNonTerminalStates n, by omega⟩
      have hxnt : idx.stateOf (nonTerminalToStateFin n k) ∈ nonTerminalStateSpace n :=
        (idx.stateOf_mem_nonTerminal_iff _).mpr (by rw [val_nonTerminalToStateFin]; exact k.isLt)
      have hP_nonneg :
          0 ≤ lpTransitionMatrix n idx q p row k * μ (lpColP n (nonTerminalToStateFin n k)) := by
        rw [lpTransitionMatrix_apply]
        exact mul_nonneg (marginalPredictiveTransition_nonneg hq hxnt _ hp_mem) (hμ _)
      have hD_nonneg : 0 ≤ lpTransitionMatrix n idx q (1 - p) row k * μ j := by
        rw [lpTransitionMatrix_apply]
        exact mul_nonneg (marginalPredictiveTransition_nonneg hq hxnt _ h1p_mem) (hμ j)
      have hD_zero : lpTransitionMatrix n idx q (1 - p) row k * μ j = 0 := by
        have hk := hterm_zero k
        have hcol : lpColD n (nonTerminalToStateFin n k) = j := by
          apply Fin.ext
          rw [val_lpColD, val_nonTerminalToStateFin]
          dsimp only [k]; omega
        rw [hcol] at hk
        linarith
      have htrans0 : lpTransitionMatrix n idx q (1 - p) row k = 0 :=
        (mul_eq_zero.mp hD_zero).resolve_right (ne_of_gt hj)
      have hne : row.val ≠ j.val - numNonTerminalStates n := by
        intro heq
        have hrlt : row.val < numNonTerminalStates n := by omega
        have hcol : lpColD n row = j := by
          apply Fin.ext; rw [val_lpColD]; omega
        rw [stateRowOccupancy_def, ite_eq_left hrlt, hcol] at hocc0
        linarith [hμ (lpColP n row)]
      change (if row.val = j.val - numNonTerminalStates n then (1 : ℝ) else 0) -
        lpTransitionMatrix n idx q (1 - p) row k = 0
      rw [ite_eq_right hne, htrans0, zero_sub, neg_zero]
    · simp only [h2, ↓reduceDIte]
      have hne : row.val ≠ j.val - numNonTerminalStates n := by
        intro heq
        have hrge : ¬ row.val < numNonTerminalStates n := by omega
        have hcol : lpColD n row = j := by
          apply Fin.ext; rw [val_lpColD]; omega
        rw [stateRowOccupancy_def, ite_eq_right hrge, hcol] at hocc0
        linarith
      simp [hne]

private lemma card_lpSupport_eq_add {n : ℕ} {μ : Fin (numLPCols n) → ℝ} (hμ : ∀ j, 0 ≤ μ j) :
    (lpSupport n μ).card =
      (Finset.univ.filter (fun row : Fin (numStates n) ↦ 0 < stateRowOccupancy n μ row)).card +
      (Finset.univ.filter (fun k : Fin (numNonTerminalStates n) ↦
        0 < μ (lpColP n (nonTerminalToStateFin n k)) ∧
          0 < μ (lpColD n (nonTerminalToStateFin n k)))).card := by
  have hS : ((lpSupport n μ).card : ℝ) =
      ∑ j : Fin (numLPCols n), if 0 < μ j then (1 : ℝ) else 0 := by
    rw [lpSupport, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  have hR : ((Finset.univ.filter (fun row : Fin (numStates n) ↦
      0 < stateRowOccupancy n μ row)).card : ℝ) =
      ∑ row : Fin (numStates n), if 0 < stateRowOccupancy n μ row then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun row _ ↦ by split_ifs <;> simp
  have hRand : ((Finset.univ.filter (fun k : Fin (numNonTerminalStates n) ↦
      0 < μ (lpColP n (nonTerminalToStateFin n k)) ∧
        0 < μ (lpColD n (nonTerminalToStateFin n k)))).card : ℝ) =
      ∑ k : Fin (numNonTerminalStates n),
        if 0 < μ (lpColP n (nonTerminalToStateFin n k)) ∧
            0 < μ (lpColD n (nonTerminalToStateFin n k)) then
          (1 : ℝ)
        else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  have hEqR : ((lpSupport n μ).card : ℝ) =
      ((Finset.univ.filter (fun row : Fin (numStates n) ↦
        0 < stateRowOccupancy n μ row)).card : ℝ) +
      ((Finset.univ.filter (fun k : Fin (numNonTerminalStates n) ↦
        0 < μ (lpColP n (nonTerminalToStateFin n k)) ∧
          0 < μ (lpColD n (nonTerminalToStateFin n k)))).card : ℝ) := by
    rw [hS, sum_fin_numLPCols, hR, hRand]
    let fP : Fin (numStates n) → ℝ := fun row ↦
      if 0 < μ (lpColP n row) then 1 else 0
    let fBoth : Fin (numStates n) → ℝ := fun row ↦
      if 0 < μ (lpColP n row) ∧ 0 < μ (lpColD n row) then 1 else 0
    have hsplit_sum : ∀ g : Fin (numStates n) → ℝ,
        ∑ k : Fin (numNonTerminalStates n), g (nonTerminalToStateFin n k) =
          ∑ row : Fin (numStates n), if row.val < numNonTerminalStates n then g row else 0 := by
      intro g
      let emb : Fin (numNonTerminalStates n) ↪ Fin (numStates n) :=
        ⟨nonTerminalToStateFin n, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hemb_val : ∀ k : Fin (numNonTerminalStates n), (emb k).val = k.val := fun k ↦ by
        dsimp [emb]; exact val_nonTerminalToStateFin n k
      symm
      rw [show (∑ row : Fin (numStates n), if row.val < numNonTerminalStates n then g row else 0) =
          ∑ row ∈ Finset.univ.map emb,
            if row.val < numNonTerminalStates n then g row else 0 by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun row _ hnot ↦ ?_
        have hge : ¬ row.val < numNonTerminalStates n := fun hlt ↦
          hnot (Finset.mem_map.mpr ⟨⟨row.val, hlt⟩, Finset.mem_univ _,
            Fin.ext (hemb_val ⟨row.val, hlt⟩)⟩)
        simp [hge]]
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hlt : (emb k).val < numNonTerminalStates n := by
        rw [hemb_val k]; exact k.isLt
      have hemb_eq : emb k = nonTerminalToStateFin n k := rfl
      rw [ite_eq_left hlt, hemb_eq]
    rw [show (∑ k : Fin (numNonTerminalStates n),
        if 0 < μ (lpColP n (nonTerminalToStateFin n k)) then (1 : ℝ) else 0) =
        ∑ k : Fin (numNonTerminalStates n), fP (nonTerminalToStateFin n k) by rfl,
      hsplit_sum fP,
      show (∑ k : Fin (numNonTerminalStates n),
        if 0 < μ (lpColP n (nonTerminalToStateFin n k)) ∧
          0 < μ (lpColD n (nonTerminalToStateFin n k)) then (1 : ℝ) else 0) =
        ∑ k : Fin (numNonTerminalStates n), fBoth (nonTerminalToStateFin n k) by rfl,
      hsplit_sum fBoth, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun row _ ↦ ?_
    dsimp only [fP, fBoth]
    rw [stateRowOccupancy_def]
    have hP0 := hμ (lpColP n row)
    have hD0 := hμ (lpColD n row)
    by_cases hr : row.val < numNonTerminalStates n <;>
      by_cases hP : 0 < μ (lpColP n row) <;>
      by_cases hD : 0 < μ (lpColD n row) <;>
      simp [hr, hP, hD] <;> linarith
  exact_mod_cast hEqR

private lemma card_rand_le_card_constraints_of_min_support {C : Type*} (Cset : Finset C) (n : ℕ)
    (idx : StorageMap n) {p : ℝ} (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1)
    {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q) (r : ArmCounts → ℝ → ℝ)
    (r_tilde : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ) {μ : Fin (numLPCols n) → ℝ}
    (hμOpt : IsOptimalCMDP_LP Cset n idx q p r r_tilde Vc μ)
    (hmin : ∀ μ' : Fin (numLPCols n) → ℝ,
      IsOptimalCMDP_LP Cset n idx q p r r_tilde Vc μ' →
        (lpSupport n μ).card ≤ (lpSupport n μ').card) :
    (Finset.univ.filter (fun k : Fin (numNonTerminalStates n) ↦
      0 < μ (lpColP n (nonTerminalToStateFin n k)) ∧
        0 < μ (lpColD n (nonTerminalToStateFin n k)))).card ≤ Cset.card := by
  by_contra hnot
  have hlt : Cset.card < (Finset.univ.filter (fun k : Fin (numNonTerminalStates n) ↦
      0 < μ (lpColP n (nonTerminalToStateFin n k)) ∧
        0 < μ (lpColD n (nonTerminalToStateFin n k)))).card := Nat.lt_of_not_ge hnot
  let S := lpSupport n μ
  let R_occ : Finset (Fin (numStates n)) :=
    Finset.univ.filter (fun row ↦ 0 < stateRowOccupancy n μ row)
  have hcons := hμOpt.isFeasible.mulVec_eq
  have hle : ∀ c ∈ Cset, μ ⬝ᵥ lpRewardVec n idx p (r_tilde c) ≤ Vc c :=
    fun c hc ↦ hμOpt.isFeasible.constraint_le hc
  have hμ := hμOpt.isFeasible.nonneg
  let L : ({j // j ∈ S} → ℝ) →ₗ[ℝ] ({row // row ∈ R_occ} → ℝ) × ({c // c ∈ Cset} → ℝ) :=
    { toFun := fun v ↦
        (fun row ↦ ∑ j : {j // j ∈ S}, lpConservationMatrix n idx q p row.1 j.1 * v j,
         fun c ↦ ∑ j : {j // j ∈ S}, lpRewardVec n idx p (r_tilde c.1) j.1 * v j)
      map_add' := fun u v ↦ by
        ext <;> simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v ↦ by
        refine Prod.ext (funext fun row ↦ ?_) (funext fun c ↦ ?_)
        · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ (mul_left_comm a _ _).symm
        · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ (mul_left_comm a _ _).symm }
  have hdom : Module.finrank ℝ ({j // j ∈ S} → ℝ) = S.card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hcod : Module.finrank ℝ (({row // row ∈ R_occ} → ℝ) × ({c // c ∈ Cset} → ℝ)) =
      R_occ.card + Cset.card := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe]
  have hlt_fr : Module.finrank ℝ (({row // row ∈ R_occ} → ℝ) × ({c // c ∈ Cset} → ℝ)) <
      Module.finrank ℝ ({j // j ∈ S} → ℝ) := by
    rw [hcod, hdom, card_lpSupport_eq_add hμ]
    exact Nat.add_lt_add_left hlt R_occ.card
  obtain ⟨v, hv_ker, hv_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hlt_fr)
  rw [LinearMap.mem_ker] at hv_ker
  let w : Fin (numLPCols n) → ℝ := fun j ↦ if hj : j ∈ S then v ⟨j, hj⟩ else 0
  have hw_ne : w ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
    exact Function.ne_iff.mpr ⟨j.1, by simpa [w, j.2] using hj⟩
  have hw_supp : ∀ j, j ∉ S → w j = 0 := fun j hj ↦ by simp [w, hj]
  have hw_cons : lpConservationMatrix n idx q p *ᵥ w = 0 := by
    ext row
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    by_cases hrow : row ∈ R_occ
    · have hsub : ∑ j : Fin (numLPCols n), lpConservationMatrix n idx q p row j * w j =
          ∑ j ∈ S, lpConservationMatrix n idx q p row j * w j := by
        symm
        exact Finset.sum_subset (Finset.subset_univ S) fun j _ hjnot ↦ by
          rw [hw_supp j hjnot, mul_zero]
      rw [hsub, ← Finset.sum_coe_sort S]
      have h1 : L v = 0 := hv_ker
      have h1' := congrFun (congrArg Prod.fst h1) ⟨row, hrow⟩
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h1'
      have hcongr_w : ∀ j ∈ (Finset.univ : Finset {j // j ∈ S}),
          lpConservationMatrix n idx q p row j.1 * w j.1 =
            lpConservationMatrix n idx q p row j.1 * v j := fun j _ ↦ by
        simp [w, j.2]
      rw [Finset.sum_congr rfl hcongr_w]
      exact h1'
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j ∈ S
      · have hnotpos : ¬ 0 < stateRowOccupancy n μ row := by simpa [R_occ] using hrow
        rw [lpConservationMatrix_eq_zero_of_stateRowOccupancy_eq_zero hq hp12 hp1 hcons hμ
          hnotpos (mem_lpSupport_iff.mp hj), zero_mul]
      · rw [hw_supp j hj, mul_zero]
  have hw_constr : ∀ c ∈ Cset, w ⬝ᵥ lpRewardVec n idx p (r_tilde c) = 0 := by
    intro c hc
    rw [dotProduct]
    have hsub : ∑ j : Fin (numLPCols n), w j * lpRewardVec n idx p (r_tilde c) j =
        ∑ j ∈ S, lpRewardVec n idx p (r_tilde c) j * w j := by
      rw [show (∑ j : Fin (numLPCols n), w j * lpRewardVec n idx p (r_tilde c) j) =
          ∑ j : Fin (numLPCols n), lpRewardVec n idx p (r_tilde c) j * w j from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
      symm
      exact Finset.sum_subset (Finset.subset_univ S) fun j _ hjnot ↦ by
        rw [hw_supp j hjnot, mul_zero]
    rw [hsub, ← Finset.sum_coe_sort S]
    have h2 : L v = 0 := hv_ker
    have h2' := congrFun (congrArg Prod.snd h2) ⟨c, hc⟩
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h2'
    have hcongr_w : ∀ j ∈ (Finset.univ : Finset {j // j ∈ S}),
        lpRewardVec n idx p (r_tilde c) j.1 * w j.1 =
          lpRewardVec n idx p (r_tilde c) j.1 * v j := fun j _ ↦ by
      simp [w, j.2]
    rw [Finset.sum_congr rfl hcongr_w]
    exact h2'
  let d : Fin (numLPCols n) → ℝ := if 0 ≤ w ⬝ᵥ lpRewardVec n idx p r then w else -w
  have hd_obj : 0 ≤ d ⬝ᵥ lpRewardVec n idx p r := by
    dsimp only [d]; split_ifs with h
    · exact h
    · rw [neg_dotProduct]; linarith
  have hd_cons : lpConservationMatrix n idx q p *ᵥ d = 0 := by
    dsimp only [d]; split_ifs
    · exact hw_cons
    · rw [Matrix.mulVec_neg, hw_cons, neg_zero]
  have hd_constr : ∀ c ∈ Cset, d ⬝ᵥ lpRewardVec n idx p (r_tilde c) = 0 := by
    intro c hc; dsimp only [d]; split_ifs
    · exact hw_constr c hc
    · rw [neg_dotProduct, hw_constr c hc, neg_zero]
  have hd_ne : d ≠ 0 := by
    dsimp only [d]; split_ifs
    · exact hw_ne
    · exact neg_ne_zero.mpr hw_ne
  have hd_supp : ∀ j, j ∉ S → d j = 0 := by
    intro j hj; dsimp only [d]; split_ifs
    · exact hw_supp j hj
    · simp [hw_supp j hj]
  have hd_sum : ∑ j : Fin (numLPCols n), d j = 0 :=
    sum_lpCols_eq_zero_of_mulVec_eq_zero n idx hq hd_cons
  let negSet : Finset (Fin (numLPCols n)) := Finset.univ.filter (fun j ↦ d j < 0)
  have hneg_ne : negSet.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hd_nonneg : ∀ j : Fin (numLPCols n), 0 ≤ d j := fun j ↦ by
      by_contra hltj
      have hjmem : j ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hltj⟩
      rw [hEmpty] at hjmem
      exact Finset.notMem_empty j hjmem
    have hd_zero : ∀ j : Fin (numLPCols n), d j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hd_nonneg k)).mp hd_sum j (Finset.mem_univ j)
    exact hd_ne (funext hd_zero)
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ :=
    Finset.exists_min_image negSet (fun j ↦ μ j / (-d j)) hneg_ne
  let ε : ℝ := μ j₀ / (-d j₀)
  have hj₀_lt : d j₀ < 0 := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_in_S : j₀ ∈ S := by
    by_contra hnotS
    have h0 := hd_supp j₀ hnotS
    linarith
  have hε_pos : 0 < ε := div_pos (mem_lpSupport_iff.mp hj₀_in_S) (by linarith)
  let μ' : Fin (numLPCols n) → ℝ := fun j ↦ μ j + ε * d j
  have hμ'_cons : lpConservationMatrix n idx q p *ᵥ μ' = lpInitialVec n idx := by
    have hμ'_eq : μ' = μ + ε • d := funext fun j ↦ rfl
    rw [hμ'_eq, Matrix.mulVec_add, Matrix.mulVec_smul, hcons, hd_cons, smul_zero, add_zero]
  have hμ'_constr : ∀ c ∈ Cset, μ' ⬝ᵥ lpRewardVec n idx p (r_tilde c) ≤ Vc c := by
    intro c hc
    have hμ'_eq : μ' = μ + ε • d := funext fun j ↦ rfl
    rw [hμ'_eq, add_dotProduct, smul_dotProduct, hd_constr c hc, smul_zero, add_zero]
    exact hle c hc
  have hμ'_nonneg : ∀ j : Fin (numLPCols n), 0 ≤ μ' j := fun j ↦ by
    dsimp only [μ']
    by_cases hj : d j < 0
    · have hjmem : j ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have hle_j : ε ≤ μ j / (-d j) := hj₀_min j hjmem
      have hneg_pos : 0 < -d j := by linarith
      have hmul := (le_div_iff₀ hneg_pos).mp hle_j
      linarith
    · have hd0 : 0 ≤ d j := le_of_not_gt hj
      exact add_nonneg (hμ j) (mul_nonneg (le_of_lt hε_pos) hd0)
  have hμ'_feas : IsFeasibleCMDP_LP Cset n idx q p r_tilde Vc μ' :=
    (isFeasibleCMDP_LP_def ..).mpr ⟨hμ'_cons, hμ'_constr, hμ'_nonneg⟩
  have hμ'_obj : μ ⬝ᵥ lpRewardVec n idx p r ≤ μ' ⬝ᵥ lpRewardVec n idx p r := by
    have hμ'_eq : μ' = μ + ε • d := funext fun j ↦ rfl
    rw [hμ'_eq, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith [mul_nonneg (le_of_lt hε_pos) hd_obj]
  have hμ'_opt : IsOptimalCMDP_LP Cset n idx q p r r_tilde Vc μ' :=
    (isOptimalCMDP_LP_def ..).mpr ⟨hμ'_feas, fun μ'' hμ'' ↦
      (hμOpt.dotProduct_ge hμ'').trans hμ'_obj⟩
  have hsub : lpSupport n μ' ⊆ S := by
    intro j hj
    rw [mem_lpSupport_iff] at hj
    by_contra hnotS
    have hμ0 : μ j = 0 := le_antisymm (le_of_not_gt (by simpa [S, mem_lpSupport_iff] using hnotS))
      (hμ j)
    have hd0 : d j = 0 := hd_supp j hnotS
    dsimp only [μ'] at hj
    rw [hμ0, hd0] at hj
    linarith
  have hj₀_not_S' : j₀ ∉ lpSupport n μ' := by
    rw [mem_lpSupport_iff]
    have hne0 : d j₀ ≠ 0 := ne_of_lt hj₀_lt
    have hμ'_j0 : μ' j₀ = 0 := by
      dsimp only [μ', ε]
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hne0, add_neg_cancel]
    rw [hμ'_j0]
    exact lt_irrefl 0
  have hssub : lpSupport n μ' ⊂ S :=
    Finset.ssubset_iff_of_subset hsub |>.mpr ⟨j₀, hj₀_in_S, hj₀_not_S'⟩
  have hcard_lt : (lpSupport n μ').card < S.card := Finset.card_lt_card hssub
  exact absurd (hmin μ' hμ'_opt) (not_le_of_gt hcard_lt)

/-- Theorem 6 (Part 2, marginal-likelihood form): every feasible multi-prior CMDP satisfying
$q(\boldsymbol{x}) = 0 \implies q_c(\boldsymbol{x}) = 0$ admits an optimal Markov policy
`πStar` that takes randomized values outside $\{1 - p, p\}$ only on non-terminal states and at
no more than $|\mathcal{C}|$ states in total. -/
theorem exists_optimal_markovPolicy_card_randomized_le {C : Type*} (Cset : Finset C) (n : ℕ)
    {p : ℝ} (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1)
    {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r)
    {qc : C → ArmCounts → ℝ} (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c))
    {Vc : C → ℝ} (hfeas : ∃ π : MarkovPolicy, IsFeasibleCMDP Cset n p qc rc Vc π) :
    ∃ πStar : MarkovPolicy,
      IsOptimalCMDP Cset n p q r qc rc Vc πStar ∧
      (∀ x : ArmCounts, πStar x ≠ 1 - p ∧ πStar x ≠ p → x ∈ nonTerminalStateSpace n) ∧
      ((nonTerminalStateSpace n).filter (fun x ↦ πStar x ≠ 1 - p ∧ πStar x ≠ p)).card ≤
        Cset.card ∧
      Set.ncard {x : ArmCounts | πStar x ≠ 1 - p ∧ πStar x ≠ p} ≤ Cset.card := by
  classical
  let idx := canonicalStorageMap n
  let r_tilde : C → ArmCounts → ℝ → ℝ := fun c ↦ transformedReward q (qc c) (rc c)
  obtain ⟨μ₀, hμ₀⟩ := exists_isOptimalCMDP_LP_of_feasible Cset n idx hp1 hq r habs hrc hfeas
  have hEx : ∃ k : ℕ, ∃ μ : Fin (numLPCols n) → ℝ,
      IsOptimalCMDP_LP Cset n idx q p r r_tilde Vc μ ∧ (lpSupport n μ).card = k :=
    ⟨(lpSupport n μ₀).card, μ₀, hμ₀, rfl⟩
  let kMin := Nat.find hEx
  obtain ⟨μ, hμOpt, hkMin⟩ := Nat.find_spec hEx
  have hmin : ∀ μ' : Fin (numLPCols n) → ℝ,
      IsOptimalCMDP_LP Cset n idx q p r r_tilde Vc μ' →
        (lpSupport n μ).card ≤ (lpSupport n μ').card := by
    intro μ' hμ'
    by_contra hlt
    have hlt' : (lpSupport n μ').card < kMin := by
      dsimp only [kMin]; rw [← hkMin]; exact lt_of_not_ge hlt
    exact Nat.find_min hEx hlt' ⟨μ', hμ', rfl⟩
  have hcons := hμOpt.isFeasible.mulVec_eq
  have hle : ∀ c ∈ Cset, μ ⬝ᵥ lpRewardVec n idx p (r_tilde c) ≤ Vc c :=
    fun c hc ↦ hμOpt.isFeasible.constraint_le hc
  have hμ := hμOpt.isFeasible.nonneg
  let πStar : MarkovPolicy := fun x ↦
    if hx : x ∈ nonTerminalStateSpace n then
      let row := idx.toEquiv ⟨x, mem_stateSpace_of_mem_nonTerminalStateSpace hx⟩
      if 0 < μ (lpColP n row) + μ (lpColD n row) then
        (p * μ (lpColP n row) + (1 - p) * μ (lpColD n row)) /
          (μ (lpColP n row) + μ (lpColD n row))
      else p
    else p
  have hπStar_adm : IsAdmissiblePolicy p πStar := by
    rw [isAdmissiblePolicy_iff]
    intro x
    dsimp only [πStar]
    split_ifs with hx hpos
    · have h1 := hμ (lpColP n (idx.toEquiv ⟨x, mem_stateSpace_of_mem_nonTerminalStateSpace hx⟩))
      have h2 := hμ (lpColD n (idx.toEquiv ⟨x, mem_stateSpace_of_mem_nonTerminalStateSpace hx⟩))
      exact ⟨(le_div_iff₀ hpos).mpr (by nlinarith), (div_le_iff₀ hpos).mpr (by nlinarith)⟩
    · exact ⟨by linarith, le_rfl⟩
    · exact ⟨by linarith, le_rfl⟩
  have hagree : ∀ (x : ArmCounts) (hx : x ∈ nonTerminalStateSpace n),
      let row := idx.toEquiv ⟨x, mem_stateSpace_of_mem_nonTerminalStateSpace hx⟩
      0 < μ (lpColP n row) + μ (lpColD n row) →
        πStar x = (p * μ (lpColP n row) + (1 - p) * μ (lpColD n row)) /
          (μ (lpColP n row) + μ (lpColD n row)) := by
    intro x hx row hpos
    dsimp only [πStar]
    rw [dite_eq_left hx, ite_eq_left hpos]
  have hπStar_feas : IsFeasibleCMDP Cset n p qc rc Vc πStar := by
    refine (isFeasibleCMDP_def ..).mpr ⟨hπStar_adm, fun c hc ↦ ?_⟩
    rw [expectedTotalReward_eq_transformedReward (isMarginalLikelihood_def n q |>.mp hq).2.1
      (habs c hc) (rc c) πStar,
      expectedTotalReward_eq_dotProduct_of_agree idx hq hcons hμ
        ((hrc c hc).transformedReward q (qc c)) hagree]
    exact hle c hc
  have hπStar_opt : IsOptimalCMDP Cset n p q r qc rc Vc πStar := by
    refine (isOptimalCMDP_def ..).mpr ⟨hπStar_feas, fun π' hπ' ↦ ?_⟩
    have hLP' := isFeasibleCMDP_LP_policyOccupancy Cset n idx hp1 hq habs hrc hπ'
    have hπ'_adm := (isFeasibleCMDP_def ..).mp hπ' |>.1
    rw [← policyOccupancy_dotProduct_lpRewardVec n idx q p hr hπ'_adm,
      expectedTotalReward_eq_dotProduct_of_agree idx hq hcons hμ hr hagree]
    exact hμOpt.dotProduct_ge hLP'
  have hsupp_nt : ∀ x : ArmCounts,
      πStar x ≠ 1 - p ∧ πStar x ≠ p → x ∈ nonTerminalStateSpace n := by
    intro x ⟨_, hnep⟩
    by_contra hnot
    apply hnep
    dsimp only [πStar]
    simp [hnot]
  have hboth_pos : ∀ {x : ArmCounts}, πStar x ≠ 1 - p ∧ πStar x ≠ p →
      ∃ hx : x ∈ nonTerminalStateSpace n,
        let row := idx.toEquiv ⟨x, mem_stateSpace_of_mem_nonTerminalStateSpace hx⟩
        0 < μ (lpColP n row) ∧ 0 < μ (lpColD n row) := by
    intro x hrand
    have hx := hsupp_nt x hrand
    refine ⟨hx, ?_⟩
    let row := idx.toEquiv ⟨x, mem_stateSpace_of_mem_nonTerminalStateSpace hx⟩
    have hpos : 0 < μ (lpColP n row) + μ (lpColD n row) := by
      by_contra hnot
      apply hrand.2
      dsimp only [πStar]
      rw [dite_eq_left hx, ite_eq_right hnot]
    have hπeq : πStar x = (p * μ (lpColP n row) + (1 - p) * μ (lpColD n row)) /
        (μ (lpColP n row) + μ (lpColD n row)) := hagree x hx hpos
    have hPpos : 0 < μ (lpColP n row) := by
      by_contra hPnot
      have hP0 : μ (lpColP n row) = 0 := le_antisymm (le_of_not_gt hPnot) (hμ _)
      have hDpos : 0 < μ (lpColD n row) := by linarith
      apply hrand.1
      rw [hπeq, hP0, mul_zero, zero_add, zero_add, mul_div_cancel_right₀ _ (ne_of_gt hDpos)]
    have hDpos : 0 < μ (lpColD n row) := by
      by_contra hDnot
      have hD0 : μ (lpColD n row) = 0 := le_antisymm (le_of_not_gt hDnot) (hμ _)
      apply hrand.2
      rw [hπeq, hD0, mul_zero, add_zero, add_zero, mul_div_cancel_right₀ _ (ne_of_gt hPpos)]
    exact ⟨hPpos, hDpos⟩
  let randStates := (nonTerminalStateSpace n).filter (fun x ↦ πStar x ≠ 1 - p ∧ πStar x ≠ p)
  let R_rand := Finset.univ.filter (fun k : Fin (numNonTerminalStates n) ↦
    0 < μ (lpColP n (nonTerminalToStateFin n k)) ∧
      0 < μ (lpColD n (nonTerminalToStateFin n k)))
  have hcard_le_rand : randStates.card ≤ R_rand.card := by
    by_cases hn0 : n = 0
    · subst hn0
      have hEmpty : nonTerminalStateSpace 0 = ∅ := by
        ext x; simp [mem_nonTerminalStateSpace]
      simp [randStates, hEmpty]
    · have h0_mem : initialCounts ∈ nonTerminalStateSpace n := by
        rw [mem_nonTerminalStateSpace, initialCounts_sC, initialCounts_sD,
          initialCounts_nC, initialCounts_nD]
        exact ⟨le_rfl, le_rfl, Nat.pos_of_ne_zero hn0⟩
      have hnum_pos : 0 < numNonTerminalStates n := by
        rw [numNonTerminalStates_def]
        exact Finset.card_pos.mpr ⟨initialCounts, h0_mem⟩
      refine Finset.card_le_card_of_injOn
        (fun x ↦ if hx : x ∈ nonTerminalStateSpace n then
          ⟨(idx.toEquiv ⟨x, mem_stateSpace_of_mem_nonTerminalStateSpace hx⟩).val,
            (idx.mem_nonTerminal_iff x _).mpr hx⟩
        else ⟨0, hnum_pos⟩) ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxnt, hrand⟩
        obtain ⟨_, hP, hD⟩ := hboth_pos hrand
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only
        rw [dite_eq_left hxnt]
        have hrow_eq : nonTerminalToStateFin n
            ⟨(idx.toEquiv ⟨x, mem_stateSpace_of_mem_nonTerminalStateSpace hxnt⟩).val,
              (idx.mem_nonTerminal_iff x _).mpr hxnt⟩ =
            idx.toEquiv ⟨x, mem_stateSpace_of_mem_nonTerminalStateSpace hxnt⟩ := by
          apply Fin.ext; rw [val_nonTerminalToStateFin]
        rw [hrow_eq]
        exact ⟨hP, hD⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        have hx₁nt := (Finset.mem_filter.mp hx₁).1
        have hx₂nt := (Finset.mem_filter.mp hx₂).1
        dsimp only at heq
        rw [dite_eq_left hx₁nt, dite_eq_left hx₂nt] at heq
        have hval_nat : (idx.toEquiv ⟨x₁, mem_stateSpace_of_mem_nonTerminalStateSpace hx₁nt⟩).val =
            (idx.toEquiv ⟨x₂, mem_stateSpace_of_mem_nonTerminalStateSpace hx₂nt⟩).val :=
          congrArg (Fin.val : Fin (numNonTerminalStates n) → ℕ) heq
        have hval : idx.toEquiv ⟨x₁, mem_stateSpace_of_mem_nonTerminalStateSpace hx₁nt⟩ =
            idx.toEquiv ⟨x₂, mem_stateSpace_of_mem_nonTerminalStateSpace hx₂nt⟩ :=
          Fin.ext hval_nat
        exact congrArg Subtype.val (idx.toEquiv.injective hval)
  have hcard_rand_le := card_rand_le_card_constraints_of_min_support Cset n idx hp12 hp1 hq r
    r_tilde Vc hμOpt hmin
  have hcard_le : randStates.card ≤ Cset.card := hcard_le_rand.trans hcard_rand_le
  have hset_eq : {x : ArmCounts | πStar x ≠ 1 - p ∧ πStar x ≠ p} =
      (randStates : Set ArmCounts) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, randStates, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨hsupp_nt x h, h⟩, fun ⟨_, h⟩ ↦ h⟩
  refine ⟨πStar, hπStar_opt, hsupp_nt, hcard_le, ?_⟩
  rw [hset_eq, Set.ncard_coe_finset]
  exact hcard_le

/-- Theorem 6 (Part 2, measure-level form): every feasible measure-level multi-prior CMDP
satisfying absolute continuity on $\mathcal{X}$ admits an optimal Markov policy randomizing
strictly inside $(1 - p, p)$ only on non-terminal states and at no more than $|\mathcal{C}|$
states. -/
theorem exists_isOptimalMeasureCMDP_card_randomized_le {C : Type*} (Cset : Finset C) (n : ℕ)
    {p : ℝ} (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1)
    {μ : MeasureTheory.Measure Param} [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : ∀ᵐ θ ∂μ, IsArmProb θ) {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r)
    {μc : C → MeasureTheory.Measure Param}
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n,
      priorMarginalLikelihood μ x = 0 → priorMarginalLikelihood (μc c) x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c))
    {Vc : C → ℝ} (hfeas : ∃ π : MarkovPolicy, IsFeasibleMeasureCMDP Cset n p μc rc Vc π) :
    ∃ πStar : MarkovPolicy,
      IsOptimalMeasureCMDP Cset n p μ r μc rc Vc πStar ∧
      (∀ x : ArmCounts, πStar x ≠ 1 - p ∧ πStar x ≠ p → x ∈ nonTerminalStateSpace n) ∧
      ((nonTerminalStateSpace n).filter (fun x ↦ πStar x ≠ 1 - p ∧ πStar x ≠ p)).card ≤
        Cset.card ∧
      Set.ncard {x : ArmCounts | πStar x ≠ 1 - p ∧ πStar x ≠ p} ≤ Cset.card := by
  have hq := isMarginalLikelihood_priorMarginalLikelihood n μ hμ
  have hfeas' : ∃ π : MarkovPolicy,
      IsFeasibleCMDP Cset n p (fun c ↦ priorMarginalLikelihood (μc c)) rc Vc π := by
    rcases hfeas with ⟨π, hπ⟩
    exact ⟨π, (isFeasibleMeasureCMDP_iff_isFeasibleCMDP Cset n p μc rc Vc π).mp hπ⟩
  obtain ⟨πStar, hopt, hsupp, hcard, hncard⟩ :=
    exists_optimal_markovPolicy_card_randomized_le Cset n hp12 hp1 hq hr habs hrc hfeas'
  exact ⟨πStar, (isOptimalMeasureCMDP_iff_isOptimalCMDP Cset n p μ r μc rc Vc πStar).mpr hopt,
    hsupp, hcard, hncard⟩

/-- Empty-constraint determinism corollary of Theorem 6: when $\mathcal{C} = \emptyset$, there
exists an optimal Markov policy taking only boundary actions $\{1 - p, p\}$ at every state. -/
theorem exists_optimal_deterministic_of_empty_constraints {C : Type*} (Cset : Finset C)
    (hC : Cset = ∅) (n : ℕ) {p : ℝ} (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1)
    {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q) {r : ArmCounts → ℝ → ℝ}
    (hr : IsActionAffine n r) (qc : C → ArmCounts → ℝ) (rc : C → ArmCounts → ℝ → ℝ)
    (Vc : C → ℝ) :
    ∃ πStar : MarkovPolicy,
      IsOptimalCMDP Cset n p q r qc rc Vc πStar ∧
      ∀ x : ArmCounts, πStar x = 1 - p ∨ πStar x = p := by
  subst hC
  have habs : ∀ c ∈ (∅ : Finset C), ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0 :=
    fun _ hc ↦ absurd hc (Finset.notMem_empty _)
  have hrc : ∀ c ∈ (∅ : Finset C), IsActionAffine n (rc c) :=
    fun _ hc ↦ absurd hc (Finset.notMem_empty _)
  have hfeas : ∃ π : MarkovPolicy, IsFeasibleCMDP (∅ : Finset C) n p qc rc Vc π :=
    ⟨equalRandomizationPolicy, (isFeasibleCMDP_def ..).mpr
      ⟨isAdmissiblePolicy_equalRandomizationPolicy hp12,
        fun _ hc ↦ absurd hc (Finset.notMem_empty _)⟩⟩
  obtain ⟨πStar, hopt, hsupp, hcard, _⟩ :=
    exists_optimal_markovPolicy_card_randomized_le (∅ : Finset C) n hp12 hp1 hq hr habs hrc hfeas
  refine ⟨πStar, hopt, fun x ↦ ?_⟩
  by_contra hnot
  rw [not_or] at hnot
  have hxnt : x ∈ nonTerminalStateSpace n := hsupp x hnot
  have hmem : x ∈ (nonTerminalStateSpace n).filter (fun x ↦ πStar x ≠ 1 - p ∧ πStar x ≠ p) :=
    Finset.mem_filter.mpr ⟨hxnt, hnot⟩
  have hpos : 0 < ((nonTerminalStateSpace n).filter
      (fun x ↦ πStar x ≠ 1 - p ∧ πStar x ≠ p)).card :=
    Finset.card_pos.mpr ⟨x, hmem⟩
  simp only [Finset.card_empty] at hcard
  omega

/-- Beta-prior witness at $n = 1, p = 1$ (Section 3.2 remark): under an informative Beta prior
favoring the control arm ($\tilde{s}_{\mathrm{C},0} = 2, \tilde{f}_{\mathrm{C},0} = 1$,
$\tilde{s}_{\mathrm{D},0} = 1, \tilde{f}_{\mathrm{D},0} = 2$) and a constraint bounding expected
control allocations under the uniform prior by $1/2$, every optimal CMDP policy is strictly
randomized at $\boldsymbol{X}_0$ ($0 < \pi^*(\boldsymbol{X}_0) < 1$), whereas every unconstrained
optimal policy allocates deterministically to control ($\pi^*(\boldsymbol{X}_0) = 1$). -/
theorem exists_p_one_optimal_strictly_randomized :
    ∃ (Cset : Finset Unit) (prior : BetaPrior) (μc : Unit → MeasureTheory.Measure Param)
      (rc : Unit → ArmCounts → ℝ → ℝ) (Vc : Unit → ℝ),
      IsPosBetaPrior prior ∧
      (∀ c ∈ Cset, MeasureTheory.IsProbabilityMeasure (μc c)) ∧
      (∀ c ∈ Cset, ∀ᵐ θ ∂(μc c), IsArmProb θ) ∧
      (∀ c ∈ Cset, ∀ x ∈ stateSpace 1,
        priorMarginalLikelihood (betaPriorMeasure prior) x = 0 →
          priorMarginalLikelihood (μc c) x = 0) ∧
      (∀ c ∈ Cset, IsActionAffine 1 (rc c)) ∧
      (∃ π : MarkovPolicy,
        IsOptimalMeasureCMDP Cset 1 1 (betaPriorMeasure prior)
          (posteriorMeanReward 1 prior) μc rc Vc π) ∧
      (∀ πStar : MarkovPolicy,
        IsOptimalMeasureCMDP Cset 1 1 (betaPriorMeasure prior)
          (posteriorMeanReward 1 prior) μc rc Vc πStar →
          0 < πStar initialCounts ∧ πStar initialCounts < 1) ∧
      (∀ πUnc : MarkovPolicy,
        IsOptimalMeasureCMDP (∅ : Finset Unit) 1 1 (betaPriorMeasure prior)
          (posteriorMeanReward 1 prior) μc rc Vc πUnc →
          πUnc initialCounts = 1) := by
  let prior : BetaPrior :=
    ⟨fun a ↦ match a with | .C => 2 | .D => 1,
     fun a ↦ match a with | .C => 1 | .D => 2⟩
  let μc : Unit → MeasureTheory.Measure Param := fun _ ↦ betaPriorMeasure uniformBetaPrior
  let rc : Unit → ArmCounts → ℝ → ℝ := fun _ x _ ↦ if x ∈ stateSpaceAt 1 then (x.nC : ℝ) else 0
  let Vc : Unit → ℝ := fun _ ↦ 1 / 2
  have hprior : IsPosBetaPrior prior := by
    rw [isPosBetaPrior_iff]; norm_num [prior]
  have _ : MeasureTheory.IsProbabilityMeasure (betaPriorMeasure prior) :=
    isProbabilityMeasure_betaPriorMeasure hprior
  have _ : MeasureTheory.IsProbabilityMeasure (betaPriorMeasure uniformBetaPrior) :=
    isProbabilityMeasure_betaPriorMeasure isPosBetaPrior_uniformBetaPrior
  have hrc : ∀ c ∈ ({()} : Finset Unit), IsActionAffine 1 (rc c) := fun _ _ ↦ by
    rw [isActionAffine_def]
    exact ⟨fun x ↦ ⟨0, if x ∈ stateSpaceAt 1 then (x.nC : ℝ) else 0, fun _ ↦ by simp [rc]⟩,
      fun _ _ _ _ ↦ rfl⟩
  have hobj_eq : ∀ π : MarkovPolicy,
      priorExpectedTotalReward 1 (betaPriorMeasure prior) (posteriorMeanReward 1 prior) π =
        (1 / 3 : ℝ) * π initialCounts + 1 / 3 := by
    intro π
    rw [priorExpectedTotalReward_def, Finset.sum_range_succ, Finset.sum_range_one,
      stateSpaceAt_zero, Finset.sum_singleton]
    have h1 : ∑ x ∈ stateSpaceAt 1,
        priorStateProb (betaPriorMeasure prior) π 1 x *
          posteriorMeanReward 1 prior x (π x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [posteriorMeanReward_of_mem_stateSpaceAt_self prior hx, mul_zero]
    rw [h1, add_zero, priorStateProb_zero]
    simp only [↓reduceIte, one_mul]
    rw [posteriorMeanReward_of_lt prior (by simp [ArmCounts.totalAllocations_def])]
    have hpC : posteriorSuccessProb prior initialCounts .C = 2 / 3 := by
      rw [posteriorSuccessProb_def, posteriorSuccesses_initialCounts,
        posteriorTrials_initialCounts]
      norm_num [prior]
    have hpD : posteriorSuccessProb prior initialCounts .D = 1 / 3 := by
      rw [posteriorSuccessProb_def, posteriorSuccesses_initialCounts,
        posteriorTrials_initialCounts]
      norm_num [prior]
    rw [hpC, hpD]; ring
  have hcon_eq : ∀ π : MarkovPolicy,
      priorExpectedTotalReward 1 (μc ()) (rc ()) π = π initialCounts := by
    intro π
    rw [priorExpectedTotalReward_eq_expectedTotalReward,
      expectedTotalReward_def, Finset.sum_range_succ, Finset.sum_range_one,
      stateSpaceAt_zero, Finset.sum_singleton]
    have h0_not : initialCounts ∉ stateSpaceAt 1 := by
      rw [mem_stateSpaceAt]; simp
    simp only [rc, h0_not, ↓reduceIte, mul_zero, zero_add]
    let qu := priorMarginalLikelihood (betaPriorMeasure uniformBetaPrior)
    have hqu : IsMarginalLikelihood 1 qu :=
      isMarginalLikelihood_priorMarginalLikelihood 1 (betaPriorMeasure uniformBetaPrior)
        (ae_isArmProb_betaPriorMeasure uniformBetaPrior)
    have hqC : qu (deltaSuccess .C) + qu (deltaFailure .C) = 1 := by
      have hnt : initialCounts ∈ nonTerminalStateSpace 1 := by
        rw [mem_nonTerminalStateSpace]; simp
      have hcons := (isMarginalLikelihood_def 1 qu |>.mp hqu).2.2 initialCounts hnt .C
      rw [initialCounts_add, initialCounts_add, (isMarginalLikelihood_def 1 qu |>.mp hqu).1]
        at hcons
      exact hcons
    have hpwSC : pathWeight π 1 (deltaSuccess .C) = π initialCounts := by
      rw [pathWeight_succ, stateSpaceAt_zero, Finset.sum_singleton, pathWeight_zero,
        ite_eq_left rfl, sum_arm, actionAllocationProb_C, actionAllocationProb_D]
      have h1 : deltaSuccess .C = initialCounts + deltaSuccess .C := (initialCounts_add _).symm
      have h3 : deltaSuccess .C ≠ initialCounts + deltaSuccess .D := by
        rw [initialCounts_add]; intro h; have := congrArg ArmCounts.nC h; simp at this
      have h4 : deltaSuccess .C ≠ initialCounts + deltaFailure .D := by
        rw [initialCounts_add]; intro h; have := congrArg ArmCounts.nC h; simp at this
      rw [ite_eq_left (Or.inl h1), ite_eq_right (not_or.mpr ⟨h3, h4⟩), one_mul, add_zero]
    have hpwFC : pathWeight π 1 (deltaFailure .C) = π initialCounts := by
      rw [pathWeight_succ, stateSpaceAt_zero, Finset.sum_singleton, pathWeight_zero,
        ite_eq_left rfl, sum_arm, actionAllocationProb_C, actionAllocationProb_D]
      have h1 : deltaFailure .C = initialCounts + deltaFailure .C := (initialCounts_add _).symm
      have h3 : deltaFailure .C ≠ initialCounts + deltaSuccess .D := by
        rw [initialCounts_add]; intro h; have := congrArg ArmCounts.nC h; simp at this
      have h4 : deltaFailure .C ≠ initialCounts + deltaFailure .D := by
        rw [initialCounts_add]; intro h; have := congrArg ArmCounts.nC h; simp at this
      rw [ite_eq_left (Or.inr h1), ite_eq_right (not_or.mpr ⟨h3, h4⟩), one_mul, add_zero]
    have hsplit : ∀ x ∈ stateSpaceAt 1,
        pathWeight π 1 x * qu x * (if x ∈ stateSpaceAt 1 then (x.nC : ℝ) else 0) =
          (if x = deltaSuccess .C then π initialCounts * qu (deltaSuccess .C) else 0) +
          (if x = deltaFailure .C then π initialCounts * qu (deltaFailure .C) else 0) := by
      intro x hx
      rw [ite_eq_left hx]
      rcases mem_stateSpaceAt.mp hx with ⟨hsC, hsD, hn⟩
      by_cases hxSC : x = deltaSuccess .C
      · subst hxSC
        have hne : deltaSuccess .C ≠ deltaFailure .C := deltaSuccess_ne_deltaFailure .C
        have hnC : (deltaSuccess .C).nC = 1 := by simp
        rw [ite_eq_left rfl, ite_eq_right hne, add_zero, hpwSC, hnC, Nat.cast_one, mul_one]
      · by_cases hxFC : x = deltaFailure .C
        · subst hxFC
          have hnC : (deltaFailure .C).nC = 1 := by simp
          rw [ite_eq_right hxSC, ite_eq_left rfl, zero_add, hpwFC, hnC, Nat.cast_one, mul_one]
        · have hnC0 : x.nC = 0 := by
            by_contra hnCpos
            have hnC1 : x.nC = 1 := by omega
            have hsC_cases : x.sC = 0 ∨ x.sC = 1 := by omega
            have hnD0 : x.nD = 0 := by omega
            have hsD0 : x.sD = 0 := by omega
            rcases hsC_cases with hsC0 | hsC1
            · exact hxFC (by ext <;> simp [hsC0, hsD0, hnC1, hnD0])
            · exact hxSC (by ext <;> simp [hsC1, hsD0, hnC1, hnD0])
          rw [ite_eq_right hxSC, ite_eq_right hxFC, add_zero, hnC0, Nat.cast_zero, mul_zero]
    have hmSC : deltaSuccess .C ∈ stateSpaceAt 1 := by rw [mem_stateSpaceAt]; simp
    have hmFC : deltaFailure .C ∈ stateSpaceAt 1 := by rw [mem_stateSpaceAt]; simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp only [hmSC, hmFC, ↓reduceIte]
    linarith [congrArg (π initialCounts * ·) hqC]
  have hER_feas : IsFeasibleMeasureCMDP ({()} : Finset Unit) 1 1 μc rc Vc
      equalRandomizationPolicy := by
    refine (isFeasibleMeasureCMDP_def ..).mpr
      ⟨isAdmissiblePolicy_equalRandomizationPolicy (by norm_num : (1 / 2 : ℝ) ≤ 1), fun c hc ↦ ?_⟩
    rw [Finset.mem_singleton] at hc; subst hc
    rw [hcon_eq, equalRandomizationPolicy_apply]
  have hER_opt : IsOptimalMeasureCMDP ({()} : Finset Unit) 1 1 (betaPriorMeasure prior)
      (posteriorMeanReward 1 prior) μc rc Vc equalRandomizationPolicy := by
    refine (isOptimalMeasureCMDP_def ..).mpr ⟨hER_feas, fun π' hπ' ↦ ?_⟩
    have hle := ((isFeasibleMeasureCMDP_def ..).mp hπ').2 () (by simp)
    rw [hcon_eq] at hle
    rw [hobj_eq, hobj_eq, equalRandomizationPolicy_apply]
    dsimp only [Vc] at hle
    linarith
  have hUnc_feas : IsFeasibleMeasureCMDP (∅ : Finset Unit) 1 1 μc rc Vc (fun _ ↦ 1) :=
    (isFeasibleMeasureCMDP_def ..).mpr
      ⟨(isAdmissiblePolicy_iff 1 (fun _ ↦ 1)).mpr (fun _ ↦ by norm_num),
        fun _ hc ↦ absurd hc (Finset.notMem_empty _)⟩
  have hUnc_opt : IsOptimalMeasureCMDP (∅ : Finset Unit) 1 1 (betaPriorMeasure prior)
      (posteriorMeanReward 1 prior) μc rc Vc (fun _ ↦ 1) := by
    refine (isOptimalMeasureCMDP_def ..).mpr ⟨hUnc_feas, fun π' hπ' ↦ ?_⟩
    have hadm := (isFeasibleMeasureCMDP_def ..).mp hπ' |>.1
    have hle1 := (isAdmissiblePolicy_iff 1 π' |>.mp hadm initialCounts).2
    rw [hobj_eq, hobj_eq]
    linarith
  refine ⟨{()}, prior, μc, rc, Vc, hprior,
    fun _ _ ↦ isProbabilityMeasure_betaPriorMeasure isPosBetaPrior_uniformBetaPrior,
    fun _ _ ↦ ae_isArmProb_betaPriorMeasure uniformBetaPrior,
    abs_cont_betaPriorMeasure {()} 1 hprior μc, hrc,
    ⟨equalRandomizationPolicy, hER_opt⟩, fun πStar hopt ↦ ?_, fun πUnc hopt ↦ ?_⟩
  · have hfeas := (isOptimalMeasureCMDP_def ..).mp hopt |>.1
    have hle := (isFeasibleMeasureCMDP_def ..).mp hfeas |>.2 () (by simp)
    have hge := (isOptimalMeasureCMDP_def ..).mp hopt |>.2 equalRandomizationPolicy hER_feas
    rw [hcon_eq] at hle
    rw [hobj_eq, hobj_eq, equalRandomizationPolicy_apply] at hge
    dsimp only [Vc] at hle
    have heq : πStar initialCounts = 1 / 2 := by linarith
    rw [heq]; norm_num
  · have hfeas := (isOptimalMeasureCMDP_def ..).mp hopt |>.1
    have hadm := (isFeasibleMeasureCMDP_def ..).mp hfeas |>.1
    have hle1 := (isAdmissiblePolicy_iff 1 πUnc |>.mp hadm initialCounts).2
    have hge := (isOptimalMeasureCMDP_def ..).mp hopt |>.2 (fun _ ↦ 1) hUnc_feas
    rw [hobj_eq, hobj_eq] at hge
    linarith

end Papers.arxiv_2401_15694
