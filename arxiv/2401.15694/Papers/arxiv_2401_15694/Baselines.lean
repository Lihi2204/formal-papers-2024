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

public import Papers.arxiv_2401_15694.Examples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Example 3 (`CMDP-R`) and Section 4 Baseline RA Procedures

This module formalizes Example 3 (`CMDP-R`, prior-misspecification robustness and its
mixture-prior Lagrangian identity) from Section 3.1 and Section 4.3, together with the Section 4
baseline response-adaptive procedures (`DP`, `CRDP`), backward-induction optimality for
unconstrained CMDPs, the `[0, 1)^2` equivalence for `CMDP-E1`, and the $0.85$ patient-benefit
upper bound under the $15\%$ minimum arm-allocation rule for `arXiv:2401.15694v1`.

## Main declarations

* `Papers.arxiv_2401_15694.robustnessSuccessReward`,
  `Papers.arxiv_2401_15694.robustnessRewardLiteral`,
  `Papers.arxiv_2401_15694.robustnessRewardLiteral_lt_zero_counterexample`,
  `Papers.arxiv_2401_15694.exists_isOptimalCMDP_R`,
  `Papers.arxiv_2401_15694.measurePosteriorMeanReward`,
  `Papers.arxiv_2401_15694.expectedTotalReward_add_mul_eq_mixturePrior`:
  Example 3 (`CMDP-R`) prior-misspecification robustness, literal sign discrepancy witness,
  unconditional feasibility and existence for $\xi \in [0, 1]$, and mixture-prior Lagrangian
  equivalence.
* `Papers.arxiv_2401_15694.unconstrainedBellmanValue`,
  `Papers.arxiv_2401_15694.unconstrainedBellmanPolicy`,
  `Papers.arxiv_2401_15694.expectedTotalReward_le_unconstrainedBellmanPolicy`,
  `Papers.arxiv_2401_15694.dpPolicy`,
  `Papers.arxiv_2401_15694.exists_optimal_dpPolicy`,
  `Papers.arxiv_2401_15694.crdpReward`,
  `Papers.arxiv_2401_15694.crdpPolicy`,
  `Papers.arxiv_2401_15694.exists_optimal_crdpPolicy`,
  `Papers.arxiv_2401_15694.truncatedBetaPriorMeasure_cmdpE1Grid_eq_self`,
  `Papers.arxiv_2401_15694.patientBenefit_le_of_min_arm_fraction`:
  Backward-induction optimality for unconstrained CMDPs, deterministic $\{0, 1\}$-valued `DP`
  optimality, `CRDP` optimality at $p = 0.9$, `[0, 1)^2` full-mass equivalence, and the
  $17/20 = 0.85$ patient-benefit bound.

## Source correspondence

* Section 3.1, Example 3 (Eq. (8), lines 415–431) and Section 4.3 (lines 817–820): `CMDP-R`,
  feasibility/optimality, and mixture-prior identity.
* Section 4 (lines 693–699, 727) and Section 4.2 (lines 753–757): `dpPolicy`, `crdpReward`,
  `crdpPolicy`, `truncatedBetaPriorMeasure_cmdpE1Grid_eq_self`, and
  `patientBenefit_le_of_min_arm_fraction`.

## Formalization notes

* In Section 3.1, Example 3 (`CMDP_for_RA_binary_arxiv.tex`, line 419), the displayed formula for
  $r_{\mathrm{LI}}(\boldsymbol{x}_t, \delta_t)$ writes $-\delta_t \mathbb{E}_{\mathrm{LI}}
  [\theta_{\mathrm{C}} \mid \boldsymbol{X}_t = \boldsymbol{x}_t] + (1 - \delta_t)
  \mathbb{E}_{\mathrm{LI}}[\theta_{\mathrm{D}} \mid \boldsymbol{X}_t = \boldsymbol{x}_t]$ with a
  minus sign on the control term, contrary to lines 421, 430, and 818 which interpret it as
  expected successes. Both `robustnessSuccessReward` (corrected) and `robustnessRewardLiteral`
  (literal) are formalized, together with `robustnessRewardLiteral_lt_zero_counterexample`.
-/

public section

namespace Papers.arxiv_2401_15694

/-! ### 3. Example 3: Robustness to Prior Misspecification (CMDP-R) -/

/-- Corrected expected success step reward $r_{\mathrm{LI}}(\boldsymbol{x}_t, \delta_t) =
\delta_t \mathbb{E}_{\mathrm{LI}}[\theta_{\mathrm{C}} \mid \boldsymbol{X}_t = \boldsymbol{x}_t] +
(1 - \delta_t) \mathbb{E}_{\mathrm{LI}}[\theta_{\mathrm{D}} \mid \boldsymbol{X}_t =
\boldsymbol{x}_t]$ under the less informative Beta prior `priorLI`. -/
noncomputable def robustnessSuccessReward (n : ℕ) (priorLI : BetaPrior) :
    ArmCounts → ℝ → ℝ :=
  posteriorMeanReward n priorLI

theorem robustnessSuccessReward_def (n : ℕ) (priorLI : BetaPrior) :
    robustnessSuccessReward n priorLI = posteriorMeanReward n priorLI := by rfl

/-- Literal display of $r_{\mathrm{LI}}$ from line 419 of the paper, carrying an erroneous minus
sign on $\delta_t \mathbb{E}_{\mathrm{LI}}[\theta_{\mathrm{C}} \mid \boldsymbol{X}_t =
\boldsymbol{x}_t]$. -/
noncomputable def robustnessRewardLiteral (n : ℕ) (priorLI : BetaPrior)
    (x : ArmCounts) (δ : ℝ) : ℝ :=
  if x.totalAllocations < n then
    -δ * posteriorSuccessProb priorLI x .C + (1 - δ) * posteriorSuccessProb priorLI x .D
  else 0

theorem robustnessRewardLiteral_def (n : ℕ) (priorLI : BetaPrior)
    (x : ArmCounts) (δ : ℝ) :
    robustnessRewardLiteral n priorLI x δ =
      if x.totalAllocations < n then
        -δ * posteriorSuccessProb priorLI x .C + (1 - δ) * posteriorSuccessProb priorLI x .D
      else 0 := by rfl

/-- Errata witness at $n = 1, p = 1$, uniform less-informative prior, and deterministic control
policy $\pi \equiv 1$: the literal display `robustnessRewardLiteral` evaluates to $-1/2 < 0$,
whereas the intended expected successes reward `robustnessSuccessReward` equals $+1/2 > 0$. -/
theorem robustnessRewardLiteral_lt_zero_counterexample :
    let π : MarkovPolicy := fun _ ↦ 1
    IsAdmissiblePolicy 1 π ∧
      priorExpectedTotalReward 1 (betaPriorMeasure uniformBetaPrior)
        (robustnessRewardLiteral 1 uniformBetaPrior) π = -1 / 2 ∧
      priorExpectedTotalReward 1 (betaPriorMeasure uniformBetaPrior)
        (robustnessRewardLiteral 1 uniformBetaPrior) π < 0 ∧
      priorExpectedTotalReward 1 (betaPriorMeasure uniformBetaPrior)
        (robustnessSuccessReward 1 uniformBetaPrior) π = 1 / 2 ∧
      0 < priorExpectedTotalReward 1 (betaPriorMeasure uniformBetaPrior)
        (robustnessSuccessReward 1 uniformBetaPrior) π := by
  intro π
  have _ := isProbabilityMeasure_betaPriorMeasure isPosBetaPrior_uniformBetaPrior
  have hadm : IsAdmissiblePolicy 1 π := by
    rw [isAdmissiblePolicy_iff]; intro _; simp [π]
  have hprobC : posteriorSuccessProb uniformBetaPrior initialCounts .C = 1 / 2 := by
    rw [posteriorSuccessProb_def, posteriorSuccesses_initialCounts,
      posteriorTrials_initialCounts]
    simp; norm_num
  have h1_lit : priorExpectedTotalReward 1 (betaPriorMeasure uniformBetaPrior)
      (robustnessRewardLiteral 1 uniformBetaPrior) π = -1 / 2 := by
    have hterm : ∀ x ∈ nonTerminalStateSpace 1,
        robustnessRewardLiteral 1 uniformBetaPrior x (π x) =
          if x = initialCounts then -1 / 2 else 0 := fun x hx ↦ by
      rcases mem_nonTerminalStateSpace.mp hx with ⟨_, _, hn⟩
      have hx0 : x = initialCounts := by
        ext <;> simp only [initialCounts_sC, initialCounts_sD, initialCounts_nC,
          initialCounts_nD] <;> omega
      subst hx0
      simp [robustnessRewardLiteral_def, π, hprobC]
      norm_num
    rw [priorExpectedTotalReward_def, Finset.sum_range_succ, Finset.sum_range_one,
      stateSpaceAt_zero, Finset.sum_singleton]
    have hsum1 : ∑ x ∈ stateSpaceAt 1,
        priorStateProb (betaPriorMeasure uniformBetaPrior) π 1 x *
          robustnessRewardLiteral 1 uniformBetaPrior x (π x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have htot : x.totalAllocations = 1 := ArmCounts.totalAllocations_eq_of_mem_stateSpaceAt hx
        rw [robustnessRewardLiteral_def, ite_eq_right (by omega), mul_zero]
    have h0 := hterm initialCounts (by rw [mem_nonTerminalStateSpace]; simp)
    simp only [↓reduceIte] at h0
    rw [hsum1, add_zero, priorStateProb_zero]
    simp [h0]
  have h1_succ : priorExpectedTotalReward 1 (betaPriorMeasure uniformBetaPrior)
      (robustnessSuccessReward 1 uniformBetaPrior) π = 1 / 2 := by
    rw [priorExpectedTotalReward_def, Finset.sum_range_succ, Finset.sum_range_one,
      stateSpaceAt_zero, Finset.sum_singleton]
    have hsum1 : ∑ x ∈ stateSpaceAt 1,
        priorStateProb (betaPriorMeasure uniformBetaPrior) π 1 x *
          robustnessSuccessReward 1 uniformBetaPrior x (π x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have htot : x.totalAllocations = 1 := ArmCounts.totalAllocations_eq_of_mem_stateSpaceAt hx
        rw [robustnessSuccessReward_def,
          posteriorMeanReward_of_ge uniformBetaPrior (le_of_eq htot.symm), mul_zero]
    rw [hsum1, add_zero, priorStateProb_zero]
    simp [robustnessSuccessReward_def, posteriorMeanReward_def, π, hprobC]
  exact ⟨hadm, h1_lit, by linarith, h1_succ, by linarith⟩

/-- Unconstrained maximum expected number of successes $v_{\mathrm{LI}}$ under the less
informative prior `priorLI` at randomization degree $p$. -/
noncomputable def robustnessOptimalValue (n : ℕ) (p : ℝ) (priorLI : BetaPrior) : ℝ :=
  measureCmdpOptimalValue (∅ : Finset Unit) n p (betaPriorMeasure priorLI)
    (robustnessSuccessReward n priorLI) (fun _ ↦ betaPriorMeasure priorLI)
    (fun _ _ _ ↦ 0) (fun _ ↦ 0)

theorem robustnessOptimalValue_def (n : ℕ) (p : ℝ) (priorLI : BetaPrior) :
    robustnessOptimalValue n p priorLI =
      measureCmdpOptimalValue (∅ : Finset Unit) n p (betaPriorMeasure priorLI)
        (robustnessSuccessReward n priorLI) (fun _ ↦ betaPriorMeasure priorLI)
        (fun _ _ _ ↦ 0) (fun _ ↦ 0) := by rfl

/-- `robustnessOptimalValue` equals the supremum of prior expected successes under `priorLI` over
all $p$-admissible Markov policies. -/
theorem robustnessOptimalValue_eq_sSup (n : ℕ) (p : ℝ) (priorLI : BetaPrior) :
    robustnessOptimalValue n p priorLI =
      sSup (priorExpectedTotalReward n (betaPriorMeasure priorLI)
        (robustnessSuccessReward n priorLI) '' {π : MarkovPolicy | IsAdmissiblePolicy p π}) := by
  rw [robustnessOptimalValue_def, measureCmdpOptimalValue_def]
  congr 2; ext π
  simp [isFeasibleMeasureCMDP_def]

/-- Under `IsPosBetaPrior priorLI` and $1/2 \le p \le 1$, `robustnessOptimalValue` is
nonnegative. -/
theorem robustnessOptimalValue_nonneg (n : ℕ) {p : ℝ} (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1)
    {priorLI : BetaPrior} (hpriorLI : IsPosBetaPrior priorLI) :
    0 ≤ robustnessOptimalValue n p priorLI := by
  have _ := isProbabilityMeasure_betaPriorMeasure hpriorLI
  have heq_feas : IsFeasibleMeasureCMDP (∅ : Finset Unit) n p
      (fun _ ↦ betaPriorMeasure priorLI) (fun _ _ _ ↦ 0) (fun _ ↦ 0)
      equalRandomizationPolicy :=
    (isFeasibleMeasureCMDP_def ..).mpr ⟨isAdmissiblePolicy_equalRandomizationPolicy hp12,
      fun _ hc ↦ absurd hc (Finset.notMem_empty _)⟩
  obtain ⟨_, _, hopt, hval⟩ := exists_isOptimalMeasureCMDP_of_feasible (∅ : Finset Unit) n
    (canonicalStorageMap n) hp12 hp1 (ae_isArmProb_betaPriorMeasure priorLI)
    (isActionAffine_posteriorMeanReward n priorLI)
    (fun _ hc ↦ absurd hc (Finset.notMem_empty _))
    (fun _ hc ↦ absurd hc (Finset.notMem_empty _)) ⟨equalRandomizationPolicy, heq_feas⟩
  change _ = robustnessOptimalValue n p priorLI at hval
  have her_nonneg : 0 ≤ priorExpectedTotalReward n (betaPriorMeasure priorLI)
      (robustnessSuccessReward n priorLI) equalRandomizationPolicy := by
    rw [priorExpectedTotalReward_def]
    refine Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg ?_ ?_
    · rw [priorStateProb_betaPriorMeasure_eq_predictiveStateProb hpriorLI]
      exact predictiveStateProb_nonneg hpriorLI hp1
        (isAdmissiblePolicy_equalRandomizationPolicy hp12) t x
    · exact posteriorMeanReward_nonneg hpriorLI x ⟨by norm_num, by norm_num⟩
  have hge := ((isOptimalMeasureCMDP_def ..).mp hopt).2 equalRandomizationPolicy heq_feas
  change _ ≤ _ at hge
  rw [hval] at hge
  exact her_nonneg.trans hge

/-- Negated less-informative success reward $-r_{\mathrm{LI}}$ appearing on the left-hand side of
the `CMDP-R` inequality constraint. -/
noncomputable def robustnessConstraintReward (n : ℕ) (priorLI : BetaPrior)
    (x : ArmCounts) (δ : ℝ) : ℝ :=
  -robustnessSuccessReward n priorLI x δ

theorem robustnessConstraintReward_def (n : ℕ) (priorLI : BetaPrior)
    (x : ArmCounts) (δ : ℝ) :
    robustnessConstraintReward n priorLI x δ = -robustnessSuccessReward n priorLI x δ := by rfl

/-- `robustnessConstraintReward` is action-affine. -/
theorem isActionAffine_robustnessConstraintReward (n : ℕ) (priorLI : BetaPrior) :
    IsActionAffine n (robustnessConstraintReward n priorLI) := by
  rw [isActionAffine_def]
  have hr := (isActionAffine_def n (posteriorMeanReward n priorLI)).mp
    (isActionAffine_posteriorMeanReward n priorLI)
  refine ⟨fun x ↦ ?_, fun x hx δ₁ δ₂ ↦ ?_⟩
  · rcases hr.1 x with ⟨a, b, hab⟩
    exact ⟨-a, -b, fun δ ↦ by rw [robustnessConstraintReward_def,
      robustnessSuccessReward_def, hab]; ring⟩
  · simp [robustnessConstraintReward_def, robustnessSuccessReward_def, hr.2 x hx δ₁ δ₂]

/-- Robustness constraint bound $V_{\mathrm{LI}} = -\xi \cdot v_{\mathrm{LI}}$ for `CMDP-R`. -/
noncomputable def robustnessConstraintBound (n : ℕ) (p : ℝ) (priorLI : BetaPrior)
    (ξ : ℝ) : ℝ :=
  -ξ * robustnessOptimalValue n p priorLI

theorem robustnessConstraintBound_def (n : ℕ) (p : ℝ) (priorLI : BetaPrior) (ξ : ℝ) :
    robustnessConstraintBound n p priorLI ξ = -ξ * robustnessOptimalValue n p priorLI := by rfl

/-- Feasibility equivalence for `CMDP-R`: the constraint holds iff the policy attains at least
fraction $\xi$ of the unconstrained optimal expected successes $v_{\mathrm{LI}}$. -/
theorem isFeasibleMeasureCMDP_cmdpR_iff (n : ℕ) (p : ℝ) (priorLI : BetaPrior) (ξ : ℝ)
    (π : MarkovPolicy) :
    IsFeasibleMeasureCMDP ({()} : Finset Unit) n p (fun _ ↦ betaPriorMeasure priorLI)
      (fun _ ↦ robustnessConstraintReward n priorLI)
      (fun _ ↦ robustnessConstraintBound n p priorLI ξ) π ↔
      IsAdmissiblePolicy p π ∧
        ξ * robustnessOptimalValue n p priorLI ≤
          priorExpectedTotalReward n (betaPriorMeasure priorLI)
            (robustnessSuccessReward n priorLI) π := by
  rw [isFeasibleMeasureCMDP_def]
  have hall : (∀ c ∈ ({()} : Finset Unit),
      priorExpectedTotalReward n (betaPriorMeasure priorLI)
        (robustnessConstraintReward n priorLI) π ≤
        robustnessConstraintBound n p priorLI ξ) ↔
      priorExpectedTotalReward n (betaPriorMeasure priorLI)
        (robustnessConstraintReward n priorLI) π ≤
        robustnessConstraintBound n p priorLI ξ :=
    ⟨fun h ↦ h () (Finset.mem_singleton_self ()), fun h _ _ ↦ h⟩
  have hneg : priorExpectedTotalReward n (betaPriorMeasure priorLI)
      (robustnessConstraintReward n priorLI) π =
      -priorExpectedTotalReward n (betaPriorMeasure priorLI)
        (robustnessSuccessReward n priorLI) π := by
    rw [priorExpectedTotalReward_eq_expectedTotalReward,
      priorExpectedTotalReward_eq_expectedTotalReward]
    exact expectedTotalReward_neg_reward n
      (priorMarginalLikelihood (betaPriorMeasure priorLI)) (robustnessSuccessReward n priorLI) π
  rw [hall, hneg, robustnessConstraintBound_def]
  constructor
  · rintro ⟨hadm, hle⟩; exact ⟨hadm, by linarith⟩
  · rintro ⟨hadm, hle⟩; exact ⟨hadm, by linarith⟩

/-- Unconditional existence of an optimal Markov policy for `CMDP-R`: under positive Beta priors
`prior`, `priorLI`, randomization degree $p \in [1/2, 1]$, and robustness level $\xi \in [0, 1]$,
feasibility is guaranteed automatically by the unconstrained `priorLI`-optimal policy. -/
theorem exists_isOptimalCMDP_R {n : ℕ} {p ξ : ℝ} {prior priorLI : BetaPrior}
    (hprior : IsPosBetaPrior prior) (hpriorLI : IsPosBetaPrior priorLI)
    (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ πStar : MarkovPolicy,
      IsOptimalMeasureCMDP ({()} : Finset Unit) n p (betaPriorMeasure prior)
        (posteriorMeanReward n prior) (fun _ ↦ betaPriorMeasure priorLI)
        (fun _ ↦ robustnessConstraintReward n priorLI)
        (fun _ ↦ robustnessConstraintBound n p priorLI ξ) πStar ∧
      priorExpectedTotalReward n (betaPriorMeasure prior) (posteriorMeanReward n prior) πStar =
        measureCmdpOptimalValue ({()} : Finset Unit) n p (betaPriorMeasure prior)
          (posteriorMeanReward n prior) (fun _ ↦ betaPriorMeasure priorLI)
          (fun _ ↦ robustnessConstraintReward n priorLI)
          (fun _ ↦ robustnessConstraintBound n p priorLI ξ) := by
  have _ := isProbabilityMeasure_betaPriorMeasure hprior
  have _ := isProbabilityMeasure_betaPriorMeasure hpriorLI
  have hfeas0 : ∃ π : MarkovPolicy, IsFeasibleMeasureCMDP (∅ : Finset Unit) n p
      (fun _ ↦ betaPriorMeasure priorLI) (fun _ _ _ ↦ 0) (fun _ ↦ 0) π :=
    ⟨equalRandomizationPolicy, (isFeasibleMeasureCMDP_def ..).mpr
      ⟨isAdmissiblePolicy_equalRandomizationPolicy hp12,
        fun _ hc ↦ absurd hc (Finset.notMem_empty _)⟩⟩
  obtain ⟨vLI, _, hoptLI, hvalLI⟩ := exists_isOptimalMeasureCMDP_of_feasible (∅ : Finset Unit) n
    (canonicalStorageMap n) hp12 hp1 (ae_isArmProb_betaPriorMeasure priorLI)
    (isActionAffine_posteriorMeanReward n priorLI)
    (fun _ hc ↦ absurd hc (Finset.notMem_empty _))
    (fun _ hc ↦ absurd hc (Finset.notMem_empty _)) hfeas0
  change _ = robustnessOptimalValue n p priorLI at hvalLI
  have hv_nn := robustnessOptimalValue_nonneg n hp12 hp1 hpriorLI
  have hfeasR : IsFeasibleMeasureCMDP ({()} : Finset Unit) n p (fun _ ↦ betaPriorMeasure priorLI)
      (fun _ ↦ robustnessConstraintReward n priorLI)
      (fun _ ↦ robustnessConstraintBound n p priorLI ξ)
      (occupancyToPolicy n (canonicalStorageMap n) p vLI) := by
    rw [isFeasibleMeasureCMDP_cmdpR_iff]
    refine ⟨((isFeasibleMeasureCMDP_def ..).mp ((isOptimalMeasureCMDP_def ..).mp hoptLI).1).1, ?_⟩
    rw [robustnessSuccessReward_def, hvalLI]
    nlinarith [hξ.2]
  obtain ⟨vStar, _, hopt, hval⟩ := exists_isOptimalMeasureCMDP_of_feasible ({()} : Finset Unit) n
    (canonicalStorageMap n) hp12 hp1 (ae_isArmProb_betaPriorMeasure prior)
    (isActionAffine_posteriorMeanReward n prior)
    (abs_cont_betaPriorMeasure ({()} : Finset Unit) n hprior _)
    (fun _ _ ↦ isActionAffine_robustnessConstraintReward n priorLI) ⟨_, hfeasR⟩
  exact ⟨occupancyToPolicy n (canonicalStorageMap n) p vStar, hopt, hval⟩

/-- Posterior mean step reward under a general prior measure $\mu$ on `Param`, computing the
posterior mean success probability $\int \theta_a \, d\Pi(\boldsymbol{\theta} \mid
\boldsymbol{X}_t = \boldsymbol{x})$ for each arm $a \in \{\mathrm{C}, \mathrm{D}\}$. -/
noncomputable def measurePosteriorMeanReward (n : ℕ) (μ : MeasureTheory.Measure Param)
    (x : ArmCounts) (δ : ℝ) : ℝ :=
  if x.totalAllocations < n then
    δ * (∫ θ, θ .C ∂posteriorParamMeasure μ x) +
      (1 - δ) * (∫ θ, θ .D ∂posteriorParamMeasure μ x)
  else 0

theorem measurePosteriorMeanReward_def (n : ℕ) (μ : MeasureTheory.Measure Param)
    (x : ArmCounts) (δ : ℝ) :
    measurePosteriorMeanReward n μ x δ =
      if x.totalAllocations < n then
        δ * (∫ θ, θ .C ∂posteriorParamMeasure μ x) +
          (1 - δ) * (∫ θ, θ .D ∂posteriorParamMeasure μ x)
      else 0 := by rfl

/-- Posterior mean of $\theta_a$ given data $\boldsymbol{x}$ equals the marginal-likelihood
predictive ratio $q(\boldsymbol{x} + \partial\boldsymbol{s}_a) / q(\boldsymbol{x})$. -/
theorem integral_arm_posteriorParamMeasure_eq {μ : MeasureTheory.Measure Param}
    (hμ : ∀ᵐ θ ∂μ, IsArmProb θ)
    {x : ArmCounts} (hq : 0 < priorMarginalLikelihood μ x) (a : Arm) :
    ∫ θ, θ a ∂posteriorParamMeasure μ x =
      priorMarginalLikelihood μ (x + deltaSuccess a) / priorMarginalLikelihood μ x := by
  rw [integral_posteriorParamMeasure hμ hq]
  have hfun : (fun θ : Param ↦ (bernoulliLikelihood θ x / priorMarginalLikelihood μ x) * θ a) =
      fun θ : Param ↦ bernoulliLikelihood θ (x + deltaSuccess a) / priorMarginalLikelihood μ x := by
    ext θ
    rw [bernoulliLikelihood_add_deltaSuccess, mul_div_right_comm]
  rw [hfun, MeasureTheory.integral_div, ← priorMarginalLikelihood_def]

/-- Under a positive Beta prior `prior`, `measurePosteriorMeanReward n (betaPriorMeasure prior)`
coincides with `posteriorMeanReward n prior` on all states $\boldsymbol{x} \in \mathcal{X}$. -/
theorem measurePosteriorMeanReward_betaPriorMeasure_eq {n : ℕ} {prior : BetaPrior}
    (hprior : IsPosBetaPrior prior) {x : ArmCounts} (hx : x ∈ stateSpace n) (δ : ℝ) :
    measurePosteriorMeanReward n (betaPriorMeasure prior) x δ =
      posteriorMeanReward n prior x δ := by
  have _ := isProbabilityMeasure_betaPriorMeasure hprior
  have hq : 0 < priorMarginalLikelihood (betaPriorMeasure prior) x :=
    priorMarginalLikelihood_betaPriorMeasure_pos hprior hx
  rcases mem_stateSpace.mp hx with ⟨hsC, hsD, _⟩
  have hratio : ∀ a : Arm,
      ∫ θ, θ a ∂posteriorParamMeasure (betaPriorMeasure prior) x =
        posteriorSuccessProb prior x a := fun a ↦ by
    have hsCa : (x + deltaSuccess a).sC ≤ (x + deltaSuccess a).nC := by
      cases a <;> simp <;> omega
    have hsDa : (x + deltaSuccess a).sD ≤ (x + deltaSuccess a).nD := by
      cases a <;> simp <;> omega
    rw [integral_arm_posteriorParamMeasure_eq (ae_isArmProb_betaPriorMeasure prior) hq a,
      priorMarginalLikelihood_betaPriorMeasure_eq hprior hsCa hsDa,
      priorMarginalLikelihood_betaPriorMeasure_eq hprior hsC hsD,
      betaBinomialMarginalLikelihood_add_deltaSuccess,
      mul_div_cancel_left₀ _ (ne_of_gt (betaBinomialMarginalLikelihood_pos hprior x))]
  rw [measurePosteriorMeanReward_def, posteriorMeanReward_def, hratio .C, hratio .D]

private lemma ae_isArmProb_mixture {μ μLI : MeasureTheory.Measure Param}
    (hμ : ∀ᵐ θ ∂μ, IsArmProb θ) (hμLI : ∀ᵐ θ ∂μLI, IsArmProb θ) (c : ENNReal) :
    ∀ᵐ θ ∂(μ + c • μLI), IsArmProb θ := by
  rw [MeasureTheory.ae_iff] at hμ hμLI ⊢
  rw [add_apply, smul_apply, hμ, hμLI, smul_zero, add_zero]

/-- Mixture-prior Lagrangian identity (lines 817–819): for any $\lambda \ge 0$, the Lagrangian
reward sum $\mathbb{E}^\pi\left[\sum_{t=0}^n r(\boldsymbol{X}_t, \delta_t)\right] + \lambda
\mathbb{E}^\pi_{\mathrm{LI}}\left[\sum_{t=0}^n r_{\mathrm{LI}}(\boldsymbol{X}_t,
\delta_t)\right]$ equals the expected total reward under the linear-combination mixture measure
`betaPriorMeasure prior + ENNReal.ofReal lam • betaPriorMeasure priorLI`. -/
theorem expectedTotalReward_add_mul_eq_mixturePrior (n : ℕ) {prior priorLI : BetaPrior}
    (hprior : IsPosBetaPrior prior) (hpriorLI : IsPosBetaPrior priorLI)
    {lam : ℝ} (hlam : 0 ≤ lam) (π : MarkovPolicy) :
    let μ := betaPriorMeasure prior
    let μLI := betaPriorMeasure priorLI
    let μMix := μ + ENNReal.ofReal lam • μLI
    expectedTotalReward n (priorMarginalLikelihood μ) (posteriorMeanReward n prior) π +
      lam * expectedTotalReward n (priorMarginalLikelihood μLI) (posteriorMeanReward n priorLI) π =
      expectedTotalReward n (priorMarginalLikelihood μMix)
        (measurePosteriorMeanReward n μMix) π := by
  intro μ μLI μMix
  have _ := isProbabilityMeasure_betaPriorMeasure hprior
  have _ := isProbabilityMeasure_betaPriorMeasure hpriorLI
  have _ : MeasureTheory.IsFiniteMeasure (ENNReal.ofReal lam • μLI) :=
    MeasureTheory.Measure.smul_finite μLI ENNReal.ofReal_ne_top
  have hmix_ae := ae_isArmProb_mixture (ae_isArmProb_betaPriorMeasure prior)
    (ae_isArmProb_betaPriorMeasure priorLI) (ENNReal.ofReal lam)
  have hqMix : ∀ x : ArmCounts,
      priorMarginalLikelihood μMix x =
        priorMarginalLikelihood μ x + lam * priorMarginalLikelihood μLI x := fun x ↦ by
    rw [priorMarginalLikelihood_def, priorMarginalLikelihood_def, priorMarginalLikelihood_def,
      MeasureTheory.integral_add_measure
        (bernoulliLikelihood_integrable (ae_isArmProb_betaPriorMeasure prior) x)
        ((bernoulliLikelihood_integrable (ae_isArmProb_betaPriorMeasure priorLI) x).smul_measure
          ENNReal.ofReal_ne_top),
      MeasureTheory.integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hlam]
  rw [expectedTotalReward_def, expectedTotalReward_def, expectedTotalReward_def,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have ht_le : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hxs : x ∈ stateSpace n := by
    rw [mem_stateSpace]; rcases mem_stateSpaceAt.mp hx with ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
  have htot : x.totalAllocations = t := ArmCounts.totalAllocations_eq_of_mem_stateSpaceAt hx
  by_cases htn : t < n
  · have hlt : x.totalAllocations < n := htot ▸ htn
    have hq_pos : 0 < priorMarginalLikelihood μ x :=
      priorMarginalLikelihood_betaPriorMeasure_pos hprior hxs
    have hqLI_pos : 0 < priorMarginalLikelihood μLI x :=
      priorMarginalLikelihood_betaPriorMeasure_pos hpriorLI hxs
    have hqMix_pos : 0 < priorMarginalLikelihood μMix x := by
      rw [hqMix x]
      linarith [mul_nonneg hlam hqLI_pos.le]
    rcases mem_stateSpaceAt.mp hx with ⟨hsC, hsD, _⟩
    have hsucc : ∀ (pr : BetaPrior) (hpr : IsPosBetaPrior pr) (a : Arm),
        priorMarginalLikelihood (betaPriorMeasure pr) x * posteriorSuccessProb pr x a =
          priorMarginalLikelihood (betaPriorMeasure pr) (x + deltaSuccess a) := fun pr hpr a ↦ by
      have hsCa : (x + deltaSuccess a).sC ≤ (x + deltaSuccess a).nC := by
        cases a <;> simp <;> omega
      have hsDa : (x + deltaSuccess a).sD ≤ (x + deltaSuccess a).nD := by
        cases a <;> simp <;> omega
      rw [priorMarginalLikelihood_betaPriorMeasure_eq hpr hsC hsD,
        priorMarginalLikelihood_betaPriorMeasure_eq hpr hsCa hsDa,
        betaBinomialMarginalLikelihood_add_deltaSuccess]
    have hC : ∫ θ : Param, θ .C ∂posteriorParamMeasure μMix x =
        priorMarginalLikelihood μMix (x + deltaSuccess .C) / priorMarginalLikelihood μMix x :=
      integral_arm_posteriorParamMeasure_eq hmix_ae hqMix_pos .C
    have hD : ∫ θ : Param, θ .D ∂posteriorParamMeasure μMix x =
        priorMarginalLikelihood μMix (x + deltaSuccess .D) / priorMarginalLikelihood μMix x :=
      integral_arm_posteriorParamMeasure_eq hmix_ae hqMix_pos .D
    rw [posteriorMeanReward_of_lt prior hlt, posteriorMeanReward_of_lt priorLI hlt,
      measurePosteriorMeanReward_def, ite_eq_left hlt, hC, hD]
    have h1 : pathWeight π t x * priorMarginalLikelihood μ x *
        (π x * posteriorSuccessProb prior x .C +
          (1 - π x) * posteriorSuccessProb prior x .D) +
        lam * (pathWeight π t x * priorMarginalLikelihood μLI x *
          (π x * posteriorSuccessProb priorLI x .C +
            (1 - π x) * posteriorSuccessProb priorLI x .D)) =
        pathWeight π t x *
          (π x * (priorMarginalLikelihood μ (x + deltaSuccess .C) +
              lam * priorMarginalLikelihood μLI (x + deltaSuccess .C)) +
            (1 - π x) * (priorMarginalLikelihood μ (x + deltaSuccess .D) +
              lam * priorMarginalLikelihood μLI (x + deltaSuccess .D))) := by
      have hc1 := hsucc prior hprior .C
      have hd1 := hsucc prior hprior .D
      have hc2 := hsucc priorLI hpriorLI .C
      have hd2 := hsucc priorLI hpriorLI .D
      calc pathWeight π t x * priorMarginalLikelihood μ x *
              (π x * posteriorSuccessProb prior x .C +
                (1 - π x) * posteriorSuccessProb prior x .D) +
              lam * (pathWeight π t x * priorMarginalLikelihood μLI x *
                (π x * posteriorSuccessProb priorLI x .C +
                  (1 - π x) * posteriorSuccessProb priorLI x .D))
          = pathWeight π t x * (π x * (priorMarginalLikelihood μ x *
                posteriorSuccessProb prior x .C) +
              (1 - π x) * (priorMarginalLikelihood μ x * posteriorSuccessProb prior x .D) +
              lam * (π x * (priorMarginalLikelihood μLI x * posteriorSuccessProb priorLI x .C) +
                (1 - π x) * (priorMarginalLikelihood μLI x *
                  posteriorSuccessProb priorLI x .D))) := by ring
        _ = pathWeight π t x *
              (π x * (priorMarginalLikelihood μ (x + deltaSuccess .C) +
                  lam * priorMarginalLikelihood μLI (x + deltaSuccess .C)) +
                (1 - π x) * (priorMarginalLikelihood μ (x + deltaSuccess .D) +
                  lam * priorMarginalLikelihood μLI (x + deltaSuccess .D))) := by
            rw [hc1, hd1, hc2, hd2]; ring
    rw [h1, ← hqMix (x + deltaSuccess .C), ← hqMix (x + deltaSuccess .D)]
    field_simp [ne_of_gt hqMix_pos]
  · have hge : n ≤ x.totalAllocations := by omega
    rw [posteriorMeanReward_of_ge prior hge, posteriorMeanReward_of_ge priorLI hge,
      measurePosteriorMeanReward_def, ite_eq_right (not_lt_of_ge hge)]
    simp only [mul_zero, add_zero]

/-- Measure-level version of the mixture-prior Lagrangian identity. -/
theorem priorExpectedTotalReward_add_mul_eq_mixturePrior (n : ℕ) {prior priorLI : BetaPrior}
    (hprior : IsPosBetaPrior prior) (hpriorLI : IsPosBetaPrior priorLI)
    {lam : ℝ} (hlam : 0 ≤ lam) (π : MarkovPolicy) :
    let μ := betaPriorMeasure prior
    let μLI := betaPriorMeasure priorLI
    let μMix := μ + ENNReal.ofReal lam • μLI
    priorExpectedTotalReward n μ (posteriorMeanReward n prior) π +
      lam * priorExpectedTotalReward n μLI (posteriorMeanReward n priorLI) π =
      priorExpectedTotalReward n μMix (measurePosteriorMeanReward n μMix) π := by
  simp_rw [priorExpectedTotalReward_eq_expectedTotalReward]
  exact expectedTotalReward_add_mul_eq_mixturePrior n hprior hpriorLI hlam π

/-! ### 4. Section 4 Baselines: DP, CRDP, and the 0.85 Patient-Benefit Bound -/

private noncomputable def policyTailValue (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ)
    (π : MarkovPolicy) : ℕ → ArmCounts → ℝ
  | 0, x => q x * r x (π x)
  | k + 1, x =>
    q x * r x (π x) +
      π x * (policyTailValue q r π k (x + deltaSuccess .C) +
        policyTailValue q r π k (x + deltaFailure .C)) +
      (1 - π x) * (policyTailValue q r π k (x + deltaSuccess .D) +
        policyTailValue q r π k (x + deltaFailure .D))

private lemma sum_stateSpaceAt_succ_pathWeight (π : MarkovPolicy) (t : ℕ) (g : ArmCounts → ℝ) :
    ∑ y ∈ stateSpaceAt (t + 1), pathWeight π (t + 1) y * g y =
      ∑ x ∈ stateSpaceAt t,
        (pathWeight π t x * π x * (g (x + deltaSuccess .C) + g (x + deltaFailure .C)) +
         pathWeight π t x * (1 - π x) * (g (x + deltaSuccess .D) + g (x + deltaFailure .D))) := by
  simp_rw [pathWeight_succ, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.sum_comm]
  have hC : ∑ y ∈ stateSpaceAt (t + 1),
      (if y = x + deltaSuccess .C ∨ y = x + deltaFailure .C then
        pathWeight π t x * actionAllocationProb π x .C else 0) * g y =
      pathWeight π t x * π x * (g (x + deltaSuccess .C) + g (x + deltaFailure .C)) := by
    have hsplit : ∀ y ∈ stateSpaceAt (t + 1),
        (if y = x + deltaSuccess .C ∨ y = x + deltaFailure .C then
          pathWeight π t x * actionAllocationProb π x .C else 0) * g y =
        (if y = x + deltaSuccess .C then pathWeight π t x * π x * g y else 0) +
        (if y = x + deltaFailure .C then pathWeight π t x * π x * g y else 0) := fun y _ ↦ by
      have hne := add_deltaSuccess_ne_add_deltaFailure x .C
      by_cases hs : y = x + deltaSuccess .C
      · subst hs
        rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl, ite_eq_right hne, add_zero,
          actionAllocationProb_C]
      · by_cases hf : y = x + deltaFailure .C
        · subst hf
          rw [ite_eq_left (Or.inr rfl), ite_eq_right hs, ite_eq_left rfl, zero_add,
            actionAllocationProb_C]
        · rw [ite_eq_right (not_or.mpr ⟨hs, hf⟩), ite_eq_right hs, ite_eq_right hf, zero_mul,
            add_zero]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', ite_eq_left (add_deltaSuccess_mem_stateSpaceAt hx .C),
      ite_eq_left (add_deltaFailure_mem_stateSpaceAt hx .C)]
    ring
  have hD : ∑ y ∈ stateSpaceAt (t + 1),
      (if y = x + deltaSuccess .D ∨ y = x + deltaFailure .D then
        pathWeight π t x * actionAllocationProb π x .D else 0) * g y =
      pathWeight π t x * (1 - π x) * (g (x + deltaSuccess .D) + g (x + deltaFailure .D)) := by
    have hsplit : ∀ y ∈ stateSpaceAt (t + 1),
        (if y = x + deltaSuccess .D ∨ y = x + deltaFailure .D then
          pathWeight π t x * actionAllocationProb π x .D else 0) * g y =
        (if y = x + deltaSuccess .D then pathWeight π t x * (1 - π x) * g y else 0) +
        (if y = x + deltaFailure .D then pathWeight π t x * (1 - π x) * g y else 0) := fun y _ ↦ by
      have hne := add_deltaSuccess_ne_add_deltaFailure x .D
      by_cases hs : y = x + deltaSuccess .D
      · subst hs
        rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl, ite_eq_right hne, add_zero,
          actionAllocationProb_D]
      · by_cases hf : y = x + deltaFailure .D
        · subst hf
          rw [ite_eq_left (Or.inr rfl), ite_eq_right hs, ite_eq_left rfl, zero_add,
            actionAllocationProb_D]
        · rw [ite_eq_right (not_or.mpr ⟨hs, hf⟩), ite_eq_right hs, ite_eq_right hf, zero_mul,
            add_zero]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', ite_eq_left (add_deltaSuccess_mem_stateSpaceAt hx .D),
      ite_eq_left (add_deltaFailure_mem_stateSpaceAt hx .D)]
    ring
  rw [sum_arm]
  change (∑ y ∈ stateSpaceAt (t + 1),
      (if y = x + deltaSuccess .C ∨ y = x + deltaFailure .C then
        pathWeight π t x * actionAllocationProb π x .C else 0) * g y) +
    (∑ y ∈ stateSpaceAt (t + 1),
      (if y = x + deltaSuccess .D ∨ y = x + deltaFailure .D then
        pathWeight π t x * actionAllocationProb π x .D else 0) * g y) = _
  rw [hC, hD]

private lemma sum_policyTailValue_eq (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ)
    (π : MarkovPolicy) (n : ℕ) :
    ∀ (k t : ℕ), t + k = n →
      ∑ x ∈ stateSpaceAt t, pathWeight π t x * policyTailValue q r π k x =
        ∑ s ∈ Finset.Ico t (n + 1), ∑ x ∈ stateSpaceAt s, pathWeight π s x * q x * r x (π x)
  | 0, t, ht => by
    have htn : t = n := by omega
    subst htn
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [policyTailValue]; ring
  | k + 1, t, ht => by
    have ih := sum_policyTailValue_eq q r π n k (t + 1) (by omega)
    have hstep : ∑ x ∈ stateSpaceAt t, pathWeight π t x * policyTailValue q r π (k + 1) x =
        (∑ x ∈ stateSpaceAt t, pathWeight π t x * q x * r x (π x)) +
          ∑ y ∈ stateSpaceAt (t + 1), pathWeight π (t + 1) y * policyTailValue q r π k y := by
      rw [sum_stateSpaceAt_succ_pathWeight, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [policyTailValue]; ring
    rw [hstep, ih, Finset.sum_eq_sum_Ico_succ_bot (by omega : t < n + 1)]

private lemma policyTailValue_initialCounts_eq (n : ℕ) (q : ArmCounts → ℝ)
    (r : ArmCounts → ℝ → ℝ) (π : MarkovPolicy) :
    policyTailValue q r π n initialCounts = expectedTotalReward n q r π := by
  have h := sum_policyTailValue_eq q r π n n 0 (zero_add n)
  rw [stateSpaceAt_zero, Finset.sum_singleton, pathWeight_zero, ite_eq_left rfl, one_mul,
    Nat.Ico_zero_eq_range] at h
  rw [expectedTotalReward_def, h]

/-- Recursive Bellman value function for unconstrained finite-horizon backward induction over the
boundary actions $\{1 - p, p\}$. -/
noncomputable def unconstrainedBellmanValue (q : ArmCounts → ℝ) (p : ℝ)
    (r : ArmCounts → ℝ → ℝ) : ℕ → ArmCounts → ℝ
  | 0, x => q x * r x (1 - p)
  | k + 1, x =>
    let qP := q x * r x p +
      p * (unconstrainedBellmanValue q p r k (x + deltaSuccess .C) +
        unconstrainedBellmanValue q p r k (x + deltaFailure .C)) +
      (1 - p) * (unconstrainedBellmanValue q p r k (x + deltaSuccess .D) +
        unconstrainedBellmanValue q p r k (x + deltaFailure .D))
    let qD := q x * r x (1 - p) +
      (1 - p) * (unconstrainedBellmanValue q p r k (x + deltaSuccess .C) +
        unconstrainedBellmanValue q p r k (x + deltaFailure .C)) +
      p * (unconstrainedBellmanValue q p r k (x + deltaSuccess .D) +
        unconstrainedBellmanValue q p r k (x + deltaFailure .D))
    max qP qD

/-- Backward-induction Markov policy choosing the optimal boundary randomization probability in
$\{1 - p, p\}$ at every state $\boldsymbol{x}$. -/
noncomputable def unconstrainedBellmanPolicy (n : ℕ) (q : ArmCounts → ℝ) (p : ℝ)
    (r : ArmCounts → ℝ → ℝ) (x : ArmCounts) : ℝ :=
  if x.totalAllocations < n then
    let k := n - 1 - x.totalAllocations
    let qP := q x * r x p +
      p * (unconstrainedBellmanValue q p r k (x + deltaSuccess .C) +
        unconstrainedBellmanValue q p r k (x + deltaFailure .C)) +
      (1 - p) * (unconstrainedBellmanValue q p r k (x + deltaSuccess .D) +
        unconstrainedBellmanValue q p r k (x + deltaFailure .D))
    let qD := q x * r x (1 - p) +
      (1 - p) * (unconstrainedBellmanValue q p r k (x + deltaSuccess .C) +
        unconstrainedBellmanValue q p r k (x + deltaFailure .C)) +
      p * (unconstrainedBellmanValue q p r k (x + deltaSuccess .D) +
        unconstrainedBellmanValue q p r k (x + deltaFailure .D))
    if qD ≤ qP then p else 1 - p
  else 1 - p

theorem unconstrainedBellmanPolicy_def (n : ℕ) (q : ArmCounts → ℝ) (p : ℝ)
    (r : ArmCounts → ℝ → ℝ) (x : ArmCounts) :
    unconstrainedBellmanPolicy n q p r x =
      if x.totalAllocations < n then
        let k := n - 1 - x.totalAllocations
        let qP := q x * r x p +
          p * (unconstrainedBellmanValue q p r k (x + deltaSuccess .C) +
            unconstrainedBellmanValue q p r k (x + deltaFailure .C)) +
          (1 - p) * (unconstrainedBellmanValue q p r k (x + deltaSuccess .D) +
            unconstrainedBellmanValue q p r k (x + deltaFailure .D))
        let qD := q x * r x (1 - p) +
          (1 - p) * (unconstrainedBellmanValue q p r k (x + deltaSuccess .C) +
            unconstrainedBellmanValue q p r k (x + deltaFailure .C)) +
          p * (unconstrainedBellmanValue q p r k (x + deltaSuccess .D) +
            unconstrainedBellmanValue q p r k (x + deltaFailure .D))
        if qD ≤ qP then p else 1 - p
      else 1 - p := by rfl

/-- `unconstrainedBellmanPolicy` takes values exclusively in the two-point boundary set
$\{p, 1 - p\}$. -/
theorem unconstrainedBellmanPolicy_mem_pair (n : ℕ) (q : ArmCounts → ℝ) (p : ℝ)
    (r : ArmCounts → ℝ → ℝ) (x : ArmCounts) :
    unconstrainedBellmanPolicy n q p r x = p ∨
      unconstrainedBellmanPolicy n q p r x = 1 - p := by
  rw [unconstrainedBellmanPolicy_def]
  by_cases hlt : x.totalAllocations < n
  · rw [ite_eq_left hlt]
    dsimp only
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [ite_eq_right hlt]; exact Or.inr rfl

/-- For $1/2 \le p$, `unconstrainedBellmanPolicy` is $p$-admissible. -/
theorem isAdmissiblePolicy_unconstrainedBellmanPolicy (n : ℕ) (q : ArmCounts → ℝ) {p : ℝ}
    (hp12 : 1 / 2 ≤ p) (r : ArmCounts → ℝ → ℝ) :
    IsAdmissiblePolicy p (unconstrainedBellmanPolicy n q p r) := by
  rw [isAdmissiblePolicy_iff]
  intro x
  rcases unconstrainedBellmanPolicy_mem_pair n q p r x with h | h <;> rw [h] <;>
    constructor <;> linarith

private lemma policyTailValue_le_unconstrainedBellmanValue {n : ℕ} (q : ArmCounts → ℝ) {p : ℝ}
    (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r)
    {π : MarkovPolicy} (hπ : IsAdmissiblePolicy p π) :
    ∀ (k t : ℕ), t + k = n → ∀ x ∈ stateSpaceAt t,
      policyTailValue q r π k x ≤ unconstrainedBellmanValue q p r k x
  | 0, t, ht, x, hx => by
    have htn : t = n := by omega
    simp only [policyTailValue, unconstrainedBellmanValue]
    rw [(isActionAffine_def n r |>.mp hr).2 x (htn ▸ hx) (π x) (1 - p)]
  | k + 1, t, ht, x, hx => by
    have ihsC := policyTailValue_le_unconstrainedBellmanValue q hp12 hp1 hr hπ k (t + 1)
      (by omega) (x + deltaSuccess .C) (add_deltaSuccess_mem_stateSpaceAt hx .C)
    have ihfC := policyTailValue_le_unconstrainedBellmanValue q hp12 hp1 hr hπ k (t + 1)
      (by omega) (x + deltaFailure .C) (add_deltaFailure_mem_stateSpaceAt hx .C)
    have ihsD := policyTailValue_le_unconstrainedBellmanValue q hp12 hp1 hr hπ k (t + 1)
      (by omega) (x + deltaSuccess .D) (add_deltaSuccess_mem_stateSpaceAt hx .D)
    have ihfD := policyTailValue_le_unconstrainedBellmanValue q hp12 hp1 hr hπ k (t + 1)
      (by omega) (x + deltaFailure .D) (add_deltaFailure_mem_stateSpaceAt hx .D)
    have hxπ := isAdmissiblePolicy_iff p π |>.mp hπ x
    have h0 : 0 ≤ π x := by linarith
    have h1 : 0 ≤ 1 - π x := by linarith
    have hmono : policyTailValue q r π (k + 1) x ≤
        q x * r x (π x) +
          π x * (unconstrainedBellmanValue q p r k (x + deltaSuccess .C) +
            unconstrainedBellmanValue q p r k (x + deltaFailure .C)) +
          (1 - π x) * (unconstrainedBellmanValue q p r k (x + deltaSuccess .D) +
            unconstrainedBellmanValue q p r k (x + deltaFailure .D)) := by
      dsimp only [policyTailValue]
      linarith [mul_le_mul_of_nonneg_left (add_le_add ihsC ihfC) h0,
        mul_le_mul_of_nonneg_left (add_le_add ihsD ihfD) h1]
    rcases (isActionAffine_def n r |>.mp hr).1 x with ⟨a, b, hab⟩
    let cC := unconstrainedBellmanValue q p r k (x + deltaSuccess .C) +
      unconstrainedBellmanValue q p r k (x + deltaFailure .C)
    let cD := unconstrainedBellmanValue q p r k (x + deltaSuccess .D) +
      unconstrainedBellmanValue q p r k (x + deltaFailure .D)
    have haff : ∀ δ : ℝ, q x * r x δ + δ * cC + (1 - δ) * cD =
        (q x * a + cC - cD) * δ + (q x * b + cD) := fun δ ↦ by rw [hab]; ring
    have hP : (q x * a + cC - cD) * p + (q x * b + cD) =
        q x * r x p + p * cC + (1 - p) * cD := (haff p).symm
    have hD : (q x * a + cC - cD) * (1 - p) + (q x * b + cD) =
        q x * r x (1 - p) + (1 - p) * cC + p * cD := by
      have := (haff (1 - p)).symm
      simpa [sub_sub_cancel] using this
    have hbound : (q x * a + cC - cD) * π x + (q x * b + cD) ≤
        unconstrainedBellmanValue q p r (k + 1) x := by
      dsimp only [unconstrainedBellmanValue]
      change _ ≤ max (q x * r x p + p * cC + (1 - p) * cD)
        (q x * r x (1 - p) + (1 - p) * cC + p * cD)
      rw [← hP, ← hD]
      by_cases hs : 0 ≤ q x * a + cC - cD
      · exact le_max_of_le_left (by nlinarith [hxπ.2])
      · exact le_max_of_le_right (by nlinarith [hxπ.1])
    have hmono' : policyTailValue q r π (k + 1) x ≤
        (q x * a + cC - cD) * π x + (q x * b + cD) := by
      rw [← haff (π x)]; exact hmono
    exact hmono'.trans hbound

private lemma policyTailValue_unconstrainedBellmanPolicy_eq {n : ℕ} (q : ArmCounts → ℝ) (p : ℝ)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) :
    ∀ (k t : ℕ), t + k = n → ∀ x ∈ stateSpaceAt t,
      policyTailValue q r (unconstrainedBellmanPolicy n q p r) k x =
        unconstrainedBellmanValue q p r k x
  | 0, t, ht, x, hx => by
    have htn : t = n := by omega
    simp only [policyTailValue, unconstrainedBellmanValue]
    rw [(isActionAffine_def n r |>.mp hr).2 x (htn ▸ hx)
      (unconstrainedBellmanPolicy n q p r x) (1 - p)]
  | k + 1, t, ht, x, hx => by
    have ihsC := policyTailValue_unconstrainedBellmanPolicy_eq q p hr k (t + 1) (by omega)
      (x + deltaSuccess .C) (add_deltaSuccess_mem_stateSpaceAt hx .C)
    have ihfC := policyTailValue_unconstrainedBellmanPolicy_eq q p hr k (t + 1) (by omega)
      (x + deltaFailure .C) (add_deltaFailure_mem_stateSpaceAt hx .C)
    have ihsD := policyTailValue_unconstrainedBellmanPolicy_eq q p hr k (t + 1) (by omega)
      (x + deltaSuccess .D) (add_deltaSuccess_mem_stateSpaceAt hx .D)
    have ihfD := policyTailValue_unconstrainedBellmanPolicy_eq q p hr k (t + 1) (by omega)
      (x + deltaFailure .D) (add_deltaFailure_mem_stateSpaceAt hx .D)
    have htot : x.totalAllocations = t := ArmCounts.totalAllocations_eq_of_mem_stateSpaceAt hx
    have hlt : x.totalAllocations < n := by omega
    have hk : n - 1 - x.totalAllocations = k := by omega
    dsimp only [policyTailValue, unconstrainedBellmanValue]
    rw [ihsC, ihfC, ihsD, ihfD, unconstrainedBellmanPolicy_def, ite_eq_left hlt]
    dsimp only
    rw [hk]
    split_ifs with hmax
    · exact (max_eq_left hmax).symm
    · rw [sub_sub_cancel]
      exact (max_eq_right (le_of_not_ge hmax)).symm

/-- Backward-induction optimality: for any $p \in [1/2, 1]$, action-affine reward `r`, and
arbitrary weight `q`, `unconstrainedBellmanPolicy n q p r` maximizes `expectedTotalReward n q r`
over all $p$-admissible Markov policies. -/
theorem expectedTotalReward_le_unconstrainedBellmanPolicy (n : ℕ) (q : ArmCounts → ℝ) {p : ℝ}
    (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r)
    {π : MarkovPolicy} (hπ : IsAdmissiblePolicy p π) :
    expectedTotalReward n q r π ≤
      expectedTotalReward n q r (unconstrainedBellmanPolicy n q p r) := by
  rw [← policyTailValue_initialCounts_eq n q r π,
    ← policyTailValue_initialCounts_eq n q r (unconstrainedBellmanPolicy n q p r),
    policyTailValue_unconstrainedBellmanPolicy_eq q p hr n 0 (zero_add n) initialCounts
      (by simp [stateSpaceAt_zero])]
  exact policyTailValue_le_unconstrainedBellmanValue q hp12 hp1 hr hπ n 0 (zero_add n)
    initialCounts (by simp [stateSpaceAt_zero])

/-- Dynamic Programming (DP) baseline RA procedure obtained from the unconstrained Bayesian MDP
at randomization degree $p = 1$. -/
noncomputable def dpPolicy (n : ℕ) (prior : BetaPrior) : MarkovPolicy :=
  unconstrainedBellmanPolicy n (priorMarginalLikelihood (betaPriorMeasure prior)) 1
    (posteriorMeanReward n prior)

theorem dpPolicy_def (n : ℕ) (prior : BetaPrior) :
    dpPolicy n prior =
      unconstrainedBellmanPolicy n (priorMarginalLikelihood (betaPriorMeasure prior)) 1
        (posteriorMeanReward n prior) := by rfl

/-- The DP policy `dpPolicy n prior` is deterministic ($\{0, 1\}$-valued) at every state. -/
theorem dpPolicy_mem_zero_one (n : ℕ) (prior : BetaPrior) (x : ArmCounts) :
    dpPolicy n prior x = 0 ∨ dpPolicy n prior x = 1 := by
  rcases unconstrainedBellmanPolicy_mem_pair n
      (priorMarginalLikelihood (betaPriorMeasure prior)) 1
      (posteriorMeanReward n prior) x with h | h
  · exact Or.inr (by simpa [dpPolicy_def] using h)
  · exact Or.inl (by rw [dpPolicy_def, h]; norm_num)

/-- `dpPolicy n prior` is $1$-admissible. -/
theorem isAdmissiblePolicy_dpPolicy (n : ℕ) (prior : BetaPrior) :
    IsAdmissiblePolicy 1 (dpPolicy n prior) :=
  isAdmissiblePolicy_unconstrainedBellmanPolicy n _ (by norm_num) _

/-- `dpPolicy n prior` is optimal for the unconstrained Bayesian MDP at $p = 1$. -/
theorem isOptimal_dpPolicy (n : ℕ) (prior : BetaPrior) :
    IsOptimalMeasureCMDP (∅ : Finset Unit) n 1 (betaPriorMeasure prior)
      (posteriorMeanReward n prior) (fun _ ↦ betaPriorMeasure prior)
      (fun _ _ _ ↦ 0) (fun _ ↦ 0) (dpPolicy n prior) := by
  refine (isOptimalMeasureCMDP_def ..).mpr ⟨(isFeasibleMeasureCMDP_def ..).mpr
    ⟨isAdmissiblePolicy_dpPolicy n prior, fun _ hc ↦ absurd hc (Finset.notMem_empty _)⟩,
    fun π' hπ' ↦ ?_⟩
  rw [priorExpectedTotalReward_eq_expectedTotalReward,
    priorExpectedTotalReward_eq_expectedTotalReward]
  exact expectedTotalReward_le_unconstrainedBellmanPolicy n
    (priorMarginalLikelihood (betaPriorMeasure prior))
    (by norm_num) le_rfl (isActionAffine_posteriorMeanReward n prior)
    ((isFeasibleMeasureCMDP_def ..).mp hπ').1

/-- Existence of a deterministic $\{0, 1\}$-valued optimal Markov policy for the Section 4 `DP`
baseline. -/
theorem exists_optimal_dpPolicy (n : ℕ) (prior : BetaPrior) :
    ∃ πStar : MarkovPolicy,
      (∀ x : ArmCounts, πStar x = 0 ∨ πStar x = 1) ∧
      IsOptimalMeasureCMDP (∅ : Finset Unit) n 1 (betaPriorMeasure prior)
        (posteriorMeanReward n prior) (fun _ ↦ betaPriorMeasure prior)
        (fun _ _ _ ↦ 0) (fun _ ↦ 0) πStar :=
  ⟨dpPolicy n prior, dpPolicy_mem_zero_one n prior, isOptimal_dpPolicy n prior⟩

/-- Step reward for Constrained Randomized Dynamic Programming (`CRDP`), subtracting a terminal
penalty $-n$ whenever $\min_a n_a(\boldsymbol{x}_n) < 0.15 n$. -/
noncomputable def crdpReward (n : ℕ) (prior : BetaPrior) (x : ArmCounts) (δ : ℝ) : ℝ :=
  posteriorMeanReward n prior x δ -
    if x ∈ stateSpaceAt n ∧ ((min x.nC x.nD : ℕ) : ℝ) < (3 / 20 : ℝ) * (n : ℝ) then
      (n : ℝ) else 0

theorem crdpReward_def (n : ℕ) (prior : BetaPrior) (x : ArmCounts) (δ : ℝ) :
    crdpReward n prior x δ =
      posteriorMeanReward n prior x δ -
        if x ∈ stateSpaceAt n ∧ ((min x.nC x.nD : ℕ) : ℝ) < (3 / 20 : ℝ) * (n : ℝ) then
          (n : ℝ) else 0 := by rfl

/-- `crdpReward` is action-affine. -/
theorem isActionAffine_crdpReward (n : ℕ) (prior : BetaPrior) :
    IsActionAffine n (crdpReward n prior) := by
  rw [isActionAffine_def]
  have hr := (isActionAffine_def n (posteriorMeanReward n prior)).mp
    (isActionAffine_posteriorMeanReward n prior)
  refine ⟨fun x ↦ ?_, fun x hx δ₁ δ₂ ↦ ?_⟩
  · rcases hr.1 x with ⟨a, b, hab⟩
    let pen : ℝ :=
      if x ∈ stateSpaceAt n ∧ ((min x.nC x.nD : ℕ) : ℝ) < (3 / 20 : ℝ) * (n : ℝ) then
        (n : ℝ) else 0
    exact ⟨a, b - pen, fun δ ↦ by rw [crdpReward_def, hab]; dsimp only [pen]; ring⟩
  · simp [crdpReward_def, hr.2 x hx δ₁ δ₂]

/-- `CRDP` baseline Markov policy maximizing `crdpReward` at randomization degree $p = 0.9$. -/
noncomputable def crdpPolicy (n : ℕ) (prior : BetaPrior) : MarkovPolicy :=
  unconstrainedBellmanPolicy n (priorMarginalLikelihood (betaPriorMeasure prior)) (9 / 10)
    (crdpReward n prior)

theorem crdpPolicy_def (n : ℕ) (prior : BetaPrior) :
    crdpPolicy n prior =
      unconstrainedBellmanPolicy n (priorMarginalLikelihood (betaPriorMeasure prior))
        (9 / 10) (crdpReward n prior) := by rfl

/-- Existence of an optimal Markov policy for the Section 4 `CRDP` baseline at $p = 9/10$. -/
theorem exists_optimal_crdpPolicy (n : ℕ) (prior : BetaPrior) :
    ∃ πStar : MarkovPolicy,
      IsOptimalMeasureCMDP (∅ : Finset Unit) n (9 / 10) (betaPriorMeasure prior)
        (crdpReward n prior) (fun _ ↦ betaPriorMeasure prior)
        (fun _ _ _ ↦ 0) (fun _ ↦ 0) πStar := by
  refine ⟨crdpPolicy n prior, (isOptimalMeasureCMDP_def ..).mpr
    ⟨(isFeasibleMeasureCMDP_def ..).mpr
      ⟨isAdmissiblePolicy_unconstrainedBellmanPolicy n _ (by norm_num) _,
        fun _ hc ↦ absurd hc (Finset.notMem_empty _)⟩, fun π' hπ' ↦ ?_⟩⟩
  rw [priorExpectedTotalReward_eq_expectedTotalReward,
    priorExpectedTotalReward_eq_expectedTotalReward]
  exact expectedTotalReward_le_unconstrainedBellmanPolicy n
    (priorMarginalLikelihood (betaPriorMeasure prior))
    (by norm_num) (by norm_num) (isActionAffine_crdpReward n prior)
    ((isFeasibleMeasureCMDP_def ..).mp hπ').1

/-- Under any positive Beta prior, the closed square $[0, 1]^2$ and half-open square $[0, 1)^2$
(the `cmdpE1Grid` cell) assign equal probability mass $1$ and equal conditional prior measures, so
Section 4.2's $\mathcal{S} = \{[0, 1]^2\}$ matches `cmdpE1Grid`. -/
theorem truncatedBetaPriorMeasure_cmdpE1Grid_eq_self {prior : BetaPrior}
    (hprior : IsPosBetaPrior prior) :
    truncatedBetaPriorMeasure prior ⟨0, 1, 0, 1⟩ = betaPriorMeasure prior := by
  have _ := isProbabilityMeasure_betaPriorMeasure hprior
  rw [truncatedBetaPriorMeasure_def]
  have hae : ∀ᵐ θ ∂betaPriorMeasure prior, θ ∈ (⟨0, 1, 0, 1⟩ : ParamRect).toSet := by
    filter_upwards [ae_mem_Ioo_betaPriorMeasure prior] with θ hθ
    rw [ParamRect.mem_toSet]
    exact ⟨⟨(hθ .C).1.le, (hθ .C).2⟩, ⟨(hθ .D).1.le, (hθ .D).2⟩⟩
  have hs : MeasurableSet (⟨0, 1, 0, 1⟩ : ParamRect).toSet :=
    measurableSet_paramRect_toSet ⟨0, 1, 0, 1⟩
  have hcompl0 : betaPriorMeasure prior ((⟨0, 1, 0, 1⟩ : ParamRect).toSetᶜ) = 0 :=
    MeasureTheory.ae_iff.mp hae
  have hs1 : betaPriorMeasure prior (⟨0, 1, 0, 1⟩ : ParamRect).toSet = 1 := by
    have hcomp := MeasureTheory.measure_compl hs
      (MeasureTheory.measure_ne_top (betaPriorMeasure prior) _)
    rw [hcompl0, MeasureTheory.measure_univ] at hcomp
    have hle : betaPriorMeasure prior (⟨0, 1, 0, 1⟩ : ParamRect).toSet ≤ 1 := by
      simpa using MeasureTheory.prob_le_one (μ := betaPriorMeasure prior)
        (s := (⟨0, 1, 0, 1⟩ : ParamRect).toSet)
    exact le_antisymm hle (tsub_eq_zero_iff_le.mp hcomp.symm)
  ext t ht
  rw [ProbabilityTheory.cond_apply hs, hs1, inv_one, one_mul]
  have hdiff0 : betaPriorMeasure prior (t \ (⟨0, 1, 0, 1⟩ : ParamRect).toSet) = 0 :=
    MeasureTheory.measure_mono_null (Set.sdiff_subset_compl t _) hcompl0
  have hsub : (⟨0, 1, 0, 1⟩ : ParamRect).toSet ∩ t ⊆ t := Set.inter_subset_right
  have heq_sdiff := MeasureTheory.measure_sdiff (μ := betaPriorMeasure prior)
    hsub (hs.inter ht).nullMeasurableSet (MeasureTheory.measure_ne_top (betaPriorMeasure prior) _)
  have hsdiff_eq : t \ ((⟨0, 1, 0, 1⟩ : ParamRect).toSet ∩ t) =
      t \ (⟨0, 1, 0, 1⟩ : ParamRect).toSet := by
    ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
  rw [hsdiff_eq, hdiff0] at heq_sdiff
  have hle : betaPriorMeasure prior ((⟨0, 1, 0, 1⟩ : ParamRect).toSet ∩ t) ≤
      betaPriorMeasure prior t := MeasureTheory.measure_mono hsub
  have := tsub_eq_zero_iff_le.mp heq_sdiff.symm
  exact le_antisymm hle this

/-- Patient-benefit $0.85$ upper bound (Section 4.1, line 727): at any nonzero horizon $n$, if
every positive-probability terminal state satisfies $\min_a n_a(\boldsymbol{x}_n) \ge 0.15 n$,
then `patientBenefit n θ π ≤ 17 / 20`. -/
theorem patientBenefit_le_of_min_arm_fraction {n : ℕ} (hn : n ≠ 0)
    {θ : Param} {p : ℝ} {π : MarkovPolicy} (hθ : IsArmProb θ) (hp : p ≤ 1)
    (hπ : IsAdmissiblePolicy p π)
    (hmin : ∀ x ∈ stateSpaceAt n, 0 < stateProb θ π n x →
      (3 / 20 : ℝ) * (n : ℝ) ≤ ((min x.nC x.nD : ℕ) : ℝ)) :
    patientBenefit n θ π ≤ 17 / 20 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hC : expectState θ π n (fun x ↦ (x.nC : ℝ) / (n : ℝ)) ≤ 17 / 20 := by
    calc expectState θ π n (fun x ↦ (x.nC : ℝ) / (n : ℝ))
        = ∑ x ∈ stateSpaceAt n, stateProb θ π n x * ((x.nC : ℝ) / (n : ℝ)) :=
          expectState_def ..
      _ ≤ ∑ x ∈ stateSpaceAt n, stateProb θ π n x * (17 / 20 : ℝ) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hprob_nn := stateProb_nonneg hθ hp hπ n x
          rcases eq_or_lt_of_le hprob_nn with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ hprob_nn
            have hmin_x := hmin x hx hpos
            have hle_nD : (3 / 20 : ℝ) * (n : ℝ) ≤ (x.nD : ℝ) := by
              have hm : ((min x.nC x.nD : ℕ) : ℝ) ≤ (x.nD : ℝ) := by
                exact_mod_cast Nat.min_le_right x.nC x.nD
              exact hmin_x.trans hm
            have hsum : (x.nC : ℝ) + (x.nD : ℝ) = (n : ℝ) := by
              exact_mod_cast (mem_stateSpaceAt.mp hx).2.2
            exact (div_le_iff₀ hn_pos).mpr (by linarith)
      _ = 17 / 20 := by
          rw [← expectState_def, expectState_const]
  have hD : expectState θ π n (fun x ↦ 1 - (x.nC : ℝ) / (n : ℝ)) ≤ 17 / 20 := by
    calc expectState θ π n (fun x ↦ 1 - (x.nC : ℝ) / (n : ℝ))
        = ∑ x ∈ stateSpaceAt n, stateProb θ π n x * (1 - (x.nC : ℝ) / (n : ℝ)) :=
          expectState_def ..
      _ ≤ ∑ x ∈ stateSpaceAt n, stateProb θ π n x * (17 / 20 : ℝ) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hprob_nn := stateProb_nonneg hθ hp hπ n x
          rcases eq_or_lt_of_le hprob_nn with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ hprob_nn
            have hmin_x := hmin x hx hpos
            have hle_nC : (3 / 20 : ℝ) * (n : ℝ) ≤ (x.nC : ℝ) := by
              have hm : ((min x.nC x.nD : ℕ) : ℝ) ≤ (x.nC : ℝ) := by
                exact_mod_cast Nat.min_le_left x.nC x.nD
              exact hmin_x.trans hm
            have hfrac : (3 / 20 : ℝ) ≤ (x.nC : ℝ) / (n : ℝ) :=
              (le_div_iff₀ hn_pos).mpr hle_nC
            linarith
      _ = 17 / 20 := by
          rw [← expectState_def, expectState_const]
  rw [patientBenefit_def]
  rcases lt_trichotomy (θ .C) (θ .D) with hlt | heq | hgt
  · have hng : ¬ (θ .C > θ .D) := not_lt.mpr hlt.le
    simp only [hlt, hng, ne_of_lt hlt, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    exact hD
  · simp only [heq, lt_self_iff_false, ↓reduceIte, mul_zero, add_zero, mul_one, zero_add]
    norm_num
  · have hnl : ¬ (θ .D > θ .C) := not_lt.mpr hgt.le
    simp only [hgt, hnl, ne_of_gt hgt, ↓reduceIte, mul_one, mul_zero, add_zero]
    exact hC

end Papers.arxiv_2401_15694
