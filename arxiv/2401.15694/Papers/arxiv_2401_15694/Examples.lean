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
public import Papers.arxiv_2401_15694.BayesianLikelihood
public import Papers.arxiv_2401_15694.LinearProgram
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# CMDP Examples: CMDP-T and CMDP-E

This module formalizes the first two Constrained Markov Decision Process (CMDP) application models
from Section 3.1 (`CMDP-T`, `CMDP-E`) and the `CMDP-E1`/`CMDP-E2` grids from Section 4.2 for
`arXiv:2401.15694v1`. All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_15694.diagParam`,
  `Papers.arxiv_2401_15694.nullBetaPriorMeasure`,
  `Papers.arxiv_2401_15694.nullMarginalLikelihood`,
  `Papers.arxiv_2401_15694.nullPredictiveTransition`,
  `Papers.arxiv_2401_15694.cmdpTPrior`, `Papers.arxiv_2401_15694.cmdpTReward`,
  `Papers.arxiv_2401_15694.cmdpTBound`, `Papers.arxiv_2401_15694.exists_isOptimalCMDP_T`:
  Example 1 (`CMDP-T`) null-diagonal Beta prior, closed-form rising-factorial Beta-Binomial
  marginal likelihood, predictive transitions, type I error and power constraints, and existence of
  an optimal policy.
* `Papers.arxiv_2401_15694.ParamRect`,
  `Papers.arxiv_2401_15694.truncatedBetaPriorMeasure`,
  `Papers.arxiv_2401_15694.posteriorParamMeasure`,
  `Papers.arxiv_2401_15694.posteriorMSE`,
  `Papers.arxiv_2401_15694.cmdpERectConstraintReward`,
  `Papers.arxiv_2401_15694.cmdpE1Grid`, `Papers.arxiv_2401_15694.cmdpE2Grid`,
  `Papers.arxiv_2401_15694.exists_isOptimalCMDP_E`:
  Example 2 (`CMDP-E`) truncated Beta priors over parameter rectangles, exact posterior MSE law of
  total expectation, the 1-cell (`CMDP-E1`) and 25-cell (`CMDP-E2`) partitions of $[0, 1)^2$, and
  existence of an optimal policy.

## Source correspondence

* Section 3.1, Example 1 (`\label{example:CMDP-T}`,
  lines 326–358): `CMDP-T` definitions and theorems.
* Section 3.1, Example 2 (`\label{example: CMDP-E}`,
  lines 360–413) and Section 4.2 (lines 753–757): `CMDP-E` definitions, `cmdpE1Grid`, `cmdpE2Grid`.
-/

public section

namespace Papers.arxiv_2401_15694

private lemma measurable_bernoulliLikelihood (x : ArmCounts) :
    Measurable (fun θ : Param ↦ bernoulliLikelihood θ x) := by
  simp only [bernoulliLikelihood_def]
  refine Finset.measurable_prod Finset.univ fun a _ ↦ ?_
  exact ((measurable_pi_apply a).pow_const (x.s a)).mul
    ((measurable_const.sub (measurable_pi_apply a)).pow_const (x.n a - x.s a))

private lemma bernoulliLikelihood_le_one {θ : Param} (hθ : IsArmProb θ) (x : ArmCounts) :
    bernoulliLikelihood θ x ≤ 1 := by
  rw [bernoulliLikelihood_def, prod_arm]
  have hf : ∀ a : Arm, (θ a) ^ (x.s a) * (1 - θ a) ^ (x.n a - x.s a) ≤ 1 := fun a ↦ by
    calc (θ a) ^ (x.s a) * (1 - θ a) ^ (x.n a - x.s a)
        ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (hθ.nonneg a) (hθ.le_one a))
            (pow_le_one₀ (hθ.one_sub_nonneg a) (sub_le_self 1 (hθ.nonneg a)))
            (pow_nonneg (hθ.one_sub_nonneg a) _) zero_le_one
      _ = 1 := one_mul 1
  calc ((θ .C) ^ (x.s .C) * (1 - θ .C) ^ (x.n .C - x.s .C)) *
         ((θ .D) ^ (x.s .D) * (1 - θ .D) ^ (x.n .D - x.s .D))
      ≤ 1 * 1 := mul_le_mul (hf .C) (hf .D)
          (mul_nonneg (pow_nonneg (hθ.nonneg .D) _) (pow_nonneg (hθ.one_sub_nonneg .D) _))
          zero_le_one
    _ = 1 := one_mul 1

private lemma beta_add_nat_left_div {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (s : ℕ) :
    ProbabilityTheory.beta (α + (s : ℝ)) β / ProbabilityTheory.beta α β =
      (∏ i ∈ Finset.range s, (α + (i : ℝ))) /
        (∏ k ∈ Finset.range s, (α + β + (k : ℝ))) := by
  induction s with
  | zero => simp [div_self (ne_of_gt (ProbabilityTheory.beta_pos hα hβ))]
  | succ s ih =>
    have hαs : α + (s : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) s]
    have hαsβ : α + (s : ℝ) + β ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) s]
    have hstep : α + ((s + 1 : ℕ) : ℝ) = α + (s : ℝ) + 1 := by push_cast; ring
    rw [hstep, ProbabilityTheory.beta_add_one_left hαs hαsβ,
      mul_div_assoc, ih, Finset.prod_range_succ, Finset.prod_range_succ, div_mul_div_comm]
    congr 1 <;> ring

private lemma beta_add_nat_div_beta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (s f : ℕ) :
    ProbabilityTheory.beta (α + (s : ℝ)) (β + (f : ℝ)) / ProbabilityTheory.beta α β =
      ((∏ i ∈ Finset.range s, (α + (i : ℝ))) *
        (∏ j ∈ Finset.range f, (β + (j : ℝ)))) /
      (∏ k ∈ Finset.range (s + f), (α + β + (k : ℝ))) := by
  induction f with
  | zero => simpa using beta_add_nat_left_div hα hβ s
  | succ f ih =>
    have hβf : β + (f : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) f]
    have hsum : β + (f : ℝ) + (α + (s : ℝ)) ≠ 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) f]
    have hstep : β + ((f + 1 : ℕ) : ℝ) = β + (f : ℝ) + 1 := by push_cast; ring
    have hcomm : ProbabilityTheory.beta (α + (s : ℝ)) (β + (f : ℝ) + 1) =
        (β + (f : ℝ)) / (α + β + ((s + f : ℕ) : ℝ)) *
          ProbabilityTheory.beta (α + (s : ℝ)) (β + (f : ℝ)) := by
      rw [ProbabilityTheory.beta_comm, ProbabilityTheory.beta_add_one_left hβf hsum,
        ProbabilityTheory.beta_comm (β + (f : ℝ))]
      congr 2; push_cast; ring
    rw [hstep, hcomm, mul_div_assoc, ih, show s + (f + 1) = (s + f) + 1 by omega,
      Finset.prod_range_succ (fun j ↦ β + (j : ℝ)) f,
      Finset.prod_range_succ (fun k ↦ α + β + (k : ℝ)) (s + f), div_mul_div_comm]
    congr 1 <;> ring

/-- For any finite measure $\mu$ supported a.e. on $[0, 1]^2$, the total expected reward of a
terminal state function supported on $\mathcal{X}_n$ equals the $\mu$-integral of its
frequentist state expectation at horizon $n$. -/
theorem priorExpectedTotalReward_terminal_eq_integral_expectState (n : ℕ)
    (μ : MeasureTheory.Measure Param) [MeasureTheory.IsFiniteMeasure μ]
    (hμ : ∀ᵐ θ ∂μ, IsArmProb θ) (f : ArmCounts → ℝ) (π : MarkovPolicy) :
    priorExpectedTotalReward n μ (fun x _ ↦ if x ∈ stateSpaceAt n then f x else 0) π =
      ∫ θ, expectState θ π n f ∂μ := by
  have hterm : ∀ x ∈ nonTerminalStateSpace n,
      (fun x _ ↦ if x ∈ stateSpaceAt n then f x else 0) x (π x) = 0 := fun x hx ↦ by
    have hdisj : x ∉ stateSpaceAt n :=
      Finset.disjoint_left.mp (disjoint_nonTerminalStateSpace_stateSpaceAt n) hx
    simp [hdisj]
  rw [@priorExpectedTotalReward_of_terminal n μ
    (fun x _ ↦ if x ∈ stateSpaceAt n then f x else 0) π hterm]
  have hinter : ∀ x ∈ stateSpaceAt n,
      priorStateProb μ π n x * (if x ∈ stateSpaceAt n then f x else 0) =
        ∫ θ, stateProb θ π n x * f x ∂μ := fun x hx ↦ by
    simp only [ite_eq_left hx, priorStateProb_def, ← MeasureTheory.integral_mul_const]
  rw [Finset.sum_congr rfl hinter, ← MeasureTheory.integral_finsetSum]
  · simp_rw [expectState_def]
  · intro x _
    simp_rw [stateProb_eq_pathWeight_mul_bernoulliLikelihood, mul_assoc]
    exact ((bernoulliLikelihood_integrable hμ x).mul_const (f x)).const_mul (pathWeight π n x)

/-! ### 1. Example 1: Control of Power and Type I Error (CMDP-T) -/

/-- Diagonal embedding $u \mapsto (u, u)$ mapping a scalar success probability into the null
locus $\{\boldsymbol{\theta} \in \mathrm{Param} : \theta_{\mathrm{C}} = \theta_{\mathrm{D}}\}$.
-/
def diagParam (u : ℝ) : Param := fun _ ↦ u

theorem diagParam_def (u : ℝ) : diagParam u = fun _ ↦ u := by rfl

@[simp, grind =]
theorem diagParam_apply (u : ℝ) (a : Arm) : diagParam u a = u := by rfl

private lemma measurable_diagParam : Measurable diagParam :=
  measurable_pi_iff.mpr fun _ ↦ measurable_id

/-- Null-hypothesis diagonal Beta prior $\Pi_0$ obtained by pushing $\mathrm{Beta}(\tilde{s}_0,
\tilde{f}_0)$ forward along `diagParam`. -/
noncomputable def nullBetaPriorMeasure (s0 f0 : ℝ) : MeasureTheory.Measure Param :=
  (ProbabilityTheory.betaMeasure s0 f0).map diagParam

theorem nullBetaPriorMeasure_def (s0 f0 : ℝ) :
    nullBetaPriorMeasure s0 f0 = (ProbabilityTheory.betaMeasure s0 f0).map diagParam := by rfl

/-- When $\tilde{s}_0 > 0$ and $\tilde{f}_0 > 0$, `nullBetaPriorMeasure s0 f0` is a probability
measure on `Param`. -/
theorem isProbabilityMeasure_nullBetaPriorMeasure {s0 f0 : ℝ} (hs0 : 0 < s0) (hf0 : 0 < f0) :
    MeasureTheory.IsProbabilityMeasure (nullBetaPriorMeasure s0 f0) := by
  have _ := ProbabilityTheory.isProbabilityMeasureBeta hs0 hf0
  rw [nullBetaPriorMeasure_def]
  exact (MeasureTheory.Measure.isProbabilityMeasure_map_iff
    measurable_diagParam.aemeasurable).mpr inferInstance

/-- Almost every parameter vector drawn from `nullBetaPriorMeasure s0 f0` satisfies
$\theta_{\mathrm{C}} = \theta_{\mathrm{D}}$ and $\boldsymbol{\theta} \in [0, 1]^2$. -/
theorem ae_mem_diag_nullBetaPriorMeasure (s0 f0 : ℝ) :
    ∀ᵐ θ ∂nullBetaPriorMeasure s0 f0, θ .C = θ .D ∧ IsArmProb θ := by
  have hms : MeasurableSet {θ : Param | θ .C = θ .D ∧ IsArmProb θ} := by
    have h1 : MeasurableSet {θ : Param | θ .C = θ .D} :=
      measurableSet_eq_fun (measurable_pi_apply Arm.C) (measurable_pi_apply Arm.D)
    have h2 : MeasurableSet {θ : Param | IsArmProb θ} := by
      have heq : {θ : Param | IsArmProb θ} =
          ((fun θ : Param ↦ θ .C) ⁻¹' Set.Icc 0 1) ∩
            ((fun θ : Param ↦ θ .D) ⁻¹' Set.Icc 0 1) := by
        ext θ; simp [isArmProb_iff]
      rw [heq]
      exact (measurableSet_Icc.preimage (measurable_pi_apply Arm.C)).inter
        (measurableSet_Icc.preimage (measurable_pi_apply Arm.D))
    exact h1.inter h2
  rw [nullBetaPriorMeasure_def, MeasureTheory.ae_map_iff measurable_diagParam.aemeasurable hms]
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure s0 f0] with u hu
  refine ⟨rfl, (isArmProb_iff _).mpr ⟨⟨hu.1.le, hu.2.le⟩, ⟨hu.1.le, hu.2.le⟩⟩⟩

/-- Almost every parameter vector drawn from `nullBetaPriorMeasure s0 f0` lies in $[0, 1]^2$. -/
theorem ae_isArmProb_nullBetaPriorMeasure (s0 f0 : ℝ) :
    ∀ᵐ θ ∂nullBetaPriorMeasure s0 f0, IsArmProb θ := by
  filter_upwards [ae_mem_diag_nullBetaPriorMeasure s0 f0] with θ hθ using hθ.2

/-- Prior marginal data likelihood $q_0(\boldsymbol{x})$ under the null-diagonal Beta prior
`nullBetaPriorMeasure s0 f0`. -/
noncomputable def nullMarginalLikelihood (s0 f0 : ℝ) (x : ArmCounts) : ℝ :=
  priorMarginalLikelihood (nullBetaPriorMeasure s0 f0) x

theorem nullMarginalLikelihood_def (s0 f0 : ℝ) (x : ArmCounts) :
    nullMarginalLikelihood s0 f0 x =
      priorMarginalLikelihood (nullBetaPriorMeasure s0 f0) x := by rfl

/-- Closed-form rising-factorial Beta-Binomial evaluation of `nullMarginalLikelihood s0 f0 x` for
any state counts satisfying $s_{\mathrm{C}} \le n_{\mathrm{C}}$ and $s_{\mathrm{D}} \le
n_{\mathrm{D}}$. -/
theorem nullMarginalLikelihood_eq {s0 f0 : ℝ} (hs0 : 0 < s0) (hf0 : 0 < f0)
    {x : ArmCounts} (hsC : x.sC ≤ x.nC) (hsD : x.sD ≤ x.nD) :
    nullMarginalLikelihood s0 f0 x =
      ((∏ i ∈ Finset.range x.totalSuccesses, (s0 + (i : ℝ))) *
        (∏ j ∈ Finset.range (x.totalAllocations - x.totalSuccesses), (f0 + (j : ℝ)))) /
      (∏ k ∈ Finset.range x.totalAllocations, (s0 + f0 + (k : ℝ))) := by
  rw [nullMarginalLikelihood_def, priorMarginalLikelihood_def, nullBetaPriorMeasure_def,
    MeasureTheory.integral_map measurable_diagParam.aemeasurable
      (measurable_bernoulliLikelihood x).aestronglyMeasurable]
  have hfun : (fun u : ℝ ↦ bernoulliLikelihood (diagParam u) x) =
      fun u : ℝ ↦ u ^ (x.totalSuccesses : ℝ) *
        (1 - u) ^ ((x.totalAllocations - x.totalSuccesses : ℕ) : ℝ) := by
    ext u
    have hfail : (x.nC - x.sC) + (x.nD - x.sD) = x.totalAllocations - x.totalSuccesses := by
      rw [ArmCounts.totalAllocations_def, ArmCounts.totalSuccesses_def]; omega
    rw [bernoulliLikelihood_def, prod_arm]
    simp only [diagParam_apply, ArmCounts.s_C, ArmCounts.n_C, ArmCounts.s_D, ArmCounts.n_D,
      Real.rpow_natCast]
    calc (u ^ x.sC * (1 - u) ^ (x.nC - x.sC)) * (u ^ x.sD * (1 - u) ^ (x.nD - x.sD))
        = (u ^ x.sC * u ^ x.sD) * ((1 - u) ^ (x.nC - x.sC) * (1 - u) ^ (x.nD - x.sD)) := by ring
      _ = u ^ (x.sC + x.sD) * (1 - u) ^ ((x.nC - x.sC) + (x.nD - x.sD)) := by
          rw [← pow_add, ← pow_add]
      _ = u ^ x.totalSuccesses * (1 - u) ^ (x.totalAllocations - x.totalSuccesses) := by
          rw [hfail, ArmCounts.totalSuccesses_def]
  have hle : x.totalSuccesses ≤ x.totalAllocations := by
    rw [ArmCounts.totalSuccesses_def, ArmCounts.totalAllocations_def]; omega
  rw [hfun, TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hs0 hf0
      (by positivity) (by positivity),
    beta_add_nat_div_beta hs0 hf0 x.totalSuccesses (x.totalAllocations - x.totalSuccesses),
    Nat.add_sub_of_le hle]

/-- Under $\tilde{s}_0 > 0$ and $\tilde{f}_0 > 0$, `nullMarginalLikelihood s0 f0 x` is strictly
positive whenever $s_{\mathrm{C}} \le n_{\mathrm{C}}$ and $s_{\mathrm{D}} \le n_{\mathrm{D}}$. -/
theorem nullMarginalLikelihood_pos {s0 f0 : ℝ} (hs0 : 0 < s0) (hf0 : 0 < f0)
    {x : ArmCounts} (hsC : x.sC ≤ x.nC) (hsD : x.sD ≤ x.nD) :
    0 < nullMarginalLikelihood s0 f0 x := by
  rw [nullMarginalLikelihood_eq hs0 hf0 hsC hsD]
  refine div_pos (mul_pos ?_ ?_) ?_
  · exact Finset.prod_pos fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i]
  · exact Finset.prod_pos fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  · exact Finset.prod_pos fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Explicit null-prior predictive transition kernel $q_0(\boldsymbol{x}_{t+1}, \boldsymbol{x}_t,
\delta_t)$ with pooled posterior success probability
$\tilde{s}(\boldsymbol{x}) / \tilde{n}(\boldsymbol{x}) = (s(\boldsymbol{x}) + \tilde{s}_0) /
(n(\boldsymbol{x}) + \tilde{s}_0 + \tilde{f}_0)$. -/
noncomputable def nullPredictiveTransition (s0 f0 : ℝ) (xNext x : ArmCounts) (δ : ℝ) : ℝ :=
  let pSucc := ((x.totalSuccesses : ℝ) + s0) / ((x.totalAllocations : ℝ) + s0 + f0)
  if xNext = x + deltaSuccess .C then δ * pSucc
  else if xNext = x + deltaFailure .C then δ * (1 - pSucc)
  else if xNext = x + deltaSuccess .D then (1 - δ) * pSucc
  else if xNext = x + deltaFailure .D then (1 - δ) * (1 - pSucc)
  else 0

theorem nullPredictiveTransition_def (s0 f0 : ℝ) (xNext x : ArmCounts) (δ : ℝ) :
    nullPredictiveTransition s0 f0 xNext x δ =
      let pSucc := ((x.totalSuccesses : ℝ) + s0) / ((x.totalAllocations : ℝ) + s0 + f0)
      if xNext = x + deltaSuccess .C then δ * pSucc
      else if xNext = x + deltaFailure .C then δ * (1 - pSucc)
      else if xNext = x + deltaSuccess .D then (1 - δ) * pSucc
      else if xNext = x + deltaFailure .D then (1 - δ) * (1 - pSucc)
      else 0 := by rfl

/-- On $\mathcal{X}_{<n}$, the marginal predictive transition associated with
`nullMarginalLikelihood s0 f0` coincides with the explicit formula `nullPredictiveTransition`. -/
theorem marginalPredictiveTransition_nullMarginalLikelihood_eq_nullPredictiveTransition
    {n : ℕ} {s0 f0 : ℝ} (hs0 : 0 < s0) (hf0 : 0 < f0)
    {x : ArmCounts} (hx : x ∈ nonTerminalStateSpace n) (xNext : ArmCounts) (δ : ℝ) :
    marginalPredictiveTransition (nullMarginalLikelihood s0 f0) xNext x δ =
      nullPredictiveTransition s0 f0 xNext x δ := by
  rcases mem_nonTerminalStateSpace.mp hx with ⟨hsC, hsD, _⟩
  have hpos : 0 < nullMarginalLikelihood s0 f0 x :=
    nullMarginalLikelihood_pos hs0 hf0 hsC hsD
  have htot : x.totalSuccesses ≤ x.totalAllocations := by
    rw [ArmCounts.totalSuccesses_def, ArmCounts.totalAllocations_def]; omega
  have hdenom_ne : (x.totalAllocations : ℝ) + s0 + f0 ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) x.totalAllocations]
  have hqS : ∀ a : Arm,
      nullMarginalLikelihood s0 f0 (x + deltaSuccess a) / nullMarginalLikelihood s0 f0 x =
        ((x.totalSuccesses : ℝ) + s0) / ((x.totalAllocations : ℝ) + s0 + f0) := fun a ↦ by
    have hsC' : (x + deltaSuccess a).sC ≤ (x + deltaSuccess a).nC := by cases a <;> simp <;> omega
    have hsD' : (x + deltaSuccess a).sD ≤ (x + deltaSuccess a).nD := by cases a <;> simp <;> omega
    have hsucc : (x + deltaSuccess a).totalSuccesses = x.totalSuccesses + 1 := by
      cases a <;> simp [ArmCounts.totalSuccesses_def] <;> omega
    have halloc : (x + deltaSuccess a).totalAllocations = x.totalAllocations + 1 := by
      cases a <;> simp [ArmCounts.totalAllocations_def] <;> omega
    have hsub : x.totalSuccesses + 1 ≤ x.totalAllocations + 1 := by omega
    rw [nullMarginalLikelihood_eq hs0 hf0 hsC' hsD', nullMarginalLikelihood_eq hs0 hf0 hsC hsD,
      hsucc, halloc, Nat.add_sub_add_right, Finset.prod_range_succ, Finset.prod_range_succ,
      div_div_div_eq]
    have hnum_ne : (∏ i ∈ Finset.range x.totalSuccesses, (s0 + (i : ℝ))) *
        (∏ j ∈ Finset.range (x.totalAllocations - x.totalSuccesses), (f0 + (j : ℝ))) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i])
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hden_ne : (∏ k ∈ Finset.range x.totalAllocations, (s0 + f0 + (k : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
    field_simp [hnum_ne, hden_ne, hdenom_ne]
    ring
  have hqF : ∀ a : Arm,
      nullMarginalLikelihood s0 f0 (x + deltaFailure a) / nullMarginalLikelihood s0 f0 x =
        1 - ((x.totalSuccesses : ℝ) + s0) / ((x.totalAllocations : ℝ) + s0 + f0) := fun a ↦ by
    have hsC' : (x + deltaFailure a).sC ≤ (x + deltaFailure a).nC := by cases a <;> simp <;> omega
    have hsD' : (x + deltaFailure a).sD ≤ (x + deltaFailure a).nD := by cases a <;> simp <;> omega
    have hsucc : (x + deltaFailure a).totalSuccesses = x.totalSuccesses := by
      cases a <;> simp [ArmCounts.totalSuccesses_def]
    have halloc : (x + deltaFailure a).totalAllocations = x.totalAllocations + 1 := by
      cases a <;> simp [ArmCounts.totalAllocations_def] <;> omega
    have hsub : x.totalAllocations + 1 - x.totalSuccesses =
        (x.totalAllocations - x.totalSuccesses) + 1 := by omega
    rw [nullMarginalLikelihood_eq hs0 hf0 hsC' hsD', nullMarginalLikelihood_eq hs0 hf0 hsC hsD,
      hsucc, halloc, hsub, Finset.prod_range_succ, Finset.prod_range_succ]
    have hcast : ((x.totalAllocations - x.totalSuccesses : ℕ) : ℝ) =
        (x.totalAllocations : ℝ) - (x.totalSuccesses : ℝ) := Nat.cast_sub htot
    have hnum_ne : (∏ i ∈ Finset.range x.totalSuccesses, (s0 + (i : ℝ))) *
        (∏ j ∈ Finset.range (x.totalAllocations - x.totalSuccesses), (f0 + (j : ℝ))) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i])
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hden_ne : (∏ k ∈ Finset.range x.totalAllocations, (s0 + f0 + (k : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
    field_simp [hnum_ne, hden_ne, hdenom_ne]
    rw [hcast]
    ring
  rw [marginalPredictiveTransition_def, nullPredictiveTransition_def]
  simp only [hpos, ↓reduceIte, hqS .C, hqF .C, hqS .D, hqF .D]

/-- Constraint prior family `![nullBetaPriorMeasure s0 f0, μ1]` for `CMDP-T`. -/
noncomputable def cmdpTPrior (s0 f0 : ℝ) (μ1 : MeasureTheory.Measure Param) :
    Fin 2 → MeasureTheory.Measure Param :=
  ![nullBetaPriorMeasure s0 f0, μ1]

theorem cmdpTPrior_def (s0 f0 : ℝ) (μ1 : MeasureTheory.Measure Param) :
    cmdpTPrior s0 f0 μ1 = ![nullBetaPriorMeasure s0 f0, μ1] := by rfl

@[simp, grind =]
theorem cmdpTPrior_zero (s0 f0 : ℝ) (μ1 : MeasureTheory.Measure Param) :
    cmdpTPrior s0 f0 μ1 0 = nullBetaPriorMeasure s0 f0 := by rfl

@[simp, grind =]
theorem cmdpTPrior_one (s0 f0 : ℝ) (μ1 : MeasureTheory.Measure Param) :
    cmdpTPrior s0 f0 μ1 1 = μ1 := by rfl

/-- Constraint step rewards $r_c(\boldsymbol{x}, \delta) = (-1)^c \mathbb{I}(\mathcal{T}
(\boldsymbol{x}_n) \le \alpha)$ supported on $\mathcal{X}_n$ for `CMDP-T`. -/
noncomputable def cmdpTReward (n : ℕ) (α : ℝ) : Fin 2 → ArmCounts → ℝ → ℝ :=
  fun c x _ ↦ if x ∈ stateSpaceAt n then
    (-1 : ℝ) ^ (c : ℕ) * (if fisherStatistic n x ≤ α then 1 else 0) else 0

theorem cmdpTReward_def (n : ℕ) (α : ℝ) (c : Fin 2) (x : ArmCounts) (δ : ℝ) :
    cmdpTReward n α c x δ = if x ∈ stateSpaceAt n then
      (-1 : ℝ) ^ (c : ℕ) * (if fisherStatistic n x ≤ α then 1 else 0) else 0 := by rfl

@[simp, grind =]
theorem cmdpTReward_zero (n : ℕ) (α : ℝ) (x : ArmCounts) (δ : ℝ) :
    cmdpTReward n α 0 x δ =
      if x ∈ stateSpaceAt n then (if fisherStatistic n x ≤ α then 1 else 0) else 0 := by
  simp [cmdpTReward_def]

@[simp, grind =]
theorem cmdpTReward_one (n : ℕ) (α : ℝ) (x : ArmCounts) (δ : ℝ) :
    cmdpTReward n α 1 x δ =
      if x ∈ stateSpaceAt n then -(if fisherStatistic n x ≤ α then 1 else 0) else 0 := by
  simp only [cmdpTReward_def, Fin.val_one, pow_one, neg_one_mul]

/-- Constraint bounds `![αStar, -(1 - β)]` for `CMDP-T`. -/
def cmdpTBound (αStar β : ℝ) : Fin 2 → ℝ := ![αStar, -(1 - β)]

theorem cmdpTBound_def (αStar β : ℝ) : cmdpTBound αStar β = ![αStar, -(1 - β)] := by rfl

@[simp, grind =] theorem cmdpTBound_zero (αStar β : ℝ) : cmdpTBound αStar β 0 = αStar := by rfl
@[simp, grind =] theorem cmdpTBound_one (αStar β : ℝ) : cmdpTBound αStar β 1 = -(1 - β) := by rfl

/-- Every constraint reward of `CMDP-T` is action-affine. -/
theorem isActionAffine_cmdpTReward (n : ℕ) (α : ℝ) (c : Fin 2) :
    IsActionAffine n (cmdpTReward n α c) := by
  rw [isActionAffine_def]
  exact ⟨fun x ↦ ⟨0, cmdpTReward n α c x 0, fun δ ↦ by simp [cmdpTReward_def]⟩,
    fun x _ _ _ ↦ rfl⟩

/-- Equation `(typeIerror)` for `CMDP-T`: the expected type I error constraint evaluates to the
$\Pi_0$-weighted average of the frequentist rejection rate. -/
theorem priorExpectedTotalReward_cmdpT_zero_eq {s0 f0 : ℝ} (hs0 : 0 < s0) (hf0 : 0 < f0)
    (n : ℕ) (α : ℝ) (π : MarkovPolicy) :
    priorExpectedTotalReward n (nullBetaPriorMeasure s0 f0) (cmdpTReward n α 0) π =
      ∫ θ, rejectionRate n α θ π ∂nullBetaPriorMeasure s0 f0 := by
  have _ := isProbabilityMeasure_nullBetaPriorMeasure hs0 hf0
  have heq : cmdpTReward n α 0 =
      fun x _ ↦ if x ∈ stateSpaceAt n then
        (if fisherStatistic n x ≤ α then (1 : ℝ) else 0) else 0 := by
    ext x δ; simp
  rw [heq, priorExpectedTotalReward_terminal_eq_integral_expectState n
    (nullBetaPriorMeasure s0 f0) (ae_isArmProb_nullBetaPriorMeasure s0 f0)]
  simp_rw [rejectionRate_def]

/-- Power constraint equivalence for `CMDP-T`: under any finite prior $\mu_1$ supported a.e. on
$[0, 1]^2$, the second CMDP constraint holds iff Bayesian expected power is at least $1 - \beta$.
-/
theorem priorExpectedTotalReward_cmdpT_one_iff (n : ℕ) (α β : ℝ)
    (μ1 : MeasureTheory.Measure Param) [MeasureTheory.IsFiniteMeasure μ1]
    (hμ1 : ∀ᵐ θ ∂μ1, IsArmProb θ) (π : MarkovPolicy) :
    priorExpectedTotalReward n μ1 (cmdpTReward n α 1) π ≤ -(1 - β) ↔
      1 - β ≤ ∫ θ, rejectionRate n α θ π ∂μ1 := by
  have heq : cmdpTReward n α 1 =
      fun x _ ↦ if x ∈ stateSpaceAt n then
        -(if fisherStatistic n x ≤ α then (1 : ℝ) else 0) else 0 := by
    ext x δ; simp
  rw [heq, priorExpectedTotalReward_terminal_eq_integral_expectState n μ1 hμ1]
  have hneg : (fun θ : Param ↦ expectState θ π n
      (fun x ↦ -(if fisherStatistic n x ≤ α then (1 : ℝ) else 0))) =
      fun θ : Param ↦ -rejectionRate n α θ π := by
    ext θ
    rw [rejectionRate_def, expectState_def, expectState_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hneg, MeasureTheory.integral_neg, neg_le_neg_iff]

/-- Under the null-diagonal prior $\Pi_0$, equal randomization achieves Bayesian expected type I
error at most $\alpha$ for every $\alpha \ge 0$. -/
theorem priorExpectedTotalReward_cmdpT_zero_equalRandomizationPolicy_le
    {s0 f0 : ℝ} (hs0 : 0 < s0) (hf0 : 0 < f0) (n : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    priorExpectedTotalReward n (nullBetaPriorMeasure s0 f0) (cmdpTReward n α 0)
      equalRandomizationPolicy ≤ α := by
  have _ := isProbabilityMeasure_nullBetaPriorMeasure hs0 hf0
  rw [priorExpectedTotalReward_cmdpT_zero_eq hs0 hf0]
  have hae : ∀ᵐ θ ∂nullBetaPriorMeasure s0 f0,
      rejectionRate n α θ equalRandomizationPolicy ≤ α := by
    filter_upwards [ae_mem_diag_nullBetaPriorMeasure s0 f0] with θ ⟨hdiag, hprob⟩
    exact rejectionRate_equalRandomizationPolicy_le_of_eq hprob hdiag hα
  have hint : MeasureTheory.Integrable
      (fun θ ↦ rejectionRate n α θ equalRandomizationPolicy)
      (nullBetaPriorMeasure s0 f0) := by
    have hmeas : Measurable (fun θ ↦ rejectionRate n α θ equalRandomizationPolicy) := by
      simp_rw [rejectionRate_def, expectState_def, stateProb_eq_pathWeight_mul_bernoulliLikelihood]
      exact Finset.measurable_sum _ fun x _ ↦
        ((measurable_const.mul (measurable_bernoulliLikelihood x)).mul measurable_const)
    refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_isArmProb_nullBetaPriorMeasure s0 f0] with θ hprob
    have hp12 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    have hadm := isAdmissiblePolicy_equalRandomizationPolicy (p := 1 / 2) le_rfl
    rw [Real.norm_of_nonneg (rejectionRate_nonneg hprob hp12 hadm)]
    exact rejectionRate_le_one hprob hp12 hadm
  calc ∫ θ, rejectionRate n α θ equalRandomizationPolicy ∂nullBetaPriorMeasure s0 f0
      ≤ ∫ _, α ∂nullBetaPriorMeasure s0 f0 :=
        MeasureTheory.integral_mono_ae hint (MeasureTheory.integrable_const α) hae
    _ = α := by simp

/-- Existence of an optimal Markov policy for `CMDP-T` whenever the problem is feasible under a
positive Beta objective prior and randomization degree $p \in [1/2, 1]$. -/
theorem exists_isOptimalCMDP_T {n : ℕ} {p s0 f0 α αStar β : ℝ} {prior : BetaPrior}
    (hprior : IsPosBetaPrior prior) (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1)
    (μ1 : MeasureTheory.Measure Param)
    (hfeas : ∃ π : MarkovPolicy,
      IsFeasibleMeasureCMDP Finset.univ n p (cmdpTPrior s0 f0 μ1)
        (cmdpTReward n α) (cmdpTBound αStar β) π) :
    ∃ πStar : MarkovPolicy,
      IsOptimalMeasureCMDP Finset.univ n p (betaPriorMeasure prior) (posteriorMeanReward n prior)
        (cmdpTPrior s0 f0 μ1) (cmdpTReward n α) (cmdpTBound αStar β) πStar ∧
      priorExpectedTotalReward n (betaPriorMeasure prior) (posteriorMeanReward n prior) πStar =
        measureCmdpOptimalValue Finset.univ n p (betaPriorMeasure prior)
          (posteriorMeanReward n prior) (cmdpTPrior s0 f0 μ1) (cmdpTReward n α)
          (cmdpTBound αStar β) := by
  have _ := isProbabilityMeasure_betaPriorMeasure hprior
  obtain ⟨_, _, hopt, hval⟩ := exists_isOptimalMeasureCMDP_of_feasible Finset.univ n
    (canonicalStorageMap n) hp12 hp1 (ae_isArmProb_betaPriorMeasure prior)
    (isActionAffine_posteriorMeanReward n prior)
    (abs_cont_betaPriorMeasure Finset.univ n hprior (cmdpTPrior s0 f0 μ1))
    (fun c _ ↦ isActionAffine_cmdpTReward n α c) hfeas
  exact ⟨_, hopt, hval⟩

/-! ### 2. Example 2: Control of Estimation Error (CMDP-E) -/

/-- Half-open two-dimensional parameter rectangle
$[\theta_{\mathrm{C}}^\ell, \theta_{\mathrm{C}}^u) \times
[\theta_{\mathrm{D}}^\ell, \theta_{\mathrm{D}}^u)$ used to partition $[0, 1)^2$ in `CMDP-E`.
-/
@[ext]
structure ParamRect where
  /-- Lower control-arm endpoint $\theta_{\mathrm{C}}^\ell$. -/
  θCLo : ℝ
  /-- Upper control-arm endpoint $\theta_{\mathrm{C}}^u$. -/
  θCHi : ℝ
  /-- Lower developmental-arm endpoint $\theta_{\mathrm{D}}^\ell$. -/
  θDLo : ℝ
  /-- Upper developmental-arm endpoint $\theta_{\mathrm{D}}^u$. -/
  θDHi : ℝ

/-- Set of parameter vectors $\boldsymbol{\theta}$ belonging to a rectangle $\sigma$. -/
def ParamRect.toSet (σ : ParamRect) : Set Param :=
  {θ | θ .C ∈ Set.Ico σ.θCLo σ.θCHi ∧ θ .D ∈ Set.Ico σ.θDLo σ.θDHi}

theorem ParamRect.toSet_def (σ : ParamRect) :
    σ.toSet = {θ | θ .C ∈ Set.Ico σ.θCLo σ.θCHi ∧ θ .D ∈ Set.Ico σ.θDLo σ.θDHi} := by rfl

@[simp, grind =]
theorem ParamRect.mem_toSet (σ : ParamRect) (θ : Param) :
    θ ∈ σ.toSet ↔ θ .C ∈ Set.Ico σ.θCLo σ.θCHi ∧ θ .D ∈ Set.Ico σ.θDLo σ.θDHi := by rfl

lemma measurableSet_paramRect_toSet (σ : ParamRect) : MeasurableSet σ.toSet := by
  have heq : σ.toSet =
      ((fun θ : Param ↦ θ .C) ⁻¹' Set.Ico σ.θCLo σ.θCHi) ∩
        ((fun θ : Param ↦ θ .D) ⁻¹' Set.Ico σ.θDLo σ.θDHi) := by
    ext θ; simp
  rw [heq]
  exact (measurableSet_Ico.preimage (measurable_pi_apply Arm.C)).inter
    (measurableSet_Ico.preimage (measurable_pi_apply Arm.D))

/-- Beta product prior `betaPriorMeasure prior` conditioned (truncated) to a rectangle
$\sigma \in \mathcal{S}$. -/
noncomputable def truncatedBetaPriorMeasure (prior : BetaPrior) (σ : ParamRect) :
    MeasureTheory.Measure Param :=
  ProbabilityTheory.cond (betaPriorMeasure prior) σ.toSet

theorem truncatedBetaPriorMeasure_def (prior : BetaPrior) (σ : ParamRect) :
    truncatedBetaPriorMeasure prior σ =
      ProbabilityTheory.cond (betaPriorMeasure prior) σ.toSet := by
  rfl

private lemma betaMeasure_Ico_pos {α β lo hi : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlo : 0 ≤ lo) (hlt : lo < hi) (hhi : hi ≤ 1) :
    0 < ProbabilityTheory.betaMeasure α β (Set.Ico lo hi) := by
  let mid : ℝ := (lo + hi) / 2
  have hmid_Ioo : mid ∈ Set.Ioo lo hi := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hmid_supp : mid ∈ (ProbabilityTheory.betaMeasure α β).support := by
    rw [TauCeti.Probability.support_betaMeasure hα hβ]
    exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  rw [MeasureTheory.Measure.support_eq_forall_isOpen] at hmid_supp
  exact lt_of_lt_of_le (hmid_supp (Set.Ioo lo hi) hmid_Ioo isOpen_Ioo)
    (MeasureTheory.measure_mono Set.Ioo_subset_Ico_self)

/-- Any nondegenerate rectangle inside $[0, 1]^2$ has strictly positive mass under a positive
Beta product prior. -/
theorem betaPriorMeasure_paramRect_pos {prior : BetaPrior} (hprior : IsPosBetaPrior prior)
    {σ : ParamRect} (hC0 : 0 ≤ σ.θCLo) (hC : σ.θCLo < σ.θCHi) (hC1 : σ.θCHi ≤ 1)
    (hD0 : 0 ≤ σ.θDLo) (hD : σ.θDLo < σ.θDHi) (hD1 : σ.θDHi ≤ 1) :
    0 < betaPriorMeasure prior σ.toSet := by
  have _ : ∀ a : Arm, MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.betaMeasure (prior.s0 a) (prior.f0 a)) :=
    fun a ↦ ProbabilityTheory.isProbabilityMeasureBeta (hprior.s0_pos a) (hprior.f0_pos a)
  let s : Arm → Set ℝ := fun a ↦ match a with
    | .C => Set.Ico σ.θCLo σ.θCHi
    | .D => Set.Ico σ.θDLo σ.θDHi
  have hpi : σ.toSet = Set.univ.pi s := by
    ext θ
    simp only [ParamRect.mem_toSet, Set.mem_pi, Set.mem_univ, forall_const, s]
    exact ⟨fun ⟨hC', hD'⟩ a ↦ by cases a <;> assumption, fun h ↦ ⟨h .C, h .D⟩⟩
  rw [betaPriorMeasure_def, hpi, MeasureTheory.Measure.pi_pi, prod_arm]
  exact ENNReal.mul_pos
    (ne_of_gt (betaMeasure_Ico_pos (hprior.s0_pos .C) (hprior.f0_pos .C) hC0 hC hC1))
    (ne_of_gt (betaMeasure_Ico_pos (hprior.s0_pos .D) (hprior.f0_pos .D) hD0 hD hD1))

/-- Conditioning a positive Beta product prior on a nondegenerate subrectangle of $[0, 1]^2$
yields a probability measure. -/
theorem isProbabilityMeasure_truncatedBetaPriorMeasure {prior : BetaPrior}
    (hprior : IsPosBetaPrior prior) {σ : ParamRect}
    (hC0 : 0 ≤ σ.θCLo) (hC : σ.θCLo < σ.θCHi) (hC1 : σ.θCHi ≤ 1)
    (hD0 : 0 ≤ σ.θDLo) (hD : σ.θDLo < σ.θDHi) (hD1 : σ.θDHi ≤ 1) :
    MeasureTheory.IsProbabilityMeasure (truncatedBetaPriorMeasure prior σ) := by
  have _ := isProbabilityMeasure_betaPriorMeasure hprior
  rw [truncatedBetaPriorMeasure_def]
  exact ProbabilityTheory.cond_isProbabilityMeasure
    (ne_of_gt (betaPriorMeasure_paramRect_pos hprior hC0 hC hC1 hD0 hD hD1))

/-- Almost every parameter vector drawn from `truncatedBetaPriorMeasure prior σ` lies in
`σ.toSet`. -/
theorem ae_mem_toSet_truncatedBetaPriorMeasure (prior : BetaPrior) (σ : ParamRect) :
    ∀ᵐ θ ∂truncatedBetaPriorMeasure prior σ, θ ∈ σ.toSet := by
  rw [truncatedBetaPriorMeasure_def]
  exact ProbabilityTheory.ae_cond_mem (measurableSet_paramRect_toSet σ)

/-- Almost every parameter vector drawn from `truncatedBetaPriorMeasure prior σ` belongs to
$[0, 1]^2$ whenever $\sigma \subseteq [0, 1]^2$. -/
theorem ae_isArmProb_truncatedBetaPriorMeasure (prior : BetaPrior) {σ : ParamRect}
    (hC0 : 0 ≤ σ.θCLo) (hC1 : σ.θCHi ≤ 1) (hD0 : 0 ≤ σ.θDLo) (hD1 : σ.θDHi ≤ 1) :
    ∀ᵐ θ ∂truncatedBetaPriorMeasure prior σ, IsArmProb θ := by
  filter_upwards [ae_mem_toSet_truncatedBetaPriorMeasure prior σ] with θ hθ
  rw [ParamRect.mem_toSet] at hθ
  exact (isArmProb_iff θ).mpr
    ⟨⟨hC0.trans hθ.1.1, hθ.1.2.le.trans hC1⟩, ⟨hD0.trans hθ.2.1, hθ.2.2.le.trans hD1⟩⟩

/-- Posterior parameter distribution $\Pi(\boldsymbol{\theta} \mid \boldsymbol{X}_n =
\boldsymbol{x})$ given prior measure $\mu$ and observed summary counts $\boldsymbol{x}$. -/
noncomputable def posteriorParamMeasure (μ : MeasureTheory.Measure Param) (x : ArmCounts) :
    MeasureTheory.Measure Param :=
  μ.withDensity (fun θ ↦ ENNReal.ofReal (bernoulliLikelihood θ x / priorMarginalLikelihood μ x))

theorem posteriorParamMeasure_def (μ : MeasureTheory.Measure Param) (x : ArmCounts) :
    posteriorParamMeasure μ x =
      μ.withDensity
        (fun θ ↦ ENNReal.ofReal (bernoulliLikelihood θ x / priorMarginalLikelihood μ x)) := by
  rfl

/-- Whenever $q(\boldsymbol{x}) > 0$ under a finite prior $\mu$ supported a.e. on $[0, 1]^2$,
the posterior measure `posteriorParamMeasure μ x` is a probability measure. -/
theorem isProbabilityMeasure_posteriorParamMeasure {μ : MeasureTheory.Measure Param}
    [MeasureTheory.IsFiniteMeasure μ] (hμ : ∀ᵐ θ ∂μ, IsArmProb θ)
    {x : ArmCounts} (hq : 0 < priorMarginalLikelihood μ x) :
    MeasureTheory.IsProbabilityMeasure (posteriorParamMeasure μ x) := by
  rw [MeasureTheory.isProbabilityMeasure_iff, posteriorParamMeasure_def,
    MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.Measure.restrict_univ]
  have hf_int : MeasureTheory.Integrable
      (fun θ ↦ bernoulliLikelihood θ x / priorMarginalLikelihood μ x) μ :=
    (bernoulliLikelihood_integrable hμ x).div_const (priorMarginalLikelihood μ x)
  have hf_nn : 0 ≤ᵐ[μ] fun θ ↦ bernoulliLikelihood θ x / priorMarginalLikelihood μ x := by
    filter_upwards [hμ] with θ hθ
    exact div_nonneg (bernoulliLikelihood_nonneg hθ x) hq.le
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int hf_nn,
    MeasureTheory.integral_div, ← priorMarginalLikelihood_def μ x, div_self (ne_of_gt hq),
    ENNReal.ofReal_one]

/-- Integration against the posterior parameter measure `posteriorParamMeasure μ x`. -/
lemma integral_posteriorParamMeasure {μ : MeasureTheory.Measure Param}
    (hμ : ∀ᵐ θ ∂μ, IsArmProb θ)
    {x : ArmCounts} (hq : 0 < priorMarginalLikelihood μ x) (g : Param → ℝ) :
    ∫ θ, g θ ∂posteriorParamMeasure μ x =
      ∫ θ, (bernoulliLikelihood θ x / priorMarginalLikelihood μ x) * g θ ∂μ := by
  let f : Param → ENNReal :=
    fun θ ↦ ENNReal.ofReal (bernoulliLikelihood θ x / priorMarginalLikelihood μ x)
  have hf_meas : Measurable f :=
    ((measurable_bernoulliLikelihood x).div_const _).ennreal_ofReal
  have hf_lt : ∀ᵐ θ ∂μ, f θ < ⊤ :=
    Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)
  rw [posteriorParamMeasure_def, integral_withDensity_eq_integral_toReal_smul
    hf_meas hf_lt]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hμ] with θ hθ
  have hnn : 0 ≤ bernoulliLikelihood θ x / priorMarginalLikelihood μ x :=
    div_nonneg (bernoulliLikelihood_nonneg hθ x) hq.le
  simp only [f, smul_eq_mul, ENNReal.toReal_ofReal hnn]

/-- Posterior mean squared error $\int (\hat{\theta}_{\mathrm{D}}(\boldsymbol{x}) -
\hat{\theta}_{\mathrm{C}}(\boldsymbol{x}) - (\theta_{\mathrm{D}} - \theta_{\mathrm{C}}))^2 \,
d\Pi(\boldsymbol{\theta} \mid \boldsymbol{x})$ given prior $\mu$ and terminal state
$\boldsymbol{x}$. -/
noncomputable def posteriorMSE (μ : MeasureTheory.Measure Param) (x : ArmCounts) : ℝ :=
  ∫ θ, (thetaHat x .D - thetaHat x .C - (θ .D - θ .C)) ^ 2 ∂posteriorParamMeasure μ x

theorem posteriorMSE_def (μ : MeasureTheory.Measure Param) (x : ArmCounts) :
    posteriorMSE μ x =
      ∫ θ, (thetaHat x .D - thetaHat x .C - (θ .D - θ .C)) ^ 2 ∂posteriorParamMeasure μ x := by
  rfl

/-- Law of total expectation (`eqn:MSE`): the prior expected posterior MSE over
$\mathcal{X}_n$ equals the prior average of the frequentist `meanSquaredError`. -/
theorem sum_priorStateProb_mul_posteriorMSE_eq_integral_meanSquaredError (n : ℕ)
    {μ : MeasureTheory.Measure Param} [MeasureTheory.IsFiniteMeasure μ]
    (hμ : ∀ᵐ θ ∂μ, IsArmProb θ) (π : MarkovPolicy) :
    ∑ x ∈ stateSpaceAt n, priorStateProb μ π n x * posteriorMSE μ x =
      ∫ θ, meanSquaredError n θ π ∂μ := by
  have hinter : ∀ x ∈ stateSpaceAt n,
      priorStateProb μ π n x * posteriorMSE μ x =
        ∫ θ, stateProb θ π n x * (thetaHat x .D - thetaHat x .C - (θ .D - θ .C)) ^ 2 ∂μ := by
    intro x _
    by_cases hq : priorMarginalLikelihood μ x = 0
    · rw [priorStateProb_eq_pathWeight_mul_priorMarginalLikelihood, hq, mul_zero, zero_mul]
      symm
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      have hzero := (priorMarginalLikelihood_eq_zero_iff_ae_eq_zero hμ x).mp hq
      filter_upwards [hzero] with θ hθ
      simp [stateProb_eq_pathWeight_mul_bernoulliLikelihood, hθ]
    · have hqpos : 0 < priorMarginalLikelihood μ x :=
        lt_of_le_of_ne (priorMarginalLikelihood_nonneg hμ x) (Ne.symm hq)
      rw [priorStateProb_eq_pathWeight_mul_priorMarginalLikelihood, posteriorMSE_def,
        integral_posteriorParamMeasure hμ hqpos, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      change pathWeight π n x * priorMarginalLikelihood μ x *
          (bernoulliLikelihood θ x / priorMarginalLikelihood μ x *
            (thetaHat x .D - thetaHat x .C - (θ .D - θ .C)) ^ 2) =
          stateProb θ π n x * (thetaHat x .D - thetaHat x .C - (θ .D - θ .C)) ^ 2
      rw [stateProb_eq_pathWeight_mul_bernoulliLikelihood]
      field_simp [hq]
  rw [Finset.sum_congr rfl hinter, ← MeasureTheory.integral_finsetSum]
  · simp_rw [meanSquaredError_def, expectState_def]
  · intro x _
    have hmeas : Measurable (fun θ : Param ↦
        stateProb θ π n x * (thetaHat x .D - thetaHat x .C - (θ .D - θ .C)) ^ 2) := by
      simp_rw [stateProb_eq_pathWeight_mul_bernoulliLikelihood]
      refine (measurable_const.mul (measurable_bernoulliLikelihood x)).mul ?_
      exact ((measurable_const.sub ((measurable_pi_apply Arm.D).sub
        (measurable_pi_apply Arm.C))).pow_const 2)
    let B : ℝ := |pathWeight π n x| * (|thetaHat x .D - thetaHat x .C| + 2) ^ 2
    refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable B ?_
    filter_upwards [hμ] with θ hθ
    rw [Real.norm_eq_abs, stateProb_eq_pathWeight_mul_bernoulliLikelihood, abs_mul, abs_mul]
    have hbl : |bernoulliLikelihood θ x| ≤ 1 := by
      rw [abs_of_nonneg (bernoulliLikelihood_nonneg hθ x)]
      exact bernoulliLikelihood_le_one hθ x
    have hdiff : |thetaHat x .D - thetaHat x .C - (θ .D - θ .C)| ≤
        |thetaHat x .D - thetaHat x .C| + 2 := by
      have hCD : |θ .D - θ .C| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [hθ.nonneg .C, hθ.le_one .C, hθ.nonneg .D, hθ.le_one .D]
      calc |thetaHat x .D - thetaHat x .C - (θ .D - θ .C)|
          ≤ |thetaHat x .D - thetaHat x .C| + |θ .D - θ .C| := abs_sub _ _
        _ ≤ |thetaHat x .D - thetaHat x .C| + 2 := by linarith
    have hsq : |thetaHat x .D - thetaHat x .C - (θ .D - θ .C)| ^ 2 ≤
        (|thetaHat x .D - thetaHat x .C| + 2) ^ 2 := by
      nlinarith [abs_nonneg (thetaHat x .D - thetaHat x .C - (θ .D - θ .C)),
        abs_nonneg (thetaHat x .D - thetaHat x .C)]
    calc |pathWeight π n x| * |bernoulliLikelihood θ x| *
          |(thetaHat x .D - thetaHat x .C - (θ .D - θ .C)) ^ 2|
        = |pathWeight π n x| * |bernoulliLikelihood θ x| *
            |thetaHat x .D - thetaHat x .C - (θ .D - θ .C)| ^ 2 := by rw [abs_pow]
      _ ≤ |pathWeight π n x| * 1 * (|thetaHat x .D - thetaHat x .C| + 2) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbl (abs_nonneg _)) hsq
            (sq_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
      _ = B := by ring

/-- Action-independent terminal step reward encoding posterior MSE in `CMDP-E`. -/
noncomputable def cmdpERectConstraintReward (n : ℕ) (μ : MeasureTheory.Measure Param)
    (x : ArmCounts) (_ : ℝ) : ℝ :=
  if x ∈ stateSpaceAt n then posteriorMSE μ x else 0

theorem cmdpERectConstraintReward_def (n : ℕ) (μ : MeasureTheory.Measure Param)
    (x : ArmCounts) (δ : ℝ) :
    cmdpERectConstraintReward n μ x δ =
      if x ∈ stateSpaceAt n then posteriorMSE μ x else 0 := by rfl

/-- `cmdpERectConstraintReward` is action-affine. -/
theorem isActionAffine_cmdpERectConstraintReward (n : ℕ) (μ : MeasureTheory.Measure Param) :
    IsActionAffine n (cmdpERectConstraintReward n μ) := by
  rw [isActionAffine_def]
  exact ⟨fun x ↦ ⟨0, cmdpERectConstraintReward n μ x 0, fun _ ↦ by
    simp [cmdpERectConstraintReward_def]⟩, fun _ _ _ _ ↦ rfl⟩

/-- The prior expected total reward of `cmdpERectConstraintReward n μ` equals the $\mu$-averaged
frequentist mean squared error. -/
theorem priorExpectedTotalReward_cmdpERectConstraintReward_eq (n : ℕ)
    {μ : MeasureTheory.Measure Param} [MeasureTheory.IsFiniteMeasure μ]
    (hμ : ∀ᵐ θ ∂μ, IsArmProb θ) (π : MarkovPolicy) :
    priorExpectedTotalReward n μ (cmdpERectConstraintReward n μ) π =
      ∫ θ, meanSquaredError n θ π ∂μ := by
  have heq : cmdpERectConstraintReward n μ =
      fun x _ ↦ if x ∈ stateSpaceAt n then posteriorMSE μ x else 0 := by
    ext x δ; simp [cmdpERectConstraintReward_def]
  have hterm : ∀ x ∈ nonTerminalStateSpace n,
      (if x ∈ stateSpaceAt n then posteriorMSE μ x else 0) = 0 := fun x hx ↦ by
    have hdisj : x ∉ stateSpaceAt n :=
      Finset.disjoint_left.mp (disjoint_nonTerminalStateSpace_stateSpaceAt n) hx
    simp [hdisj]
  rw [heq, @priorExpectedTotalReward_of_terminal n μ _ π hterm]
  have hinter : ∀ x ∈ stateSpaceAt n,
      priorStateProb μ π n x * (if x ∈ stateSpaceAt n then posteriorMSE μ x else 0) =
        priorStateProb μ π n x * posteriorMSE μ x := fun x hx ↦ by simp [hx]
  rw [Finset.sum_congr rfl hinter,
    sum_priorStateProb_mul_posteriorMSE_eq_integral_meanSquaredError n hμ π]

/-- Combined constraint index set `Fin 2 ⊕ S` for `CMDP-E`. -/
def cmdpECset (S : Finset ParamRect) : Finset (Fin 2 ⊕ ParamRect) :=
  Finset.disjSum Finset.univ S

theorem cmdpECset_def (S : Finset ParamRect) :
    cmdpECset S = Finset.disjSum Finset.univ S := by rfl

/-- Constraint prior family for `CMDP-E`, combining the `CMDP-T` priors with the truncated Beta
priors over $\sigma \in \mathcal{S}$. -/
noncomputable def cmdpEPrior (s0 f0 : ℝ) (μ1 : MeasureTheory.Measure Param)
    (priorE : BetaPrior) : Fin 2 ⊕ ParamRect → MeasureTheory.Measure Param :=
  Sum.elim (cmdpTPrior s0 f0 μ1) (truncatedBetaPriorMeasure priorE)

theorem cmdpEPrior_def (s0 f0 : ℝ) (μ1 : MeasureTheory.Measure Param) (priorE : BetaPrior) :
    cmdpEPrior s0 f0 μ1 priorE =
      Sum.elim (cmdpTPrior s0 f0 μ1) (truncatedBetaPriorMeasure priorE) := by rfl

/-- Constraint step rewards for `CMDP-E`. -/
noncomputable def cmdpEReward (n : ℕ) (α : ℝ) (priorE : BetaPrior) :
    Fin 2 ⊕ ParamRect → ArmCounts → ℝ → ℝ :=
  Sum.elim (cmdpTReward n α)
    (fun σ ↦ cmdpERectConstraintReward n (truncatedBetaPriorMeasure priorE σ))

theorem cmdpEReward_def (n : ℕ) (α : ℝ) (priorE : BetaPrior) :
    cmdpEReward n α priorE =
      Sum.elim (cmdpTReward n α)
        (fun σ ↦ cmdpERectConstraintReward n (truncatedBetaPriorMeasure priorE σ)) := by rfl

/-- Constraint bounds for `CMDP-E`. -/
def cmdpEBound (αStar β : ℝ) (Vσ : ParamRect → ℝ) : Fin 2 ⊕ ParamRect → ℝ :=
  Sum.elim (cmdpTBound αStar β) Vσ

theorem cmdpEBound_def (αStar β : ℝ) (Vσ : ParamRect → ℝ) :
    cmdpEBound αStar β Vσ = Sum.elim (cmdpTBound αStar β) Vσ := by rfl

/-- Every constraint reward in `CMDP-E` is action-affine. -/
theorem isActionAffine_cmdpEReward (n : ℕ) (α : ℝ) (priorE : BetaPrior)
    (c : Fin 2 ⊕ ParamRect) : IsActionAffine n (cmdpEReward n α priorE c) := by
  cases c with
  | inl c0 => exact isActionAffine_cmdpTReward n α c0
  | inr σ => exact isActionAffine_cmdpERectConstraintReward n _

/-- Existence of an optimal Markov policy for `CMDP-E` whenever the problem is feasible under a
positive Beta objective prior and $p \in [1/2, 1]$. -/
theorem exists_isOptimalCMDP_E {n : ℕ} {p s0 f0 α αStar β : ℝ}
    {prior priorE : BetaPrior} (hprior : IsPosBetaPrior prior)
    (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) (μ1 : MeasureTheory.Measure Param)
    (S : Finset ParamRect) (Vσ : ParamRect → ℝ)
    (hfeas : ∃ π : MarkovPolicy,
      IsFeasibleMeasureCMDP (cmdpECset S) n p (cmdpEPrior s0 f0 μ1 priorE)
        (cmdpEReward n α priorE) (cmdpEBound αStar β Vσ) π) :
    ∃ πStar : MarkovPolicy,
      IsOptimalMeasureCMDP (cmdpECset S) n p (betaPriorMeasure prior)
        (posteriorMeanReward n prior) (cmdpEPrior s0 f0 μ1 priorE)
        (cmdpEReward n α priorE) (cmdpEBound αStar β Vσ) πStar ∧
      priorExpectedTotalReward n (betaPriorMeasure prior) (posteriorMeanReward n prior) πStar =
        measureCmdpOptimalValue (cmdpECset S) n p (betaPriorMeasure prior)
          (posteriorMeanReward n prior) (cmdpEPrior s0 f0 μ1 priorE)
          (cmdpEReward n α priorE) (cmdpEBound αStar β Vσ) := by
  have _ := isProbabilityMeasure_betaPriorMeasure hprior
  obtain ⟨_, _, hopt, hval⟩ := exists_isOptimalMeasureCMDP_of_feasible (cmdpECset S) n
    (canonicalStorageMap n) hp12 hp1 (ae_isArmProb_betaPriorMeasure prior)
    (isActionAffine_posteriorMeanReward n prior)
    (abs_cont_betaPriorMeasure (cmdpECset S) n hprior (cmdpEPrior s0 f0 μ1 priorE))
    (fun c _ ↦ isActionAffine_cmdpEReward n α priorE c) hfeas
  exact ⟨_, hopt, hval⟩

/-- Single-square parameter grid $\mathcal{S} = \{[0, 1)^2\}$ used for `CMDP-E1`. -/
def cmdpE1Grid : Finset ParamRect := {⟨0, 1, 0, 1⟩}

theorem cmdpE1Grid_def : cmdpE1Grid = {⟨0, 1, 0, 1⟩} := by rfl

/-- Auxiliary partition intervals on $[0, 1)$ for the $5 \times 5$ `CMDP-E2` grid. -/
noncomputable def cmdpE2Intervals : Finset (ℝ × ℝ) :=
  {(0, 1 / 4), (1 / 4, 1 / 2), (1 / 2, 3 / 4), (3 / 4, 9 / 10), (9 / 10, 1)}

/-- 25-cell parameter grid $\mathcal{S}$ partitioning $[0, 1)^2$ via
$[0, 0.25), [0.25, 0.5), [0.5, 0.75), [0.75, 0.9), [0.9, 1.0)$ on each arm for `CMDP-E2`. -/
noncomputable def cmdpE2Grid : Finset ParamRect :=
  let _ := Classical.decEq ParamRect
  (cmdpE2Intervals ×ˢ cmdpE2Intervals).image
    (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ : ParamRect))

theorem cmdpE2Grid_def :
    cmdpE2Grid =
      let _ := Classical.decEq ParamRect
      (cmdpE2Intervals ×ˢ cmdpE2Intervals).image
        (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ : ParamRect)) := by rfl

private lemma cmdpE2Intervals_card : cmdpE2Intervals.card = 5 := by
  rw [cmdpE2Intervals]
  rw [Finset.card_insert_of_notMem (by simp; norm_num),
    Finset.card_insert_of_notMem (by simp; norm_num),
    Finset.card_insert_of_notMem (by simp; norm_num),
    Finset.card_insert_of_notMem (by simp; norm_num),
    Finset.card_singleton]

/-- `cmdpE2Grid` contains exactly $25$ parameter rectangles. -/
theorem cmdpE2Grid_card : cmdpE2Grid.card = 25 := by
  let _ := Classical.decEq ParamRect
  rw [cmdpE2Grid_def, Finset.card_image_of_injective]
  · rw [Finset.card_product, cmdpE2Intervals_card]
  · intro p₁ p₂ h
    rcases p₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
    rcases p₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
    injection h with h1 h2 h3 h4
    subst h1 h2 h3 h4; rfl

private lemma cmdpE2Intervals_bounds {lo hi : ℝ} (h : (lo, hi) ∈ cmdpE2Intervals) :
    0 ≤ lo ∧ lo < hi ∧ hi ≤ 1 := by
  simp only [cmdpE2Intervals, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨by norm_num, by norm_num, by norm_num⟩

private lemma cmdpE2Intervals_disjoint {I₁ I₂ : ℝ × ℝ}
    (h₁ : I₁ ∈ cmdpE2Intervals) (h₂ : I₂ ∈ cmdpE2Intervals) (hne : I₁ ≠ I₂) :
    Disjoint (Set.Ico I₁.1 I₁.2) (Set.Ico I₂.1 I₂.2) := by
  simp only [cmdpE2Intervals, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  rw [Set.disjoint_left]
  intro t ht₁ ht₂
  rcases h₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases h₂ with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Set.mem_Ico] at ht₁ ht₂ <;>
    first | exact hne rfl | linarith

/-- Distinct rectangles in `cmdpE2Grid` are pairwise disjoint subsets of `Param`. -/
theorem pairwiseDisjoint_cmdpE2Grid :
    (cmdpE2Grid : Set ParamRect).PairwiseDisjoint ParamRect.toSet := by
  intro σ₁ hσ₁ σ₂ hσ₂ hne
  simp only [Finset.mem_coe, cmdpE2Grid_def, Finset.mem_image, Finset.mem_product] at hσ₁ hσ₂
  rcases hσ₁ with ⟨p₁, ⟨hp₁C, hp₁D⟩, rfl⟩
  rcases hσ₂ with ⟨p₂, ⟨hp₂C, hp₂D⟩, rfl⟩
  rw [Function.onFun, Set.disjoint_left]
  intro θ hθ₁ hθ₂
  rw [ParamRect.mem_toSet] at hθ₁ hθ₂
  by_cases hC : p₁.1 = p₂.1
  · have hD : p₁.2 ≠ p₂.2 := fun hD ↦ hne (by rw [hC, hD])
    exact Set.disjoint_left.mp (cmdpE2Intervals_disjoint hp₁D hp₂D hD) hθ₁.2 hθ₂.2
  · exact Set.disjoint_left.mp (cmdpE2Intervals_disjoint hp₁C hp₂C hC) hθ₁.1 hθ₂.1

private lemma mem_Ico_exists_cmdpE2Intervals {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ p ∈ cmdpE2Intervals, t ∈ Set.Ico p.1 p.2 := by
  by_cases h1 : t < 1 / 4
  · exact ⟨(0, 1 / 4), by simp [cmdpE2Intervals], ht0, h1⟩
  · by_cases h2 : t < 1 / 2
    · exact ⟨(1 / 4, 1 / 2), by simp [cmdpE2Intervals], by linarith, h2⟩
    · by_cases h3 : t < 3 / 4
      · exact ⟨(1 / 2, 3 / 4), by simp [cmdpE2Intervals], by linarith, h3⟩
      · by_cases h4 : t < 9 / 10
        · exact ⟨(3 / 4, 9 / 10), by simp [cmdpE2Intervals], by linarith, h4⟩
        · exact ⟨(9 / 10, 1), by simp [cmdpE2Intervals], by linarith, ht1⟩

/-- The union of the $25$ rectangles in `cmdpE2Grid` equals $[0, 1)^2$. -/
theorem iUnion_cmdpE2Grid :
    (⋃ σ ∈ cmdpE2Grid, σ.toSet) =
      {θ : Param | θ .C ∈ Set.Ico (0 : ℝ) 1 ∧ θ .D ∈ Set.Ico (0 : ℝ) 1} := by
  let _ := Classical.decEq ParamRect
  ext θ
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, ParamRect.mem_toSet]
  constructor
  · rintro ⟨σ, hσ, hC, hD⟩
    simp only [cmdpE2Grid_def, Finset.mem_image, Finset.mem_product] at hσ
    rcases hσ with ⟨p, ⟨hpC, hpD⟩, rfl⟩
    have bC := cmdpE2Intervals_bounds hpC
    have bD := cmdpE2Intervals_bounds hpD
    exact ⟨⟨bC.1.trans hC.1, hC.2.trans_le bC.2.2⟩,
      ⟨bD.1.trans hD.1, hD.2.trans_le bD.2.2⟩⟩
  · rintro ⟨⟨hC0, hC1⟩, ⟨hD0, hD1⟩⟩
    obtain ⟨pC, hpC, htC⟩ := mem_Ico_exists_cmdpE2Intervals hC0 hC1
    obtain ⟨pD, hpD, htD⟩ := mem_Ico_exists_cmdpE2Intervals hD0 hD1
    refine ⟨⟨pC.1, pC.2, pD.1, pD.2⟩, ?_, htC, htD⟩
    rw [cmdpE2Grid_def, Finset.mem_image]
    exact ⟨(pC, pD), Finset.mem_product.mpr ⟨hpC, hpD⟩, rfl⟩

/-- Every cell $\sigma$ in `cmdpE2Grid` defines a proper truncated Beta probability measure under
`IsPosBetaPrior priorE`. -/
theorem isProbabilityMeasure_truncatedBetaPriorMeasure_of_mem_cmdpE2Grid
    {priorE : BetaPrior} (hpriorE : IsPosBetaPrior priorE)
    {σ : ParamRect} (hσ : σ ∈ cmdpE2Grid) :
    MeasureTheory.IsProbabilityMeasure (truncatedBetaPriorMeasure priorE σ) := by
  simp only [cmdpE2Grid_def, Finset.mem_image, Finset.mem_product] at hσ
  rcases hσ with ⟨p, ⟨hpC, hpD⟩, rfl⟩
  have bC := cmdpE2Intervals_bounds hpC
  have bD := cmdpE2Intervals_bounds hpD
  exact isProbabilityMeasure_truncatedBetaPriorMeasure hpriorE
    bC.1 bC.2.1 bC.2.2 bD.1 bD.2.1 bD.2.2

/-- The single unit-square cell in `cmdpE1Grid` defines a proper truncated Beta probability
measure under `IsPosBetaPrior priorE`. -/
theorem isProbabilityMeasure_truncatedBetaPriorMeasure_of_mem_cmdpE1Grid
    {priorE : BetaPrior} (hpriorE : IsPosBetaPrior priorE)
    {σ : ParamRect} (hσ : σ ∈ cmdpE1Grid) :
    MeasureTheory.IsProbabilityMeasure (truncatedBetaPriorMeasure priorE σ) := by
  rw [cmdpE1Grid_def, Finset.mem_singleton] at hσ
  subst hσ
  exact isProbabilityMeasure_truncatedBetaPriorMeasure hpriorE
    le_rfl zero_lt_one le_rfl le_rfl zero_lt_one le_rfl

end Papers.arxiv_2401_15694

