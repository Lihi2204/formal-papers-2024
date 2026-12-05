module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Learning
   with Linear Function Approximations in Mean-Field Control", arXiv:2408.00991,
   https://arxiv.org/abs/2408.00991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.PseudoMinorization
public import Papers.arxiv_2408_00991.ErgodicSGD
public import Papers.arxiv_2408_00991.LinearApproximation

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Exploration Mean-Field Dynamics, Trained Conditional Measure, and Kernel $L^2$ Decomposition

Formalization of the exploration flow, controllability/minorization remarks, trained conditional
measure, and indicator-to-kernel $L^2$ orthogonal decomposition of Section 2.2
(`\label{ind_learn_inf}`) of Erhan Bayraktar and Ali D. Kara, *Learning with Linear Function
Approximations in Mean-Field Control*, `arXiv:2408.00991` (JMLR 26 (2025), 1--38).

## Main declarations

- **Exploration flow & controllability remarks (`\label{expo_random}`, `\label{exp_assmp}`,
  `\label{reach}`, `\label{common_prob}`)**: `avgExplorePolicy`,
  `meanFieldStep_independent_randomization`,
  `meanFieldStep_heterogeneous_independent_randomization`, `commonNoiseMfKernel`,
  `isMarkovKernel_commonNoiseMfKernel`, `isDoeblinMinorized_commonNoiseMfKernel`,
  `existsUnique_invariant_and_ergodic_commonNoiseMfKernel`, `minStepProb`, `maxStepProb`,
  `policyStepKernel_mem_stepProb_Icc`, `exists_pmf_stepProb_eq`, `mem_stepProb_Icc_iff_exists_pmf`,
  `exists_policy_meanFieldStep_bernoulliPMF`, `counterexample_common_prob_fin_three`,
  `reset_mem_stepProb_Icc`, `meanFieldStep_const_pure_reset`,
  `isDoeblinMinorized_commonNoise_of_reset`, `reach_joint_of_reach_and_explore`,
  `reach_joint_of_reach_and_uniform_T`, `reach_joint_of_reset`.
- **Trained measure & indicator-to-kernel $L^2$ equivalence (`\label{learned_set_ind}`)**:
  `trainedMeasureInf`, `isProbabilityMeasure_trainedMeasureInf`, `trainedMeasureInf_real_apply`,
  `trainedMeasureInf_bayes_action_indep`, `integral_trainedMeasureInf`, `pmfTargetKernel`,
  `isMarkovKernel_pmfTargetKernel`, `sgdPopLoss_eq_l2_integral`,
  `forall_sgdPopLoss_le_iff_isL2Minimizer`, `minGramEigenvalue_mul_norm_sq_le_integral_inner`,
  `sgdPopLoss_indicator_compProd_eq`, `indicator_sgdPopLoss_le_iff_isL2Minimizer`,
  `integral_inner_sq_compProd_pmfTargetKernel`.
-/

public section

namespace Papers.arxiv_2408_00991

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology

section ExplorationFlowAndMinorization

/-- Averaged exploration policy `x ↦ P_w.bind (fun w ↦ γ w x)` induced by independent policy
randomization `w ~ P_w`. -/
def avgExplorePolicy {W X U : Type*} (P_w : PMF W) (γ : W → X → PMF U) (x : X) : PMF U :=
  P_w.bind (fun w ↦ γ w x)

/-- Unfolding formula for `avgExplorePolicy`. -/
lemma avgExplorePolicy_def {W X U : Type*} (P_w : PMF W) (γ : W → X → PMF U) (x : X) :
    avgExplorePolicy P_w γ x = P_w.bind (fun w ↦ γ w x) := (rfl)

@[simp] lemma avgExplorePolicy_apply {W X U : Type*} (P_w : PMF W) (γ : W → X → PMF U)
    (x : X) : avgExplorePolicy P_w γ x = P_w.bind (fun w ↦ γ w x) := (rfl)

/-- Without common randomness, independent per-agent randomization `w ~ P_w` collapses to the
deterministic mean-field update `meanFieldStep T μ (avgExplorePolicy P_w γ)`. -/
theorem meanFieldStep_independent_randomization {W X U : Type*}
    (T : X → U → PMF X → PMF X) (P_w : PMF W) (γ : W → X → PMF U) (μ : PMF X) :
    μ.bind (fun x ↦ P_w.bind (fun w ↦ (γ w x).bind (fun u ↦ T x u μ))) =
      meanFieldStep T μ (avgExplorePolicy P_w γ) := by
  rw [meanFieldStep_def]
  refine congrArg (PMF.bind μ) (funext fun x ↦ ?_)
  rw [policyStepKernel_def, avgExplorePolicy_def, PMF.bind_bind]

/-- Heterogeneous independent randomization across sub-populations `i ~ νPop` with distributions
`P_w i` still yields a deterministic mean-field flow driven by `avgExplorePolicy (νPop.bind P_w) γ`.
-/
theorem meanFieldStep_heterogeneous_independent_randomization {I W X U : Type*}
    (T : X → U → PMF X → PMF X) (νPop : PMF I) (P_w : I → PMF W)
    (γ : W → X → PMF U) (μ : PMF X) :
    μ.bind (fun x ↦ νPop.bind (fun i ↦ (P_w i).bind (fun w ↦ (γ w x).bind (fun u ↦ T x u μ)))) =
      meanFieldStep T μ (avgExplorePolicy (νPop.bind P_w) γ) := by
  rw [meanFieldStep_def]
  refine congrArg (PMF.bind μ) (funext fun x ↦ ?_)
  rw [policyStepKernel_def, avgExplorePolicy_def, PMF.bind_bind, PMF.bind_bind]

/-- Common-noise stochastic mean-field transition kernel (`\label{expo_random}`), pushing `(μ, w)`
with `w ~ P_w` forward along `(μ, w) ↦ meanFieldStep T μ (γ w)`. -/
def commonNoiseMfKernel {W X U : Type*} [MeasurableSpace W] (mPMF : MeasurableSpace (PMF X))
    (T : X → U → PMF X → PMF X) (P_w : Measure W) (γ : W → X → PMF U) :
    Kernel (PMF X) (PMF X) :=
  (Kernel.id ×ₖ Kernel.const (PMF X) P_w).map (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2))

/-- Unfolding formula for `commonNoiseMfKernel`. -/
lemma commonNoiseMfKernel_def {W X U : Type*} [MeasurableSpace W]
    (mPMF : MeasurableSpace (PMF X))
    (T : X → U → PMF X → PMF X) (P_w : Measure W) (γ : W → X → PMF U) :
    commonNoiseMfKernel mPMF T P_w γ =
      (Kernel.id ×ₖ Kernel.const (PMF X) P_w).map
        (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2)) := (rfl)

/-- `commonNoiseMfKernel` is a Markov kernel whenever `P_w` is a probability measure and
`(μ, w) ↦ meanFieldStep T μ (γ w)` is measurable. -/
theorem isMarkovKernel_commonNoiseMfKernel {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} (T : X → U → PMF X → PMF X) (P_w : Measure W)
    [IsProbabilityMeasure P_w] (γ : W → X → PMF U)
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2))) :
    IsMarkovKernel (commonNoiseMfKernel mPMF T P_w γ) := by
  rw [commonNoiseMfKernel_def]
  exact Kernel.IsMarkovKernel.map _ hF

/-- Pointwise measure evaluation of `commonNoiseMfKernel`: `(commonNoiseMfKernel mPMF T P_w γ) μ`
equals `P_w.map (fun w ↦ meanFieldStep T μ (γ w))`. -/
theorem commonNoiseMfKernel_apply {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} (T : X → U → PMF X → PMF X) (P_w : Measure W)
    [SFinite P_w] (γ : W → X → PMF U)
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2))) (μ : PMF X) :
    commonNoiseMfKernel mPMF T P_w γ μ = P_w.map (fun w ↦ meanFieldStep T μ (γ w)) := by
  ext B hB
  have hFp : Measurable (fun w : W ↦ meanFieldStep T μ (γ w)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [commonNoiseMfKernel_def, Kernel.map_apply' _ hF μ hB,
    show (Kernel.id : Kernel (PMF X) (PMF X)) = Kernel.deterministic id measurable_id from rfl,
    Kernel.deterministic_prod_apply' measurable_id _ μ (hF hB), Kernel.const_apply,
    Measure.map_apply hFp hB]
  rfl

/-- Set evaluation of `commonNoiseMfKernel`: `(commonNoiseMfKernel mPMF T P_w γ) μ B` is the
`P_w`-mass of `{w | meanFieldStep T μ (γ w) ∈ B}`. -/
theorem commonNoiseMfKernel_apply' {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} (T : X → U → PMF X → PMF X) (P_w : Measure W)
    [SFinite P_w] (γ : W → X → PMF U)
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2)))
    (μ : PMF X) {B : Set (PMF X)} (hB : MeasurableSet B) :
    commonNoiseMfKernel mPMF T P_w γ μ B = P_w {w | meanFieldStep T μ (γ w) ∈ B} := by
  have hFp : Measurable (fun w : W ↦ meanFieldStep T μ (γ w)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [commonNoiseMfKernel_apply T P_w γ hF μ, Measure.map_apply hFp hB]
  rfl

/-- Uniform stochastic reachability (`\label{reach}`) implies Doeblin minorization of
`commonNoiseMfKernel` by `ε • Measure.dirac μStar`. -/
theorem isDoeblinMinorized_commonNoiseMfKernel {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} (T : X → U → PMF X → PMF X) (P_w : Measure W)
    [IsProbabilityMeasure P_w] (γ : W → X → PMF U)
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2)))
    (μStar : PMF X) {ε : ℝ} (hε : 0 ≤ ε)
    (hreach : ∀ μ : PMF X, ENNReal.ofReal ε ≤ P_w {w | meanFieldStep T μ (γ w) = μStar}) :
    IsDoeblinMinorized (commonNoiseMfKernel mPMF T P_w γ) ε (Measure.dirac μStar) := by
  refine isDoeblinMinorized_iff.mpr ⟨hε, inferInstance, fun μ B hB ↦ ?_⟩
  rw [commonNoiseMfKernel_apply' T P_w γ hF μ hB, Measure.dirac_apply' μStar hB]
  by_cases hmem : μStar ∈ B
  · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    exact (hreach μ).trans (measure_mono fun w (hw : meanFieldStep T μ (γ w) = μStar) ↦
      show meanFieldStep T μ (γ w) ∈ B from hw ▸ hmem)
  · simp [hmem]

/-- Uniform stochastic reachability (`\label{reach}` with `0 < ε`) implies Assumption 2.2
(`\label{exp_assmp}`): `commonNoiseMfKernel` admits a unique invariant probability measure `P` and
satisfies uniform geometric ergodicity `tvDist ((κ ^ t) μ) P ≤ 2 * (1 - ε) ^ t`. -/
theorem existsUnique_invariant_and_ergodic_commonNoiseMfKernel {W X U : Type*}
    [MeasurableSpace W] {mPMF : MeasurableSpace (PMF X)} (T : X → U → PMF X → PMF X)
    (P_w : Measure W) [IsProbabilityMeasure P_w] (γ : W → X → PMF U)
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2)))
    (μStar : PMF X) {ε : ℝ} (hε : 0 < ε)
    (hreach : ∀ μ : PMF X, ENNReal.ofReal ε ≤ P_w {w | meanFieldStep T μ (γ w) = μStar}) :
    let κ := commonNoiseMfKernel mPMF T P_w γ
    0 ≤ 1 - ε ∧ 1 - ε < 1 ∧
      (∃! P : Measure (PMF X), IsProbabilityMeasure P ∧ κ.Invariant P) ∧
      ∀ P : Measure (PMF X), IsProbabilityMeasure P → κ.Invariant P →
        ∀ (t : ℕ) (μ : PMF X), tvDist ((κ ^ t) μ) P ≤ 2 * (1 - ε) ^ t := by
  intro κ
  have : Nonempty (PMF X) := ⟨μStar⟩
  have : IsMarkovKernel κ := isMarkovKernel_commonNoiseMfKernel T P_w γ hF
  have hD : IsDoeblinMinorized κ ε (Measure.dirac μStar) :=
    isDoeblinMinorized_commonNoiseMfKernel T P_w γ hF μStar hε.le hreach
  have hD1 : IsDoeblinMinorized (κ ^ 1) ε (Measure.dirac μStar) := by simpa [pow_one] using hD
  refine ⟨sub_nonneg.mpr hD.eps_le_one, sub_lt_self 1 hε,
    hD1.existsUnique_invariant_pow zero_lt_one hε, fun P hP_prob hP_inv t μ ↦ ?_⟩
  have : IsProbabilityMeasure P := hP_prob
  have hcomp : (κ ^ t) μ = (κ ^ t : Kernel (PMF X) (PMF X)) ∘ₘ Measure.dirac μ :=
    (Measure.dirac_bind (κ ^ t).measurable μ).symm
  rw [hcomp, ← hP_inv.pow_comp t]
  exact hD.tvDist_pow_comp_le t

/-- Minimum one-step probability `L(x, μ) = min_{u ∈ U} T(x₁ | x, u, μ)` (`\label{common_prob}`). -/
def minStepProb {X U : Type*} [Fintype U] [Nonempty U]
    (T : X → U → PMF X → PMF X) (x₁ x : X) (μ : PMF X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun u ↦ (T x u μ x₁).toReal)

/-- Unfolding formula for `minStepProb`. -/
lemma minStepProb_def {X U : Type*} [Fintype U] [Nonempty U]
    (T : X → U → PMF X → PMF X) (x₁ x : X) (μ : PMF X) :
    minStepProb T x₁ x μ =
      Finset.univ.inf' Finset.univ_nonempty (fun u ↦ (T x u μ x₁).toReal) := (rfl)

/-- Maximum one-step probability `U(x, μ) = max_{u ∈ U} T(x₁ | x, u, μ)` (`\label{common_prob}`). -/
def maxStepProb {X U : Type*} [Fintype U] [Nonempty U]
    (T : X → U → PMF X → PMF X) (x₁ x : X) (μ : PMF X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun u ↦ (T x u μ x₁).toReal)

/-- Unfolding formula for `maxStepProb`. -/
lemma maxStepProb_def {X U : Type*} [Fintype U] [Nonempty U]
    (T : X → U → PMF X → PMF X) (x₁ x : X) (μ : PMF X) :
    maxStepProb T x₁ x μ =
      Finset.univ.sup' Finset.univ_nonempty (fun u ↦ (T x u μ x₁).toReal) := (rfl)

/-- Nonnegativity of `minStepProb`. -/
lemma minStepProb_nonneg {X U : Type*} [Fintype U] [Nonempty U]
    (T : X → U → PMF X → PMF X) (x₁ x : X) (μ : PMF X) :
    0 ≤ minStepProb T x₁ x μ :=
  (Finset.le_inf'_iff _ _).mpr fun _ _ ↦ ENNReal.toReal_nonneg

/-- Upper bound `maxStepProb ≤ 1`. -/
lemma maxStepProb_le_one {X U : Type*} [Fintype U] [Nonempty U]
    (T : X → U → PMF X → PMF X) (x₁ x : X) (μ : PMF X) :
    maxStepProb T x₁ x μ ≤ 1 :=
  (Finset.sup'_le_iff _ _).mpr fun u _ ↦
    ENNReal.toReal_mono ENNReal.one_ne_top ((T x u μ).coe_le_one x₁)

/-- Ordering `minStepProb ≤ maxStepProb`. -/
lemma minStepProb_le_maxStepProb {X U : Type*} [Fintype U] [Nonempty U]
    (T : X → U → PMF X → PMF X) (x₁ x : X) (μ : PMF X) :
    minStepProb T x₁ x μ ≤ maxStepProb T x₁ x μ := by
  obtain ⟨u⟩ := ‹Nonempty U›
  exact (Finset.inf'_le (fun u' ↦ (T x u' μ x₁).toReal) (Finset.mem_univ u)).trans
    (Finset.le_sup' (fun u' ↦ (T x u' μ x₁).toReal) (Finset.mem_univ u))

/-- Every randomized policy `γ` places `(policyStepKernel T μ γ x x₁).toReal` inside
`[minStepProb T x₁ x μ, maxStepProb T x₁ x μ]`. -/
theorem policyStepKernel_mem_stepProb_Icc {X U : Type*} [Fintype U] [Nonempty U]
    (T : X → U → PMF X → PMF X) (μ : PMF X) (γ : X → PMF U) (x x₁ : X) :
    (policyStepKernel T μ γ x x₁).toReal ∈
      Set.Icc (minStepProb T x₁ x μ) (maxStepProb T x₁ x μ) := by
  rw [toReal_policyStepKernel_apply, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · calc minStepProb T x₁ x μ
        = (∑ u : U, (γ x u).toReal) * minStepProb T x₁ x μ := by
            rw [PMF.sum_toReal_eq_one, one_mul]
      _ = ∑ u : U, (γ x u).toReal * minStepProb T x₁ x μ := Finset.sum_mul _ _ _
      _ ≤ ∑ u : U, (γ x u).toReal * (T x u μ x₁).toReal := Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.inf'_le (fun u' ↦ (T x u' μ x₁).toReal) (Finset.mem_univ u))
            ENNReal.toReal_nonneg
  · calc ∑ u : U, (γ x u).toReal * (T x u μ x₁).toReal
        ≤ ∑ u : U, (γ x u).toReal * maxStepProb T x₁ x μ := Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun u' ↦ (T x u' μ x₁).toReal) (Finset.mem_univ u))
            ENNReal.toReal_nonneg
      _ = (∑ u : U, (γ x u).toReal) * maxStepProb T x₁ x μ := (Finset.sum_mul _ _ _).symm
      _ = maxStepProb T x₁ x μ := by rw [PMF.sum_toReal_eq_one, one_mul]

/-- Every target probability `p ∈ [minStepProb T x₁ x μ, maxStepProb T x₁ x μ]` is achieved by a
two-action randomized distribution `q : PMF U`. -/
theorem exists_pmf_stepProb_eq {X U : Type*} [Fintype U] [Nonempty U]
    (T : X → U → PMF X → PMF X) (x₁ x : X) (μ : PMF X) {p : ℝ}
    (hp : p ∈ Set.Icc (minStepProb T x₁ x μ) (maxStepProb T x₁ x μ)) :
    ∃ q : PMF U, (q.bind (fun u ↦ T x u μ) x₁).toReal = p := by
  obtain ⟨uMin, _, huMin⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun u : U ↦ (T x u μ x₁).toReal)
  obtain ⟨uMax, _, huMax⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun u : U ↦ (T x u μ x₁).toReal)
  rw [← minStepProb_def] at huMin
  rw [← maxStepProb_def] at huMax
  rcases eq_or_lt_of_le (minStepProb_le_maxStepProb T x₁ x μ) with heq | hlt
  · refine ⟨PMF.pure uMin, ?_⟩
    rw [PMF.pure_bind, ← huMin]
    linarith [hp.1, hp.2]
  · let t : ℝ := (p - minStepProb T x₁ x μ) / (maxStepProb T x₁ x μ - minStepProb T x₁ x μ)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp.1) (sub_pos.mpr hlt).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hp.2 _)
    let f : Fin 2 → U := fun i ↦ if i = 0 then uMin else uMax
    refine ⟨(bernoulliPMF (1 - t)).map f, ?_⟩
    rw [PMF.bind_map, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
    dsimp only [Function.comp_apply]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ((bernoulliPMF _).apply_ne_top 0)
          ((T x _ μ).apply_ne_top x₁))
          (ENNReal.mul_ne_top ((bernoulliPMF _).apply_ne_top 1) ((T x _ μ).apply_ne_top x₁)),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      toReal_bernoulliPMF_zero (by linarith) (by linarith),
      toReal_bernoulliPMF_one (by linarith) (by linarith)]
    simp only [f, Fin.isValue, ↓reduceIte, one_ne_zero, ← huMin, ← huMax, sub_sub_cancel]
    have hne : maxStepProb T x₁ x μ - minStepProb T x₁ x μ ≠ 0 := (sub_pos.mpr hlt).ne'
    dsimp only [t]
    field_simp [hne]
    ring

/-- Exact characterization of the achievable one-step probabilities at `(x, μ)` as the closed
interval `[minStepProb T x₁ x μ, maxStepProb T x₁ x μ]`. -/
theorem mem_stepProb_Icc_iff_exists_pmf {X U : Type*} [Fintype U] [Nonempty U]
    (T : X → U → PMF X → PMF X) (x₁ x : X) (μ : PMF X) (p : ℝ) :
    p ∈ Set.Icc (minStepProb T x₁ x μ) (maxStepProb T x₁ x μ) ↔
      ∃ q : PMF U, (q.bind (fun u ↦ T x u μ) x₁).toReal = p := by
  refine ⟨exists_pmf_stepProb_eq T x₁ x μ, fun ⟨q, hq⟩ ↦ ?_⟩
  rw [← hq, ← policyStepKernel_def T μ (fun _ ↦ q) x]
  exact policyStepKernel_mem_stepProb_Icc T μ (fun _ ↦ q) x x₁

/-- On a two-state space `Fin 2`, if `\label{common_prob}` holds for coordinate `0` with
`p₀ ∈ ⋂_{x, μ} [minStepProb T 0 x μ, maxStepProb T 0 x μ]`, then `bernoulliPMF p₀` is reachable in
one step from every initial distribution `μ : PMF (Fin 2)`. -/
theorem exists_policy_meanFieldStep_bernoulliPMF {U : Type*} [Fintype U] [Nonempty U]
    (T : Fin 2 → U → PMF (Fin 2) → PMF (Fin 2)) {p₀ : ℝ}
    (hp₀ : ∀ (x : Fin 2) (μ : PMF (Fin 2)),
      p₀ ∈ Set.Icc (minStepProb T 0 x μ) (maxStepProb T 0 x μ)) :
    (0 ≤ p₀ ∧ p₀ ≤ 1) ∧
      ∀ μ : PMF (Fin 2), ∃ γ : Fin 2 → PMF U, meanFieldStep T μ γ = bernoulliPMF p₀ := by
  have hp01 : 0 ≤ p₀ ∧ p₀ ≤ 1 :=
    ⟨(minStepProb_nonneg T 0 0 (PMF.pure 0)).trans (hp₀ 0 (PMF.pure 0)).1,
      (hp₀ 0 (PMF.pure 0)).2.trans (maxStepProb_le_one T 0 0 (PMF.pure 0))⟩
  refine ⟨hp01, fun μ ↦ ?_⟩
  let γ : Fin 2 → PMF U := fun x ↦ (exists_pmf_stepProb_eq T 0 x μ (hp₀ x μ)).choose
  have hγ : ∀ x : Fin 2, (policyStepKernel T μ γ x 0).toReal = p₀ := fun x ↦ by
    rw [policyStepKernel_def]
    exact (exists_pmf_stepProb_eq T 0 x μ (hp₀ x μ)).choose_spec
  refine ⟨γ, ?_⟩
  have h0 : (meanFieldStep T μ γ 0).toReal = (bernoulliPMF p₀ 0).toReal := by
    rw [meanFieldStep_def, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top x)
        ((policyStepKernel T μ γ x).apply_ne_top 0))]
    simp_rw [ENNReal.toReal_mul, hγ, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
      toReal_bernoulliPMF_zero hp01.1 hp01.2]
  have hsumL := PMF.sum_toReal_eq_one (meanFieldStep T μ γ)
  have hsumR := PMF.sum_toReal_eq_one (bernoulliPMF p₀)
  rw [Fin.sum_univ_two] at hsumL hsumR
  ext j
  refine (ENNReal.toReal_eq_toReal_iff' ((meanFieldStep T μ γ).apply_ne_top j)
    ((bernoulliPMF p₀).apply_ne_top j)).mp ?_
  fin_cases j
  · exact h0
  · change (meanFieldStep T μ γ 1).toReal = (bernoulliPMF p₀ 1).toReal
    linarith

/-- Reset-action interval membership (Section 2.2 Remark, TeX L829--833): if `uStar` resets every
`(x, μ)` to `PMF.pure xStar`, then `1 ∈ I(x, μ)` at `xStar` and `0 ∈ I(x, μ)` at every
`x₁ ≠ xStar`. -/
theorem reset_mem_stepProb_Icc {X U : Type*} [Fintype U] [Nonempty U]
    (T : X → U → PMF X → PMF X) {uStar : U} {xStar : X}
    (hreset : ∀ x μ, T x uStar μ = PMF.pure xStar) (x : X) (μ : PMF X) :
    (1 : ℝ) ∈ Set.Icc (minStepProb T xStar x μ) (maxStepProb T xStar x μ) ∧
      ∀ x₁ : X, x₁ ≠ xStar →
        (0 : ℝ) ∈ Set.Icc (minStepProb T x₁ x μ) (maxStepProb T x₁ x μ) := by
  refine ⟨?_, fun x₁ hx₁ ↦ ?_⟩
  · have hpure : ((PMF.pure uStar).bind (fun u ↦ T x u μ) xStar).toReal = 1 := by
      simp [hreset x μ]
    exact (mem_stepProb_Icc_iff_exists_pmf T xStar x μ 1).mpr ⟨PMF.pure uStar, hpure⟩
  · have hpure : ((PMF.pure uStar).bind (fun u ↦ T x u μ) x₁).toReal = 0 := by
      simp [hreset x μ, hx₁]
    exact (mem_stepProb_Icc_iff_exists_pmf T x₁ x μ 0).mpr ⟨PMF.pure uStar, hpure⟩

/-- Under the constant reset policy `fun _ ↦ PMF.pure uStar`, `meanFieldStep` maps every
starting distribution `μ : PMF X` to `PMF.pure xStar`. -/
theorem meanFieldStep_const_pure_reset {X U : Type*}
    (T : X → U → PMF X → PMF X) {uStar : U} {xStar : X}
    (hreset : ∀ x μ, T x uStar μ = PMF.pure xStar) (μ : PMF X) :
    meanFieldStep T μ (fun _ ↦ PMF.pure uStar) = PMF.pure xStar := by
  rw [meanFieldStep_def]
  have hpol : policyStepKernel T μ (fun _ ↦ PMF.pure uStar) = fun _ ↦ PMF.pure xStar := by
    funext x
    rw [policyStepKernel_def, PMF.pure_bind, hreset x μ]
  rw [hpol, PMF.bind_const]

/-- If the common-noise distribution assigns probability at least `ε > 0` to the constant reset
policy `fun _ ↦ PMF.pure uStar`, then `commonNoiseMfKernel` is Doeblin minorized at
`Measure.dirac (PMF.pure xStar)`. -/
theorem isDoeblinMinorized_commonNoise_of_reset {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} (T : X → U → PMF X → PMF X) (P_w : Measure W)
    [IsProbabilityMeasure P_w] (γ : W → X → PMF U)
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2)))
    {uStar : U} {xStar : X} (hreset : ∀ x μ, T x uStar μ = PMF.pure xStar)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hw : ENNReal.ofReal ε ≤ P_w {w | γ w = fun _ ↦ PMF.pure uStar}) :
    IsDoeblinMinorized (commonNoiseMfKernel mPMF T P_w γ) ε (Measure.dirac (PMF.pure xStar)) :=
  isDoeblinMinorized_commonNoiseMfKernel T P_w γ hF (PMF.pure xStar) hε fun μ ↦
    hw.trans (measure_mono fun w (hγw : γ w = fun _ ↦ PMF.pure uStar) ↦ by
      change meanFieldStep T μ (γ w) = PMF.pure xStar
      rw [hγw, meanFieldStep_const_pure_reset T hreset μ])

private def pmfFin3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 1) : PMF (Fin 3) :=
  PMF.ofFintype ![ENNReal.ofReal a, ENNReal.ofReal b, ENNReal.ofReal c] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) hc, h,
      ENNReal.ofReal_one])

private def ceCommonProbT : Fin 3 → Fin 2 → PMF (Fin 3) → PMF (Fin 3)
  | 0, 0, _ => pmfFin3 (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 0, 1, _ => pmfFin3 0 (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 1, 0, _ => pmfFin3 0 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 1, 1, _ => pmfFin3 (3 / 4) 0 (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 2, 0, _ => pmfFin3 (1 / 2) 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | 2, 1, _ => pmfFin3 (1 / 4) (3 / 4) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma ceCommonProbT_toReal (x x₁ : Fin 3) (u : Fin 2) (μ : PMF (Fin 3)) :
    (ceCommonProbT x u μ x₁).toReal =
      match x, u, x₁ with
      | 0, 0, 0 => 1 / 2 | 0, 0, 1 => 1 / 2 | 0, 0, 2 => 0
      | 0, 1, 0 => 0 | 0, 1, 1 => 1 / 4 | 0, 1, 2 => 3 / 4
      | 1, 0, 0 => 0 | 1, 0, 1 => 1 / 2 | 1, 0, 2 => 1 / 2
      | 1, 1, 0 => 3 / 4 | 1, 1, 1 => 0 | 1, 1, 2 => 1 / 4
      | 2, 0, 0 => 1 / 2 | 2, 0, 1 => 0 | 2, 0, 2 => 1 / 2
      | 2, 1, 0 => 1 / 4 | 2, 1, 1 => 3 / 4 | 2, 1, 2 => 0 := by
  fin_cases x <;> fin_cases u <;> fin_cases x₁ <;>
    simp [ceCommonProbT, pmfFin3] <;> norm_num

/-- **Counterexample to Section 2.2 Remark `\eqref{common_prob}` (`|X| ≥ 3`)**: on `Fin 3 × Fin 2`,
the coordinatewise interval intersection `⋂_{x, μ} [L_{x₁}(x, μ), U_{x₁}(x, μ)]` equals
`[1 / 4, 1 / 2]` for every `x₁ ∈ Fin 3` (even containing `uniformFinPMF 3`), yet **no** `μStar` is
jointly reachable from every initial distribution `μ` via `meanFieldStep`, so `\eqref{reach}`
cannot hold for any common-noise exploration scheme. -/
theorem counterexample_common_prob_fin_three.{u} :
    ∃ (T : Fin 3 → Fin 2 → PMF (Fin 3) → PMF (Fin 3)),
      (∀ x₁ : Fin 3, ∀ p ∈ Set.Icc (1 / 4 : ℝ) (1 / 2),
        ∀ (x : Fin 3) (μ : PMF (Fin 3)),
          p ∈ Set.Icc (minStepProb T x₁ x μ) (maxStepProb T x₁ x μ)) ∧
      (∀ (x₁ x : Fin 3) (μ : PMF (Fin 3)),
        (uniformFinPMF 3 x₁).toReal ∈ Set.Icc (minStepProb T x₁ x μ) (maxStepProb T x₁ x μ)) ∧
      (¬ ∃ μStar : PMF (Fin 3), ∀ μ : PMF (Fin 3), ∃ γ : Fin 3 → PMF (Fin 2),
        meanFieldStep T μ γ = μStar) ∧
      (∀ {W : Type u} [MeasurableSpace W] (P_w : Measure W) (γ : W → Fin 3 → PMF (Fin 2))
        (μStar : PMF (Fin 3)),
        ¬ ∀ μ : PMF (Fin 3), 0 < P_w {w | meanFieldStep T μ (γ w) = μStar}) := by
  have hIcc : ∀ (x₁ : Fin 3) (p : ℝ), p ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) →
      ∀ (x : Fin 3) (μ : PMF (Fin 3)),
        p ∈ Set.Icc (minStepProb ceCommonProbT x₁ x μ) (maxStepProb ceCommonProbT x₁ x μ) := by
    intro x₁ p hp x μ
    rw [Set.mem_Icc, minStepProb_def, maxStepProb_def]
    have hlo : (Finset.univ.inf' Finset.univ_nonempty
        fun v : Fin 2 ↦ (ceCommonProbT x v μ x₁).toReal) ≤ 1 / 4 := by
      have hmin : (Finset.univ.inf' Finset.univ_nonempty
          fun v : Fin 2 ↦ (ceCommonProbT x v μ x₁).toReal) ≤
          min (ceCommonProbT x 0 μ x₁).toReal (ceCommonProbT x 1 μ x₁).toReal :=
        le_min (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.inf'_le _ (Finset.mem_univ 1))
      refine hmin.trans ?_
      fin_cases x <;> fin_cases x₁ <;> simp [ceCommonProbT_toReal]
    have hhi : (1 / 2 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty
        fun v : Fin 2 ↦ (ceCommonProbT x v μ x₁).toReal := by
      have hmax : max (ceCommonProbT x 0 μ x₁).toReal (ceCommonProbT x 1 μ x₁).toReal ≤
          Finset.univ.sup' Finset.univ_nonempty
            fun v : Fin 2 ↦ (ceCommonProbT x v μ x₁).toReal :=
        max_le
          (Finset.le_sup' (fun v : Fin 2 ↦ (ceCommonProbT x v μ x₁).toReal)
            (Finset.mem_univ (0 : Fin 2)))
          (Finset.le_sup' (fun v : Fin 2 ↦ (ceCommonProbT x v μ x₁).toReal)
            (Finset.mem_univ (1 : Fin 2)))
      refine LE.le.trans ?_ hmax
      fin_cases x <;> fin_cases x₁ <;> simp [ceCommonProbT_toReal] <;> norm_num
    exact ⟨hlo.trans hp.1, hp.2.trans hhi⟩
  have hno_det : ¬ ∃ μStar : PMF (Fin 3), ∀ μ : PMF (Fin 3), ∃ γ : Fin 3 → PMF (Fin 2),
      meanFieldStep ceCommonProbT μ γ = μStar := by
    rintro ⟨μStar, hreach⟩
    obtain ⟨γ₀, hγ₀⟩ := hreach (PMF.pure 0)
    obtain ⟨γ₁, hγ₁⟩ := hreach (PMF.pure 1)
    obtain ⟨γ₂, hγ₂⟩ := hreach (PMF.pure 2)
    have hcoord : ∀ (x₀ : Fin 3) (γ : Fin 3 → PMF (Fin 2)) (x₁ : Fin 3),
        meanFieldStep ceCommonProbT (PMF.pure x₀) γ = μStar →
        (μStar x₁).toReal =
          (γ x₀ 0).toReal * (ceCommonProbT x₀ 0 (PMF.pure x₀) x₁).toReal +
            (γ x₀ 1).toReal * (ceCommonProbT x₀ 1 (PMF.pure x₀) x₁).toReal := by
      intro x₀ γ x₁ h
      rw [← h, meanFieldStep_def, PMF.pure_bind, toReal_policyStepKernel_apply, Fin.sum_univ_two]
    have h00 := hcoord 0 γ₀ 0 hγ₀
    have h01 := hcoord 0 γ₀ 1 hγ₀
    have h02 := hcoord 0 γ₀ 2 hγ₀
    have h11 := hcoord 1 γ₁ 1 hγ₁
    have h12 := hcoord 1 γ₁ 2 hγ₁
    have h20 := hcoord 2 γ₂ 0 hγ₂
    have h22 := hcoord 2 γ₂ 2 hγ₂
    simp only [ceCommonProbT_toReal] at h00 h01 h02 h11 h12 h20 h22
    have hnn01 : 0 ≤ (γ₀ 0 1).toReal := ENNReal.toReal_nonneg
    have hnn11 : 0 ≤ (γ₁ 1 1).toReal := ENNReal.toReal_nonneg
    have hnn21 : 0 ≤ (γ₂ 2 1).toReal := ENNReal.toReal_nonneg
    have hsum := PMF.sum_toReal_eq_one μStar
    rw [Fin.sum_univ_three] at hsum
    linarith
  refine ⟨ceCommonProbT, hIcc, fun x₁ x μ ↦ ?_, hno_det, fun P_w γ μStar hpos ↦ ?_⟩
  · have hunif : (uniformFinPMF 3 x₁).toReal = 1 / 3 := by
      simp [uniformFinPMF_apply]
    rw [hunif]
    exact hIcc x₁ (1 / 3) ⟨by norm_num, by norm_num⟩ x μ
  · apply hno_det
    refine ⟨μStar, fun μ ↦ ?_⟩
    have hm : P_w {w | meanFieldStep ceCommonProbT μ (γ w) = μStar} ≠ 0 := (hpos μ).ne'
    have hne : {w | meanFieldStep ceCommonProbT μ (γ w) = μStar}.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp, measure_empty] at hm
      exact hm rfl
    obtain ⟨w, hw⟩ := hne
    exact ⟨γ w, hw⟩

/-- Joint one-step mean-field and individual-state reachability (`(μ, x') ↦ (μStar, xStar)`):
combining uniform common-noise reachability `hreach` (`\label{reach}`) with a lower bound
`hexplore` on `policyStepKernel T μ (γ w) x' xStar` over the reaching noise realizations yields a
uniform lower bound `ε_MF * ε_T` on hitting `(μStar, xStar)` in one step. -/
theorem reach_joint_of_reach_and_explore {W X U : Type*} [MeasurableSpace W]
    (T : X → U → PMF X → PMF X) (P_w : Measure W) (γ : W → X → PMF U)
    (μStar : PMF X) (xStar : X) {ε_MF ε_T : ℝ} (hε_MF : 0 ≤ ε_MF) (_hε_T : 0 ≤ ε_T)
    (hreach : ∀ μ : PMF X, ENNReal.ofReal ε_MF ≤ P_w {w | meanFieldStep T μ (γ w) = μStar})
    (hexplore : ∀ (x' : X) (μ : PMF X) (w : W),
      meanFieldStep T μ (γ w) = μStar → ε_T ≤ (policyStepKernel T μ (γ w) x' xStar).toReal)
    (μ : PMF X) (hS : MeasurableSet {w | meanFieldStep T μ (γ w) = μStar}) (x' : X) :
    ENNReal.ofReal (ε_MF * ε_T) ≤
      ∫⁻ w in {w | meanFieldStep T μ (γ w) = μStar},
        policyStepKernel T μ (γ w) x' xStar ∂P_w := by
  have hpt : ∀ w ∈ {w | meanFieldStep T μ (γ w) = μStar},
      ENNReal.ofReal ε_T ≤ policyStepKernel T μ (γ w) x' xStar := fun w hw ↦ by
    rw [← ENNReal.ofReal_toReal ((policyStepKernel T μ (γ w) x').apply_ne_top xStar)]
    exact ENNReal.ofReal_le_ofReal (hexplore x' μ w hw)
  calc ENNReal.ofReal (ε_MF * ε_T)
      = ENNReal.ofReal ε_T * ENNReal.ofReal ε_MF := by
        rw [ENNReal.ofReal_mul hε_MF, mul_comm]
    _ ≤ ENNReal.ofReal ε_T * P_w {w | meanFieldStep T μ (γ w) = μStar} := by
        gcongr; exact hreach μ
    _ = ∫⁻ _w in {w | meanFieldStep T μ (γ w) = μStar}, ENNReal.ofReal ε_T ∂P_w := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ w in {w | meanFieldStep T μ (γ w) = μStar},
          policyStepKernel T μ (γ w) x' xStar ∂P_w := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hS] with w hw
        exact hpt w hw

/-- Joint one-step reachability under a uniform individual transition lower bound
`∀ x' u' μ, ε_T ≤ (T x' u' μ xStar).toReal`. -/
theorem reach_joint_of_reach_and_uniform_T {W X U : Type*} [MeasurableSpace W]
    [Finite U] (T : X → U → PMF X → PMF X) (P_w : Measure W) (γ : W → X → PMF U)
    (μStar : PMF X) (xStar : X) {ε_MF ε_T : ℝ} (hε_MF : 0 ≤ ε_MF) (hε_T : 0 ≤ ε_T)
    (hreach : ∀ μ : PMF X, ENNReal.ofReal ε_MF ≤ P_w {w | meanFieldStep T μ (γ w) = μStar})
    (hlb : ∀ (x' : X) (u' : U) (μ : PMF X), ε_T ≤ (T x' u' μ xStar).toReal)
    (μ : PMF X) (hS : MeasurableSet {w | meanFieldStep T μ (γ w) = μStar}) (x' : X) :
    ENNReal.ofReal (ε_MF * ε_T) ≤
      ∫⁻ w in {w | meanFieldStep T μ (γ w) = μStar},
        policyStepKernel T μ (γ w) x' xStar ∂P_w := by
  cases nonempty_fintype U
  refine reach_joint_of_reach_and_explore T P_w γ μStar xStar hε_MF hε_T hreach
    (fun x' μ w _ ↦ ?_) μ hS x'
  rw [toReal_policyStepKernel_apply]
  calc ε_T = (∑ u' : U, (γ w x' u').toReal) * ε_T := by rw [PMF.sum_toReal_eq_one, one_mul]
    _ = ∑ u' : U, (γ w x' u').toReal * ε_T := Finset.sum_mul _ _ _
    _ ≤ ∑ u' : U, (γ w x' u').toReal * (T x' u' μ xStar).toReal :=
        Finset.sum_le_sum fun u' _ ↦
          mul_le_mul_of_nonneg_left (hlb x' u' μ) ENNReal.toReal_nonneg

/-- Joint one-step reachability to `(PMF.pure xStar, xStar)` under a common-noise reset action
`uStar` (`T x uStar μ = PMF.pure xStar`). -/
theorem reach_joint_of_reset {W X U : Type*} [MeasurableSpace W]
    (T : X → U → PMF X → PMF X) (P_w : Measure W) (γ : W → X → PMF U)
    {uStar : U} {xStar : X} (hreset : ∀ x μ, T x uStar μ = PMF.pure xStar)
    {ε : ℝ} (_hε : 0 ≤ ε)
    (hS : MeasurableSet {w | γ w = fun _ ↦ PMF.pure uStar})
    (hw : ENNReal.ofReal ε ≤ P_w {w | γ w = fun _ ↦ PMF.pure uStar})
    (μ : PMF X) (x' : X) :
    ENNReal.ofReal ε ≤
      ∫⁻ w in {w | meanFieldStep T μ (γ w) = PMF.pure xStar},
        policyStepKernel T μ (γ w) x' xStar ∂P_w := by
  have hsub : {w : W | γ w = fun _ ↦ PMF.pure uStar} ⊆
      {w : W | meanFieldStep T μ (γ w) = PMF.pure xStar} := by
    intro w (hw' : γ w = fun _ ↦ PMF.pure uStar)
    change meanFieldStep T μ (γ w) = PMF.pure xStar
    rw [hw', meanFieldStep_const_pure_reset T hreset μ]
  calc ENNReal.ofReal ε
      ≤ P_w {w | γ w = fun _ ↦ PMF.pure uStar} := hw
    _ = ∫⁻ _w in {w | γ w = fun _ ↦ PMF.pure uStar}, (1 : ℝ≥0∞) ∂P_w := by
        rw [setLIntegral_const, one_mul]
    _ ≤ ∫⁻ w in {w | γ w = fun _ ↦ PMF.pure uStar},
          policyStepKernel T μ (γ w) x' xStar ∂P_w := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hS] with w hw'
        have hpol : policyStepKernel T μ (γ w) x' = PMF.pure xStar := by
          rw [hw', policyStepKernel_def, PMF.pure_bind, hreset x' μ]
        simp [hpol]
    _ ≤ ∫⁻ w in {w | meanFieldStep T μ (γ w) = PMF.pure xStar},
          policyStepKernel T μ (γ w) x' xStar ∂P_w :=
        MeasureTheory.lintegral_mono_set hsub

end ExplorationFlowAndMinorization

section TrainedMeasureAndKernelL2

/-- Trained conditional distribution `P_x` over `PMF X` (`\label{learned_set_ind}`, TeX L845):
`dP_x(μ) = (μ(x) / ∫ ν(x) dP(ν)) dP(μ)`. -/
def trainedMeasureInf {X : Type*} {mPMF : MeasurableSpace (PMF X)}
    (P : Measure (PMF X)) (x : X) : Measure (PMF X) :=
  P.withDensity (fun μ ↦ ENNReal.ofReal ((μ x).toReal / ∫ ν, (ν x).toReal ∂P))

/-- Unfolding formula for `trainedMeasureInf`. -/
lemma trainedMeasureInf_def {X : Type*} {mPMF : MeasurableSpace (PMF X)}
    (P : Measure (PMF X)) (x : X) :
    trainedMeasureInf P x =
      P.withDensity (fun μ ↦ ENNReal.ofReal ((μ x).toReal / ∫ ν, (ν x).toReal ∂P)) := (rfl)

/-- Coordinate evaluation `μ ↦ (μ x).toReal` is integrable under any finite measure `P` whenever
measurable. -/
theorem integrable_pmf_eval_toReal {X : Type*} {mPMF : MeasurableSpace (PMF X)}
    {P : Measure (PMF X)} [IsFiniteMeasure P] {x : X}
    (hm : Measurable (fun μ : PMF X ↦ (μ x).toReal)) :
    Integrable (fun μ : PMF X ↦ (μ x).toReal) P :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun μ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one x))

/-- `trainedMeasureInf P x` is a probability measure whenever `0 < ∫ ν, (ν x).toReal ∂P`. -/
theorem isProbabilityMeasure_trainedMeasureInf {X : Type*} {mPMF : MeasurableSpace (PMF X)}
    {P : Measure (PMF X)} [IsFiniteMeasure P] {x : X}
    (hm : Measurable (fun μ : PMF X ↦ (μ x).toReal))
    (hpos : 0 < ∫ ν, (ν x).toReal ∂P) :
    IsProbabilityMeasure (trainedMeasureInf P x) := by
  constructor
  rw [trainedMeasureInf_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun μ : PMF X ↦ (μ x).toReal / ∫ ν, (ν x).toReal ∂P) P :=
    (integrable_pmf_eval_toReal hm).div_const _
  have hnn : 0 ≤ᵐ[P] fun μ : PMF X ↦ (μ x).toReal / ∫ ν, (ν x).toReal ∂P :=
    Filter.Eventually.of_forall fun μ ↦ div_nonneg ENNReal.toReal_nonneg hpos.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div, div_self hpos.ne',
    ENNReal.ofReal_one]

/-- Real-valued set mass of `trainedMeasureInf P x` (`\label{learned_set_ind}`). -/
theorem trainedMeasureInf_real_apply {X : Type*} {mPMF : MeasurableSpace (PMF X)}
    {P : Measure (PMF X)} [IsFiniteMeasure P] {x : X}
    (hm : Measurable (fun μ : PMF X ↦ (μ x).toReal))
    (hpos : 0 < ∫ ν, (ν x).toReal ∂P) {A : Set (PMF X)} (hA : MeasurableSet A) :
    (trainedMeasureInf P x).real A =
      (∫ μ in A, (μ x).toReal ∂P) / ∫ ν, (ν x).toReal ∂P := by
  have hint : IntegrableOn (fun μ : PMF X ↦ (μ x).toReal / ∫ ν, (ν x).toReal ∂P) A P :=
    ((integrable_pmf_eval_toReal hm).div_const _).integrableOn
  have hnn : 0 ≤ᵐ[P.restrict A] fun μ : PMF X ↦ (μ x).toReal / ∫ ν, (ν x).toReal ∂P :=
    Filter.Eventually.of_forall fun μ ↦ div_nonneg ENNReal.toReal_nonneg hpos.le
  have hdiv_nn : 0 ≤ (∫ μ in A, (μ x).toReal ∂P) / ∫ ν, (ν x).toReal ∂P :=
    div_nonneg (setIntegral_nonneg hA fun _ _ ↦ ENNReal.toReal_nonneg) hpos.le
  rw [Measure.real, trainedMeasureInf_def, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div,
    ENNReal.toReal_ofReal hdiv_nn]

/-- Action-independence Bayes identity (`\label{learned_set_ind}`, TeX L843--846): for every
action `u` with positive expected exploration weight `0 < ∫ w, (γ w x u).toReal ∂P_w`, the
conditional distribution of `μ ∈ A` given `(x, u)` cancels the `u`-dependent exploration factor
and equals `(trainedMeasureInf P x).real A`. -/
theorem trainedMeasureInf_bayes_action_indep {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} {P : Measure (PMF X)} [IsFiniteMeasure P]
    {P_w : Measure W} {γ : W → X → PMF U} {x : X} {u : U}
    (hm : Measurable (fun μ : PMF X ↦ (μ x).toReal))
    (hpos : 0 < ∫ ν, (ν x).toReal ∂P)
    (hexp : 0 < ∫ w, (γ w x u).toReal ∂P_w) {A : Set (PMF X)} (hA : MeasurableSet A) :
    (∫ μ in A, (∫ w, (γ w x u).toReal ∂P_w) * (μ x).toReal ∂P) /
        (∫ μ, (∫ w, (γ w x u).toReal ∂P_w) * (μ x).toReal ∂P) =
      (trainedMeasureInf P x).real A := by
  rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hexp.ne',
    trainedMeasureInf_real_apply hm hpos hA]

/-- Integral formula with respect to `trainedMeasureInf P x`. -/
theorem integral_trainedMeasureInf {X : Type*} {mPMF : MeasurableSpace (PMF X)}
    {P : Measure (PMF X)} {x : X}
    (hm : Measurable (fun μ : PMF X ↦ (μ x).toReal))
    (hpos : 0 < ∫ ν, (ν x).toReal ∂P) (g : PMF X → ℝ) :
    ∫ μ, g μ ∂(trainedMeasureInf P x) =
      (∫ μ, (μ x).toReal * g μ ∂P) / ∫ ν, (ν x).toReal ∂P := by
  have hd_meas : Measurable (fun μ : PMF X ↦
      ENNReal.ofReal ((μ x).toReal / ∫ ν, (ν x).toReal ∂P)) :=
    ENNReal.measurable_ofReal.comp (hm.div_const _)
  have hd_lt : ∀ᵐ μ ∂P, ENNReal.ofReal ((μ x).toReal / ∫ ν, (ν x).toReal ∂P) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [trainedMeasureInf_def, integral_withDensity_eq_integral_toReal_smul hd_meas hd_lt]
  have hcongr : (fun μ : PMF X ↦
      (ENNReal.ofReal ((μ x).toReal / ∫ ν, (ν x).toReal ∂P)).toReal • g μ) =
      fun μ ↦ ((∫ ν, (ν x).toReal ∂P)⁻¹ * ((μ x).toReal * g μ)) := by
    funext μ
    rw [ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hpos.le), smul_eq_mul,
      div_eq_mul_inv]
    ring
  rw [hcongr, integral_const_mul, div_eq_inv_mul]

/-- Measurability of `s ↦ (K s).toMeasure` on a finite space `X` from coordinate measurability. -/
lemma measurable_pmf_toMeasure_of_toReal {S X : Type*} [MeasurableSpace S] [Finite X]
    [MeasurableSpace X] {K : S → PMF X} (hK : ∀ j : X, Measurable (fun s ↦ (K s j).toReal)) :
    Measurable (fun s ↦ (K s).toMeasure) := by
  cases nonempty_fintype X
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have heq : (fun s ↦ (K s).toMeasure B) = fun s ↦ ∑ j : X, B.indicator (K s) j := by
    funext s
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply (K s) hB,
      PMF.toOuterMeasure_apply_fintype]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  by_cases hj : j ∈ B
  · simp only [Set.indicator_of_mem hj]
    have h1 : (fun s ↦ K s j) = fun s ↦ ENNReal.ofReal (K s j).toReal :=
      funext fun s ↦ (ENNReal.ofReal_toReal ((K s).apply_ne_top j)).symm
    rw [h1]
    exact ENNReal.measurable_ofReal.comp (hK j)
  · simp only [Set.indicator_of_notMem hj, measurable_const]

/-- Markov kernel from an arbitrary measurable space `S` into a finite measurable space `X`
sending `s ↦ (K s).toMeasure` when `K` has measurable coordinates `s ↦ (K s j).toReal`. -/
def pmfTargetKernel {S X : Type*} [MeasurableSpace S] [Finite X] [MeasurableSpace X]
    (K : S → PMF X) : Kernel S X :=
  @dite _ (∀ j : X, Measurable (fun s ↦ (K s j).toReal)) (Classical.propDecidable _)
    (fun hK ↦ ⟨fun s ↦ (K s).toMeasure, measurable_pmf_toMeasure_of_toReal hK⟩)
    (fun _ ↦ Kernel.const S 0)

/-- Unfolding formula for `pmfTargetKernel`. -/
lemma pmfTargetKernel_def {S X : Type*} [MeasurableSpace S] [Finite X] [MeasurableSpace X]
    (K : S → PMF X) :
    pmfTargetKernel K =
      @dite _ (∀ j : X, Measurable (fun s ↦ (K s j).toReal)) (Classical.propDecidable _)
        (fun hK ↦ ⟨fun s ↦ (K s).toMeasure, measurable_pmf_toMeasure_of_toReal hK⟩)
        (fun _ ↦ Kernel.const S 0) := (rfl)

/-- Pointwise evaluation of `pmfTargetKernel` under coordinate measurability. -/
theorem pmfTargetKernel_apply {S X : Type*} [MeasurableSpace S] [Finite X] [MeasurableSpace X]
    {K : S → PMF X} (hK : ∀ j : X, Measurable (fun s ↦ (K s j).toReal)) (s : S) :
    pmfTargetKernel K s = (K s).toMeasure := by
  rw [pmfTargetKernel_def]
  split_ifs
  rfl

/-- `pmfTargetKernel K` is a Markov kernel whenever `K` has measurable coordinates. -/
theorem isMarkovKernel_pmfTargetKernel {S X : Type*} [MeasurableSpace S] [Finite X]
    [MeasurableSpace X] {K : S → PMF X}
    (hK : ∀ j : X, Measurable (fun s ↦ (K s j).toReal)) :
    IsMarkovKernel (pmfTargetKernel K) :=
  ⟨fun s ↦ by rw [pmfTargetKernel_apply hK s]; infer_instance⟩

/-- Bridge from `sgdPopLoss` on `EuclideanSpace ℝ (Fin d)` to the `L^2(P)` regression integral
of `LinearApproxDefs`. -/
theorem sgdPopLoss_eq_l2_integral {S : Type*} [MeasurableSpace S] (P : Measure S) {d : ℕ}
    (φ : S → Fin d → ℝ) (f : S → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    sgdPopLoss (fun s ↦ WithLp.toLp 2 (φ s)) f P v =
      ∫ s, (f s - ∑ k : Fin d, φ s k * v.ofLp k) ^ 2 ∂P := by
  rw [sgdPopLoss_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [sgdQuadLoss_apply, PiLp.inner_apply]
  have hsum : ∑ i : Fin d, v.ofLp i * (WithLp.toLp 2 (φ s)).ofLp i =
      ∑ k : Fin d, φ s k * v.ofLp k :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hsum]
  ring

/-- Global minimization of `sgdPopLoss (fun s ↦ WithLp.toLp 2 (φ s)) f P` is equivalent to
`IsL2Minimizer P φ f vStar.ofLp`. -/
theorem forall_sgdPopLoss_le_iff_isL2Minimizer {S : Type*} [MeasurableSpace S] (P : Measure S)
    {d : ℕ} (φ : S → Fin d → ℝ) (f : S → ℝ) (vStar : EuclideanSpace ℝ (Fin d)) :
    (∀ v : EuclideanSpace ℝ (Fin d),
      sgdPopLoss (fun s ↦ WithLp.toLp 2 (φ s)) f P vStar ≤
        sgdPopLoss (fun s ↦ WithLp.toLp 2 (φ s)) f P v) ↔
      IsL2Minimizer P φ f vStar.ofLp := by
  rw [isL2Minimizer_def]
  refine ⟨fun h θ ↦ ?_, fun h v ↦ ?_⟩
  · simpa [sgdPopLoss_eq_l2_integral] using h (WithLp.toLp 2 θ)
  · simpa [sgdPopLoss_eq_l2_integral] using h v.ofLp

/-- Spectral coercivity of `gramMatrix P φ` in `EuclideanSpace ℝ (Fin d)` inner-product form:
`minGramEigenvalue P hd φ * ‖u‖ ^ 2 ≤ ∫ s, ⟪WithLp.toLp 2 (φ s), u⟫_ℝ ^ 2 ∂P`. -/
theorem minGramEigenvalue_mul_norm_sq_le_integral_inner {S : Type*} [MeasurableSpace S]
    {P : Measure S} {d : ℕ} (hd : 0 < d) {φ : S → Fin d → ℝ}
    (hφ_int : ∀ i j : Fin d, Integrable (fun s ↦ φ s i * φ s j) P)
    (u : EuclideanSpace ℝ (Fin d)) :
    minGramEigenvalue P hd φ * ‖u‖ ^ 2 ≤
      ∫ s, ⟪WithLp.toLp 2 (φ s), u⟫_ℝ ^ 2 ∂P := by
  have hnorm : ‖u‖ ^ 2 = ∑ k : Fin d, u.ofLp k ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq u
  have heq : (fun s ↦ ⟪WithLp.toLp 2 (φ s), u⟫_ℝ ^ 2) =
      fun s ↦ (∑ k : Fin d, φ s k * u.ofLp k) ^ 2 := by
    funext s
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hnorm, heq, ← dotProduct_mulVec_gramMatrix hφ_int u.ofLp]
  exact minGramEigenvalue_mul_sum_sq_le P hd φ u.ofLp

/-- Measurability of `s ↦ WithLp.toLp 2 (φ s)` from measurability of `φ : S → Fin d → ℝ`. -/
lemma measurable_toLp_of_measurable {S : Type*} [MeasurableSpace S] {d : ℕ}
    {φ : S → Fin d → ℝ} (hφ : Measurable φ) :
    Measurable (fun s ↦ WithLp.toLp 2 (φ s)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp hφ

/-- Euclidean norm bound `‖WithLp.toLp 2 (φ s)‖ ≤ √d` when `|φ s k| ≤ 1` coordinatewise. -/
lemma norm_toLp_le_sqrt_d {S : Type*} {d : ℕ} {φ : S → Fin d → ℝ}
    (hφ_bdd : ∀ s k, |φ s k| ≤ 1) (s : S) :
    ‖(WithLp.toLp 2 (φ s) : EuclideanSpace ℝ (Fin d))‖ ≤ Real.sqrt d := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ k : Fin d, ‖(WithLp.toLp 2 (φ s)).ofLp k‖ ^ 2
      ≤ ∑ _k : Fin d, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
        rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_le_one_iff_abs_le_one, abs_abs]
        exact hφ_bdd s k
    _ = d := by simp

/-- Pointwise bound `|1_{x₁ = j}| ≤ 1` for singleton indicator targets. -/
lemma abs_indicator_singleton_one_le {X : Type*} (j x₁ : X) :
    |Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) x₁| ≤ 1 := by
  by_cases hx : x₁ = j <;> simp [hx]

private lemma integral_pmf_toMeasure_indicator_sq {X : Type*} [Finite X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : PMF X) (j : X) (y : ℝ) :
    ∫ x₁, (y - Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) x₁) ^ 2 ∂μ.toMeasure =
      (y - (μ j).toReal) ^ 2 + (μ j).toReal * (1 - (μ j).toReal) := by
  cases nonempty_fintype X
  rw [integral_fintype Integrable.of_finite]
  have hsing (x₁ : X) : μ.toMeasure.real {x₁} = (μ x₁).toReal := by
    rw [Measure.real, μ.toMeasure_apply_singleton x₁ (measurableSet_singleton x₁)]
  simp_rw [hsing, smul_eq_mul]
  have hsplit : ∑ x₁ : X, (μ x₁).toReal *
        (y - Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) x₁) ^ 2 =
      ∑ x₁ : X, ((μ x₁).toReal * y ^ 2 +
        Set.indicator ({j} : Set X) (fun _ ↦ (μ j).toReal * (1 - 2 * y)) x₁) := by
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    by_cases hxj : x₁ = j
    · subst hxj; simp; ring
    · simp [hxj]
  rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul,
    Finset.sum_eq_single j (fun x₁ _ hx₁ ↦ by simp [hx₁])
      (fun hm ↦ absurd (Finset.mem_univ j) hm)]
  simp only [Set.mem_singleton_iff, Set.indicator_of_mem]
  ring

/-- **Indicator-to-kernel $L^2$ orthogonal variance-bias decomposition** (Corollary 2.1 proof,
TeX L917--935): on the joint distribution `P_x ⊗ₘ pmfTargetKernel K` on `S × X`, regressing the
binary next-state indicator `1_{X_1 = j}` against `Φ(s)ᵀ q` equals the kernel `L^2(P_x)` loss of
`T(j | s)` plus the `q`-independent conditional Bernoulli variance `∫ T(j | s)(1 - T(j | s)) dP_x`.
-/
theorem sgdPopLoss_indicator_compProd_eq {S X : Type*} [MeasurableSpace S] [Finite X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {P_x : Measure S} [IsFiniteMeasure P_x] {d : ℕ}
    {φ : S → Fin d → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∀ s k, |φ s k| ≤ 1)
    {K : S → PMF X} (hK_meas : ∀ j : X, Measurable (fun s ↦ (K s j).toReal))
    (j : X) (q : EuclideanSpace ℝ (Fin d)) :
    sgdPopLoss (fun p : S × X ↦ WithLp.toLp 2 (φ p.1))
        (fun p : S × X ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) p.2)
        (P_x ⊗ₘ pmfTargetKernel K) q =
      sgdPopLoss (fun s ↦ WithLp.toLp 2 (φ s)) (fun s ↦ (K s j).toReal) P_x q +
        ∫ s, (K s j).toReal * (1 - (K s j).toReal) ∂P_x := by
  have : IsMarkovKernel (pmfTargetKernel K) := isMarkovKernel_pmfTargetKernel hK_meas
  have hkS : Measurable (fun s ↦ WithLp.toLp 2 (φ s)) := measurable_toLp_of_measurable hφ_meas
  have hkP : Measurable (fun p : S × X ↦ WithLp.toLp 2 (φ p.1)) := hkS.comp measurable_fst
  have hhP : Measurable (fun p : S × X ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) p.2) :=
    (measurable_const.indicator (measurableSet_singleton j)).comp measurable_snd
  have hint_joint : Integrable (fun p : S × X ↦
      sgdQuadLoss (fun p : S × X ↦ WithLp.toLp 2 (φ p.1))
        (fun p : S × X ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) p.2) p q)
      (P_x ⊗ₘ pmfTargetKernel K) :=
    integrable_sgdQuadLoss (P_x ⊗ₘ pmfTargetKernel K) hkP hhP
      (fun p ↦ norm_toLp_le_sqrt_d hφ_bdd p.1)
      (fun p ↦ abs_indicator_singleton_one_le j p.2) q
  have hint_ker : Integrable
      (fun s ↦ sgdQuadLoss (fun s ↦ WithLp.toLp 2 (φ s)) (fun s ↦ (K s j).toReal) s q) P_x :=
    integrable_sgdQuadLoss P_x hkS (hK_meas j) (norm_toLp_le_sqrt_d hφ_bdd)
      (fun s ↦ by
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono ENNReal.one_ne_top ((K s).coe_le_one j)) q
  have hint_var : Integrable (fun s ↦ (K s j).toReal * (1 - (K s j).toReal)) P_x :=
    integrable_of_bounded (M := 1) ((hK_meas j).mul (measurable_const.sub (hK_meas j))) fun s ↦ by
      have h0 : 0 ≤ (K s j).toReal := ENNReal.toReal_nonneg
      have h1 : (K s j).toReal ≤ 1 :=
        ENNReal.toReal_mono ENNReal.one_ne_top ((K s).coe_le_one j)
      rw [abs_of_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1))]
      nlinarith
  rw [sgdPopLoss_def, Measure.integral_compProd hint_joint]
  have hinner : (fun s ↦ ∫ x₁, sgdQuadLoss (fun p : S × X ↦ WithLp.toLp 2 (φ p.1))
        (fun p : S × X ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) p.2) (s, x₁) q
          ∂(pmfTargetKernel K s)) =
      fun s ↦ sgdQuadLoss (fun s ↦ WithLp.toLp 2 (φ s)) (fun s ↦ (K s j).toReal) s q +
        (K s j).toReal * (1 - (K s j).toReal) := by
    funext s
    rw [pmfTargetKernel_apply hK_meas s]
    simpa only [sgdQuadLoss_apply] using
      integral_pmf_toMeasure_indicator_sq (K s) j ⟪WithLp.toLp 2 (φ s), q⟫_ℝ
  rw [hinner, integral_add hint_ker hint_var, ← sgdPopLoss_def]

/-- Minimizing the indicator `sgdPopLoss` over `P_x ⊗ₘ pmfTargetKernel K` is equivalent to
`IsL2Minimizer P_x φ (fun s ↦ (K s j).toReal) qStar.ofLp`. -/
theorem indicator_sgdPopLoss_le_iff_isL2Minimizer {S X : Type*} [MeasurableSpace S] [Finite X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {P_x : Measure S} [IsFiniteMeasure P_x] {d : ℕ}
    {φ : S → Fin d → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∀ s k, |φ s k| ≤ 1)
    {K : S → PMF X} (hK_meas : ∀ j : X, Measurable (fun s ↦ (K s j).toReal))
    (j : X) (qStar : EuclideanSpace ℝ (Fin d)) :
    (∀ q : EuclideanSpace ℝ (Fin d),
      sgdPopLoss (fun p : S × X ↦ WithLp.toLp 2 (φ p.1))
          (fun p : S × X ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) p.2)
          (P_x ⊗ₘ pmfTargetKernel K) qStar ≤
        sgdPopLoss (fun p : S × X ↦ WithLp.toLp 2 (φ p.1))
          (fun p : S × X ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) p.2)
          (P_x ⊗ₘ pmfTargetKernel K) q) ↔
      IsL2Minimizer P_x φ (fun s ↦ (K s j).toReal) qStar.ofLp := by
  simp_rw [sgdPopLoss_indicator_compProd_eq hφ_meas hφ_bdd hK_meas j, add_le_add_iff_right]
  exact forall_sgdPopLoss_le_iff_isL2Minimizer P_x φ (fun s ↦ (K s j).toReal) qStar

/-- The feature quadratic form on `P_x ⊗ₘ pmfTargetKernel K` equals the feature quadratic form on
`P_x`. -/
theorem integral_inner_sq_compProd_pmfTargetKernel {S X : Type*} [MeasurableSpace S] [Finite X]
    [MeasurableSpace X] {P_x : Measure S} [IsFiniteMeasure P_x] {d : ℕ}
    {φ : S → Fin d → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∀ s k, |φ s k| ≤ 1)
    {K : S → PMF X} (hK_meas : ∀ j : X, Measurable (fun s ↦ (K s j).toReal))
    (u : EuclideanSpace ℝ (Fin d)) :
    ∫ p, ⟪WithLp.toLp 2 (φ p.1), u⟫_ℝ ^ 2 ∂(P_x ⊗ₘ pmfTargetKernel K) =
      ∫ s, ⟪WithLp.toLp 2 (φ s), u⟫_ℝ ^ 2 ∂P_x := by
  have : IsMarkovKernel (pmfTargetKernel K) := isMarkovKernel_pmfTargetKernel hK_meas
  have hkP : Measurable (fun p : S × X ↦ WithLp.toLp 2 (φ p.1)) :=
    (measurable_toLp_of_measurable hφ_meas).comp measurable_fst
  have hint : Integrable (fun p : S × X ↦ ⟪WithLp.toLp 2 (φ p.1), u⟫_ℝ ^ 2)
      (P_x ⊗ₘ pmfTargetKernel K) :=
    integrable_inner_sq (P_x ⊗ₘ pmfTargetKernel K) hkP
      (fun p ↦ norm_toLp_le_sqrt_d hφ_bdd p.1) u
  rw [Measure.integral_compProd hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [pmfTargetKernel_apply hK_meas s, integral_const, probReal_univ, one_smul]

end TrainedMeasureAndKernelL2

end

end Papers.arxiv_2408_00991

end
