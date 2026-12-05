module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harley Wiltzer, Marc G. Bellemare, David
   Meger, Patrick Shafto, Yash Jhaveri, "Action Gaps and Advantages in Continuous-Time
   Distributional Reinforcement Learning", arXiv:2410.11022 (v1),
   https://arxiv.org/abs/2410.11022. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11022.DistributionalSuperiority
public import Papers.arxiv_2410_11022.GaussianReturnLaw
public import Papers.arxiv_2410_11022.ItoSDESolution
public import Papers.arxiv_2410_11022.Setting
public import Papers.arxiv_2410_11022.WitnessActionGap

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Quantile

/-!
# Errata Counterexamples and Joint Non-Vacuity Witnesses

Explicit counterexamples and joint non-vacuity witnesses for Wiltzer, Bellemare, Meger, Shafto,
and Jhaveri, *Action Gaps and Advantages in Continuous-Time Distributional Reinforcement Learning*
(`arXiv:2410.11022v1`), under standard Lean axioms:

1. **Deterministic bounded discontinuous counterexample (Erratum 2)**:
   `deterministicDiscontinuousMDP` satisfies `IsFiniteHorizonMDP`, `IsActionItoRegular 1`,
   `HasBoundedCoefficients 1`, `IsAveragedItoRegular 1` under `alwaysZeroPolicy`, bounded rewards,
   and strong Wiener-space SDE solutions, yet `W_p(ζ_h(0, 0, 1), η(0, 0)) = 1` and
   `wpActionGap p ζ_h 0 0 = 1` for all `h ∈ (0, 2]` and `1 ≤ p`, refuting vanishing `W_p` action
   gaps without reward/terminal-reward continuity.
2. **Elliptic two-action `α = 1/2` CVaR counterexample (Erratum 4)**:
   `distortionRisk_cvar_half_gaussianReal` evaluates `ρ_{β_{1/2}}(N(μ, v)) = μ - √v √(2 / π)`,
   and `ellipticTwoActionMDP` satisfies every regularity, ellipticity, boundedness, TV-Lipschitz,
   and global Lipschitz assumption while reversing the `1/2`-CVaR greedy action set between
   `ζ_1(0, 0, ·)` and `ψ_{1, q}(0, 0, ·)`.
3. **Joint `n = 2` non-vacuity**:
   `dim2EllipticMDP`, the state-dependent smooth policy `dim2SoftmaxPolicy`, and the uniform
   policy `dim2HalfPolicy` jointly satisfy every finite-horizon, ellipticity, TV-Lipschitz,
   averaged Itô regularity, Lipschitz reward, and strong Wiener-space SDE hypothesis.

## Source correspondence

* `sections/distributional-action-gap.tex:51-54`
  (`\label{thm:vanishingwassersteingap}`).
* `sections/distributional-superiority.tex:118-122`
  (`\label{thm:rescaleddsuprank}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology Matrix
open scoped ENNReal NNReal MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_11022

/-! ### 1. Erratum 2: Deterministic Bounded Discontinuous Counterexample -/

section DeterministicDiscontinuousCounterexample

/-- Deterministic `1`-dimensional, `2`-action MDP with bounded coefficients and discontinuous
terminal reward `1_{(0, ∞)}(y_0)`. -/
def deterministicDiscontinuousMDP : ContinuousTimeMDP 1 (Fin 2) where
  horizon := 2
  discount := 1
  drift := fun _ _ a ↦ if a = 0 then 0 else EuclideanSpace.single 0 1
  diffusion := fun _ _ _ ↦ 0
  reward := fun _ _ ↦ 0
  terminalReward := fun y ↦ if 0 < y 0 then 1 else 0

theorem deterministicDiscontinuousMDP_def :
    deterministicDiscontinuousMDP =
      { horizon := 2, discount := 1,
        drift := fun _ _ a ↦ if a = 0 then 0 else EuclideanSpace.single 0 1,
        diffusion := fun _ _ _ ↦ 0, reward := fun _ _ ↦ 0,
        terminalReward := fun y ↦ if 0 < y 0 then 1 else 0 } := by rfl

@[simp, grind =] theorem deterministicDiscontinuousMDP_horizon :
    deterministicDiscontinuousMDP.horizon = 2 := by rfl

@[simp, grind =] theorem deterministicDiscontinuousMDP_discount :
    deterministicDiscontinuousMDP.discount = 1 := by rfl

@[simp, grind =] theorem deterministicDiscontinuousMDP_drift (s : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    deterministicDiscontinuousMDP.drift s y a =
      if a = 0 then 0 else EuclideanSpace.single 0 1 := by rfl

@[simp, grind =] theorem deterministicDiscontinuousMDP_diffusion (s : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    deterministicDiscontinuousMDP.diffusion s y a = 0 := by rfl

@[simp, grind =] theorem deterministicDiscontinuousMDP_reward (s : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) :
    deterministicDiscontinuousMDP.reward s y = 0 := by rfl

@[simp, grind =] theorem deterministicDiscontinuousMDP_terminalReward
    (y : EuclideanSpace ℝ (Fin 1)) :
    deterministicDiscontinuousMDP.terminalReward y = if 0 < y 0 then 1 else 0 := by rfl

/-- `deterministicDiscontinuousMDP` is a valid finite-horizon MDP (`T = 2 > 0`, `γ = 1`). -/
theorem isFiniteHorizonMDP_deterministicDiscontinuousMDP :
    IsFiniteHorizonMDP deterministicDiscontinuousMDP :=
  isFiniteHorizonMDP_iff.mpr ⟨by norm_num, zero_lt_one, le_rfl⟩

private lemma norm_euclideanSpace_single_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.single, PiLp.norm_single]
  simp

/-- `deterministicDiscontinuousMDP` satisfies `IsActionItoRegular` with constant `1`. -/
theorem isActionItoRegular_deterministicDiscontinuousMDP :
    IsActionItoRegular deterministicDiscontinuousMDP.drift
      deterministicDiscontinuousMDP.diffusion 1 := by
  refine isActionItoRegular_iff.mpr ⟨zero_lt_one, fun t x a ↦ ?_, fun t x y a ↦ ?_⟩
  · simp only [deterministicDiscontinuousMDP_drift, deterministicDiscontinuousMDP_diffusion,
      norm_zero, add_zero, one_mul]
    have hnorm : ‖if a = 0 then (0 : EuclideanSpace ℝ (Fin 1))
        else EuclideanSpace.single 0 1‖ ≤ 1 := by
      split_ifs
      · simp
      · rw [norm_euclideanSpace_single_one]
    exact hnorm.trans (le_add_of_nonneg_right (norm_nonneg x))
  · simp

/-- `deterministicDiscontinuousMDP` satisfies `HasBoundedCoefficients` with constant `1`. -/
theorem hasBoundedCoefficients_deterministicDiscontinuousMDP :
    HasBoundedCoefficients deterministicDiscontinuousMDP.drift
      deterministicDiscontinuousMDP.diffusion 1 := by
  refine hasBoundedCoefficients_iff.mpr ⟨zero_lt_one, fun t x a ↦ ?_⟩
  simp only [deterministicDiscontinuousMDP_drift, deterministicDiscontinuousMDP_diffusion,
    norm_zero, add_zero]
  split_ifs
  · simp
  · rw [norm_euclideanSpace_single_one]

/-- `deterministicDiscontinuousMDP` under `alwaysZeroPolicy` satisfies `IsAveragedItoRegular 1`. -/
theorem isAveragedItoRegular_deterministicDiscontinuousMDP :
    IsAveragedItoRegular deterministicDiscontinuousMDP.drift
      deterministicDiscontinuousMDP.diffusion alwaysZeroPolicy 1 := by
  refine isAveragedItoRegular_iff.mpr ⟨zero_lt_one, fun t x y ↦ ?_⟩
  simp [avgDrift_def, alwaysZeroPolicy_apply, avgDiffusion_def, avgDiffCov_def,
    actionDiffCov_def, norm_nonneg]

/-- Running reward of `deterministicDiscontinuousMDP` is bounded by `1`. -/
theorem reward_abs_le_one_deterministicDiscontinuousMDP (s : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) :
    |deterministicDiscontinuousMDP.reward s y| ≤ 1 := by
  simp

/-- Terminal reward of `deterministicDiscontinuousMDP` is bounded by `1`. -/
theorem terminalReward_abs_le_one_deterministicDiscontinuousMDP (y : EuclideanSpace ℝ (Fin 1)) :
    |deterministicDiscontinuousMDP.terminalReward y| ≤ 1 := by
  rw [deterministicDiscontinuousMDP_terminalReward]
  split_ifs <;> norm_num

/-- Policy-induced strong SDE solution path for `deterministicDiscontinuousMDP` under
`alwaysZeroPolicy`. -/
def detDiscPolicyProcess (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ℝ → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  constCoeffWienerProcess t x 0 0

theorem detDiscPolicyProcess_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    detDiscPolicyProcess t x = constCoeffWienerProcess t x 0 0 := by rfl

@[simp, grind =] theorem detDiscPolicyProcess_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (s : ℝ) (ω : MultiWienerSpace (Fin 1)) :
    detDiscPolicyProcess t x s ω = constCoeffWienerProcess t x 0 0 s ω := by rfl

/-- `(h, a)`-persistent strong SDE solution path for `deterministicDiscontinuousMDP`. -/
def detDiscActionProcess (t h : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    ℝ → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  piecewiseConstWienerProcess t h x
    (if a = 0 then 0 else EuclideanSpace.single 0 1) 0 0 0

theorem detDiscActionProcess_def (t h : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    detDiscActionProcess t h x a =
      piecewiseConstWienerProcess t h x
        (if a = 0 then 0 else EuclideanSpace.single 0 1) 0 0 0 := by rfl

@[simp, grind =] theorem detDiscActionProcess_apply (t h : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (a : Fin 2) (s : ℝ) (ω : MultiWienerSpace (Fin 1)) :
    detDiscActionProcess t h x a s ω =
      piecewiseConstWienerProcess t h x
        (if a = 0 then 0 else EuclideanSpace.single 0 1) 0 0 0 s ω := by rfl

/-- `detDiscPolicyProcess t x` is a strong Itô SDE solution under `alwaysZeroPolicy`. -/
theorem isStrongItoSDESolution_detDiscPolicyProcess {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin 1)) :
    IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1)) t x
      (avgDrift deterministicDiscontinuousMDP.drift alwaysZeroPolicy)
      (avgDiffusion deterministicDiscontinuousMDP.diffusion alwaysZeroPolicy)
      (detDiscPolicyProcess t x) :=
  isStrongItoSDESolution_constCoeffWienerProcess ht x 0 0
    (fun u _ y ↦ by simp [avgDrift_def, alwaysZeroPolicy_apply])
    (fun u _ y ↦ by simp [avgDiffusion_def, avgDiffCov_def, actionDiffCov_def])

/-- `detDiscActionProcess t h x a` is a strong Itô SDE solution under `persistentMod`. -/
theorem isStrongItoSDESolution_detDiscActionProcess {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    (x : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1)) t x
      (avgDrift deterministicDiscontinuousMDP.drift (persistentMod alwaysZeroPolicy h a t))
      (avgDiffusion deterministicDiscontinuousMDP.diffusion
        (persistentMod alwaysZeroPolicy h a t))
      (detDiscActionProcess t h x a) :=
  isStrongItoSDESolution_piecewiseConstWienerProcess ht hh x
    (if a = 0 then 0 else EuclideanSpace.single 0 1) 0 0 0
    (fun u hu y ↦ by
      rw [avgDrift_persistentMod_of_mem_Ico _ _ a ⟨hu.1.le, hu.2⟩ y,
        deterministicDiscontinuousMDP_drift])
    (fun u hu y ↦ by
      rw [avgDiffusion_persistentMod_of_mem_Ico _ _ a ⟨hu.1.le, hu.2⟩ y, actionDiffCov_def,
        deterministicDiscontinuousMDP_diffusion]; simp)
    (fun u _ y ↦ by
      rw [avgDrift_persistentMod_of_notMem_Ico _ _ a (fun hm ↦ not_lt.mpr hm.2.le (by linarith)) y,
        avgDrift_def, alwaysZeroPolicy_apply, integral_dirac, deterministicDiscontinuousMDP_drift]
      simp)
    (fun u _ y ↦ by
      rw [avgDiffusion_persistentMod_of_notMem_Ico _ _ a
        (fun hm ↦ not_lt.mpr hm.2.le (by linarith)) y, avgDiffusion_def, avgDiffCov_def,
        alwaysZeroPolicy_apply, integral_dirac, actionDiffCov_def,
        deterministicDiscontinuousMDP_diffusion]
      simp)
    fun _ ↦ by
      have hfn : avgDiffusion deterministicDiscontinuousMDP.diffusion
          (persistentMod alwaysZeroPolicy h a t) (t + h) = fun _ ↦ 0 := funext fun y ↦ by
        rw [avgDiffusion_persistentMod_of_notMem_Ico _ _ a (fun hm ↦ lt_irrefl _ hm.2) y,
          avgDiffusion_def, avgDiffCov_def, alwaysZeroPolicy_apply,
          integral_dirac, actionDiffCov_def, deterministicDiscontinuousMDP_diffusion]
        simp
      rw [hfn]
      exact measurable_const

/-- Finite-horizon policy return distribution for `deterministicDiscontinuousMDP`. -/
def detDiscReturnDist : ℝ → EuclideanSpace ℝ (Fin 1) → Measure ℝ :=
  returnDist (multiWienerMeasure (Fin 1))
    (fun t' x' ω ↦ trajectoryReturn deterministicDiscontinuousMDP (detDiscPolicyProcess t' x') t' ω)

theorem detDiscReturnDist_def :
    detDiscReturnDist = returnDist (multiWienerMeasure (Fin 1))
      (fun t' x' ω ↦ trajectoryReturn deterministicDiscontinuousMDP
        (detDiscPolicyProcess t' x') t' ω) := by rfl

@[simp, grind =] theorem detDiscReturnDist_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    detDiscReturnDist t x = returnDist (multiWienerMeasure (Fin 1))
      (fun t' x' ω ↦ trajectoryReturn deterministicDiscontinuousMDP
        (detDiscPolicyProcess t' x') t' ω) t x := by rfl

/-- Finite-horizon action-return distribution for `deterministicDiscontinuousMDP`. -/
def detDiscActionReturnDist (h : ℝ) : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 2 → Measure ℝ :=
  actionReturnDist (multiWienerMeasure (Fin 1))
    (fun t' x' a ω ↦ trajectoryReturn deterministicDiscontinuousMDP
      (detDiscActionProcess t' h x' a) t' ω)

theorem detDiscActionReturnDist_def (h : ℝ) :
    detDiscActionReturnDist h = actionReturnDist (multiWienerMeasure (Fin 1))
      (fun t' x' a ω ↦ trajectoryReturn deterministicDiscontinuousMDP
        (detDiscActionProcess t' h x' a) t' ω) := by rfl

@[simp, grind =] theorem detDiscActionReturnDist_apply (h t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    detDiscActionReturnDist h t x a = actionReturnDist (multiWienerMeasure (Fin 1))
      (fun t' x' a' ω ↦ trajectoryReturn deterministicDiscontinuousMDP
        (detDiscActionProcess t' h x' a') t' ω) t x a := by rfl

/-- At `(t, x) = (0, 0)`, the policy return law of `deterministicDiscontinuousMDP` is `δ_0`. -/
theorem detDiscReturnDist_zero_zero : detDiscReturnDist 0 0 = Measure.dirac 0 := by
  have hfn : (fun ω ↦ trajectoryReturn deterministicDiscontinuousMDP
      (detDiscPolicyProcess 0 0) 0 ω) = fun _ ↦ 0 := by
    ext ω
    rw [trajectoryReturn_def, deterministicDiscontinuousMDP_horizon,
      deterministicDiscontinuousMDP_discount]
    simp [detDiscPolicyProcess_apply]
  rw [detDiscReturnDist_apply, returnDist_def, hfn, Measure.map_const, measure_univ, one_smul]

/-- At `(t, x, a) = (0, 0, 0)`, the action return law of `deterministicDiscontinuousMDP` is `δ_0`.
-/
theorem detDiscActionReturnDist_zero_zero_zero (h : ℝ) :
    detDiscActionReturnDist h 0 0 0 = Measure.dirac 0 := by
  have hfn : (fun ω ↦ trajectoryReturn deterministicDiscontinuousMDP
      (detDiscActionProcess 0 h 0 0) 0 ω) = fun _ ↦ 0 := by
    ext ω
    rw [trajectoryReturn_def, deterministicDiscontinuousMDP_horizon,
      deterministicDiscontinuousMDP_discount]
    simp [detDiscActionProcess_apply]
  rw [detDiscActionReturnDist_apply, actionReturnDist_def, hfn, Measure.map_const, measure_univ,
    one_smul]

/-- For `h ∈ (0, 2]`, the action return law at `(0, 0, 1)` of `deterministicDiscontinuousMDP` is
`δ_1`. -/
theorem detDiscActionReturnDist_zero_zero_one {h : ℝ} (hh : h ∈ Set.Ioc 0 2) :
    detDiscActionReturnDist h 0 0 1 = Measure.dirac 1 := by
  have hfn : (fun ω ↦ trajectoryReturn deterministicDiscontinuousMDP
      (detDiscActionProcess 0 h 0 1) 0 ω) = fun _ ↦ 1 := by
    ext ω
    have hy : (detDiscActionProcess 0 h 0 1 2 ω) 0 = h := by
      rw [detDiscActionProcess_apply, piecewiseConstWienerProcess_of_add_le hh.1.le 0 _ 0 0 0
        (by linarith [hh.2]) ω]
      simp [EuclideanSpace.single]
    rw [trajectoryReturn_def, deterministicDiscontinuousMDP_horizon,
      deterministicDiscontinuousMDP_discount, deterministicDiscontinuousMDP_terminalReward, hy]
    simp [hh.1]
  rw [detDiscActionReturnDist_apply, actionReturnDist_def, hfn, Measure.map_const, measure_univ,
    one_smul]

/-- **Erratum 2 counterexample**: without reward/terminal-reward continuity, neither
`W_p(ζ_h(0, 0, 1), η(0, 0))` nor `wpActionGap p ζ_h 0 0` vanishes as `h ↓ 0`. -/
theorem not_vanishing_wpActionGap_without_continuity {p : ℝ} (hp : 1 ≤ p) :
    (∀ h ∈ Set.Ioc (0 : ℝ) 2,
      wassersteinDist p (detDiscActionReturnDist h 0 0 1) (detDiscReturnDist 0 0) = 1 ∧
        wpActionGap p (detDiscActionReturnDist h) 0 0 = 1) ∧
      ¬ Tendsto (fun h ↦ wassersteinDist p
          (detDiscActionReturnDist h 0 0 1) (detDiscReturnDist 0 0)) (𝓝[>] 0) (𝓝 0) ∧
      ¬ Tendsto (fun h ↦ wpActionGap p (detDiscActionReturnDist h) 0 0) (𝓝[>] 0) (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have heq : ∀ h ∈ Set.Ioc (0 : ℝ) 2,
      wassersteinDist p (detDiscActionReturnDist h 0 0 1) (detDiscReturnDist 0 0) = 1 ∧
        wpActionGap p (detDiscActionReturnDist h) 0 0 = 1 := fun h hh ↦ by
    have hW : wassersteinDist p (detDiscActionReturnDist h 0 0 1) (detDiscReturnDist 0 0) = 1 := by
      rw [detDiscActionReturnDist_zero_zero_one hh, detDiscReturnDist_zero_zero,
        wassersteinDist_dirac_dirac hp0]
      norm_num
    refine ⟨hW, ?_⟩
    rw [wpActionGap_def, distActionGap_fin_two _ _ _ _ (wassersteinDist_comm _ _ _),
      detDiscActionReturnDist_zero_zero_zero h, detDiscActionReturnDist_zero_zero_one hh,
      wassersteinDist_dirac_dirac hp0]
    norm_num
  have hmem : Set.Ioc (0 : ℝ) 2 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT (by norm_num)
  refine ⟨heq, fun ht ↦ ?_, fun ht ↦ ?_⟩
  · have ht1 : Tendsto (fun h ↦ wassersteinDist p
        (detDiscActionReturnDist h 0 0 1) (detDiscReturnDist 0 0)) (𝓝[>] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_of_mem hmem fun h hh ↦ (heq h hh).1.symm)
    linarith [tendsto_nhds_unique ht ht1]
  · have ht1 : Tendsto (fun h ↦ wpActionGap p (detDiscActionReturnDist h) 0 0)
        (𝓝[>] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_of_mem hmem fun h hh ↦ (heq h hh).2.symm)
    linarith [tendsto_nhds_unique ht ht1]

end DeterministicDiscontinuousCounterexample

/-! ### 2. Erratum 4: Elliptic Two-Action MDP Counterexample for `α = 1/2` CVaR -/

section EllipticCVaRCounterexample

private lemma ofReal_one_half : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
  rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]

private lemma gaussianReal_zero_one_Iic_zero : gaussianReal 0 1 (Set.Iic 0) = 1 / 2 := by
  rw [← ofReal_cdf, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, ofReal_one_half]

private lemma map_cvar_half_quantile_std :
    (cvarDistortion (1 / 2)).map (gaussianReal 0 1).quantile =
      (2 : ℝ≥0∞) • (gaussianReal 0 1).restrict (Set.Iic 0) := by
  let γ : Measure ℝ := gaussianReal 0 1
  have : IsProbabilityMeasure (cvarDistortion (1 / 2)) :=
    isProbabilityMeasure_cvarDistortion (by norm_num)
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply γ.measurable_quantile measurableSet_Iic, cvarDistortion_def, smul_apply,
    Measure.restrict_apply (γ.measurable_quantile measurableSet_Iic), smul_apply,
    Measure.restrict_apply measurableSet_Iic, smul_eq_mul, smul_eq_mul,
    show ENNReal.ofReal (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
  have hinter : γ.quantile ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) (1 / 2) =
      {τ ∈ Set.Ioo (0 : ℝ) (1 / 2) | τ ≤ cdf γ x} := by
    ext τ
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (γ.quantile_le_iff h2.1 (by linarith [h2.2])).mp h1⟩,
      fun ⟨h2, h1⟩ ↦ ⟨(γ.quantile_le_iff h2.1 (by linarith [h2.2])).mpr h1, h2⟩⟩
  rw [hinter]
  rcases le_or_gt x 0 with hx | hx
  · have hcdf_le : cdf γ x ≤ 1 / 2 :=
      (monotone_cdf γ hx).trans_eq (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero)
    have hsub1 : Set.Ioo (0 : ℝ) (cdf γ x) ⊆ {τ ∈ Set.Ioo (0 : ℝ) (1 / 2) | τ ≤ cdf γ x} :=
      fun τ hτ ↦ ⟨⟨hτ.1, hτ.2.trans_le hcdf_le⟩, hτ.2.le⟩
    have hsub2 : {τ ∈ Set.Ioo (0 : ℝ) (1 / 2) | τ ≤ cdf γ x} ⊆ Set.Ioc (0 : ℝ) (cdf γ x) :=
      fun τ ⟨hτ1, hτ2⟩ ↦ ⟨hτ1.1, hτ2⟩
    have hvol : volume {τ ∈ Set.Ioo (0 : ℝ) (1 / 2) | τ ≤ cdf γ x} =
        ENNReal.ofReal (cdf γ x) := by
      refine le_antisymm ?_ ?_
      · exact (measure_mono hsub2).trans_eq (by simp [Real.volume_Ioc])
      · exact (by simp [Real.volume_Ioo] :
          ENNReal.ofReal (cdf γ x) = volume (Set.Ioo (0 : ℝ) (cdf γ x))).trans_le
          (measure_mono hsub1)
    rw [hvol, ofReal_cdf, Set.Iic_inter_Iic, min_eq_left hx]
  · have hcdf_ge : 1 / 2 ≤ cdf γ x :=
      (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero).symm.trans_le
        (monotone_cdf γ hx.le)
    have heq : {τ ∈ Set.Ioo (0 : ℝ) (1 / 2) | τ ≤ cdf γ x} = Set.Ioo (0 : ℝ) (1 / 2) := by
      ext τ; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hτ; exact hτ.2.le.trans hcdf_ge
    rw [heq, Real.volume_Ioo, sub_zero, Set.Iic_inter_Iic, min_eq_right hx.le,
      gaussianReal_zero_one_Iic_zero, ofReal_one_half]

private lemma setIntegral_Iic_zero_gaussianReal_zero_one :
    ∫ x in Set.Iic (0 : ℝ), x ∂(gaussianReal 0 1) = -(1 / 2) * √(2 / Real.pi) := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hint_id : Integrable id γ :=
    (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl
  have hneg_eq : γ.map (fun x : ℝ ↦ -x) = γ :=
    IsGaussian.map_neg_eq_self γ (by simp [γ])
  have hind_neg : (fun x : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ y) (-x)) =
      (Set.Iic (0 : ℝ)).indicator (fun x : ℝ ↦ -x) := by
    ext x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [Set.indicator_of_mem, hx, hx.le]
    · simp
    · simp [Set.indicator_of_notMem, not_lt.mpr hx.le, not_le.mpr hx]
  have hIoi : ∫ x in Set.Ioi (0 : ℝ), x ∂γ = - ∫ x in Set.Iic (0 : ℝ), x ∂γ := by
    have hmap : ∫ x, (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ y) x ∂(γ.map (fun x : ℝ ↦ -x)) =
        ∫ x, (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ y) (-x) ∂γ :=
      integral_map measurable_neg.aemeasurable
        (measurable_id.indicator measurableSet_Ioi).aestronglyMeasurable
    rw [← integral_indicator measurableSet_Ioi]
    conv_lhs => rw [← hneg_eq, hmap, hind_neg]
    rw [integral_indicator measurableSet_Iic, integral_neg]
  have habs_eq : (fun x : ℝ ↦ |x|) = fun x ↦
      (Set.Iic (0 : ℝ)).indicator (fun x : ℝ ↦ -x) x +
        (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ y) x := by
    ext x
    rcases le_or_gt x 0 with hx | hx
    · simp [hx, not_lt.mpr hx, abs_of_nonpos hx]
    · simp [hx, not_le.mpr hx, abs_of_pos hx]
  have h1 : Integrable ((Set.Iic (0 : ℝ)).indicator (fun x : ℝ ↦ -x)) γ :=
    (integrable_indicator_iff measurableSet_Iic).mpr hint_id.neg.integrableOn
  have h2 : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ y)) γ :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hint_id.integrableOn
  have htot : √(2 / Real.pi) = -2 * ∫ x in Set.Iic (0 : ℝ), x ∂γ := by
    have ha := TauCeti.Probability.integral_abs_gaussianReal (1 : ℝ≥0)
    simp only [NNReal.coe_one, mul_one] at ha
    change ∫ x, |x| ∂γ = √(2 / Real.pi) at ha
    rw [← ha, habs_eq, integral_add h1 h2, integral_indicator measurableSet_Iic,
      integral_neg, integral_indicator measurableSet_Ioi, hIoi]
    ring
  linarith

/-- Closed-form `α = 1/2`-CVaR of any real Gaussian distribution `gaussianReal μ v`. -/
theorem distortionRisk_cvar_half_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    distortionRisk (cvarDistortion (1 / 2)) (gaussianReal μ v) =
      μ - √(v : ℝ) * √(2 / Real.pi) := by
  let γ : Measure ℝ := gaussianReal 0 1
  have : IsProbabilityMeasure (cvarDistortion (1 / 2)) :=
    isProbabilityMeasure_cvarDistortion (by norm_num)
  have hstd : distortionRisk (cvarDistortion (1 / 2)) γ = -√(2 / Real.pi) := by
    have hmap : ∫ x, x ∂((cvarDistortion (1 / 2)).map γ.quantile) =
        ∫ τ, γ.quantile τ ∂(cvarDistortion (1 / 2)) := by
      simpa only [id_eq] using integral_map γ.measurable_quantile.aemeasurable
        aestronglyMeasurable_id
    rw [distortionRisk_def, ← hmap, map_cvar_half_quantile_std, integral_smul_measure]
    simp only [ENNReal.toReal_ofNat]
    rw [setIntegral_Iic_zero_gaussianReal_zero_one]
    ring
  have hint_id : Integrable id γ :=
    (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl
  have hint_q : Integrable γ.quantile (cvarDistortion (1 / 2)) := by
    rw [cvarDistortion_def]
    exact ((γ.integrableOn_quantile_iff.mpr hint_id).mono_set
      (Ioo_subset_Ioo_right (by norm_num : (1 / 2 : ℝ) ≤ 1))).smul_measure ENNReal.ofReal_ne_top
  have hae : (gaussianReal μ v).quantile =ᵐ[cvarDistortion (1 / 2)]
      fun τ ↦ μ + √(v : ℝ) * γ.quantile τ :=
    (cvarDistortion_absolutelyContinuous_unitUniform (by norm_num)).ae_le
      (quantile_gaussianReal_ae μ v)
  rw [distortionRisk_def, integral_congr_ae hae,
    integral_add (integrable_const μ) (hint_q.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    ← distortionRisk_def (cvarDistortion (1 / 2)) γ, hstd]
  ring

/-- Elliptic `1`-dimensional `2`-action MDP with `T = 1`, `γ = 1`, `b = 0`, `r = 0`,
`f(y) = y_0`, and diffusion `σ(·, ·, a) = (if a = 0 then 2 else 1) • 1`. -/
def ellipticTwoActionMDP : ContinuousTimeMDP 1 (Fin 2) where
  horizon := 1
  discount := 1
  drift := fun _ _ _ ↦ 0
  diffusion := fun _ _ a ↦ (if a = 0 then (2 : ℝ) else 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  reward := fun _ _ ↦ 0
  terminalReward := fun y ↦ y 0

theorem ellipticTwoActionMDP_def :
    ellipticTwoActionMDP =
      { horizon := 1, discount := 1, drift := fun _ _ _ ↦ 0,
        diffusion := fun _ _ a ↦ (if a = 0 then (2 : ℝ) else 1) •
          (1 : Matrix (Fin 1) (Fin 1) ℝ),
        reward := fun _ _ ↦ 0, terminalReward := fun y ↦ y 0 } := by rfl

@[simp, grind =] theorem ellipticTwoActionMDP_horizon :
    ellipticTwoActionMDP.horizon = 1 := by rfl

@[simp, grind =] theorem ellipticTwoActionMDP_discount :
    ellipticTwoActionMDP.discount = 1 := by rfl

@[simp, grind =] theorem ellipticTwoActionMDP_drift (s : ℝ) (y : EuclideanSpace ℝ (Fin 1))
    (a : Fin 2) : ellipticTwoActionMDP.drift s y a = 0 := by rfl

@[simp, grind =] theorem ellipticTwoActionMDP_diffusion (s : ℝ) (y : EuclideanSpace ℝ (Fin 1))
    (a : Fin 2) :
    ellipticTwoActionMDP.diffusion s y a =
      (if a = 0 then (2 : ℝ) else 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

@[simp, grind =] theorem ellipticTwoActionMDP_reward (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    ellipticTwoActionMDP.reward s y = 0 := by rfl

@[simp, grind =] theorem ellipticTwoActionMDP_terminalReward (y : EuclideanSpace ℝ (Fin 1)) :
    ellipticTwoActionMDP.terminalReward y = y 0 := by rfl

/-- `ellipticTwoActionMDP` is a valid finite-horizon MDP. -/
theorem isFiniteHorizonMDP_ellipticTwoActionMDP :
    IsFiniteHorizonMDP ellipticTwoActionMDP :=
  isFiniteHorizonMDP_iff.mpr ⟨zero_lt_one, zero_lt_one, le_rfl⟩

/-- `ellipticTwoActionMDP` satisfies `HasBoundedCoefficients` with constant `2`. -/
theorem hasBoundedCoefficients_ellipticTwoActionMDP :
    HasBoundedCoefficients ellipticTwoActionMDP.drift ellipticTwoActionMDP.diffusion 2 := by
  refine hasBoundedCoefficients_iff.mpr ⟨by norm_num, fun t x a ↦ ?_⟩
  simp only [ellipticTwoActionMDP_drift, norm_zero, zero_add, ellipticTwoActionMDP_diffusion,
    norm_smul]
  split_ifs <;> simp

/-- `ellipticTwoActionMDP` satisfies `IsActionItoRegular` with constant `2`. -/
theorem isActionItoRegular_ellipticTwoActionMDP :
    IsActionItoRegular ellipticTwoActionMDP.drift ellipticTwoActionMDP.diffusion 2 := by
  refine isActionItoRegular_iff.mpr ⟨by norm_num, fun t x a ↦ ?_, fun t x y a ↦ ?_⟩
  · have hb := (hasBoundedCoefficients_iff.mp hasBoundedCoefficients_ellipticTwoActionMDP).2 t x a
    exact hb.trans (le_mul_of_one_le_right (by norm_num) (le_add_of_nonneg_right (norm_nonneg x)))
  · simp

private lemma actionDiffCov_ellipticTwoActionMDP (s : ℝ) (y : EuclideanSpace ℝ (Fin 1))
    (a : Fin 2) :
    actionDiffCov ellipticTwoActionMDP.diffusion s y a =
      ((if a = 0 then (4 : ℝ) else 1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [actionDiffCov_def, ellipticTwoActionMDP_diffusion]
  split_ifs
  · simp [smul_smul]; norm_num
  · simp

private lemma toEuclideanLin_smul_one {n : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (c • (1 : Matrix (Fin n) (Fin n) ℝ)) v = c • v := by
  ext i
  simp [Matrix.toEuclideanLin]

/-- `ellipticTwoActionMDP` is uniformly elliptic with constant `1`. -/
theorem isUniformlyElliptic_ellipticTwoActionMDP :
    IsUniformlyElliptic ellipticTwoActionMDP.diffusion 1 := by
  refine isUniformlyElliptic_iff.mpr ⟨zero_lt_one, fun t x a v ↦ ?_⟩
  rw [actionDiffCov_ellipticTwoActionMDP, toEuclideanLin_smul_one, real_inner_smul_right,
    real_inner_self_eq_norm_sq, one_pow, one_mul]
  refine le_mul_of_one_le_left (sq_nonneg _) ?_
  split_ifs <;> norm_num

/-- `alwaysZeroPolicy` is trivially TV-Lipschitz with constant `1`. -/
theorem hasTVLipschitzPolicy_alwaysZeroPolicy {n : ℕ} :
    HasTVLipschitzPolicy (alwaysZeroPolicy (n := n)) 1 := by
  refine hasTVLipschitzPolicy_iff.mpr ⟨zero_lt_one, fun t x y ↦ ?_⟩
  rw [alwaysZeroPolicy_apply, alwaysZeroPolicy_apply, tvDist_self]
  positivity

/-- `ellipticTwoActionMDP` under `alwaysZeroPolicy` satisfies `IsAveragedItoRegular 1`. -/
theorem isAveragedItoRegular_ellipticTwoActionMDP :
    IsAveragedItoRegular ellipticTwoActionMDP.drift ellipticTwoActionMDP.diffusion
      alwaysZeroPolicy 1 := by
  refine isAveragedItoRegular_iff.mpr ⟨zero_lt_one, fun t x y ↦ ?_⟩
  have ha : ∀ z : EuclideanSpace ℝ (Fin 1),
      avgDrift ellipticTwoActionMDP.drift alwaysZeroPolicy t z = 0 := fun z ↦ by
    simp [avgDrift_def, alwaysZeroPolicy_apply]
  have hs : ∀ z : EuclideanSpace ℝ (Fin 1),
      avgDiffusion ellipticTwoActionMDP.diffusion alwaysZeroPolicy t z =
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun z ↦ by
    rw [avgDiffusion_def, avgDiffCov_def, alwaysZeroPolicy_apply, integral_dirac,
      actionDiffCov_ellipticTwoActionMDP]
    simp only [↓reduceIte]
    refine (CFC.sqrt_eq_iff _ _ (Matrix.PosSemidef.one.smul (by norm_num)).nonneg
      (Matrix.PosSemidef.one.smul (by norm_num)).nonneg).mpr ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one]; norm_num
  rw [ha x, ha y, hs x, hs y]
  simp [norm_nonneg]

/-- Running and terminal rewards of `ellipticTwoActionMDP` are globally state-Lipschitz. -/
theorem lipschitz_rewards_ellipticTwoActionMDP :
    (∀ s (x y : EuclideanSpace ℝ (Fin 1)),
      |ellipticTwoActionMDP.reward s x - ellipticTwoActionMDP.reward s y| ≤ 1 * ‖x - y‖) ∧
    (∀ (x y : EuclideanSpace ℝ (Fin 1)),
      |ellipticTwoActionMDP.terminalReward x - ellipticTwoActionMDP.terminalReward y| ≤
        1 * ‖x - y‖) := by
  refine ⟨fun s x y ↦ by simp [norm_nonneg], fun x y ↦ ?_⟩
  simpa [ellipticTwoActionMDP_terminalReward, PiLp.sub_apply] using
    (PiLp.norm_apply_le (x - y) (0 : Fin 1) : ‖(x - y) 0‖ ≤ ‖x - y‖)

/-- Policy-induced strong SDE solution path for `ellipticTwoActionMDP` under `alwaysZeroPolicy`. -/
def ellipticPolicyProcess (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ℝ → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  constCoeffWienerProcess t x 0 ((2 : ℝ) • 1)

theorem ellipticPolicyProcess_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ellipticPolicyProcess t x = constCoeffWienerProcess t x 0 ((2 : ℝ) • 1) := by rfl

@[simp, grind =] theorem ellipticPolicyProcess_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (s : ℝ) (ω : MultiWienerSpace (Fin 1)) :
    ellipticPolicyProcess t x s ω = constCoeffWienerProcess t x 0 ((2 : ℝ) • 1) s ω := by rfl

/-- `(h, a)`-persistent strong SDE solution path for `ellipticTwoActionMDP`. -/
def ellipticActionProcess (t h : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    ℝ → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  piecewiseConstWienerProcess t h x 0 ((if a = 0 then (2 : ℝ) else 1) • 1) 0 ((2 : ℝ) • 1)

theorem ellipticActionProcess_def (t h : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    ellipticActionProcess t h x a =
      piecewiseConstWienerProcess t h x 0 ((if a = 0 then (2 : ℝ) else 1) • 1) 0
        ((2 : ℝ) • 1) := by rfl

@[simp, grind =] theorem ellipticActionProcess_apply (t h : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (a : Fin 2) (s : ℝ) (ω : MultiWienerSpace (Fin 1)) :
    ellipticActionProcess t h x a s ω =
      piecewiseConstWienerProcess t h x 0 ((if a = 0 then (2 : ℝ) else 1) • 1) 0
        ((2 : ℝ) • 1) s ω := by rfl

private lemma avgDiffusion_elliptic_alwaysZeroPolicy (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    avgDiffusion ellipticTwoActionMDP.diffusion alwaysZeroPolicy s y =
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [avgDiffusion_def, avgDiffCov_def, alwaysZeroPolicy_apply, integral_dirac,
    actionDiffCov_ellipticTwoActionMDP]
  simp only [↓reduceIte]
  refine (CFC.sqrt_eq_iff _ _ (Matrix.PosSemidef.one.smul (by norm_num)).nonneg
    (Matrix.PosSemidef.one.smul (by norm_num)).nonneg).mpr ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one]; norm_num

private lemma sqrt_actionDiffCov_elliptic (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    CFC.sqrt (actionDiffCov ellipticTwoActionMDP.diffusion s y a) =
      (if a = 0 then (2 : ℝ) else 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [actionDiffCov_ellipticTwoActionMDP]
  refine (CFC.sqrt_eq_iff _ _
    (Matrix.PosSemidef.one.smul (by split_ifs <;> norm_num)).nonneg
    (Matrix.PosSemidef.one.smul (by split_ifs <;> norm_num)).nonneg).mpr ?_
  split_ifs
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one]; norm_num
  · simp

/-- `ellipticPolicyProcess t x` is a strong Itô SDE solution under `alwaysZeroPolicy`. -/
theorem isStrongItoSDESolution_ellipticPolicyProcess {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin 1)) :
    IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1)) t x
      (avgDrift ellipticTwoActionMDP.drift alwaysZeroPolicy)
      (avgDiffusion ellipticTwoActionMDP.diffusion alwaysZeroPolicy)
      (ellipticPolicyProcess t x) :=
  isStrongItoSDESolution_constCoeffWienerProcess ht x 0 ((2 : ℝ) • 1)
    (fun u _ y ↦ by simp [avgDrift_def, alwaysZeroPolicy_apply])
    (fun u _ y ↦ avgDiffusion_elliptic_alwaysZeroPolicy u y)

/-- `ellipticActionProcess t h x a` is a strong Itô SDE solution under `persistentMod`. -/
theorem isStrongItoSDESolution_ellipticActionProcess {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    (x : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1)) t x
      (avgDrift ellipticTwoActionMDP.drift (persistentMod alwaysZeroPolicy h a t))
      (avgDiffusion ellipticTwoActionMDP.diffusion (persistentMod alwaysZeroPolicy h a t))
      (ellipticActionProcess t h x a) :=
  isStrongItoSDESolution_piecewiseConstWienerProcess ht hh x 0
    ((if a = 0 then (2 : ℝ) else 1) • 1) 0 ((2 : ℝ) • 1)
    (fun u hu y ↦ by
      rw [avgDrift_persistentMod_of_mem_Ico _ _ a ⟨hu.1.le, hu.2⟩ y,
        ellipticTwoActionMDP_drift])
    (fun u hu y ↦ by
      rw [avgDiffusion_persistentMod_of_mem_Ico _ _ a ⟨hu.1.le, hu.2⟩ y,
        sqrt_actionDiffCov_elliptic])
    (fun u _ y ↦ by
      rw [avgDrift_persistentMod_of_notMem_Ico _ _ a (fun hm ↦ not_lt.mpr hm.2.le (by linarith)) y,
        avgDrift_def, alwaysZeroPolicy_apply, integral_dirac, ellipticTwoActionMDP_drift])
    (fun u _ y ↦ by
      rw [avgDiffusion_persistentMod_of_notMem_Ico _ _ a
        (fun hm ↦ not_lt.mpr hm.2.le (by linarith)) y,
        avgDiffusion_elliptic_alwaysZeroPolicy])
    fun _ ↦ by
      have hfn : avgDiffusion ellipticTwoActionMDP.diffusion
          (persistentMod alwaysZeroPolicy h a t) (t + h) = fun _ ↦ (2 : ℝ) • 1 :=
        funext fun y ↦ by
          rw [avgDiffusion_persistentMod_of_notMem_Ico _ _ a (fun hm ↦ lt_irrefl _ hm.2) y,
            avgDiffusion_elliptic_alwaysZeroPolicy]
      rw [hfn]
      exact measurable_const

/-- Policy return distribution for `ellipticTwoActionMDP`. -/
def ellipticReturnDist : ℝ → EuclideanSpace ℝ (Fin 1) → Measure ℝ :=
  returnDist (multiWienerMeasure (Fin 1))
    (fun t' x' ω ↦ trajectoryReturn ellipticTwoActionMDP (ellipticPolicyProcess t' x') t' ω)

theorem ellipticReturnDist_def :
    ellipticReturnDist = returnDist (multiWienerMeasure (Fin 1))
      (fun t' x' ω ↦ trajectoryReturn ellipticTwoActionMDP
        (ellipticPolicyProcess t' x') t' ω) := by rfl

@[simp, grind =] theorem ellipticReturnDist_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ellipticReturnDist t x = returnDist (multiWienerMeasure (Fin 1))
      (fun t' x' ω ↦ trajectoryReturn ellipticTwoActionMDP
        (ellipticPolicyProcess t' x') t' ω) t x := by rfl

/-- Action-return distribution for `ellipticTwoActionMDP`. -/
def ellipticActionReturnDist (h : ℝ) : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 2 → Measure ℝ :=
  actionReturnDist (multiWienerMeasure (Fin 1))
    (fun t' x' a ω ↦ trajectoryReturn ellipticTwoActionMDP
      (ellipticActionProcess t' h x' a) t' ω)

theorem ellipticActionReturnDist_def (h : ℝ) :
    ellipticActionReturnDist h = actionReturnDist (multiWienerMeasure (Fin 1))
      (fun t' x' a ω ↦ trajectoryReturn ellipticTwoActionMDP
        (ellipticActionProcess t' h x' a) t' ω) := by rfl

@[simp, grind =] theorem ellipticActionReturnDist_apply (h t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    ellipticActionReturnDist h t x a = actionReturnDist (multiWienerMeasure (Fin 1))
      (fun t' x' a' ω ↦ trajectoryReturn ellipticTwoActionMDP
        (ellipticActionProcess t' h x' a') t' ω) t x a := by rfl

/-- At `(t, x) = (0, 0)`, `ellipticReturnDist 0 0 = gaussianReal 0 4`. -/
theorem ellipticReturnDist_zero_zero : ellipticReturnDist 0 0 = gaussianReal 0 4 := by
  have hlaw := hasLaw_add_const_singlePhaseBrownianFunctional 0 2 0 1 one_pos le_rfl zero_le_one
  have hfn : (fun ω ↦ trajectoryReturn ellipticTwoActionMDP (ellipticPolicyProcess 0 0) 0 ω) =
      fun ω ↦ 0 + 2 * singlePhaseBrownianFunctional 1 0 1 0 1 ω := by
    ext ω
    rw [trajectoryReturn_def, ellipticTwoActionMDP_horizon, ellipticTwoActionMDP_discount,
      ellipticTwoActionMDP_terminalReward, ellipticPolicyProcess_apply,
      constCoeffWienerProcess_apply]
    simp [singlePhaseBrownianFunctional_apply]
  have hv : ((2 : ℝ) ^ 2 * singlePhaseBrownianVar 1 0 1 1).toNNReal = 4 := by
    apply NNReal.eq
    rw [singlePhaseBrownianVar_one 0 1 zero_le_one]
    norm_num
  rw [ellipticReturnDist_apply, returnDist_def, hfn, hlaw.map_eq, hv]

/-- At `(t, x, h) = (0, 0, 1)`, `ellipticActionReturnDist 1 0 0 a` is `gaussianReal 0 4` for
`a = 0` and `gaussianReal 0 1` for `a = 1`. -/
theorem ellipticActionReturnDist_one_zero_zero (a : Fin 2) :
    ellipticActionReturnDist 1 0 0 a =
      if a = 0 then gaussianReal 0 4 else gaussianReal 0 1 := by
  let σa : ℝ := if a = 0 then 2 else 1
  have hlaw := hasLaw_add_const_singlePhaseBrownianFunctional 0 σa 0 1 one_pos le_rfl zero_le_one
  have hfn : (fun ω ↦ trajectoryReturn ellipticTwoActionMDP
      (ellipticActionProcess 0 1 0 a) 0 ω) =
      fun ω ↦ 0 + σa * singlePhaseBrownianFunctional 1 0 1 0 1 ω := by
    ext ω
    rw [trajectoryReturn_def, ellipticTwoActionMDP_horizon, ellipticTwoActionMDP_discount,
      ellipticTwoActionMDP_terminalReward, ellipticActionProcess_apply,
      piecewiseConstWienerProcess_mem_Icc zero_le_one 0 0 _ 0 _
        (by norm_num : (1 : ℝ) ∈ Set.Icc 0 (0 + 1))]
    simp [singlePhaseBrownianFunctional_apply, σa]
  rw [ellipticActionReturnDist_apply, actionReturnDist_def, hfn, hlaw.map_eq]
  fin_cases a
  · have hv : (σa ^ 2 * singlePhaseBrownianVar 1 0 1 1).toNNReal = 4 := by
      apply NNReal.eq; rw [singlePhaseBrownianVar_one 0 1 zero_le_one]; simp [σa]; norm_num
    rw [hv]; rfl
  · have hv : (σa ^ 2 * singlePhaseBrownianVar 1 0 1 1).toNNReal = 1 := by
      apply NNReal.eq; rw [singlePhaseBrownianVar_one 0 1 zero_le_one]; simp [σa]
    rw [hv]; rfl

/-- **Erratum 4 counterexample**: in the uniformly elliptic two-action MDP `ellipticTwoActionMDP`
with `alwaysZeroPolicy`, `α = 1/2` CVaR strictly prefers `a = 1` under `ζ_1(0, 0, ·)` (`-√(2/π) >
-2√(2/π)`) while strictly preferring `a = 0` under `ψ_{1, q}(0, 0, ·)` (`0 > -√(2/π)`). -/
theorem cvar_half_argmax_ellipticTwoActionMDP_ne (q : ℝ) :
    let ζ := ellipticActionReturnDist 1 0 0
    let η := ellipticReturnDist 0 0
    distortionRisk (cvarDistortion (1 / 2)) (ζ 0) <
        distortionRisk (cvarDistortion (1 / 2)) (ζ 1) ∧
      distortionRisk (cvarDistortion (1 / 2)) (rescaledSuperiorityDist 1 q (ζ 1) η) <
        distortionRisk (cvarDistortion (1 / 2)) (rescaledSuperiorityDist 1 q (ζ 0) η) ∧
      {a : Fin 2 | ∀ b : Fin 2,
        distortionRisk (cvarDistortion (1 / 2)) (rescaledSuperiorityDist 1 q (ζ b) η) ≤
          distortionRisk (cvarDistortion (1 / 2)) (rescaledSuperiorityDist 1 q (ζ a) η)} ≠
      {a : Fin 2 | ∀ b : Fin 2,
        distortionRisk (cvarDistortion (1 / 2)) (ζ b) ≤
          distortionRisk (cvarDistortion (1 / 2)) (ζ a)} := by
  intro ζ η
  have hpi : 0 < √(2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hζ0 : distortionRisk (cvarDistortion (1 / 2)) (ζ 0) = -2 * √(2 / Real.pi) := by
    simp only [ζ, ellipticActionReturnDist_one_zero_zero 0, ↓reduceIte,
      distortionRisk_cvar_half_gaussianReal, show ((4 : ℝ≥0) : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hζ1 : distortionRisk (cvarDistortion (1 / 2)) (ζ 1) = -√(2 / Real.pi) := by
    dsimp only [ζ]
    rw [ellipticActionReturnDist_one_zero_zero 1, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
      distortionRisk_cvar_half_gaussianReal]
    simp only [NNReal.coe_one, Real.sqrt_one, one_mul, zero_sub]
  have hψ0 : distortionRisk (cvarDistortion (1 / 2)) (rescaledSuperiorityDist 1 q (ζ 0) η) = 0 := by
    dsimp only [ζ, η]
    rw [ellipticActionReturnDist_one_zero_zero 0, ite_eq_left rfl, ellipticReturnDist_zero_zero,
      rescaledSuperiorityDist_self, distortionRisk_cvar_half_dirac]
  have hψ1 : distortionRisk (cvarDistortion (1 / 2)) (rescaledSuperiorityDist 1 q (ζ 1) η) =
      -√(2 / Real.pi) := by
    have hlaw : rescaledSuperiorityDist 1 q (gaussianReal 0 1) (gaussianReal 0 4) =
        gaussianReal 0 1 := by
      rw [rescaledSuperiorityDist_gaussianReal]
      have hv : (((1 : ℝ) ^ (-q) * (√((1 : ℝ≥0) : ℝ) - √((4 : ℝ≥0) : ℝ))) ^ 2).toNNReal = 1 := by
        apply NNReal.eq
        simp [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [hv]
      simp
    dsimp only [ζ, η]
    rw [ellipticActionReturnDist_one_zero_zero 1, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
      ellipticReturnDist_zero_zero, hlaw, distortionRisk_cvar_half_gaussianReal]
    simp only [NNReal.coe_one, Real.sqrt_one, one_mul, zero_sub]
  have hlt_ζ : distortionRisk (cvarDistortion (1 / 2)) (ζ 0) <
      distortionRisk (cvarDistortion (1 / 2)) (ζ 1) := by linarith
  have hlt_ψ : distortionRisk (cvarDistortion (1 / 2)) (rescaledSuperiorityDist 1 q (ζ 1) η) <
      distortionRisk (cvarDistortion (1 / 2)) (rescaledSuperiorityDist 1 q (ζ 0) η) := by linarith
  refine ⟨hlt_ζ, hlt_ψ, fun heq ↦ ?_⟩
  have h0 : (0 : Fin 2) ∈ {a : Fin 2 | ∀ b : Fin 2,
      distortionRisk (cvarDistortion (1 / 2)) (rescaledSuperiorityDist 1 q (ζ b) η) ≤
        distortionRisk (cvarDistortion (1 / 2)) (rescaledSuperiorityDist 1 q (ζ a) η)} := by
    intro b
    rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;> linarith [hψ0, hψ1]
  rw [heq] at h0
  exact (not_le_of_gt hlt_ζ) (h0 1)

end EllipticCVaRCounterexample

/-! ### 3. Joint `n = 2` Non-Vacuity Witness -/

section Dim2NonVacuity

/-- Genuine `2`-dimensional, `2`-action uniformly elliptic MDP with non-trivial state-dependent
running/terminal rewards and anisotropic drift/diffusion. -/
def dim2EllipticMDP : ContinuousTimeMDP 2 (Fin 2) where
  horizon := 2
  discount := 1 / 2
  drift := fun _ _ a ↦ if a = 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
  diffusion := fun _ _ a ↦ if a = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else (2 : ℝ) • 1
  reward := fun _ y ↦ Real.sin (y 0) + Real.cos (y 1)
  terminalReward := fun y ↦ Real.sin (y 0)

theorem dim2EllipticMDP_def :
    dim2EllipticMDP =
      { horizon := 2, discount := 1 / 2,
        drift := fun _ _ a ↦ if a = 0 then EuclideanSpace.single 0 1
          else EuclideanSpace.single 1 1,
        diffusion := fun _ _ a ↦ if a = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else (2 : ℝ) • 1,
        reward := fun _ y ↦ Real.sin (y 0) + Real.cos (y 1),
        terminalReward := fun y ↦ Real.sin (y 0) } := by rfl

@[simp, grind =] theorem dim2EllipticMDP_horizon : dim2EllipticMDP.horizon = 2 := by rfl

@[simp, grind =] theorem dim2EllipticMDP_discount : dim2EllipticMDP.discount = 1 / 2 := by rfl

@[simp, grind =] theorem dim2EllipticMDP_drift (s : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (a : Fin 2) :
    dim2EllipticMDP.drift s y a =
      if a = 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1 := by rfl

@[simp, grind =] theorem dim2EllipticMDP_diffusion (s : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (a : Fin 2) :
    dim2EllipticMDP.diffusion s y a =
      if a = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else (2 : ℝ) • 1 := by rfl

@[simp, grind =] theorem dim2EllipticMDP_reward (s : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dim2EllipticMDP.reward s y = Real.sin (y 0) + Real.cos (y 1) := by rfl

@[simp, grind =] theorem dim2EllipticMDP_terminalReward (y : EuclideanSpace ℝ (Fin 2)) :
    dim2EllipticMDP.terminalReward y = Real.sin (y 0) := by rfl

/-- `dim2EllipticMDP` satisfies `IsFiniteHorizonMDP`. -/
theorem isFiniteHorizonMDP_dim2EllipticMDP : IsFiniteHorizonMDP dim2EllipticMDP :=
  isFiniteHorizonMDP_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩

/-- `dim2EllipticMDP` satisfies `HasBoundedCoefficients 3`. -/
theorem hasBoundedCoefficients_dim2EllipticMDP :
    HasBoundedCoefficients dim2EllipticMDP.drift dim2EllipticMDP.diffusion 3 := by
  refine hasBoundedCoefficients_iff.mpr ⟨by norm_num, fun t x a ↦ ?_⟩
  rw [dim2EllipticMDP_drift, dim2EllipticMDP_diffusion]
  have hb : ‖if a = 0 then EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      else EuclideanSpace.single 1 1‖ ≤ 1 := by
    split_ifs <;> rw [norm_euclideanSpace_single_one]
  have hs : ‖if a = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else (2 : ℝ) • 1‖ ≤ 2 := by
    have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    split_ifs
    · exact h1.trans (by norm_num)
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
  linarith

/-- `dim2EllipticMDP` satisfies `IsActionItoRegular 3`. -/
theorem isActionItoRegular_dim2EllipticMDP :
    IsActionItoRegular dim2EllipticMDP.drift dim2EllipticMDP.diffusion 3 := by
  refine isActionItoRegular_iff.mpr ⟨by norm_num, fun t x a ↦ ?_, fun t x y a ↦ ?_⟩
  · exact ((hasBoundedCoefficients_iff.mp hasBoundedCoefficients_dim2EllipticMDP).2 t x a).trans
      (le_mul_of_one_le_right (by norm_num) (le_add_of_nonneg_right (norm_nonneg x)))
  · simp

/-- `dim2EllipticMDP` satisfies `IsUniformlyElliptic 1`. -/
theorem isUniformlyElliptic_dim2EllipticMDP :
    IsUniformlyElliptic dim2EllipticMDP.diffusion 1 := by
  refine isUniformlyElliptic_iff.mpr ⟨zero_lt_one, fun t x a v ↦ ?_⟩
  have hcov : actionDiffCov dim2EllipticMDP.diffusion t x a =
      (if a = 0 then (1 : ℝ) else 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [actionDiffCov_def, dim2EllipticMDP_diffusion]
    split_ifs
    · simp
    · simp [smul_smul]; norm_num
  rw [hcov, toEuclideanLin_smul_one, real_inner_smul_right, real_inner_self_eq_norm_sq,
    one_pow, one_mul]
  refine le_mul_of_one_le_left (sq_nonneg _) ?_
  split_ifs <;> norm_num

/-- Global state-Lipschitz bounds for the running and terminal rewards of `dim2EllipticMDP`. -/
theorem lipschitz_rewards_dim2EllipticMDP :
    (∀ s (x y : EuclideanSpace ℝ (Fin 2)),
      |dim2EllipticMDP.reward s x - dim2EllipticMDP.reward s y| ≤ 2 * ‖x - y‖) ∧
    (∀ (x y : EuclideanSpace ℝ (Fin 2)),
      |dim2EllipticMDP.terminalReward x - dim2EllipticMDP.terminalReward y| ≤ 1 * ‖x - y‖) := by
  refine ⟨fun s x y ↦ ?_, fun x y ↦ ?_⟩
  · have hsin : |Real.sin (x 0) - Real.sin (y 0)| ≤ ‖x - y‖ :=
      (Real.abs_sin_sub_sin_le _ _).trans (by
        simpa [PiLp.sub_apply] using (PiLp.norm_apply_le (x - y) (0 : Fin 2)))
    have hcos : |Real.cos (x 1) - Real.cos (y 1)| ≤ ‖x - y‖ :=
      (Real.abs_cos_sub_cos_le _ _).trans (by
        simpa [PiLp.sub_apply] using (PiLp.norm_apply_le (x - y) (1 : Fin 2)))
    have hsplit : dim2EllipticMDP.reward s x - dim2EllipticMDP.reward s y =
        (Real.sin (x 0) - Real.sin (y 0)) + (Real.cos (x 1) - Real.cos (y 1)) := by
      simp [dim2EllipticMDP_reward]; ring
    rw [hsplit]
    linarith [abs_add_le (Real.sin (x 0) - Real.sin (y 0)) (Real.cos (x 1) - Real.cos (y 1))]
  · simpa [dim2EllipticMDP_terminalReward, PiLp.sub_apply] using
      (Real.abs_sin_sub_sin_le (x 0) (y 0)).trans (PiLp.norm_apply_le (x - y) (0 : Fin 2))

private def sigmoid (u : ℝ) : ℝ := (1 + Real.exp (-u))⁻¹

private lemma sigmoid_nonneg (u : ℝ) : 0 ≤ sigmoid u := by
  dsimp only [sigmoid]; positivity

private lemma sigmoid_le_one (u : ℝ) : sigmoid u ≤ 1 := by
  dsimp only [sigmoid]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.exp_nonneg _))

private lemma abs_sigmoid_sub_le (u v : ℝ) : |sigmoid u - sigmoid v| ≤ |u - v| := by
  suffices h : ∀ a b : ℝ, b ≤ a → |sigmoid a - sigmoid b| ≤ |a - b| by
    rcases le_total v u with hvu | huv
    · exact h u v hvu
    · rw [abs_sub_comm (sigmoid u), abs_sub_comm u]; exact h v u huv
  intro a b hba
  have hda : 0 < 1 + Real.exp (-a) := by positivity
  have hdb : 0 < 1 + Real.exp (-b) := by positivity
  have ha1 : 1 ≤ 1 + Real.exp (-a) := le_add_of_nonneg_right (Real.exp_nonneg _)
  have hexp : Real.exp (-a) ≤ Real.exp (-b) := Real.exp_le_exp.mpr (neg_le_neg hba)
  have hnonneg : 0 ≤ sigmoid a - sigmoid b := by
    dsimp only [sigmoid]
    rw [inv_sub_inv hda.ne' hdb.ne', div_nonneg_iff]
    exact Or.inl ⟨by linarith, mul_nonneg hda.le hdb.le⟩
  rw [abs_of_nonneg hnonneg, abs_of_nonneg (sub_nonneg.mpr hba)]
  have hdiff : sigmoid a - sigmoid b =
      (Real.exp (-b) * (1 - Real.exp (b - a))) / ((1 + Real.exp (-a)) * (1 + Real.exp (-b))) := by
    dsimp only [sigmoid]
    rw [inv_sub_inv hda.ne' hdb.ne']
    congr 1
    calc (1 + Real.exp (-b)) - (1 + Real.exp (-a))
        = Real.exp (-b) - Real.exp (-b + (b - a)) := by ring_nf
      _ = Real.exp (-b) * (1 - Real.exp (b - a)) := by rw [Real.exp_add]; ring
  rw [hdiff, div_le_iff₀ (mul_pos hda hdb)]
  have h1 : 1 - Real.exp (b - a) ≤ a - b := by linarith [Real.add_one_le_exp (b - a)]
  have h2 : 0 ≤ 1 - Real.exp (b - a) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hba))
  calc Real.exp (-b) * (1 - Real.exp (b - a))
      ≤ (1 + Real.exp (-b)) * (a - b) :=
        mul_le_mul (le_add_of_nonneg_left zero_le_one) h1 h2 hdb.le
    _ = 1 * ((1 + Real.exp (-b)) * (a - b)) := (one_mul _).symm
    _ ≤ (1 + Real.exp (-a)) * ((1 + Real.exp (-b)) * (a - b)) :=
        mul_le_mul_of_nonneg_right ha1 (mul_nonneg hdb.le (sub_nonneg.mpr hba))
    _ = (a - b) * ((1 + Real.exp (-a)) * (1 + Real.exp (-b))) := by ring

/-- Smooth state-dependent softmax Markov policy on `ℝ^2 × Fin 2`. -/
def dim2SoftmaxPolicy (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Measure (Fin 2) :=
  ENNReal.ofReal ((1 + Real.exp (-x 0))⁻¹) • Measure.dirac 0 +
    ENNReal.ofReal (1 - (1 + Real.exp (-x 0))⁻¹) • Measure.dirac 1

theorem dim2SoftmaxPolicy_def :
    dim2SoftmaxPolicy = fun _ (x : EuclideanSpace ℝ (Fin 2)) ↦
      ENNReal.ofReal ((1 + Real.exp (-x 0))⁻¹) • Measure.dirac 0 +
        ENNReal.ofReal (1 - (1 + Real.exp (-x 0))⁻¹) • Measure.dirac 1 := by rfl

@[simp, grind =] theorem dim2SoftmaxPolicy_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dim2SoftmaxPolicy t x =
      ENNReal.ofReal ((1 + Real.exp (-x 0))⁻¹) • Measure.dirac 0 +
        ENNReal.ofReal (1 - (1 + Real.exp (-x 0))⁻¹) • Measure.dirac 1 := by rfl

/-- `dim2SoftmaxPolicy` is a valid Markov policy. -/
theorem isPolicy_dim2SoftmaxPolicy : IsPolicy dim2SoftmaxPolicy := by
  refine isPolicy_iff.mpr fun t x ↦ ⟨?_⟩
  rw [dim2SoftmaxPolicy_apply]
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  change ENNReal.ofReal (sigmoid (x 0)) + ENNReal.ofReal (1 - sigmoid (x 0)) = 1
  rw [← ENNReal.ofReal_add (sigmoid_nonneg (x 0)) (sub_nonneg.mpr (sigmoid_le_one (x 0))),
    add_sub_cancel, ENNReal.ofReal_one]

/-- `dim2SoftmaxPolicy` satisfies `HasTVLipschitzPolicy` with constant `1`. -/
theorem hasTVLipschitzPolicy_dim2SoftmaxPolicy : HasTVLipschitzPolicy dim2SoftmaxPolicy 1 := by
  refine hasTVLipschitzPolicy_iff.mpr ⟨zero_lt_one, fun t x y ↦ ?_⟩
  have hx : IsProbabilityMeasure (dim2SoftmaxPolicy t x) :=
    isPolicy_iff.mp isPolicy_dim2SoftmaxPolicy t x
  have hy : IsProbabilityMeasure (dim2SoftmaxPolicy t y) :=
    isPolicy_iff.mp isPolicy_dim2SoftmaxPolicy t y
  have hetv : etvDist (dim2SoftmaxPolicy t x) (dim2SoftmaxPolicy t y) ≤
      2 * ENNReal.ofReal |x 0 - y 0| := by
    refine (etvDist_le_two_mul_iff (hx.measure_univ.trans hy.measure_univ.symm)).mpr fun A _ ↦ ?_
    have hdiff : |sigmoid (x 0) - sigmoid (y 0)| ≤ |x 0 - y 0| := abs_sigmoid_sub_le (x 0) (y 0)
    have hp_le : sigmoid (x 0) ≤ sigmoid (y 0) + |x 0 - y 0| := by
      linarith [le_abs_self (sigmoid (x 0) - sigmoid (y 0))]
    have hq_le : 1 - sigmoid (x 0) ≤ (1 - sigmoid (y 0)) + |x 0 - y 0| := by
      linarith [neg_le_abs (sigmoid (x 0) - sigmoid (y 0))]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [dim2SoftmaxPolicy_apply, dim2SoftmaxPolicy_apply]
    by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A
    · simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_of_mem h0,
        Set.indicator_of_mem h1, Pi.one_apply, mul_one]
      change ENNReal.ofReal (sigmoid (x 0)) + ENNReal.ofReal (1 - sigmoid (x 0)) ≤
        ENNReal.ofReal (sigmoid (y 0)) + ENNReal.ofReal (1 - sigmoid (y 0)) +
          ENNReal.ofReal |x 0 - y 0|
      rw [← ENNReal.ofReal_add (sigmoid_nonneg (x 0)) (sub_nonneg.mpr (sigmoid_le_one (x 0))),
        ← ENNReal.ofReal_add (sigmoid_nonneg (y 0)) (sub_nonneg.mpr (sigmoid_le_one (y 0))),
        add_sub_cancel, add_sub_cancel]
      exact le_self_add
    · simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_of_mem h0,
        Set.indicator_of_notMem h1, Pi.one_apply, mul_one, mul_zero, add_zero]
      exact (ENNReal.ofReal_le_ofReal hp_le).trans_eq
        (ENNReal.ofReal_add (sigmoid_nonneg (y 0)) (abs_nonneg _))
    · simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply,
        Set.indicator_of_notMem h0, Set.indicator_of_mem h1, Pi.one_apply, mul_zero, mul_one,
        zero_add]
      exact (ENNReal.ofReal_le_ofReal hq_le).trans_eq
        (ENNReal.ofReal_add (sub_nonneg.mpr (sigmoid_le_one (y 0))) (abs_nonneg _))
    · simp [h0, h1]
  have hle : tvDist (dim2SoftmaxPolicy t x) (dim2SoftmaxPolicy t y) ≤ 2 * |x 0 - y 0| := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two (abs_nonneg _)),
      MeasureTheory.ofReal_tvDist, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    exact hetv
  have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply] using (PiLp.norm_apply_le (x - y) (0 : Fin 2) : ‖(x - y) 0‖ ≤ ‖x - y‖)
  linarith

/-- Policy-averaged Itô regularity of `dim2EllipticMDP` under `dim2SoftmaxPolicy` via
`isAveragedItoRegular_of_elliptic`. -/
theorem exists_isAveragedItoRegular_dim2EllipticMDP_dim2SoftmaxPolicy :
    ∃ C : ℝ, IsAveragedItoRegular dim2EllipticMDP.drift dim2EllipticMDP.diffusion
      dim2SoftmaxPolicy C :=
  isAveragedItoRegular_of_elliptic isActionItoRegular_dim2EllipticMDP
    hasBoundedCoefficients_dim2EllipticMDP isUniformlyElliptic_dim2EllipticMDP
    hasTVLipschitzPolicy_dim2SoftmaxPolicy isPolicy_dim2SoftmaxPolicy
    (fun _ _ ↦ Measurable.of_discrete.stronglyMeasurable)
    (fun _ _ ↦ Measurable.of_discrete.stronglyMeasurable)

/-- Uniform `1/2`-`1/2` two-action policy on `ℝ^2 × Fin 2`. -/
def dim2HalfPolicy (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

theorem dim2HalfPolicy_def :
    dim2HalfPolicy = fun _ (_ : EuclideanSpace ℝ (Fin 2)) ↦
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by rfl

@[simp, grind =] theorem dim2HalfPolicy_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dim2HalfPolicy t x =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by rfl

/-- `dim2HalfPolicy` is a valid Markov policy. -/
theorem isPolicy_dim2HalfPolicy : IsPolicy dim2HalfPolicy := by
  refine isPolicy_iff.mpr fun t x ↦ ⟨?_⟩
  rw [dim2HalfPolicy_apply]
  simp [ENNReal.inv_two_add_inv_two]

private lemma integral_dim2HalfPolicy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Fin 2 → E) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ a, g a ∂(dim2HalfPolicy t x) = (1 / 2 : ℝ) • g 0 + (1 / 2 : ℝ) • g 1 := by
  have h0 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [dim2HalfPolicy_apply, integral_add_measure h0 h1, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp

/-- Policy-averaged drift of `dim2EllipticMDP` under `dim2HalfPolicy`. -/
theorem avgDrift_dim2EllipticMDP_dim2HalfPolicy (s : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    avgDrift dim2EllipticMDP.drift dim2HalfPolicy s y =
      (1 / 2 : ℝ) • EuclideanSpace.single 0 1 + (1 / 2 : ℝ) • EuclideanSpace.single 1 1 := by
  rw [avgDrift_def, integral_dim2HalfPolicy]
  simp

/-- Policy-averaged diffusion covariance of `dim2EllipticMDP` under `dim2HalfPolicy`. -/
theorem avgDiffCov_dim2EllipticMDP_dim2HalfPolicy (s : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    avgDiffCov dim2EllipticMDP.diffusion dim2HalfPolicy s y =
      (5 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [avgDiffCov_def, integral_dim2HalfPolicy]
  have h0 : actionDiffCov dim2EllipticMDP.diffusion s y 0 = 1 := by
    rw [actionDiffCov_def, dim2EllipticMDP_diffusion]; simp
  have h1 : actionDiffCov dim2EllipticMDP.diffusion s y 1 = (4 : ℝ) • 1 := by
    rw [actionDiffCov_def, dim2EllipticMDP_diffusion]
    ext i j; simp; ring
  rw [h0, h1, smul_smul, ← add_smul]
  norm_num

/-- Policy-averaged diffusion matrix of `dim2EllipticMDP` under `dim2HalfPolicy`. -/
theorem avgDiffusion_dim2EllipticMDP_dim2HalfPolicy (s : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    avgDiffusion dim2EllipticMDP.diffusion dim2HalfPolicy s y =
      √(5 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [avgDiffusion_def, avgDiffCov_dim2EllipticMDP_dim2HalfPolicy]
  refine (CFC.sqrt_eq_iff _ _ (Matrix.PosSemidef.one.smul (by norm_num)).nonneg
    (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg _)).nonneg).mpr ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one,
    Real.mul_self_sqrt (by norm_num)]

/-- `dim2EllipticMDP` under `dim2HalfPolicy` satisfies `IsAveragedItoRegular 1`. -/
theorem isAveragedItoRegular_dim2EllipticMDP_dim2HalfPolicy :
    IsAveragedItoRegular dim2EllipticMDP.drift dim2EllipticMDP.diffusion dim2HalfPolicy 1 := by
  refine isAveragedItoRegular_iff.mpr ⟨zero_lt_one, fun t x y ↦ ?_⟩
  rw [avgDrift_dim2EllipticMDP_dim2HalfPolicy t x,
    avgDrift_dim2EllipticMDP_dim2HalfPolicy t y,
    avgDiffusion_dim2EllipticMDP_dim2HalfPolicy t x,
    avgDiffusion_dim2EllipticMDP_dim2HalfPolicy t y]
  simp [norm_nonneg]

/-- Canonical `MultiWienerSpace (Fin 2)` strong SDE solution under `dim2HalfPolicy`. -/
def dim2PolicyProcess (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ℝ → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  constCoeffWienerProcess t x
    ((1 / 2 : ℝ) • EuclideanSpace.single 0 1 + (1 / 2 : ℝ) • EuclideanSpace.single 1 1)
    (√(5 / 2 : ℝ) • 1)

theorem dim2PolicyProcess_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dim2PolicyProcess t x = constCoeffWienerProcess t x
      ((1 / 2 : ℝ) • EuclideanSpace.single 0 1 + (1 / 2 : ℝ) • EuclideanSpace.single 1 1)
      (√(5 / 2 : ℝ) • 1) := by rfl

@[simp, grind =] theorem dim2PolicyProcess_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (s : ℝ) (ω : MultiWienerSpace (Fin 2)) :
    dim2PolicyProcess t x s ω = constCoeffWienerProcess t x
      ((1 / 2 : ℝ) • EuclideanSpace.single 0 1 + (1 / 2 : ℝ) • EuclideanSpace.single 1 1)
      (√(5 / 2 : ℝ) • 1) s ω := by rfl

/-- Canonical `MultiWienerSpace (Fin 2)` strong `(h, a)`-persistent SDE solution for
`dim2EllipticMDP` under `persistentMod dim2HalfPolicy h a t`. -/
def dim2ActionProcess (t h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (a : Fin 2) :
    ℝ → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  piecewiseConstWienerProcess t h x
    (dim2EllipticMDP.drift 0 0 a) (dim2EllipticMDP.diffusion 0 0 a)
    ((1 / 2 : ℝ) • EuclideanSpace.single 0 1 + (1 / 2 : ℝ) • EuclideanSpace.single 1 1)
    (√(5 / 2 : ℝ) • 1)

theorem dim2ActionProcess_def (t h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (a : Fin 2) :
    dim2ActionProcess t h x a = piecewiseConstWienerProcess t h x
      (dim2EllipticMDP.drift 0 0 a) (dim2EllipticMDP.diffusion 0 0 a)
      ((1 / 2 : ℝ) • EuclideanSpace.single 0 1 + (1 / 2 : ℝ) • EuclideanSpace.single 1 1)
      (√(5 / 2 : ℝ) • 1) := by rfl

@[simp, grind =] theorem dim2ActionProcess_apply (t h : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (a : Fin 2) (s : ℝ) (ω : MultiWienerSpace (Fin 2)) :
    dim2ActionProcess t h x a s ω = piecewiseConstWienerProcess t h x
      (dim2EllipticMDP.drift 0 0 a) (dim2EllipticMDP.diffusion 0 0 a)
      ((1 / 2 : ℝ) • EuclideanSpace.single 0 1 + (1 / 2 : ℝ) • EuclideanSpace.single 1 1)
      (√(5 / 2 : ℝ) • 1) s ω := by rfl

private lemma sqrt_actionDiffCov_dim2 (s : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (a : Fin 2) :
    CFC.sqrt (actionDiffCov dim2EllipticMDP.diffusion s y a) = dim2EllipticMDP.diffusion 0 0 a := by
  refine (CFC.sqrt_eq_iff _ _
    (posSemidef_actionDiffCov dim2EllipticMDP.diffusion s y a).nonneg ?_).mpr ?_
  · rw [dim2EllipticMDP_diffusion]
    split_ifs
    · exact Matrix.PosSemidef.one.nonneg
    · exact (Matrix.PosSemidef.one.smul (by norm_num)).nonneg
  · rw [actionDiffCov_def, dim2EllipticMDP_diffusion, dim2EllipticMDP_diffusion]
    split_ifs
    · simp
    · simp

/-- `dim2PolicyProcess t x` is a strong Itô SDE solution under `dim2HalfPolicy`. -/
theorem isStrongItoSDESolution_dim2PolicyProcess {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 2)) t x
      (avgDrift dim2EllipticMDP.drift dim2HalfPolicy)
      (avgDiffusion dim2EllipticMDP.diffusion dim2HalfPolicy)
      (dim2PolicyProcess t x) :=
  isStrongItoSDESolution_constCoeffWienerProcess ht x
    ((1 / 2 : ℝ) • EuclideanSpace.single 0 1 + (1 / 2 : ℝ) • EuclideanSpace.single 1 1)
    (√(5 / 2 : ℝ) • 1)
    (fun u _ y ↦ avgDrift_dim2EllipticMDP_dim2HalfPolicy u y)
    (fun u _ y ↦ avgDiffusion_dim2EllipticMDP_dim2HalfPolicy u y)

/-- `dim2ActionProcess t h x a` is a strong Itô SDE solution under
`persistentMod dim2HalfPolicy h a t`. -/
theorem isStrongItoSDESolution_dim2ActionProcess {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    (x : EuclideanSpace ℝ (Fin 2)) (a : Fin 2) :
    IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 2)) t x
      (avgDrift dim2EllipticMDP.drift (persistentMod dim2HalfPolicy h a t))
      (avgDiffusion dim2EllipticMDP.diffusion (persistentMod dim2HalfPolicy h a t))
      (dim2ActionProcess t h x a) :=
  isStrongItoSDESolution_piecewiseConstWienerProcess ht hh x
    (dim2EllipticMDP.drift 0 0 a) (dim2EllipticMDP.diffusion 0 0 a)
    ((1 / 2 : ℝ) • EuclideanSpace.single 0 1 + (1 / 2 : ℝ) • EuclideanSpace.single 1 1)
    (√(5 / 2 : ℝ) • 1)
    (fun u hu y ↦ by
      rw [avgDrift_persistentMod_of_mem_Ico _ _ a ⟨hu.1.le, hu.2⟩ y]; simp)
    (fun u hu y ↦ by
      rw [avgDiffusion_persistentMod_of_mem_Ico _ _ a ⟨hu.1.le, hu.2⟩ y, sqrt_actionDiffCov_dim2])
    (fun u _ y ↦ by
      rw [avgDrift_persistentMod_of_notMem_Ico _ _ a
        (fun hm ↦ not_lt.mpr hm.2.le (by linarith)) y,
        avgDrift_dim2EllipticMDP_dim2HalfPolicy])
    (fun u _ y ↦ by
      rw [avgDiffusion_persistentMod_of_notMem_Ico _ _ a
        (fun hm ↦ not_lt.mpr hm.2.le (by linarith)) y,
        avgDiffusion_dim2EllipticMDP_dim2HalfPolicy])
    fun _ ↦ by
      have hfn : avgDiffusion dim2EllipticMDP.diffusion
          (persistentMod dim2HalfPolicy h a t) (t + h) = fun _ ↦ √(5 / 2 : ℝ) • 1 :=
        funext fun y ↦ by
          rw [avgDiffusion_persistentMod_of_notMem_Ico _ _ a (fun hm ↦ lt_irrefl _ hm.2) y,
            avgDiffusion_dim2EllipticMDP_dim2HalfPolicy]
      rw [hfn]
      exact measurable_const

end Dim2NonVacuity

end Papers.arxiv_2410_11022
