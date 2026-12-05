module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrei Beinarovich, Sergey Stepanov, Alexander Zaslavsky, "Optimization of Discrete Parameters
Using the Adaptive Gradient Method and Directed Evolution", arXiv:2401.06834 (v1, 2024-01-12),
https://arxiv.org/abs/2401.06834. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2401_06834.AdaptiveGradient
public import Papers.arxiv_2401_06834.HotStochasticSigmoid
public import Papers.arxiv_2401_06834.PenaltyLoss

import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Two-Temperature Annealing, Multi-Epoch CONGA Dynamics, and Directed Evolution

Lean 4 formalization (under standard Lean axioms) of the two-temperature stochasticity variance
and annealing schedules, coordinatewise hard and soft activations, individual CONGA trajectory
states and multi-epoch rollouts, elitist top-`k` / top-20% population selection, proportional
$\mu$-interval expansion, and multi-generation directed evolutionary dynamics from Andrei
Beinarovich, Sergey Stepanov, and Alexander Zaslavsky, *Optimization of Discrete Parameters Using
the Adaptive Gradient Method and Directed Evolution* (`arXiv:2401.06834v1`,
`main.tex`).

## Main declarations

- **Two-temperature stochasticity variance and annealing**:
  - `Papers.arxiv_2401_06834.variance_heaviside_sub_logisticMeasure`,
    `Papers.arxiv_2401_06834.variance_heaviside_add_logisticMeasure`: exact Bernoulli variance
    $\sigma(t / s)\,(1 - \sigma(t / s))$ of $H(t \mp \varepsilon)$ for
    $\varepsilon \sim \mathcal{L}(0, s)$ with $s > 0$.
  - `Papers.arxiv_2401_06834.variance_heaviside_sub_le_quarter`,
    `Papers.arxiv_2401_06834.variance_heaviside_sub_eq_quarter_iff` : sharp global upper bound $1
    / 4$
    attained if and only if $t = 0$.
  - `Papers.arxiv_2401_06834.variance_heaviside_sub_one_eq`,
    `Papers.arxiv_2401_06834.tendsto_variance_heaviside_sub_one_atTop`,
    `Papers.arxiv_2401_06834.tendsto_variance_heaviside_sub_one_atBot`,
    `Papers.arxiv_2401_06834.tendsto_variance_heaviside_sub_logisticMeasure_one_atTop`,
    `Papers.arxiv_2401_06834.tendsto_variance_heaviside_sub_logisticMeasure_one_atBot` : at unit
    dispersion
    $s = 1$, stochasticity is independent of the deterministic temperature $\tau$ and decays to $0$
    only as $|t| \to \infty$.
  - `Papers.arxiv_2401_06834.tendsto_bernoulliVar_nhdsGT_zero_of_ne_zero`,
    `Papers.arxiv_2401_06834.bernoulliVar_zero_eq_quarter` : zero-dispersion $s \to 0^+$ variance
    decay for
    every nonzero logit $t \ne 0$, contrasted with constant variance $1 / 4$ at $t = 0$.
- **Coordinatewise activations, individual state, and multi-epoch CONGA dynamics**:
  - `Papers.arxiv_2401_06834.hardActivate`, `Papers.arxiv_2401_06834.softActivate`,
    `Papers.arxiv_2401_06834.hardActivate_mem_binarySet`,
    `Papers.arxiv_2401_06834.hardActivate_eq_roundHalfToEven_hotSigmoid`,
    `Papers.arxiv_2401_06834.isUnitIntervalVec_softActivate`,
    `Papers.arxiv_2401_06834.tendsto_softActivate_nhdsGT_zero_of_forall_ne_zero`,
    `Papers.arxiv_2401_06834.tendsto_norm_softActivate_sub_hardActivate_nhdsGT_zero`.
  - `Papers.arxiv_2401_06834.CongaIndividual`, `Papers.arxiv_2401_06834.congaEpochStep`,
    `Papers.arxiv_2401_06834.congaEpochStepEps` ,
    `Papers.arxiv_2401_06834.congaEpochStepEps_zero` ,
    `Papers.arxiv_2401_06834.congaEpochStep_logit_eq_alg1_of_one_lt`,
    `Papers.arxiv_2401_06834.congaEpochStep_logit_of_pos` ,
    `Papers.arxiv_2401_06834.congaEpochStep_logit_of_nonpos` ,
    `Papers.arxiv_2401_06834.congaEpochStep_zero_ema`.
  - `Papers.arxiv_2401_06834.congaRunEpochs` ,
    `Papers.arxiv_2401_06834.congaRunEpochs_congaEpochStep_mu` ,
    `Papers.arxiv_2401_06834.congaRunEpochs_congaEpochStepEps_mu`,
    `Papers.arxiv_2401_06834.congaRunEpochs_emaVal_eq_emaSeq`,
    `Papers.arxiv_2401_06834.congaRunEpochs_emaConstr_eq_emaSeq`.
- **Population selection, proportional $\mu$-range expansion, and directed evolution**:
  - `Papers.arxiv_2401_06834.exists_topK_subset` ,
    `Papers.arxiv_2401_06834.topTwentyPercentCount` ,
    `Papers.arxiv_2401_06834.one_le_topTwentyPercentCount` ,
    `Papers.arxiv_2401_06834.topTwentyPercentCount_le_self` ,
    `Papers.arxiv_2401_06834.topTwentyPercentCount_of_five_le` ,
    `Papers.arxiv_2401_06834.exists_topTwentyPercent_subset` .
  - `Papers.arxiv_2401_06834.sup'_feasible_le_of_subset` ,
    `Papers.arxiv_2401_06834.sSup_image_allowedRegion_le_of_subset` ,
    `Papers.arxiv_2401_06834.exists_isMaxOn_allowedRegion_le_of_subset`.
  - `Papers.arxiv_2401_06834.eliteMuMin` , `Papers.arxiv_2401_06834.eliteMuMax` ,
    `Papers.arxiv_2401_06834.eliteMuMin_le` ,
    `Papers.arxiv_2401_06834.le_eliteMuMax`, `Papers.arxiv_2401_06834.eliteMuMin_le_eliteMuMax`,
    `Papers.arxiv_2401_06834.exists_mem_eq_eliteMuMin` ,
    `Papers.arxiv_2401_06834.exists_mem_eq_eliteMuMax` .
  - `Papers.arxiv_2401_06834.expandedMuLower`, `Papers.arxiv_2401_06834.expandedMuUpper`,
    `Papers.arxiv_2401_06834.expandedMuInterval`, `Papers.arxiv_2401_06834.expandedMuLower_pos`,
    `Papers.arxiv_2401_06834.expandedMuLower_le_self` ,
    `Papers.arxiv_2401_06834.self_le_expandedMuUpper` ,
    `Papers.arxiv_2401_06834.Icc_subset_expandedMuInterval` ,
    `Papers.arxiv_2401_06834.elite_mem_expandedMuInterval` ,
    `Papers.arxiv_2401_06834.expandedMuLower_lt_self` ,
    `Papers.arxiv_2401_06834.self_lt_expandedMuUpper` ,
    `Papers.arxiv_2401_06834.Icc_ssubset_expandedMuInterval`.
  - `Papers.arxiv_2401_06834.congaEvolution`, `Papers.arxiv_2401_06834.congaTrainedPop`,
    `Papers.arxiv_2401_06834.congaEvolution_zero` ,
    `Papers.arxiv_2401_06834.congaTrainedPop_zero` ,
    `Papers.arxiv_2401_06834.sSup_cumulative_congaTrainedPop_mono`,
    `Papers.arxiv_2401_06834.elitist_selection_retains_feasible_max`,
    `Papers.arxiv_2401_06834.congaEvolution_feasible_mono_of_step_retains`,
    `Papers.arxiv_2401_06834.monotone_sSup_feasible_congaTrainedPop`.
- **Concrete intended-domain instantiation witnesses**:
  - `Papers.arxiv_2401_06834.congaEpochStep_fin2_infeasible_to_optimal_witness`: concrete
    `CongaIndividual (Fin 2)` trajectory on `knapsackValFin2` / `knapsackConstrFin2` transitioning
    in one epoch from an infeasible overpacked binary state to the unique constrained global
    maximizer.
  - `Papers.arxiv_2401_06834.congaPopFin5` ,
    `Papers.arxiv_2401_06834.congaPopFin5_directedEvolution_witness` : concrete
    5-agent population (`Fin 5`) simultaneously instantiating top-20% selection
    (`topTwentyPercentCount 5 = 1`), multi-agent feasible-best dominance, nontrivial elite
    $\mu$-bounds, and strict proportional $\mu$-interval expansion (`frac = 3 / 2 > 1`).
  - `Papers.arxiv_2401_06834.congaEpochStep_circleBench_witness`: concrete continuous-activation
    `CongaIndividual (Fin 2)` epoch transition on `circleBenchObj` / `circleBenchConstr`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2401.06834v1`):
- Section 3.2 (lines 310–319, two-temperature stochasticity and dispersion annealing):
  `variance_heaviside_sub_logisticMeasure`, `variance_heaviside_sub_le_quarter`,
  `variance_heaviside_sub_eq_quarter_iff`, `variance_heaviside_sub_one_eq`,
  `tendsto_variance_heaviside_sub_one_atTop`, `tendsto_variance_heaviside_sub_one_atBot`,
  `tendsto_bernoulliVar_nhdsGT_zero_of_ne_zero`.
- Section 3.4 (lines 351–364) & Algorithm 1 (`\label{alg:CONGA}`, lines 366–391) & Table 2
  (`\label{table:hyperparameters}`, line 755):
  `hardActivate`, `softActivate`, `CongaIndividual`, `congaEpochStep`, `congaEpochStepEps`,
  `congaEpochStep_logit_eq_alg1_of_one_lt`, `congaRunEpochs`, `exists_topK_subset`,
  `topTwentyPercentCount`, `eliteMuMin`, `eliteMuMax`, `expandedMuLower`, `expandedMuUpper`,
  `expandedMuInterval`, `congaEvolution`, `congaTrainedPop`.
- Sections 4.1–4.3 (lines 421–557, single-agent vs. multi-agent candidate pools and directed
  evolutionary dynamics):
  `congaTrainedPop_zero`, `sup'_feasible_le_of_subset`, `sSup_image_allowedRegion_le_of_subset`,
  `sSup_cumulative_congaTrainedPop_mono`, `elitist_selection_retains_feasible_max`,
  `congaEvolution_feasible_mono_of_step_retains`, `monotone_sSup_feasible_congaTrainedPop`,
  `congaEpochStep_fin2_infeasible_to_optimal_witness`, `congaPopFin5_directedEvolution_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2401_06834

open Optimization

/-! ### 1. Two-Temperature Stochasticity Variance and Annealing -/

section TwoTemperatureStochasticity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Variance of the subtractive stochastic sigmoid: if `ε` has centered logistic law
`TauCeti.Probability.logisticMeasure 0 s` with dispersion `s > 0`, then `ω ↦ heaviside (t - ε ω)`
has variance `Real.sigmoid (t / s) * (1 - Real.sigmoid (t / s))`. -/
theorem variance_heaviside_sub_logisticMeasure {ε : Ω → ℝ} {s : ℝ} (hs : 0 < s) (t : ℝ)
    (hε : HasLaw ε (TauCeti.Probability.logisticMeasure 0 s) P) :
    variance (fun ω ↦ heaviside (t - ε ω)) P =
      Real.sigmoid (t / s) * (1 - Real.sigmoid (t / s)) :=
  TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure
    (hasLaw_heaviside_sub_logisticMeasure hs t hε)

/-- Variance of the additive stochastic sigmoid: if `ε` has centered logistic law
`TauCeti.Probability.logisticMeasure 0 s` with dispersion `s > 0`, then `ω ↦ heaviside (t + ε ω)`
has variance `Real.sigmoid (t / s) * (1 - Real.sigmoid (t / s))`. -/
theorem variance_heaviside_add_logisticMeasure {ε : Ω → ℝ} {s : ℝ} (hs : 0 < s) (t : ℝ)
    (hε : HasLaw ε (TauCeti.Probability.logisticMeasure 0 s) P) :
    variance (fun ω ↦ heaviside (t + ε ω)) P =
      Real.sigmoid (t / s) * (1 - Real.sigmoid (t / s)) :=
  TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure
    (hasLaw_heaviside_add_logisticMeasure hs t hε)

/-- For every positive dispersion `s > 0` and real logit `t`, the variance of the stochastic
sigmoid `ω ↦ heaviside (t - ε ω)` is bounded above by `1 / 4`. -/
theorem variance_heaviside_sub_le_quarter {ε : Ω → ℝ} {s : ℝ} (hs : 0 < s) (t : ℝ)
    (hε : HasLaw ε (TauCeti.Probability.logisticMeasure 0 s) P) :
    variance (fun ω ↦ heaviside (t - ε ω)) P ≤ 4⁻¹ := by
  rw [variance_heaviside_sub_logisticMeasure hs t hε]
  nlinarith [sq_nonneg (Real.sigmoid (t / s) - 2⁻¹)]

/-- For positive dispersion `s > 0`, the variance of `ω ↦ heaviside (t - ε ω)` attains its global
maximum `1 / 4` if and only if `t = 0`. -/
theorem variance_heaviside_sub_eq_quarter_iff {ε : Ω → ℝ} {s : ℝ} (hs : 0 < s) {t : ℝ}
    (hε : HasLaw ε (TauCeti.Probability.logisticMeasure 0 s) P) :
    variance (fun ω ↦ heaviside (t - ε ω)) P = 4⁻¹ ↔ t = 0 := by
  rw [variance_heaviside_sub_logisticMeasure hs t hε]
  constructor
  · intro h
    have hsq : (Real.sigmoid (t / s) - 2⁻¹) ^ 2 = 0 := by nlinarith
    have hsig : Real.sigmoid (t / s) = Real.sigmoid 0 := by
      rw [Real.sigmoid_zero]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact (div_eq_zero_iff.mp (Real.sigmoid_injective hsig)).resolve_right hs.ne'
  · rintro rfl
    rw [zero_div, Real.sigmoid_zero]
    norm_num

/-- At unit dispersion `s = 1`, the variance of `ω ↦ heaviside (t - ε ω)` equals
`Real.sigmoid t * (1 - Real.sigmoid t)`, which depends only on the logit `t` and is invariant
under changes in any deterministic relaxation temperature `τ`. -/
theorem variance_heaviside_sub_one_eq {ε : Ω → ℝ} (t : ℝ)
    (hε : HasLaw ε (TauCeti.Probability.logisticMeasure 0 1) P) :
    variance (fun ω ↦ heaviside (t - ε ω)) P = Real.sigmoid t * (1 - Real.sigmoid t) := by
  simpa only [div_one] using variance_heaviside_sub_logisticMeasure one_pos t hε

/-- At fixed unit dispersion `s = 1`, the Bernoulli variance `Real.sigmoid t * (1 - Real.sigmoid t)`
converges to `0` as `t → +∞`. -/
theorem tendsto_variance_heaviside_sub_one_atTop :
    Tendsto (fun t : ℝ ↦ Real.sigmoid t * (1 - Real.sigmoid t)) atTop (𝓝 0) := by
  have hsub : Tendsto (fun t : ℝ ↦ 1 - Real.sigmoid t) atTop (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub Real.tendsto_sigmoid_atTop
  simpa using Real.tendsto_sigmoid_atTop.mul hsub

/-- At fixed unit dispersion `s = 1`, the Bernoulli variance `Real.sigmoid t * (1 - Real.sigmoid t)`
converges to `0` as `t → -∞`. -/
theorem tendsto_variance_heaviside_sub_one_atBot :
    Tendsto (fun t : ℝ ↦ Real.sigmoid t * (1 - Real.sigmoid t)) atBot (𝓝 0) := by
  have hsub : Tendsto (fun t : ℝ ↦ 1 - Real.sigmoid t) atBot (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub Real.tendsto_sigmoid_atBot
  simpa using Real.tendsto_sigmoid_atBot.mul hsub

/-- For `ε` with law `TauCeti.Probability.logisticMeasure 0 1`, the variance of
`ω ↦ heaviside (t - ε ω)` tends to `0` as `t → +∞`. -/
theorem tendsto_variance_heaviside_sub_logisticMeasure_one_atTop {ε : Ω → ℝ}
    (hε : HasLaw ε (TauCeti.Probability.logisticMeasure 0 1) P) :
    Tendsto (fun t : ℝ ↦ variance (fun ω ↦ heaviside (t - ε ω)) P) atTop (𝓝 0) := by
  simp_rw [variance_heaviside_sub_one_eq _ hε]
  exact tendsto_variance_heaviside_sub_one_atTop

/-- For `ε` with law `TauCeti.Probability.logisticMeasure 0 1`, the variance of
`ω ↦ heaviside (t - ε ω)` tends to `0` as `t → -∞`. -/
theorem tendsto_variance_heaviside_sub_logisticMeasure_one_atBot {ε : Ω → ℝ}
    (hε : HasLaw ε (TauCeti.Probability.logisticMeasure 0 1) P) :
    Tendsto (fun t : ℝ ↦ variance (fun ω ↦ heaviside (t - ε ω)) P) atBot (𝓝 0) := by
  simp_rw [variance_heaviside_sub_one_eq _ hε]
  exact tendsto_variance_heaviside_sub_one_atBot

/-- Zero-dispersion annealing limit: for every nonzero logit `t ≠ 0`, the stochastic-sigmoid
variance `Real.sigmoid (t / s) * (1 - Real.sigmoid (t / s))` converges to `0` as `s → 0⁺`. -/
theorem tendsto_bernoulliVar_nhdsGT_zero_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun s : ℝ ↦ Real.sigmoid (t / s) * (1 - Real.sigmoid (t / s))) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun s : ℝ ↦ Real.sigmoid (t / s)) (𝓝[>] 0) (𝓝 (heaviside t)) := by
    simpa only [← hotSigmoid_def] using tendsto_hotSigmoid_nhdsGT_zero_of_ne_zero ht
  have hprod :
      Tendsto (fun s : ℝ ↦ Real.sigmoid (t / s) * (1 - Real.sigmoid (t / s))) (𝓝[>] 0)
        (𝓝 (heaviside t * (1 - heaviside t))) :=
    hlim.mul (tendsto_const_nhds.sub hlim)
  have hzero : heaviside t * (1 - heaviside t) = 0 := by
    rcases heaviside_mem_zero_one t with h | h <;> simp [h]
  rwa [hzero] at hprod

/-- Sharpness of `t ≠ 0` in zero-dispersion annealing: at `t = 0`, the Bernoulli variance expression
`Real.sigmoid (0 / s) * (1 - Real.sigmoid (0 / s))` equals `1 / 4` identically for all `s : ℝ`. -/
theorem bernoulliVar_zero_eq_quarter (s : ℝ) :
    Real.sigmoid ((0 : ℝ) / s) * (1 - Real.sigmoid ((0 : ℝ) / s)) = 4⁻¹ := by
  rw [zero_div, Real.sigmoid_zero]
  norm_num

end TwoTemperatureStochasticity

/-! ### 2. Coordinatewise Activations, Individual State, and Multi-Epoch CONGA Dynamics -/

section Activations

/-- Coordinatewise hard step activation mapping a continuous logit vector `p` in
`EuclideanSpace ℝ ι` to the binary vector `i ↦ heaviside (p.ofLp i)`. -/
noncomputable def hardActivate {ι : Type*} (p : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ heaviside (p.ofLp i))

theorem hardActivate_def {ι : Type*} (p : EuclideanSpace ℝ ι) :
    hardActivate p = WithLp.toLp 2 (fun i ↦ heaviside (p.ofLp i)) := rfl

@[simp, grind =] theorem hardActivate_ofLp {ι : Type*} (p : EuclideanSpace ℝ ι) (i : ι) :
    (hardActivate p).ofLp i = heaviside (p.ofLp i) := rfl

/-- Coordinatewise soft hot-sigmoid activation with temperature `τ` on `EuclideanSpace ℝ ι`,
mapping `p` to `i ↦ hotSigmoid τ (p.ofLp i)`. -/
noncomputable def softActivate {ι : Type*} (τ : ℝ) (p : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ hotSigmoid τ (p.ofLp i))

theorem softActivate_def {ι : Type*} (τ : ℝ) (p : EuclideanSpace ℝ ι) :
    softActivate τ p = WithLp.toLp 2 (fun i ↦ hotSigmoid τ (p.ofLp i)) := rfl

@[simp, grind =] theorem softActivate_ofLp {ι : Type*} (τ : ℝ) (p : EuclideanSpace ℝ ι) (i : ι) :
    (softActivate τ p).ofLp i = hotSigmoid τ (p.ofLp i) := rfl

/-- Every vector produced by `hardActivate` belongs to the binary hypercube `binarySet ι`. -/
theorem hardActivate_mem_binarySet {ι : Type*} (p : EuclideanSpace ℝ ι) :
    hardActivate p ∈ binarySet ι := by
  rw [mem_binarySet_iff_forall]
  intro i
  rw [hardActivate_ofLp]
  exact heaviside_mem_zero_one (p.ofLp i)

/-- Every vector produced by `hardActivate` has binary coordinates. -/
theorem isBinaryVec_hardActivate {ι : Type*} (p : EuclideanSpace ℝ ι) :
    IsBinaryVec (hardActivate p).ofLp :=
  mem_binarySet_iff.mp (hardActivate_mem_binarySet p)

/-- For positive temperature `τ > 0`, coordinatewise IEEE-754 round-half-to-even rounding of
`softActivate τ p` equals `hardActivate p` at every logit vector `p` (including coordinates equal
to `0`). -/
theorem hardActivate_eq_roundHalfToEven_hotSigmoid {ι : Type*} {τ : ℝ} (p : EuclideanSpace ℝ ι)
    (hτ : 0 < τ) :
    hardActivate p = WithLp.toLp 2 (fun i ↦ (roundHalfToEven (hotSigmoid τ (p.ofLp i)) : ℝ)) := by
  ext i
  simp only [hardActivate_ofLp, roundHalfToEven_hotSigmoid_eq_heaviside hτ]

/-- Every vector produced by `softActivate τ` lies in the unit hypercube `[0, 1]^ι`. -/
theorem isUnitIntervalVec_softActivate {ι : Type*} (τ : ℝ) (p : EuclideanSpace ℝ ι) :
    IsUnitIntervalVec (softActivate τ p).ofLp := by
  rw [isUnitIntervalVec_iff]
  intro i
  rw [softActivate_ofLp]
  exact ⟨hotSigmoid_nonneg τ (p.ofLp i), hotSigmoid_le_one τ (p.ofLp i)⟩

/-- Zero-temperature convergence of `softActivate`: if every coordinate of `p` is nonzero, then
`softActivate τ p` converges to `hardActivate p` as `τ → 0⁺`. -/
theorem tendsto_softActivate_nhdsGT_zero_of_forall_ne_zero {ι : Type*}
    {p : EuclideanSpace ℝ ι} (hp : ∀ i, p.ofLp i ≠ 0) :
    Tendsto (fun τ ↦ softActivate τ p) (𝓝[>] 0) (𝓝 (hardActivate p)) := by
  have hpi : Tendsto (fun (τ : ℝ) (i : ι) ↦ hotSigmoid τ (p.ofLp i)) (𝓝[>] 0)
      (𝓝 fun i : ι ↦ heaviside (p.ofLp i)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_hotSigmoid_nhdsGT_zero_of_ne_zero (hp i)
  exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).continuousAt.tendsto.comp hpi

/-- On a finite-dimensional Euclidean space `EuclideanSpace ℝ ι`, if every coordinate of `p` is
nonzero, then `‖softActivate τ p - hardActivate p‖` converges to `0` as `τ → 0⁺`. -/
theorem tendsto_norm_softActivate_sub_hardActivate_nhdsGT_zero {ι : Type*} [Fintype ι]
    {p : EuclideanSpace ℝ ι} (hp : ∀ i, p.ofLp i ≠ 0) :
    Tendsto (fun τ ↦ ‖softActivate τ p - hardActivate p‖) (𝓝[>] 0) (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_softActivate_nhdsGT_zero_of_forall_ne_zero hp)

end Activations

/-- State of a single individual in a CONGA optimization trajectory over index type `ι`,
consisting of its continuous logit vector `logit`, smoothed objective-gradient accumulator
`emaVal`, smoothed constraint-gradient accumulator `emaConstr`, and individual relative
constraint-reduction hyperparameter `mu`. -/
@[ext]
structure CongaIndividual (ι : Type*) where
  /-- Continuous parameter / logit vector `p_k`. -/
  logit : EuclideanSpace ℝ ι
  /-- Exponential moving average `V_k` of the objective gradient. -/
  emaVal : EuclideanSpace ℝ ι
  /-- Exponential moving average `W_k` of the constraint gradient. -/
  emaConstr : EuclideanSpace ℝ ι
  /-- Individual target relative constraint-violation reduction factor `μ`. -/
  mu : ℝ

section EpochDynamics

variable {ι : Type*} [Fintype ι]

/-- Single-epoch CONGA state transition: activates `xk = act ind.logit`, evaluates `wk = w xk`,
updates the exponentially smoothed gradient accumulators `Vk` and `Wk` with factors `βv` and `βw`,
and updates `ind.logit` via `congaStep` while keeping `ind.mu` fixed. -/
noncomputable def congaEpochStep (gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → ℝ) (βv βw ν lr : ℝ)
    (act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ind : CongaIndividual ι) : CongaIndividual ι :=
  let xk := act ind.logit
  let wk := w xk
  let Vk := emaStep βv ind.emaVal (gv xk)
  let Wk := emaStep βw ind.emaConstr (gw xk)
  { logit := congaStep Vk Wk ind.logit wk ν ind.mu lr, emaVal := Vk, emaConstr := Wk, mu := ind.mu }

theorem congaEpochStep_def (gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → ℝ) (βv βw ν lr : ℝ)
    (act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ind : CongaIndividual ι) :
    congaEpochStep gv gw w βv βw ν lr act ind =
      let xk := act ind.logit; let wk := w xk
      let Vk := emaStep βv ind.emaVal (gv xk); let Wk := emaStep βw ind.emaConstr (gw xk)
      { logit := congaStep Vk Wk ind.logit wk ν ind.mu lr
        emaVal := Vk, emaConstr := Wk, mu := ind.mu } := rfl

@[simp, grind =] theorem congaEpochStep_logit (gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → ℝ) (βv βw ν lr : ℝ)
    (act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ind : CongaIndividual ι) :
    (congaEpochStep gv gw w βv βw ν lr act ind).logit =
      congaStep (emaStep βv ind.emaVal (gv (act ind.logit)))
        (emaStep βw ind.emaConstr (gw (act ind.logit)))
        ind.logit (w (act ind.logit)) ν ind.mu lr := rfl

@[simp, grind =] theorem congaEpochStep_emaVal (gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → ℝ) (βv βw ν lr : ℝ)
    (act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ind : CongaIndividual ι) :
    (congaEpochStep gv gw w βv βw ν lr act ind).emaVal =
      emaStep βv ind.emaVal (gv (act ind.logit)) := rfl

@[simp, grind =] theorem congaEpochStep_emaConstr (gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → ℝ) (βv βw ν lr : ℝ)
    (act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ind : CongaIndividual ι) :
    (congaEpochStep gv gw w βv βw ν lr act ind).emaConstr =
      emaStep βw ind.emaConstr (gw (act ind.logit)) := rfl

@[simp, grind =] theorem congaEpochStep_mu (gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → ℝ) (βv βw ν lr : ℝ)
    (act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ind : CongaIndividual ι) :
    (congaEpochStep gv gw w βv βw ν lr act ind).mu = ind.mu := rfl

/-- Denominator-regularized single-epoch CONGA state transition using
`congaGammaEps Vk Wk wk ν ind.mu lr eps` inside `congaDirection` to guard against vanishing
denominators `wk ^ (ν - 1) * ‖Wk‖ ^ 2`. -/
noncomputable def congaEpochStepEps (gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → ℝ) (βv βw ν lr : ℝ)
    (act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (eps : ℝ)
    (ind : CongaIndividual ι) : CongaIndividual ι :=
  let xk := act ind.logit
  let wk := w xk
  let Vk := emaStep βv ind.emaVal (gv xk)
  let Wk := emaStep βw ind.emaConstr (gw xk)
  let γk := congaGammaEps Vk Wk wk ν ind.mu lr eps
  { logit := ind.logit - lr • congaDirection Vk Wk wk γk ν
    emaVal := Vk, emaConstr := Wk, mu := ind.mu }

theorem congaEpochStepEps_def (gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → ℝ) (βv βw ν lr : ℝ)
    (act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (eps : ℝ) (ind : CongaIndividual ι) :
    congaEpochStepEps gv gw w βv βw ν lr act eps ind =
      let xk := act ind.logit; let wk := w xk
      let Vk := emaStep βv ind.emaVal (gv xk); let Wk := emaStep βw ind.emaConstr (gw xk)
      let γk := congaGammaEps Vk Wk wk ν ind.mu lr eps
      { logit := ind.logit - lr • congaDirection Vk Wk wk γk ν
        emaVal := Vk, emaConstr := Wk, mu := ind.mu } := rfl

@[simp, grind =] theorem congaEpochStepEps_logit (gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → ℝ) (βv βw ν lr : ℝ)
    (act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (eps : ℝ) (ind : CongaIndividual ι) :
    (congaEpochStepEps gv gw w βv βw ν lr act eps ind).logit =
      let xk := act ind.logit; let wk := w xk
      let Vk := emaStep βv ind.emaVal (gv xk); let Wk := emaStep βw ind.emaConstr (gw xk)
      ind.logit - lr • congaDirection Vk Wk wk (congaGammaEps Vk Wk wk ν ind.mu lr eps) ν := rfl

@[simp, grind =] theorem congaEpochStepEps_emaVal (gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → ℝ) (βv βw ν lr : ℝ)
    (act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (eps : ℝ) (ind : CongaIndividual ι) :
    (congaEpochStepEps gv gw w βv βw ν lr act eps ind).emaVal =
      emaStep βv ind.emaVal (gv (act ind.logit)) := rfl

@[simp, grind =] theorem congaEpochStepEps_emaConstr
    (gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → ℝ) (βv βw ν lr : ℝ)
    (act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (eps : ℝ) (ind : CongaIndividual ι) :
    (congaEpochStepEps gv gw w βv βw ν lr act eps ind).emaConstr =
      emaStep βw ind.emaConstr (gw (act ind.logit)) := rfl

@[simp, grind =] theorem congaEpochStepEps_mu (gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → ℝ) (βv βw ν lr : ℝ)
    (act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (eps : ℝ) (ind : CongaIndividual ι) :
    (congaEpochStepEps gv gw w βv βw ν lr act eps ind).mu = ind.mu := rfl

/-- At zero denominator regularization `eps = 0`, `congaEpochStepEps` coincides with
`congaEpochStep`. -/
@[simp, grind =] theorem congaEpochStepEps_zero (gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → ℝ) (βv βw ν lr : ℝ)
    (act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ind : CongaIndividual ι) :
    congaEpochStepEps gv gw w βv βw ν lr act 0 ind =
      congaEpochStep gv gw w βv βw ν lr act ind := by
  ext : 1
  · simp only [congaEpochStepEps_logit, congaEpochStep_logit, congaGammaEps_zero, ← congaStep_def]
  · rfl
  · rfl
  · rfl

/-- For penalty exponent `1 < ν`, the logit update of `congaEpochStep` coincides at both feasible
and infeasible states with the single-branch positive-part formula
`ind.logit - lr • (-Vk + (congaGamma Vk Wk wk ν ind.mu lr * max 0 wk ^ (ν - 1)) • Wk)`. -/
theorem congaEpochStep_logit_eq_alg1_of_one_lt (gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → ℝ) (βv βw : ℝ) {ν : ℝ} (lr : ℝ)
    (act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ind : CongaIndividual ι) (hν : 1 < ν) :
    let xk := act ind.logit; let wk := w xk
    let Vk := emaStep βv ind.emaVal (gv xk); let Wk := emaStep βw ind.emaConstr (gw xk)
    (congaEpochStep gv gw w βv βw ν lr act ind).logit =
      ind.logit -
        lr • (-Vk + (congaGamma Vk Wk wk ν ind.mu lr * (max 0 wk) ^ (ν - 1)) • Wk) := by
  dsimp only
  rw [congaEpochStep_logit, congaStep_def, congaDirection_eq_max_rpow_of_one_lt _ _ _ _ hν]

/-- When the activated state violates the constraint (`0 < w (act ind.logit)`), `congaEpochStep`
applies the penalized gradient direction
`-Vk + (congaGamma Vk Wk wk ν ind.mu lr * wk ^ (ν - 1)) • Wk` for every real exponent `ν`. -/
theorem congaEpochStep_logit_of_pos {gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {w : EuclideanSpace ℝ ι → ℝ} {βv βw ν lr : ℝ}
    {act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ind : CongaIndividual ι}
    (hw : 0 < w (act ind.logit)) :
    let xk := act ind.logit; let wk := w xk
    let Vk := emaStep βv ind.emaVal (gv xk); let Wk := emaStep βw ind.emaConstr (gw xk)
    (congaEpochStep gv gw w βv βw ν lr act ind).logit =
      ind.logit - lr • (-Vk + (congaGamma Vk Wk wk ν ind.mu lr * wk ^ (ν - 1)) • Wk) := by
  dsimp only
  rw [congaEpochStep_logit, congaStep_def, congaDirection_of_pos hw]

/-- When the activated state is feasible (`w (act ind.logit) ≤ 0`), `congaEpochStep` performs pure
smoothed objective ascent `ind.logit + lr • Vk`. -/
theorem congaEpochStep_logit_of_nonpos {gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {w : EuclideanSpace ℝ ι → ℝ} {βv βw ν lr : ℝ}
    {act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ind : CongaIndividual ι}
    (hw : w (act ind.logit) ≤ 0) :
    (congaEpochStep gv gw w βv βw ν lr act ind).logit =
      ind.logit + lr • emaStep βv ind.emaVal (gv (act ind.logit)) := by
  rw [congaEpochStep_logit, congaStep_of_nonpos hw]

/-- Unsmoothed specialization (`βv = 0`, `βw = 0`): the EMA accumulators collapse directly to the
raw gradients `gv (act ind.logit)` and `gw (act ind.logit)`. -/
theorem congaEpochStep_zero_ema (gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → ℝ) (ν lr : ℝ)
    (act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ind : CongaIndividual ι) :
    congaEpochStep gv gw w 0 0 ν lr act ind =
      let xk := act ind.logit
      { logit := congaStep (gv xk) (gw xk) ind.logit (w xk) ν ind.mu lr
        emaVal := gv xk, emaConstr := gw xk, mu := ind.mu } := by
  ext : 1 <;> simp [emaStep_zero]

end EpochDynamics

section EpochRollout

/-- Multi-epoch rollout iterating a single-epoch transition `step` for a given number of epochs
starting from individual state `ind`. -/
def congaRunEpochs {ι : Type*} (step : CongaIndividual ι → CongaIndividual ι) :
    ℕ → CongaIndividual ι → CongaIndividual ι
  | 0, ind => ind
  | k + 1, ind => step (congaRunEpochs step k ind)

@[simp, grind =] theorem congaRunEpochs_zero {ι : Type*}
    (step : CongaIndividual ι → CongaIndividual ι) (ind : CongaIndividual ι) :
    congaRunEpochs step 0 ind = ind := rfl

@[simp, grind =] theorem congaRunEpochs_succ {ι : Type*}
    (step : CongaIndividual ι → CongaIndividual ι) (k : ℕ) (ind : CongaIndividual ι) :
    congaRunEpochs step (k + 1) ind = step (congaRunEpochs step k ind) := rfl

/-- Semigroup composition law for multi-epoch rollouts: running `a + b` epochs equals running `b`
epochs followed by `a` additional epochs. -/
theorem congaRunEpochs_add {ι : Type*} (step : CongaIndividual ι → CongaIndividual ι)
    (a b : ℕ) (ind : CongaIndividual ι) :
    congaRunEpochs step (a + b) ind = congaRunEpochs step a (congaRunEpochs step b ind) := by
  induction a with
  | zero => simp
  | succ k ih => simp [Nat.succ_add, ih]

/-- Any epoch transition preserving `mu` at each single step preserves `mu` over arbitrary
multi-epoch horizons. -/
theorem congaRunEpochs_mu_of_forall {ι : Type*} {step : CongaIndividual ι → CongaIndividual ι}
    (hmu : ∀ x, (step x).mu = x.mu) (epochs : ℕ) (ind : CongaIndividual ι) :
    (congaRunEpochs step epochs ind).mu = ind.mu := by
  induction epochs with
  | zero => rfl
  | succ k ih => rw [congaRunEpochs_succ, hmu, ih]

/-- Within a single generation, `congaRunEpochs` under `congaEpochStep` leaves the individual's
hyperparameter `mu` invariant across all epochs. -/
@[simp, grind =] theorem congaRunEpochs_congaEpochStep_mu {ι : Type*} [Fintype ι]
    (gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → ℝ) (βv βw ν lr : ℝ)
    (act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (epochs : ℕ) (ind : CongaIndividual ι) :
    (congaRunEpochs (congaEpochStep gv gw w βv βw ν lr act) epochs ind).mu = ind.mu :=
  congaRunEpochs_mu_of_forall (congaEpochStep_mu gv gw w βv βw ν lr act) epochs ind

/-- Within a single generation, `congaRunEpochs` under `congaEpochStepEps` leaves the individual's
hyperparameter `mu` invariant across all epochs. -/
@[simp, grind =] theorem congaRunEpochs_congaEpochStepEps_mu {ι : Type*} [Fintype ι]
    (gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → ℝ) (βv βw ν lr : ℝ)
    (act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (eps : ℝ)
    (epochs : ℕ) (ind : CongaIndividual ι) :
    (congaRunEpochs (congaEpochStepEps gv gw w βv βw ν lr act eps) epochs ind).mu = ind.mu :=
  congaRunEpochs_mu_of_forall (congaEpochStepEps_mu gv gw w βv βw ν lr act eps) epochs ind

/-- Along a `congaEpochStep` rollout, the smoothed value-gradient state `emaVal` at epoch `K`
equals `emaSeq` driven by the evaluated value gradients along the trajectory. -/
theorem congaRunEpochs_emaVal_eq_emaSeq {ι : Type*} [Fintype ι]
    (gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → ℝ) (βv βw ν lr : ℝ)
    (act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ind : CongaIndividual ι) (K : ℕ) :
    let step := congaEpochStep gv gw w βv βw ν lr act
    (congaRunEpochs step K ind).emaVal =
      emaSeq βv ind.emaVal (fun j ↦ gv (act (congaRunEpochs step j ind).logit)) K := by
  dsimp only
  induction K with
  | zero => rfl
  | succ k ih => rw [congaRunEpochs_succ, congaEpochStep_emaVal, ih, emaSeq_succ]

/-- Along a `congaEpochStep` rollout, the smoothed constraint-gradient state `emaConstr` at epoch
`K` equals `emaSeq` driven by the evaluated constraint gradients along the trajectory. -/
theorem congaRunEpochs_emaConstr_eq_emaSeq {ι : Type*} [Fintype ι]
    (gv gw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → ℝ) (βv βw ν lr : ℝ)
    (act : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ind : CongaIndividual ι) (K : ℕ) :
    let step := congaEpochStep gv gw w βv βw ν lr act
    (congaRunEpochs step K ind).emaConstr =
      emaSeq βw ind.emaConstr (fun j ↦ gw (act (congaRunEpochs step j ind).logit)) K := by
  dsimp only
  induction K with
  | zero => rfl
  | succ k ih => rw [congaRunEpochs_succ, congaEpochStep_emaConstr, ih, emaSeq_succ]

end EpochRollout

/-! ### 3. Population Selection, Proportional `μ`-Range Expansion, and Directed Evolution -/

section PopulationSelection

/-- Top-`k` elitist selection on finite sets: for every finite set `S : Finset α`, real-valued
fitness function `score : α → ℝ`, and `k ≤ S.card`, there exists an elite subset `E ⊆ S` of
cardinality `k` whose members dominate every unselected element `b ∈ S \ E`. -/
theorem exists_topK_subset {α : Type*} [DecidableEq α] (S : Finset α) (score : α → ℝ)
    {k : ℕ} (hk : k ≤ S.card) :
    ∃ E : Finset α, E ⊆ S ∧ E.card = k ∧ ∀ a ∈ E, ∀ b ∈ S \ E, score b ≤ score a := by
  induction k with
  | zero =>
    exact ⟨∅, Finset.empty_subset S, Finset.card_empty, fun _ ha ↦ False.elim (by simp at ha)⟩
  | succ n ih =>
    obtain ⟨E₀, hE₀_sub, hE₀_card, hE₀_dom⟩ := ih (Nat.le_of_succ_le hk)
    have hrem_pos : 0 < (S \ E₀).card := by
      rw [Finset.card_sdiff_of_subset hE₀_sub, hE₀_card]; omega
    obtain ⟨x, hx_mem, hx_max⟩ :=
      Finset.exists_max_image (S \ E₀) score (Finset.card_pos.mp hrem_pos)
    obtain ⟨hxS, hx_not_E₀⟩ := Finset.mem_sdiff.mp hx_mem
    refine ⟨insert x E₀, Finset.insert_subset hxS hE₀_sub, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hx_not_E₀, hE₀_card]
    · intro a ha b hb
      obtain ⟨hbS, hb_not_ins⟩ := Finset.mem_sdiff.mp hb
      have hb_sdiff : b ∈ S \ E₀ :=
        Finset.mem_sdiff.mpr ⟨hbS, fun hbE₀ ↦ hb_not_ins (Finset.mem_insert_of_mem hbE₀)⟩
      rcases Finset.mem_insert.mp ha with rfl | haE₀
      · exact hx_max b hb_sdiff
      · exact hE₀_dom a haE₀ b hb_sdiff

/-- Top-20% elite count `max 1 (m / 5)` for a population of size `m`, guaranteeing at least one
selected elite individual for every positive population size. -/
def topTwentyPercentCount (m : ℕ) : ℕ := max 1 (m / 5)

theorem topTwentyPercentCount_def (m : ℕ) : topTwentyPercentCount m = max 1 (m / 5) := rfl

/-- `topTwentyPercentCount m` is always at least `1`. -/
@[simp, grind .] theorem one_le_topTwentyPercentCount (m : ℕ) : 1 ≤ topTwentyPercentCount m :=
  le_max_left 1 (m / 5)

/-- `topTwentyPercentCount m` is strictly positive for all `m`. -/
@[simp, grind .] theorem topTwentyPercentCount_pos (m : ℕ) : 0 < topTwentyPercentCount m :=
  one_le_topTwentyPercentCount m

/-- Whenever `1 ≤ m`, `topTwentyPercentCount m` does not exceed the population size `m`. -/
theorem topTwentyPercentCount_le_self {m : ℕ} (hm : 1 ≤ m) : topTwentyPercentCount m ≤ m := by
  rw [topTwentyPercentCount_def]; exact max_le hm (Nat.div_le_self m 5)

/-- For any population of size `5 ≤ m`, `topTwentyPercentCount m` equals `m / 5` exactly. -/
theorem topTwentyPercentCount_of_five_le {m : ℕ} (hm : 5 ≤ m) :
    topTwentyPercentCount m = m / 5 := by
  rw [topTwentyPercentCount_def]; omega

/-- Top-20% elitist selection on any nonempty finite population `S`: there exists a nonempty elite
subset `E ⊆ S` of cardinality `topTwentyPercentCount S.card` dominating `S \ E` under `score`. -/
theorem exists_topTwentyPercent_subset {α : Type*} [DecidableEq α] {S : Finset α} (score : α → ℝ)
    (hS : S.Nonempty) :
    ∃ E : Finset α, E ⊆ S ∧ E.Nonempty ∧ E.card = topTwentyPercentCount S.card ∧
      ∀ a ∈ E, ∀ b ∈ S \ E, score b ≤ score a := by
  have hm : 1 ≤ S.card := Finset.one_le_card.mpr hS
  obtain ⟨E, hE_sub, hE_card, hE_dom⟩ :=
    exists_topK_subset S score (topTwentyPercentCount_le_self hm)
  exact ⟨E, hE_sub, Finset.card_pos.mp (hE_card ▸ topTwentyPercentCount_pos S.card), hE_card,
    hE_dom⟩

/-- Multi-agent feasible-best dominance on finite candidate pools (`Finset` form): if `S₁ ⊆ S₂` and
`S₁` contains at least one feasible candidate (`w x ≤ 0`), then `S₂` also contains a feasible
candidate and the maximum of `v` over feasible candidates of `S₁` is at most that of `S₂`. -/
theorem sup'_feasible_le_of_subset {α : Type*} {S₁ S₂ : Finset α} (v w : α → ℝ)
    [DecidablePred fun x ↦ w x ≤ 0] (hsub : S₁ ⊆ S₂)
    (h₁ : (S₁.filter fun x ↦ w x ≤ 0).Nonempty) :
    have h₂ : (S₂.filter fun x ↦ w x ≤ 0).Nonempty :=
      h₁.mono (Finset.filter_subset_filter _ hsub)
    (S₁.filter fun x ↦ w x ≤ 0).sup' h₁ v ≤ (S₂.filter fun x ↦ w x ≤ 0).sup' h₂ v :=
  Finset.sup'_le h₁ v fun _ hx ↦ Finset.le_sup' v (Finset.filter_subset_filter _ hsub hx)

/-- Multi-agent feasible-best dominance on sets (`sSup` form): if `S₁ ⊆ S₂`, the feasible pool
`S₂ ∩ allowedRegion w` is finite, and `S₁ ∩ allowedRegion w` is nonempty, then
`sSup (v '' (S₁ ∩ allowedRegion w)) ≤ sSup (v '' (S₂ ∩ allowedRegion w))`. -/
theorem sSup_image_allowedRegion_le_of_subset {α : Type*} {S₁ S₂ : Set α} (v w : α → ℝ)
    (hsub : S₁ ⊆ S₂) (hfin₂ : (S₂ ∩ allowedRegion w).Finite)
    (hne₁ : (S₁ ∩ allowedRegion w).Nonempty) :
    sSup (v '' (S₁ ∩ allowedRegion w)) ≤ sSup (v '' (S₂ ∩ allowedRegion w)) :=
  csSup_le_csSup (hfin₂.image v).bddAbove (hne₁.image v)
    (Set.image_mono (Set.inter_subset_inter_left (allowedRegion w) hsub))

/-- Attained feasible-best dominance on sets: if `S₁ ⊆ S₂`, `S₂ ∩ allowedRegion w` is finite, and
`S₁ ∩ allowedRegion w` is nonempty, then both feasible pools attain global maximizers `x₁` and `x₂`
of `v` satisfying `v x₁ ≤ v x₂`. -/
theorem exists_isMaxOn_allowedRegion_le_of_subset {α : Type*} {S₁ S₂ : Set α} (v w : α → ℝ)
    (hsub : S₁ ⊆ S₂) (hfin₂ : (S₂ ∩ allowedRegion w).Finite)
    (hne₁ : (S₁ ∩ allowedRegion w).Nonempty) :
    ∃ x₁ ∈ S₁ ∩ allowedRegion w, ∃ x₂ ∈ S₂ ∩ allowedRegion w,
      IsMaxOn v (S₁ ∩ allowedRegion w) x₁ ∧ IsMaxOn v (S₂ ∩ allowedRegion w) x₂ ∧ v x₁ ≤ v x₂ := by
  have hinter_sub : S₁ ∩ allowedRegion w ⊆ S₂ ∩ allowedRegion w :=
    Set.inter_subset_inter_left (allowedRegion w) hsub
  obtain ⟨x₁, hx₁, hmax₁⟩ :=
    Set.exists_max_image (S₁ ∩ allowedRegion w) v (hfin₂.subset hinter_sub) hne₁
  obtain ⟨x₂, hx₂, hmax₂⟩ :=
    Set.exists_max_image (S₂ ∩ allowedRegion w) v hfin₂ (hne₁.mono hinter_sub)
  exact ⟨x₁, hx₁, x₂, hx₂, hmax₁, hmax₂, hmax₂ x₁ (hinter_sub hx₁)⟩

end PopulationSelection

section EliteMuRange

/-- Minimum hyperparameter value `μ_min` attained across a nonempty elite subset `E`. -/
def eliteMuMin {α : Type*} (E : Finset α) (hE : E.Nonempty) (μ : α → ℝ) : ℝ := E.inf' hE μ

theorem eliteMuMin_def {α : Type*} (E : Finset α) (hE : E.Nonempty) (μ : α → ℝ) :
    eliteMuMin E hE μ = E.inf' hE μ := rfl

/-- Maximum hyperparameter value `μ_max` attained across a nonempty elite subset `E`. -/
def eliteMuMax {α : Type*} (E : Finset α) (hE : E.Nonempty) (μ : α → ℝ) : ℝ := E.sup' hE μ

theorem eliteMuMax_def {α : Type*} (E : Finset α) (hE : E.Nonempty) (μ : α → ℝ) :
    eliteMuMax E hE μ = E.sup' hE μ := rfl

/-- Every elite member `a ∈ E` satisfies `eliteMuMin E hE μ ≤ μ a`. -/
theorem eliteMuMin_le {α : Type*} (E : Finset α) (hE : E.Nonempty) (μ : α → ℝ)
    {a : α} (ha : a ∈ E) : eliteMuMin E hE μ ≤ μ a :=
  Finset.inf'_le μ ha

/-- Every elite member `a ∈ E` satisfies `μ a ≤ eliteMuMax E hE μ`. -/
theorem le_eliteMuMax {α : Type*} (E : Finset α) (hE : E.Nonempty) (μ : α → ℝ)
    {a : α} (ha : a ∈ E) : μ a ≤ eliteMuMax E hE μ :=
  Finset.le_sup' μ ha

/-- On any nonempty elite set `E`, `eliteMuMin E hE μ ≤ eliteMuMax E hE μ`. -/
theorem eliteMuMin_le_eliteMuMax {α : Type*} (E : Finset α) (hE : E.Nonempty) (μ : α → ℝ) :
    eliteMuMin E hE μ ≤ eliteMuMax E hE μ := by
  have ⟨a, ha⟩ := hE
  exact (eliteMuMin_le E hE μ ha).trans (le_eliteMuMax E hE μ ha)

/-- Every elite member's `μ` value belongs to `[eliteMuMin E hE μ, eliteMuMax E hE μ]`. -/
theorem mem_Icc_eliteMuMin_eliteMuMax {α : Type*} (E : Finset α) (hE : E.Nonempty) (μ : α → ℝ)
    {a : α} (ha : a ∈ E) : μ a ∈ Set.Icc (eliteMuMin E hE μ) (eliteMuMax E hE μ) :=
  ⟨eliteMuMin_le E hE μ ha, le_eliteMuMax E hE μ ha⟩

/-- `eliteMuMin E hE μ` is attained by at least one member of `E`. -/
theorem exists_mem_eq_eliteMuMin {α : Type*} (E : Finset α) (hE : E.Nonempty) (μ : α → ℝ) :
    ∃ a ∈ E, μ a = eliteMuMin E hE μ := by
  obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_inf' hE μ
  exact ⟨a, ha, heq.symm⟩

/-- `eliteMuMax E hE μ` is attained by at least one member of `E`. -/
theorem exists_mem_eq_eliteMuMax {α : Type*} (E : Finset α) (hE : E.Nonempty) (μ : α → ℝ) :
    ∃ a ∈ E, μ a = eliteMuMax E hE μ := by
  obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_sup' hE μ
  exact ⟨a, ha, heq.symm⟩

/-- If every elite member has nonnegative `μ`, then `0 ≤ eliteMuMin E hE μ`. -/
theorem eliteMuMin_nonneg {α : Type*} (E : Finset α) (hE : E.Nonempty) (μ : α → ℝ)
    (hμ : ∀ a ∈ E, 0 ≤ μ a) : 0 ≤ eliteMuMin E hE μ := by
  obtain ⟨a, ha, heq⟩ := exists_mem_eq_eliteMuMin E hE μ
  exact heq ▸ hμ a ha

/-- If every elite member has strictly positive `μ`, then `0 < eliteMuMin E hE μ`. -/
theorem eliteMuMin_pos {α : Type*} (E : Finset α) (hE : E.Nonempty) (μ : α → ℝ)
    (hμ : ∀ a ∈ E, 0 < μ a) : 0 < eliteMuMin E hE μ := by
  obtain ⟨a, ha, heq⟩ := exists_mem_eq_eliteMuMin E hE μ
  exact heq ▸ hμ a ha

/-- Proportionally expanded lower bound `μMin / frac` for the next-generation `μ` distribution. -/
noncomputable def expandedMuLower (μMin frac : ℝ) : ℝ := μMin / frac

theorem expandedMuLower_def (μMin frac : ℝ) : expandedMuLower μMin frac = μMin / frac := rfl

/-- Proportionally expanded upper bound `μMax * frac` for the next-generation `μ` distribution. -/
def expandedMuUpper (μMax frac : ℝ) : ℝ := μMax * frac

theorem expandedMuUpper_def (μMax frac : ℝ) : expandedMuUpper μMax frac = μMax * frac := rfl

/-- Proportionally expanded next-generation `μ` interval
`[expandedMuLower μMin frac, expandedMuUpper μMax frac] = [μMin / frac, μMax * frac]`. -/
noncomputable def expandedMuInterval (μMin μMax frac : ℝ) : Set ℝ :=
  Set.Icc (expandedMuLower μMin frac) (expandedMuUpper μMax frac)

theorem expandedMuInterval_def (μMin μMax frac : ℝ) :
    expandedMuInterval μMin μMax frac =
      Set.Icc (expandedMuLower μMin frac) (expandedMuUpper μMax frac) := rfl

@[simp, grind =] theorem mem_expandedMuInterval_iff {μMin μMax frac x : ℝ} :
    x ∈ expandedMuInterval μMin μMax frac ↔
      expandedMuLower μMin frac ≤ x ∧ x ≤ expandedMuUpper μMax frac := Iff.rfl

@[simp, grind =] theorem expandedMuLower_one (μMin : ℝ) : expandedMuLower μMin 1 = μMin :=
  div_one μMin

@[simp, grind =] theorem expandedMuUpper_one (μMax : ℝ) : expandedMuUpper μMax 1 = μMax :=
  mul_one μMax

@[simp, grind =] theorem expandedMuInterval_one (μMin μMax : ℝ) :
    expandedMuInterval μMin μMax 1 = Set.Icc μMin μMax := by
  rw [expandedMuInterval_def, expandedMuLower_one, expandedMuUpper_one]

/-- When `0 < μMin` and `0 < frac`, the expanded lower endpoint `μMin / frac` remains strictly
positive. -/
theorem expandedMuLower_pos {μMin frac : ℝ} (hμ : 0 < μMin) (hfrac : 0 < frac) :
    0 < expandedMuLower μMin frac := div_pos hμ hfrac

/-- When `0 ≤ μMin` and `0 < frac`, the expanded lower endpoint `μMin / frac` is nonnegative. -/
theorem expandedMuLower_nonneg {μMin frac : ℝ} (hμ : 0 ≤ μMin) (hfrac : 0 < frac) :
    0 ≤ expandedMuLower μMin frac := div_nonneg hμ hfrac.le

/-- When `0 ≤ μMin` and `1 ≤ frac`, proportional division moves the lower endpoint downward:
`expandedMuLower μMin frac ≤ μMin`. -/
theorem expandedMuLower_le_self {μMin frac : ℝ} (hμ : 0 ≤ μMin) (hfrac : 1 ≤ frac) :
    expandedMuLower μMin frac ≤ μMin := div_le_self hμ hfrac

/-- When `0 ≤ μMax` and `1 ≤ frac`, proportional multiplication moves the upper endpoint upward:
`μMax ≤ expandedMuUpper μMax frac`. -/
theorem self_le_expandedMuUpper {μMax frac : ℝ} (hμ : 0 ≤ μMax) (hfrac : 1 ≤ frac) :
    μMax ≤ expandedMuUpper μMax frac := le_mul_of_one_le_right hμ hfrac

/-- When `0 ≤ μMin` and `1 ≤ frac`, `[μMin, μMax]` is contained in the proportionally expanded
interval `expandedMuInterval μMin μMax frac`. -/
theorem Icc_subset_expandedMuInterval {μMin μMax frac : ℝ}
    (hμMin : 0 ≤ μMin) (hfrac : 1 ≤ frac) :
    Set.Icc μMin μMax ⊆ expandedMuInterval μMin μMax frac := by
  rintro x ⟨hx₁, hx₂⟩
  have hμMax : 0 ≤ μMax := hμMin.trans (hx₁.trans hx₂)
  exact ⟨(expandedMuLower_le_self hμMin hfrac).trans hx₁,
    hx₂.trans (self_le_expandedMuUpper hμMax hfrac)⟩

/-- When `0 ≤ μMin`, `μMin ≤ μMax`, and `1 ≤ frac`, `expandedMuInterval μMin μMax frac` is
nonempty. -/
theorem expandedMuInterval_nonempty {μMin μMax frac : ℝ}
    (hμMin : 0 ≤ μMin) (hle : μMin ≤ μMax) (hfrac : 1 ≤ frac) :
    (expandedMuInterval μMin μMax frac).Nonempty :=
  ⟨μMin, Icc_subset_expandedMuInterval hμMin hfrac ⟨le_rfl, hle⟩⟩

/-- Every elite member `a ∈ E` in a population with nonnegative `μ` values lies in the
proportionally expanded next-generation `μ` interval for any expansion factor `1 ≤ frac`. -/
theorem elite_mem_expandedMuInterval {α : Type*} {E : Finset α} (hE : E.Nonempty)
    {μ : α → ℝ} {frac : ℝ} (hμ : ∀ a ∈ E, 0 ≤ μ a) (hfrac : 1 ≤ frac) {a : α} (ha : a ∈ E) :
    μ a ∈ expandedMuInterval (eliteMuMin E hE μ) (eliteMuMax E hE μ) frac :=
  Icc_subset_expandedMuInterval (eliteMuMin_nonneg E hE μ hμ) hfrac
    (mem_Icc_eliteMuMin_eliteMuMax E hE μ ha)

/-- Strict lower-endpoint expansion: when `0 < μMin` and `1 < frac`,
`expandedMuLower μMin frac < μMin`. -/
theorem expandedMuLower_lt_self {μMin frac : ℝ} (hμ : 0 < μMin) (hfrac : 1 < frac) :
    expandedMuLower μMin frac < μMin := div_lt_self hμ hfrac

/-- Strict upper-endpoint expansion: when `0 < μMax` and `1 < frac`,
`μMax < expandedMuUpper μMax frac`. -/
theorem self_lt_expandedMuUpper {μMax frac : ℝ} (hμ : 0 < μMax) (hfrac : 1 < frac) :
    μMax < expandedMuUpper μMax frac := lt_mul_of_one_lt_right hμ hfrac

/-- Strict interval expansion: when `0 < μMin`, `μMin ≤ μMax`, and `1 < frac`, `[μMin, μMax]` is a
strict subset of `expandedMuInterval μMin μMax frac`. -/
theorem Icc_ssubset_expandedMuInterval {μMin μMax frac : ℝ}
    (hμMin : 0 < μMin) (hle : μMin ≤ μMax) (hfrac : 1 < frac) :
    Set.Icc μMin μMax ⊂ expandedMuInterval μMin μMax frac := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨Icc_subset_expandedMuInterval hμMin.le hfrac.le, ?_⟩
  intro heq
  have hlt_low : expandedMuLower μMin frac < μMin := expandedMuLower_lt_self hμMin hfrac
  have hlt_up : μMax < expandedMuUpper μMax frac :=
    self_lt_expandedMuUpper (hμMin.trans_le hle) hfrac
  have hmem : expandedMuUpper μMax frac ∈ expandedMuInterval μMin μMax frac :=
    ⟨hlt_low.le.trans (hle.trans hlt_up.le), le_rfl⟩
  rw [← heq] at hmem
  exact hlt_up.not_ge hmem.2

end EliteMuRange

section MultiGenerationEvolution

/-- Multi-generation CONGA evolutionary outer loop over agent index type `J`: generation `0`
initializes the population with `initPop`, and generation `g + 1` applies `selectAndResample g` to
the post-epoch population produced by running `epochs` steps of `epochStep` on each individual of
generation `g`. -/
def congaEvolution {ι J : Type*} (epochStep : CongaIndividual ι → CongaIndividual ι) (epochs : ℕ)
    (selectAndResample : ℕ → (J → CongaIndividual ι) → (J → CongaIndividual ι))
    (initPop : J → CongaIndividual ι) : ℕ → J → CongaIndividual ι
  | 0 => initPop
  | g + 1 =>
    selectAndResample g
      (fun j ↦ congaRunEpochs epochStep epochs
        (congaEvolution epochStep epochs selectAndResample initPop g j))

/-- Post-epoch population at the end of generation `g`, obtained by running `epochs` steps of
`epochStep` on every individual of `congaEvolution ... g`. -/
def congaTrainedPop {ι J : Type*} (epochStep : CongaIndividual ι → CongaIndividual ι) (epochs : ℕ)
    (selectAndResample : ℕ → (J → CongaIndividual ι) → (J → CongaIndividual ι))
    (initPop : J → CongaIndividual ι) (g : ℕ) (j : J) : CongaIndividual ι :=
  congaRunEpochs epochStep epochs
    (congaEvolution epochStep epochs selectAndResample initPop g j)

@[simp, grind =] theorem congaEvolution_zero {ι J : Type*}
    (epochStep : CongaIndividual ι → CongaIndividual ι) (epochs : ℕ)
    (selectAndResample : ℕ → (J → CongaIndividual ι) → (J → CongaIndividual ι))
    (initPop : J → CongaIndividual ι) :
    congaEvolution epochStep epochs selectAndResample initPop 0 = initPop := rfl

@[simp, grind =] theorem congaEvolution_succ {ι J : Type*}
    (epochStep : CongaIndividual ι → CongaIndividual ι) (epochs : ℕ)
    (selectAndResample : ℕ → (J → CongaIndividual ι) → (J → CongaIndividual ι))
    (initPop : J → CongaIndividual ι) (g : ℕ) :
    congaEvolution epochStep epochs selectAndResample initPop (g + 1) =
      selectAndResample g (congaTrainedPop epochStep epochs selectAndResample initPop g) := rfl

theorem congaTrainedPop_def {ι J : Type*} (epochStep : CongaIndividual ι → CongaIndividual ι)
    (epochs : ℕ) (selectAndResample : ℕ → (J → CongaIndividual ι) → (J → CongaIndividual ι))
    (initPop : J → CongaIndividual ι) (g : ℕ) (j : J) :
    congaTrainedPop epochStep epochs selectAndResample initPop g j =
      congaRunEpochs epochStep epochs
        (congaEvolution epochStep epochs selectAndResample initPop g j) := rfl

/-- Generation-`0` rollout identity: at `g = 0` (single-generation mode), `congaTrainedPop` runs
`congaRunEpochs epochStep epochs` independently on each initial agent `initPop j` without invoking
selection. -/
@[simp, grind =] theorem congaTrainedPop_zero {ι J : Type*}
    (epochStep : CongaIndividual ι → CongaIndividual ι) (epochs : ℕ)
    (selectAndResample : ℕ → (J → CongaIndividual ι) → (J → CongaIndividual ι))
    (initPop : J → CongaIndividual ι) (j : J) :
    congaTrainedPop epochStep epochs selectAndResample initPop 0 j =
      congaRunEpochs epochStep epochs (initPop j) := rfl

/-- Unconditional monotonicity of the cumulative feasible best across generations: on a finite
agent set `J`, if generation `0` evaluates at least one feasible candidate, then the supremum of `v`
over all feasible decoded individuals encountered up to generation `G` is `Monotone` in `G`. -/
theorem sSup_cumulative_congaTrainedPop_mono {ι J : Type*} [Finite J]
    (epochStep : CongaIndividual ι → CongaIndividual ι) (epochs : ℕ)
    (selectAndResample : ℕ → (J → CongaIndividual ι) → (J → CongaIndividual ι))
    (initPop : J → CongaIndividual ι) (decode : CongaIndividual ι → EuclideanSpace ℝ ι)
    (v w : EuclideanSpace ℝ ι → ℝ)
    (hne₀ : (Set.range (fun j ↦
      decode (congaTrainedPop epochStep epochs selectAndResample initPop 0 j)) ∩
        allowedRegion w).Nonempty) :
    Monotone (fun G : ℕ ↦ sSup (v ''
      ((⋃ g ∈ Set.Iic G, Set.range (fun j ↦
        decode (congaTrainedPop epochStep epochs selectAndResample initPop g j))) ∩
        allowedRegion w))) := by
  intro G₁ G₂ hG
  let genSet : ℕ → Set (EuclideanSpace ℝ ι) := fun g ↦
    Set.range (fun j ↦ decode (congaTrainedPop epochStep epochs selectAndResample initPop g j))
  let pool : ℕ → Set (EuclideanSpace ℝ ι) := fun G ↦ ⋃ g ∈ Set.Iic G, genSet g
  have hsub : pool G₁ ⊆ pool G₂ :=
    Set.biUnion_mono (Set.Iic_subset_Iic.mpr hG) fun _ _ ↦ Subset.rfl
  have hfin₂ : (pool G₂ ∩ allowedRegion w).Finite :=
    ((Set.finite_Iic G₂).biUnion fun g _ ↦ Set.finite_range _).inter_of_left (allowedRegion w)
  have hsub₀ : genSet 0 ⊆ pool G₁ :=
    Set.subset_biUnion_of_mem (u := genSet) (Set.mem_Iic.mpr (Nat.zero_le G₁))
  exact sSup_image_allowedRegion_le_of_subset v w hsub hfin₂
    (hne₀.mono (Set.inter_subset_inter_left _ hsub₀))

/-- One-step elitist selection retention: if `selectAndResample g` retains in generation `g + 1`
an elite survivor `jStar` maximizing `v ∘ decode` over the feasible individuals of
`P = congaTrainedPop ... g`, then every feasible score attained in `P` is dominated by a feasible
individual of `congaEvolution ... (g + 1)`. -/
theorem elitist_selection_retains_feasible_max {ι J : Type*}
    (epochStep : CongaIndividual ι → CongaIndividual ι) (epochs : ℕ)
    (selectAndResample : ℕ → (J → CongaIndividual ι) → (J → CongaIndividual ι))
    (initPop : J → CongaIndividual ι) (decode : CongaIndividual ι → EuclideanSpace ℝ ι)
    (v w : EuclideanSpace ℝ ι → ℝ) {g : ℕ} {jStar jNext : J}
    (hfeasStar : decode (congaTrainedPop epochStep epochs selectAndResample initPop g jStar) ∈
      allowedRegion w)
    (hmaxStar : IsMaxOn (fun j ↦ v (decode
        (congaTrainedPop epochStep epochs selectAndResample initPop g j)))
      {j | decode (congaTrainedPop epochStep epochs selectAndResample initPop g j) ∈
        allowedRegion w} jStar)
    (hretain : congaEvolution epochStep epochs selectAndResample initPop (g + 1) jNext =
      congaTrainedPop epochStep epochs selectAndResample initPop g jStar)
    {j : J}
    (hj : decode (congaTrainedPop epochStep epochs selectAndResample initPop g j) ∈
      allowedRegion w) :
    decode (congaEvolution epochStep epochs selectAndResample initPop (g + 1) jNext) ∈
      allowedRegion w ∧
      v (decode (congaTrainedPop epochStep epochs selectAndResample initPop g j)) ≤
        v (decode (congaEvolution epochStep epochs selectAndResample initPop (g + 1) jNext)) := by
  rw [hretain]; exact ⟨hfeasStar, hmaxStar hj⟩

/-- Multi-generation elitist monotonicity along `congaEvolution`: if each generation step preserves
or improves feasible decoded objective values, then for all `g₁ ≤ g₂` every feasible individual at
generation `g₁` is dominated by a feasible individual at generation `g₂`. -/
theorem congaEvolution_feasible_mono_of_step_retains {ι J : Type*}
    {pop : ℕ → J → CongaIndividual ι} {decode : CongaIndividual ι → EuclideanSpace ℝ ι}
    {v w : EuclideanSpace ℝ ι → ℝ}
    (hstep : ∀ g j, decode (pop g j) ∈ allowedRegion w →
      ∃ j', decode (pop (g + 1) j') ∈ allowedRegion w ∧
        v (decode (pop g j)) ≤ v (decode (pop (g + 1) j')))
    {g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) {j₁ : J} (hj₁ : decode (pop g₁ j₁) ∈ allowedRegion w) :
    ∃ j₂ : J, decode (pop g₂ j₂) ∈ allowedRegion w ∧
      v (decode (pop g₁ j₁)) ≤ v (decode (pop g₂ j₂)) := by
  induction hg with
  | refl => exact ⟨j₁, hj₁, le_rfl⟩
  | step _ ih =>
    obtain ⟨jMid, hjMid_feas, hjMid_le⟩ := ih
    obtain ⟨j₂, hj₂_feas, hj₂_le⟩ := hstep _ jMid hjMid_feas
    exact ⟨j₂, hj₂_feas, hjMid_le.trans hj₂_le⟩

/-- On a finite agent set `J`, if generation `0` of `congaTrainedPop` contains at least one
feasible individual and each generation transition preserves or improves the best feasible score,
then the maximum feasible objective value across `congaTrainedPop` is `Monotone` in the generation
index `g`. -/
theorem monotone_sSup_feasible_congaTrainedPop {ι J : Type*} [Finite J]
    (epochStep : CongaIndividual ι → CongaIndividual ι) (epochs : ℕ)
    (selectAndResample : ℕ → (J → CongaIndividual ι) → (J → CongaIndividual ι))
    (initPop : J → CongaIndividual ι) (decode : CongaIndividual ι → EuclideanSpace ℝ ι)
    (v w : EuclideanSpace ℝ ι → ℝ)
    (hne₀ : (Set.range (fun j ↦ decode
      (congaTrainedPop epochStep epochs selectAndResample initPop 0 j)) ∩ allowedRegion w).Nonempty)
    (hstep : ∀ g j,
      decode (congaTrainedPop epochStep epochs selectAndResample initPop g j) ∈ allowedRegion w →
      ∃ j', decode (congaTrainedPop epochStep epochs selectAndResample initPop (g + 1) j') ∈
          allowedRegion w ∧
        v (decode (congaTrainedPop epochStep epochs selectAndResample initPop g j)) ≤
          v (decode (congaTrainedPop epochStep epochs selectAndResample initPop (g + 1) j'))) :
    Monotone (fun g ↦ sSup (v '' (Set.range (fun j ↦ decode
      (congaTrainedPop epochStep epochs selectAndResample initPop g j)) ∩ allowedRegion w))) := by
  let S : ℕ → Set (EuclideanSpace ℝ ι) := fun g ↦
    Set.range (fun j ↦ decode (congaTrainedPop epochStep epochs selectAndResample initPop g j)) ∩
      allowedRegion w
  have hfin : ∀ g, (S g).Finite := fun g ↦ (Set.finite_range _).inter_of_left (allowedRegion w)
  obtain ⟨_, ⟨⟨j₀, rfl⟩, hj₀_feas⟩⟩ := hne₀
  intro g₁ g₂ hg
  obtain ⟨j₁, hj₁_feas, _⟩ :=
    congaEvolution_feasible_mono_of_step_retains hstep (Nat.zero_le g₁) hj₀_feas
  refine csSup_le ⟨_, ⟨decode _, ⟨⟨j₁, rfl⟩, hj₁_feas⟩, rfl⟩⟩ ?_
  rintro _ ⟨x, ⟨⟨j, rfl⟩, hj_feas⟩, rfl⟩
  obtain ⟨j₂, hj₂_feas, hle⟩ := congaEvolution_feasible_mono_of_step_retains hstep hg hj_feas
  exact hle.trans (le_csSup (hfin g₂ |>.image v).bddAbove ⟨decode _, ⟨⟨j₂, rfl⟩, hj₂_feas⟩, rfl⟩)

end MultiGenerationEvolution

/-! ### 4. Concrete Non-Degenerate Intended-Domain Instantiation Witnesses -/

section ConcreteWitnesses

private lemma ext_fin2 {p q : EuclideanSpace ℝ (Fin 2)}
    (h0 : p.ofLp 0 = q.ofLp 0) (h1 : p.ofLp 1 = q.ofLp 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma inner_fin2_apply (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, q⟫_ℝ = p.ofLp 0 * q.ofLp 0 + p.ofLp 1 * q.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_fin2_apply (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2_apply, sq, sq]

private lemma hasGradientAt_valFin2_local (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt knapsackValFin2 (WithLp.toLp 2 ![3, 4]) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hzero :
      (fun h : EuclideanSpace ℝ (Fin 2) ↦
        knapsackValFin2 (x + h) - knapsackValFin2 x -
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
            (WithLp.toLp 2 ![3, 4])) h) = 0 := by
    ext h
    rw [knapsackValFin2_def, knapsackValFin2_def, InnerProductSpace.toDual_apply_apply,
      inner_fin2_apply]
    simp only [PiLp.add_apply, Pi.zero_apply]
    change 3 * (x.ofLp 0 + h.ofLp 0) + 4 * (x.ofLp 1 + h.ofLp 1) -
        (3 * x.ofLp 0 + 4 * x.ofLp 1) - (3 * h.ofLp 0 + 4 * h.ofLp 1) = 0
    ring
  rw [hzero]; exact Asymptotics.isLittleO_zero _ _

private lemma hasGradientAt_constrFin2_local (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt knapsackConstrFin2 (WithLp.toLp 2 ![2, 2]) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hzero :
      (fun h : EuclideanSpace ℝ (Fin 2) ↦
        knapsackConstrFin2 (x + h) - knapsackConstrFin2 x -
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
            (WithLp.toLp 2 ![2, 2])) h) = 0 := by
    ext h
    rw [knapsackConstrFin2_def, knapsackConstrFin2_def, InnerProductSpace.toDual_apply_apply,
      inner_fin2_apply]
    simp only [PiLp.add_apply, Pi.zero_apply]
    change 2 * (x.ofLp 0 + h.ofLp 0) + 2 * (x.ofLp 1 + h.ofLp 1) - 3 -
        (2 * x.ofLp 0 + 2 * x.ofLp 1 - 3) - (2 * h.ofLp 0 + 2 * h.ofLp 1) = 0
    ring
  rw [hzero]; exact Asymptotics.isLittleO_zero _ _

private lemma gradient_valFin2_local (x : EuclideanSpace ℝ (Fin 2)) :
    gradient knapsackValFin2 x = WithLp.toLp 2 ![3, 4] :=
  (hasGradientAt_valFin2_local x).gradient

private lemma gradient_constrFin2_local (x : EuclideanSpace ℝ (Fin 2)) :
    gradient knapsackConstrFin2 x = WithLp.toLp 2 ![2, 2] :=
  (hasGradientAt_constrFin2_local x).gradient

/-- Concrete `CongaIndividual (Fin 2)` instantiation on `knapsackValFin2` and `knapsackConstrFin2`
with EMA parameters `βv = 1 / 2`, `βw = 1 / 2`, exponent `ν = 2`, step size `lr = 1 / 10`, and
`mu = 1 / 2`: starting from the infeasible logit `![1 / 10, 1]` whose hard activation `(1, 1)` lies
in `forbiddenRegion knapsackConstrFin2`, one `congaEpochStep` transitions the logit to
`![-7 / 40, 31 / 40]`, whose hard activation `(0, 1)` is feasible and globally maximizes
`knapsackValFin2` over `binarySet (Fin 2) ∩ allowedRegion knapsackConstrFin2`. -/
theorem congaEpochStep_fin2_infeasible_to_optimal_witness :
    let ind₀ : CongaIndividual (Fin 2) :=
      { logit := WithLp.toLp 2 ![1 / 10, 1], emaVal := 0, emaConstr := 0, mu := 1 / 2 }
    let ind₁ := congaEpochStep (gradient knapsackValFin2) (gradient knapsackConstrFin2)
      knapsackConstrFin2 (1 / 2) (1 / 2) 2 (1 / 10) hardActivate ind₀
    hardActivate ind₀.logit ∈ binarySet (Fin 2) ∩ forbiddenRegion knapsackConstrFin2 ∧
      ind₁.logit = WithLp.toLp 2 ![-7 / 40, 31 / 40] ∧
      ind₁.mu = 1 / 2 ∧
      hardActivate ind₁.logit = boolToEuclidean ![false, true] ∧
      hardActivate ind₁.logit ∈ binarySet (Fin 2) ∩ allowedRegion knapsackConstrFin2 ∧
      IsMaxOn knapsackValFin2 (binarySet (Fin 2) ∩ allowedRegion knapsackConstrFin2)
        (hardActivate ind₁.logit) := by
  intro ind₀ ind₁
  have hx₀ : hardActivate ind₀.logit = WithLp.toLp 2 ![1, 1] := by
    refine ext_fin2 ?_ ?_
    · rw [hardActivate_ofLp]; change heaviside (1 / 10) = 1; exact heaviside_of_pos (by norm_num)
    · rw [hardActivate_ofLp]; change heaviside 1 = 1; exact heaviside_of_pos (by norm_num)
  have hw₀ : knapsackConstrFin2 (hardActivate ind₀.logit) = 1 := by
    rw [hx₀, knapsackConstrFin2_def]; norm_num
  have hV₀ : emaStep (1 / 2 : ℝ) ind₀.emaVal (gradient knapsackValFin2 (hardActivate ind₀.logit)) =
      WithLp.toLp 2 ![3 / 2, 2] := by
    rw [gradient_valFin2_local, emaStep_def]
    refine ext_fin2 ?_ ?_ <;>
      · simp only [ind₀, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; norm_num
  have hW₀ :
      emaStep (1 / 2 : ℝ) ind₀.emaConstr (gradient knapsackConstrFin2 (hardActivate ind₀.logit)) =
      WithLp.toLp 2 ![1, 1] := by
    rw [gradient_constrFin2_local, emaStep_def]
    refine ext_fin2 ?_ ?_ <;>
      · simp only [ind₀, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; norm_num
  have hγ₀ :
      congaGamma (WithLp.toLp 2 ![3 / 2, 2] : EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![1, 1]) 1 2 (1 / 2) (1 / 10) = 17 / 4 := by
    rw [congaGamma_def, congaGammaRaw_def, inner_fin2_apply, norm_sq_fin2_apply]; norm_num
  have hlogit₁ : ind₁.logit = WithLp.toLp 2 ![-7 / 40, 31 / 40] := by
    rw [show ind₁.logit = _ from congaEpochStep_logit _ _ _ _ _ _ _ _ ind₀, hV₀, hW₀, hw₀,
      congaStep_def, congaDirection_of_pos (by norm_num : (0 : ℝ) < 1)]
    change ind₀.logit - (1 / 10 : ℝ) • (-WithLp.toLp 2 ![3 / 2, 2] +
      (congaGamma (WithLp.toLp 2 ![3 / 2, 2]) (WithLp.toLp 2 ![1, 1]) 1 2 (1 / 2) (1 / 10) *
        (1 : ℝ) ^ ((2 : ℝ) - 1)) • WithLp.toLp 2 ![1, 1]) = _
    rw [hγ₀]
    refine ext_fin2 ?_ ?_ <;>
      · simp only [ind₀, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
          smul_eq_mul]
        norm_num
  have hx₁ : hardActivate ind₁.logit = boolToEuclidean ![false, true] := by
    rw [hlogit₁]
    refine ext_fin2 ?_ ?_
    · rw [hardActivate_ofLp, boolToEuclidean_ofLp]
      change heaviside (-7 / 40) = if false = true then 1 else 0
      rw [heaviside_of_nonpos (by norm_num)]; simp
    · rw [hardActivate_ofLp, boolToEuclidean_ofLp]
      change heaviside (31 / 40) = if true = true then 1 else 0
      rw [heaviside_of_pos (by norm_num)]; simp
  have hopt := knapsackFin2_large_gamma_allowed_min
  dsimp only at hopt
  refine ⟨⟨hardActivate_mem_binarySet _, ?_⟩, hlogit₁, rfl, hx₁, hx₁ ▸ hopt.1, hx₁ ▸ hopt.2.2⟩
  rw [mem_forbiddenRegion_iff, hw₀]; norm_num

/-- Concrete 5-agent population (`Fin 5 → CongaIndividual (Fin 2)`) with initial `mu` values drawn
from `[1 / 5, 4 / 5]` and distinct initial binary/logit configurations. -/
noncomputable def congaPopFin5 : Fin 5 → CongaIndividual (Fin 2)
  | 0 => { logit := WithLp.toLp 2 ![1 / 10, 1], emaVal := 0, emaConstr := 0, mu := 1 / 2 }
  | 1 => { logit := WithLp.toLp 2 ![1, -1], emaVal := 0, emaConstr := 0, mu := 1 / 5 }
  | 2 => { logit := WithLp.toLp 2 ![-1, -1], emaVal := 0, emaConstr := 0, mu := 3 / 10 }
  | 3 => { logit := WithLp.toLp 2 ![2, 2], emaVal := 0, emaConstr := 0, mu := 3 / 5 }
  | 4 => { logit := WithLp.toLp 2 ![-1 / 2, 1], emaVal := 0, emaConstr := 0, mu := 4 / 5 }

/-- Joint 5-agent directed-evolution witness on `congaPopFin5`:
1. `topTwentyPercentCount 5 = 1`, and the singleton elite set `{0}` after 1 epoch satisfies the
   top-20% dominance condition over `Finset.univ \ {0}`;
2. moving from agent `1` (feasible value `3`) to elite agent `0` in the 5-agent pool (optimal
   feasible value `4`) strictly increases the best feasible objective value;
3. across the optimal feasible elite pair `E = {0, 4}`, `eliteMuMin = 1 / 2`, `eliteMuMax = 4 / 5`,
   and proportional expansion with `frac = 3 / 2 > 1` yields `[1 / 3, 6 / 5]`, strictly containing
   `[1 / 2, 4 / 5]` while keeping the lower bound strictly positive. -/
theorem congaPopFin5_directedEvolution_witness :
    let step := congaEpochStep (gradient knapsackValFin2) (gradient knapsackConstrFin2)
      knapsackConstrFin2 (1 / 2) (1 / 2) 2 (1 / 10) hardActivate
    let trained : Fin 5 → CongaIndividual (Fin 2) := fun j ↦ step (congaPopFin5 j)
    let score : Fin 5 → ℝ := fun j ↦
      if knapsackConstrFin2 (hardActivate (trained j).logit) ≤ 0 then
        knapsackValFin2 (hardActivate (trained j).logit)
      else -1
    let E₁ : Finset (Fin 5) := {0}
    let E₂ : Finset (Fin 5) := {0, 4}
    let hE₂ : E₂.Nonempty := Finset.insert_nonempty 0 {4}
    let μFn : Fin 5 → ℝ := fun j ↦ (trained j).mu
    topTwentyPercentCount (Finset.univ : Finset (Fin 5)).card = 1 ∧
      E₁.card = topTwentyPercentCount (Finset.univ : Finset (Fin 5)).card ∧
      (∀ a ∈ E₁, ∀ b ∈ (Finset.univ : Finset (Fin 5)) \ E₁, score b ≤ score a) ∧
      score 1 = 3 ∧ score 0 = 4 ∧ score 1 < score 0 ∧
      eliteMuMin E₂ hE₂ μFn = 1 / 2 ∧
      eliteMuMax E₂ hE₂ μFn = 4 / 5 ∧
      expandedMuInterval (eliteMuMin E₂ hE₂ μFn) (eliteMuMax E₂ hE₂ μFn) (3 / 2) =
        Set.Icc (1 / 3) (6 / 5) ∧
      0 < expandedMuLower (eliteMuMin E₂ hE₂ μFn) (3 / 2) ∧
      Set.Icc (eliteMuMin E₂ hE₂ μFn) (eliteMuMax E₂ hE₂ μFn) ⊂
        expandedMuInterval (eliteMuMin E₂ hE₂ μFn) (eliteMuMax E₂ hE₂ μFn) (3 / 2) := by
  intro step trained score E₁ E₂ hE₂ μFn
  have hwit0 := congaEpochStep_fin2_infeasible_to_optimal_witness
  dsimp only at hwit0
  have hx0 : hardActivate (trained 0).logit = boolToEuclidean ![false, true] := hwit0.2.2.2.1
  have hmax0 : IsMaxOn knapsackValFin2 (binarySet (Fin 2) ∩ allowedRegion knapsackConstrFin2)
      (boolToEuclidean ![false, true]) := by
    have h := hwit0.2.2.2.2.2; rwa [hwit0.2.2.2.1] at h
  have hs0 : score 0 = 4 := by
    simp only [score, hx0, knapsackConstrFin2_def, knapsackValFin2_def, boolToEuclidean_ofLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hx1_init : hardActivate (congaPopFin5 1).logit = WithLp.toLp 2 ![1, 0] := by
    refine ext_fin2 ?_ ?_
    · rw [hardActivate_ofLp]; change heaviside 1 = 1; exact heaviside_of_pos (by norm_num)
    · rw [hardActivate_ofLp]; change heaviside (-1) = 0; exact heaviside_of_nonpos (by norm_num)
  have hw1_init : knapsackConstrFin2 (hardActivate (congaPopFin5 1).logit) ≤ 0 := by
    rw [hx1_init, knapsackConstrFin2_def]; norm_num
  have hlogit1 : (trained 1).logit = WithLp.toLp 2 ![23 / 20, -4 / 5] := by
    simp only [trained, step]
    rw [congaEpochStep_logit_of_nonpos hw1_init, gradient_valFin2_local, emaStep_def]
    refine ext_fin2 ?_ ?_ <;>
      · simp only [congaPopFin5, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
        norm_num
  have hx1 : hardActivate (trained 1).logit = WithLp.toLp 2 ![1, 0] := by
    rw [hlogit1]
    refine ext_fin2 ?_ ?_
    · rw [hardActivate_ofLp]; change heaviside (23 / 20) = 1; exact heaviside_of_pos (by norm_num)
    · rw [hardActivate_ofLp]; change heaviside (-4 / 5) = 0; exact heaviside_of_nonpos (by norm_num)
  have hs1 : score 1 = 3 := by
    simp only [score, hx1, knapsackConstrFin2_def, knapsackValFin2_def]; norm_num
  have hs_le_4 : ∀ b : Fin 5, score b ≤ 4 := by
    intro b; simp only [score]; split_ifs with hb
    · have hle : knapsackValFin2 (hardActivate (trained b).logit) ≤
          knapsackValFin2 (boolToEuclidean ![false, true]) :=
        hmax0 ⟨hardActivate_mem_binarySet _, hb⟩
      rw [knapsackValFin2_def (boolToEuclidean ![false, true])] at hle
      simpa using hle
    · norm_num
  have hμ0 : μFn 0 = 1 / 2 := by simp [μFn, trained, step, congaPopFin5]
  have hμ4 : μFn 4 = 4 / 5 := by simp [μFn, trained, step, congaPopFin5]
  have hmin : eliteMuMin E₂ hE₂ μFn = 1 / 2 := by
    apply le_antisymm
    · exact (eliteMuMin_le E₂ hE₂ μFn (by simp [E₂] : (0 : Fin 5) ∈ E₂)).trans_eq hμ0
    · refine Finset.le_inf' hE₂ μFn fun j hj ↦ ?_
      rcases Finset.mem_insert.mp hj with rfl | hj4
      · linarith [hμ0]
      · rw [Finset.mem_singleton.mp hj4, hμ4]; norm_num
  have hmax : eliteMuMax E₂ hE₂ μFn = 4 / 5 := by
    apply le_antisymm
    · refine Finset.sup'_le hE₂ μFn fun j hj ↦ ?_
      rcases Finset.mem_insert.mp hj with rfl | hj4
      · linarith [hμ0]
      · rw [Finset.mem_singleton.mp hj4, hμ4]
    · exact hμ4.symm.trans_le (le_eliteMuMax E₂ hE₂ μFn (by simp [E₂] : (4 : Fin 5) ∈ E₂))
  have hcard : topTwentyPercentCount (Finset.univ : Finset (Fin 5)).card = 1 := by
    simp [topTwentyPercentCount_def]
  have hcard_eq : E₁.card = topTwentyPercentCount (Finset.univ : Finset (Fin 5)).card := by
    rw [hcard]; rfl
  refine ⟨hcard, hcard_eq, ?_, hs1, hs0, by linarith, hmin, hmax, ?_, ?_, ?_⟩
  · intro a ha b _; rw [Finset.mem_singleton.mp ha, hs0]; exact hs_le_4 b
  · rw [hmin, hmax, expandedMuInterval_def, expandedMuLower_def, expandedMuUpper_def]; norm_num
  · rw [hmin]; exact expandedMuLower_pos (by norm_num) (by norm_num)
  · rw [hmin, hmax]; exact Icc_ssubset_expandedMuInterval (by norm_num) (by norm_num) (by norm_num)

/-- Concrete continuous-activation `congaEpochStep` witness on the circular benchmark
`circleBenchObj` / `circleBenchConstr`: starting at the infeasible point `p = (3, 1)` where
`circleBenchConstr p = 3 > 0`, one unsmoothed (`βv = 0`, `βw = 0`) epoch with `ν = 2`,
`lr = 1 / 10`, and `mu = 1 / 2` moves `p` to `(21 / 8, 6 / 5)` and reduces `circleBenchConstr`
strictly from `3` to `2689 / 1600 < 3`. -/
theorem congaEpochStep_circleBench_witness :
    let ind₀ : CongaIndividual (Fin 2) :=
      { logit := WithLp.toLp 2 ![3, 1], emaVal := 0, emaConstr := 0, mu := 1 / 2 }
    let ind₁ := congaEpochStep (gradient circleBenchObj) (gradient circleBenchConstr)
      circleBenchConstr 0 0 2 (1 / 10) id ind₀
    circleBenchConstr ind₀.logit = 3 ∧
      ind₁.logit = WithLp.toLp 2 ![21 / 8, 6 / 5] ∧
      circleBenchConstr ind₁.logit = 2689 / 1600 ∧
      circleBenchConstr ind₁.logit < circleBenchConstr ind₀.logit := by
  intro ind₀ ind₁
  have hw₀ : circleBenchConstr ind₀.logit = 3 := by rw [circleBenchConstr_def]; norm_num [ind₀]
  have hgv₀ : gradient circleBenchObj ind₀.logit = WithLp.toLp 2 ![6, 2] := by
    rw [gradient_circleBenchObj]
    refine ext_fin2 ?_ ?_ <;> · simp only [ind₀, PiLp.smul_apply, smul_eq_mul]; norm_num
  have hgw₀ : gradient circleBenchConstr ind₀.logit = WithLp.toLp 2 ![4, 0] := by
    rw [gradient_circleBenchConstr, circleBenchCenter_def]
    refine ext_fin2 ?_ ?_ <;>
      · simp only [ind₀, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; norm_num
  have hγ₀ :
      congaGamma (WithLp.toLp 2 ![6, 2] : EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![4, 0]) 3 2 (1 / 2) (1 / 10) = 13 / 16 := by
    rw [congaGamma_def, congaGammaRaw_def, inner_fin2_apply, norm_sq_fin2_apply]; norm_num
  have hlogit₁ : ind₁.logit = WithLp.toLp 2 ![21 / 8, 6 / 5] := by
    rw [show ind₁.logit = _ from congaEpochStep_logit _ _ _ _ _ _ _ _ ind₀, id_eq, emaStep_zero,
      emaStep_zero, hgv₀, hgw₀, hw₀, congaStep_def,
      congaDirection_of_pos (by norm_num : (0 : ℝ) < 3)]
    change ind₀.logit - (1 / 10 : ℝ) • (-WithLp.toLp 2 ![6, 2] +
      (congaGamma (WithLp.toLp 2 ![6, 2]) (WithLp.toLp 2 ![4, 0]) 3 2 (1 / 2) (1 / 10) *
        (3 : ℝ) ^ ((2 : ℝ) - 1)) • WithLp.toLp 2 ![4, 0]) = _
    rw [hγ₀]
    refine ext_fin2 ?_ ?_ <;>
      · simp only [ind₀, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
          smul_eq_mul]
        norm_num
  have hw₁ : circleBenchConstr ind₁.logit = 2689 / 1600 := by
    rw [hlogit₁, circleBenchConstr_def]; norm_num
  exact ⟨hw₀, hlogit₁, hw₁, by linarith⟩

end ConcreteWitnesses

end Papers.arxiv_2401_06834
