module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Guo, "Self-Calibrated Transit
   Service Monitoring Using Automated Collected Data", arXiv:2401.03121,
   https://arxiv.org/abs/2401.03121. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03121.PathChoice
public import Papers.arxiv_2401_03121.TransitSimulation
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.SaddleSystem

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Simulation-Based Calibration Optimization and CORS Surrogate

This module formalizes the path-choice calibration optimization model from Section 3.4
(`\label{sec_calibration}`, Equations `\label{eq_DL}` and `\label{eq_opt}`) of Hongyu Guo,
*Self-Calibrated Transit Service Monitoring Using Automated Collected Data* (`arXiv:2401.03121`):

1. **Discrete time intervals and OD exit flows**: uniform time-grid partitioning (`TimeGrid`,
   `intervalContains`), pairwise interval disjointness, and OD exit flows `odExitFlow`
   extracted from simulated `CompletedTrip` records, together with the thresholded index set
   $\mathcal{WT}^* = \{(o, d, t) \in \mathcal{W} \times \mathcal{T} : \hat{q}_{o,d,t} \ge
   Q^{\mathrm{KL}}\}$.
2. **Journey-time KL divergence**: both the general measure-theoretic
   divergence `continuousKL` (`InformationTheory.klDiv`) and the discrete sum `discreteKL`,
   bridged identically via `TauCeti.klDiv_eq_ofReal_sum_log_singleton`, with Gibbs
   nonnegativity and zero characterization.
3. **Composite calibration objective**: `calibrationObjective` combining
   exit-flow squared error and $\eta$-weighted KL divergence over $\mathcal{WT}^*$, plus the
   simulator-coupled specialization `transitCalibrationObjective` driven by `cLogitPMF` and
   `stochasticSimPMF`, nonnegativity, exact zero characterization, and global optimality at
   synthetic ground-truth parameters $\boldsymbol{\beta}^*$.
4. **CORS RBF surrogate $\hat{Z}(\boldsymbol{\beta})$**: polyharmonic spline response surface
   interpolation (`corsSurrogate`) via `RadialBasis.polyharmonicInterpolant`, establishing exact
   nodal interpolation, global continuity, and off-node $C^\infty$ smoothness.

## Main declarations

- `Papers.arxiv_2401_03121.TimeGrid`, `Papers.arxiv_2401_03121.intervalContains`,
  `Papers.arxiv_2401_03121.disjoint_intervalContains`, `Papers.arxiv_2401_03121.odExitFlow`:
  time-interval grid and simulated OD exit flows.
- `Papers.arxiv_2401_03121.thresholdSet`, `Papers.arxiv_2401_03121.mem_thresholdSet_iff`:
  sample-size thresholded OD-time set $\mathcal{WT}^*$.
- `Papers.arxiv_2401_03121.continuousKL`, `Papers.arxiv_2401_03121.discreteKL`,
  `Papers.arxiv_2401_03121.measureKL_eq_ofReal_discreteKL`,
  `Papers.arxiv_2401_03121.discreteKL_nonneg`,
  `Papers.arxiv_2401_03121.discreteKL_eq_zero_iff`:
  continuous and discrete KL divergence and measure-theoretic equivalence.
- `Papers.arxiv_2401_03121.calibrationObjective`,
  `Papers.arxiv_2401_03121.expectedSimExitFlow`,
  `Papers.arxiv_2401_03121.expectedSimJourneyDist`,
  `Papers.arxiv_2401_03121.expectedSimJourneyDist_isProbDist`,
  `Papers.arxiv_2401_03121.transitCalibrationObjective`,
  `Papers.arxiv_2401_03121.transitCalibrationObjective_nonneg`,
  `Papers.arxiv_2401_03121.transitCalibrationObjective_self_eq_zero`,
  `Papers.arxiv_2401_03121.isMinOn_transitCalibrationObjective_synthetic_groundTruth`,
  `Papers.arxiv_2401_03121.calibrationObjective_nonneg`,
  `Papers.arxiv_2401_03121.calibrationObjective_self_eq_zero`,
  `Papers.arxiv_2401_03121.isMinOn_synthetic_groundTruth`,
  `Papers.arxiv_2401_03121.calibrationObjective_eq_zero_iff`:
  calibration objective and synthetic ground-truth optimality.
- `Papers.arxiv_2401_03121.corsSurrogate`,
  `Papers.arxiv_2401_03121.corsSurrogate_interpolates`,
  `Papers.arxiv_2401_03121.continuous_corsSurrogate`,
  `Papers.arxiv_2401_03121.contDiffAt_corsSurrogate`:
  CORS radial-basis response surface surrogate $\hat{Z}(\boldsymbol{\beta})$.

## Source correspondence

- `main.tex` (`arXiv:2401.03121`), Section 3.4:
  - Time intervals & OD exit flows: `TimeGrid`, `intervalContains`, `odExitFlow`.
  - Threshold set $\mathcal{WT}^*$: `thresholdSet`, `mem_thresholdSet_iff`.
  - Equation `\label{eq_DL}`: `continuousKL`, `discreteKL`, `measureKL_eq_ofReal_discreteKL`.
  - Equation `\label{eq_opt}`: `calibrationObjective`, `expectedSimExitFlow`,
    `transitCalibrationObjective`, `isMinOn_synthetic_groundTruth`.
  - CORS RBF surrogate: `corsSurrogate`, `corsSurrogate_interpolates`,
    `continuous_corsSurrogate`, `contDiffAt_corsSurrogate`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory InformationTheory

namespace Papers.arxiv_2401_03121

/-! ### Discrete Time Intervals, OD Exit Flows, and Threshold Set $\mathcal{WT}^*$ -/

section TimeIntervalsAndFlows

/-- Uniform grid of discrete time intervals of length `stepLen` starting at `startTime`
(Section 3.4). -/
@[ext]
structure TimeGrid where
  /-- Start timestamp of the monitoring period. -/
  startTime : ℝ
  /-- Duration $\tau$ of each discrete interval (e.g. 15 minutes). -/
  stepLen : ℝ
  /-- Total number of intervals $|\mathcal{T}|$. -/
  numIntervals : ℕ

/-- Positivity of the time-interval length $\tau > 0$. -/
def TimeGrid.IsPosStep (g : TimeGrid) : Prop :=
  0 < g.stepLen

@[simp, grind =]
lemma TimeGrid.isPosStep_iff (g : TimeGrid) : g.IsPosStep ↔ 0 < g.stepLen :=
  Iff.rfl

/-- Membership of timestamp `x` in the `t`-th half-open interval
`[startTime + t * stepLen, startTime + (t + 1) * stepLen)`. -/
def intervalContains (g : TimeGrid) (t : Fin g.numIntervals) (x : ℝ) : Prop :=
  g.startTime + (t : ℝ) * g.stepLen ≤ x ∧ x < g.startTime + ((t : ℝ) + 1) * g.stepLen

lemma intervalContains_def (g : TimeGrid) (t : Fin g.numIntervals) (x : ℝ) :
    intervalContains g t x =
      (g.startTime + (t : ℝ) * g.stepLen ≤ x ∧
        x < g.startTime + ((t : ℝ) + 1) * g.stepLen) :=
  rfl

/-- Distinct intervals in a positive-step `TimeGrid` are pairwise disjoint. -/
theorem disjoint_intervalContains {g : TimeGrid} (hg : g.IsPosStep)
    {t₁ t₂ : Fin g.numIntervals} (hne : t₁ ≠ t₂) (x : ℝ) :
    ¬ (intervalContains g t₁ x ∧ intervalContains g t₂ x) := by
  rintro ⟨h₁, h₂⟩
  have hval : (t₁ : ℕ) ≠ (t₂ : ℕ) := fun h ↦ hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hval with hlt | hlt
  · have hsucc : ((t₁ : ℝ) + 1) ≤ (t₂ : ℝ) := by
      have h' : (((t₁ : ℕ) + 1 : ℕ) : ℝ) ≤ (t₂ : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      simpa using h'
    have hmul : ((t₁ : ℝ) + 1) * g.stepLen ≤ (t₂ : ℝ) * g.stepLen :=
      mul_le_mul_of_nonneg_right hsucc hg.le
    linarith [h₁.2, h₂.1]
  · have hsucc : ((t₂ : ℝ) + 1) ≤ (t₁ : ℝ) := by
      have h' : (((t₂ : ℕ) + 1 : ℕ) : ℝ) ≤ (t₁ : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      simpa using h'
    have hmul : ((t₂ : ℝ) + 1) * g.stepLen ≤ (t₁ : ℝ) * g.stepLen :=
      mul_le_mul_of_nonneg_right hsucc hg.le
    linarith [h₂.2, h₁.1]

/-- Simulated OD exit flow $q_{o,d,t}$: number of completed trips from origin `o` to destination
`d` whose tap-out time falls in interval `t`. -/
noncomputable def odExitFlow {Station Path : Type*}
    (completed : List (CompletedTrip Station Path)) (g : TimeGrid)
    (o d : Station) (t : Fin g.numIntervals) : ℕ :=
  completed.countP fun c ↦
    @decide (c.origin = o ∧ c.dest = d ∧ intervalContains g t c.tapOutTime)
      (Classical.propDecidable _)

lemma odExitFlow_def {Station Path : Type*}
    (completed : List (CompletedTrip Station Path)) (g : TimeGrid)
    (o d : Station) (t : Fin g.numIntervals) :
    odExitFlow completed g o d t =
      completed.countP fun c ↦
        @decide (c.origin = o ∧ c.dest = d ∧ intervalContains g t c.tapOutTime)
          (Classical.propDecidable _) :=
  rfl

/-- Exit flow in any OD pair and interval cannot exceed the total number of completed trips. -/
theorem odExitFlow_le_length {Station Path : Type*}
    (completed : List (CompletedTrip Station Path)) (g : TimeGrid)
    (o d : Station) (t : Fin g.numIntervals) :
    odExitFlow completed g o d t ≤ completed.length :=
  List.countP_le_length

/-- Sample-size thresholded OD-time set
$\mathcal{WT}^* = \{(o, d, t) : (o, d) \in \mathcal{W},\; t \in \mathcal{T},\;
\hat{q}_{o,d,t} \ge Q^{\mathrm{KL}}\}$ (Section 3.4). -/
noncomputable def thresholdSet {Station T : Type*} (odPairs : Finset (Station × Station))
    (times : Finset T) (obsFlow : Station × Station → T → ℝ) (qKL : ℝ) :
    Finset ((Station × Station) × T) :=
  @Finset.filter ((Station × Station) × T) (fun wt ↦ qKL ≤ obsFlow wt.1 wt.2)
    (fun _ ↦ Classical.propDecidable _) (odPairs ×ˢ times)

lemma thresholdSet_def {Station T : Type*} (odPairs : Finset (Station × Station))
    (times : Finset T) (obsFlow : Station × Station → T → ℝ) (qKL : ℝ) :
    thresholdSet odPairs times obsFlow qKL =
      @Finset.filter ((Station × Station) × T) (fun wt ↦ qKL ≤ obsFlow wt.1 wt.2)
        (fun _ ↦ Classical.propDecidable _) (odPairs ×ˢ times) :=
  rfl

@[simp, grind =]
lemma mem_thresholdSet_iff {Station T : Type*} {odPairs : Finset (Station × Station)}
    {times : Finset T} {obsFlow : Station × Station → T → ℝ} {qKL : ℝ}
    {wt : (Station × Station) × T} :
    wt ∈ thresholdSet odPairs times obsFlow qKL ↔
      wt.1 ∈ odPairs ∧ wt.2 ∈ times ∧ qKL ≤ obsFlow wt.1 wt.2 := by
  classical
  simp [thresholdSet_def, Finset.mem_product, and_assoc]

/-- Raising the sample-size threshold $Q^{\mathrm{KL}}$ shrinks $\mathcal{WT}^*$. -/
theorem thresholdSet_antitone {Station T : Type*} (odPairs : Finset (Station × Station))
    (times : Finset T) (obsFlow : Station × Station → T → ℝ) {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) :
    thresholdSet odPairs times obsFlow q₂ ⊆ thresholdSet odPairs times obsFlow q₁ := by
  intro wt hwt
  rw [mem_thresholdSet_iff] at hwt ⊢
  exact ⟨hwt.1, hwt.2.1, hq.trans hwt.2.2⟩

end TimeIntervalsAndFlows

/-! ### Kullback–Leibler Divergence (Equation `eq_DL`) -/

section KLDivergence

/-- Continuous/general measure-theoretic Kullback–Leibler divergence
$D^{\mathrm{KL}}(\mu \Vert \nu)$ (Equation `\label{eq_DL}`), reusing `InformationTheory.klDiv`. -/
noncomputable def continuousKL {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ≥0∞ :=
  InformationTheory.klDiv μ ν

lemma continuousKL_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    continuousKL μ ν = InformationTheory.klDiv μ ν :=
  rfl

/-- Characterization of vanishing continuous KL divergence for finite measures. -/
theorem continuousKL_eq_zero_iff {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    continuousKL μ ν = 0 ↔ μ = ν :=
  InformationTheory.klDiv_eq_zero_iff

/-- Discrete Kullback–Leibler divergence
$D^{\mathrm{KL}}(p \Vert q) = \sum_{x \in \mathrm{Bin}} p(x) \log(p(x) / q(x))$
on a finite journey-time bin type `Bin` (Equation `\label{eq_DL}`, discrete case). -/
noncomputable def discreteKL {Bin : Type*} [Fintype Bin] (p q : Bin → ℝ) : ℝ :=
  ∑ x : Bin, p x * Real.log (p x / q x)

lemma discreteKL_def {Bin : Type*} [Fintype Bin] (p q : Bin → ℝ) :
    discreteKL p q = ∑ x : Bin, p x * Real.log (p x / q x) :=
  rfl

/-- Self-KL divergence vanishes identically: $D^{\mathrm{KL}}(p \Vert p) = 0$. -/
@[simp, grind =]
theorem discreteKL_self {Bin : Type*} [Fintype Bin] (p : Bin → ℝ) :
    discreteKL p p = 0 := by
  rw [discreteKL_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : p x = 0
  · simp [hx]
  · rw [div_self hx, Real.log_one, mul_zero]

/-- Exact representation of `discreteKL` as a `q`-weighted sum of `InformationTheory.klFun`
for probability distributions with strictly positive reference weights. -/
theorem discreteKL_eq_sum_klFun {Bin : Type*} [Fintype Bin] {p q : Bin → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (hq_pos : ∀ x, 0 < q x) :
    discreteKL p q = ∑ x : Bin, q x * InformationTheory.klFun (p x / q x) := by
  have hpt (x : Bin) :
      q x * InformationTheory.klFun (p x / q x) = p x * Real.log (p x / q x) + q x - p x := by
    rw [InformationTheory.klFun_apply]
    have hq0 : q x ≠ 0 := (hq_pos x).ne'
    have hmul : q x * (p x / q x) = p x := mul_div_cancel₀ (p x) hq0
    calc
      q x * (p x / q x * Real.log (p x / q x) + 1 - p x / q x)
        = (q x * (p x / q x)) * Real.log (p x / q x) + q x - q x * (p x / q x) := by ring
      _ = p x * Real.log (p x / q x) + q x - p x := by rw [hmul]
  symm
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp.sum_eq_one, hq.sum_eq_one]
  rw [← discreteKL_def]
  ring

/-- Gibbs' inequality: `discreteKL p q ≥ 0` for any probability distributions `p, q` with
strictly positive reference probabilities `∀ x, 0 < q x`. -/
theorem discreteKL_nonneg {Bin : Type*} [Fintype Bin] {p q : Bin → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (hq_pos : ∀ x, 0 < q x) :
    0 ≤ discreteKL p q := by
  rw [discreteKL_eq_sum_klFun hp hq hq_pos]
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg (hq.nonneg x) (InformationTheory.klFun_nonneg (div_nonneg (hp.nonneg x)
      (hq_pos x).le))

/-- Exact zero characterization of `discreteKL`: under `0 < q x`, `discreteKL p q = 0` iff
`p = q`. -/
theorem discreteKL_eq_zero_iff {Bin : Type*} [Fintype Bin] {p q : Bin → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (hq_pos : ∀ x, 0 < q x) :
    discreteKL p q = 0 ↔ p = q := by
  rw [discreteKL_eq_sum_klFun hp hq hq_pos,
    Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (hq.nonneg x) (InformationTheory.klFun_nonneg
        (div_nonneg (hp.nonneg x) (hq_pos x).le))]
  constructor
  · intro h
    ext x
    have hx := h x (Finset.mem_univ x)
    rw [mul_eq_zero, or_iff_right (hq_pos x).ne',
      InformationTheory.klFun_eq_zero_iff (div_nonneg (hp.nonneg x) (hq_pos x).le),
      div_eq_one_iff_eq (hq_pos x).ne'] at hx
    exact hx
  · intro heq x _
    subst heq
    rw [div_self (hq_pos x).ne', InformationTheory.klFun_one, mul_zero]

/-- Exact bridge between `discreteKL` and Mathlib/TauCeti's measure-theoretic
`InformationTheory.klDiv` applied to `IsProbDist.toPMF.toMeasure`. -/
theorem measureKL_eq_ofReal_discreteKL {Bin : Type*} [Fintype Bin] [MeasurableSpace Bin]
    [MeasurableSingletonClass Bin] {p q : Bin → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (hq_pos : ∀ x, 0 < q x) :
    InformationTheory.klDiv hp.toPMF.toMeasure hq.toPMF.toMeasure =
      ENNReal.ofReal (discreteKL p q) := by
  have hq_meas : ∀ x : Bin, hq.toPMF.toMeasure {x} ≠ 0 := by
    intro x h0
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton x),
      ProbabilityTheory.IsProbDist.toPMF_apply, ENNReal.ofReal_eq_zero] at h0
    linarith [hq_pos x]
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hq_meas]
  have hreal_p (x : Bin) : hp.toPMF.toMeasure.real {x} = p x := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton x),
      ProbabilityTheory.IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hp.nonneg x)]
  have hreal_q (x : Bin) : hq.toPMF.toMeasure.real {x} = q x := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton x),
      ProbabilityTheory.IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hq.nonneg x)]
  have huniv_p : hp.toPMF.toMeasure.real Set.univ = 1 := by
    rw [Measure.real, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one]
  have huniv_q : hq.toPMF.toMeasure.real Set.univ = 1 := by
    rw [Measure.real, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one]
  congr 1
  simp_rw [hreal_p, hreal_q, huniv_p, huniv_q, add_sub_cancel_right]
  rfl

end KLDivergence

/-! ### Composite Calibration Objective (Equation `eq_opt`) -/

section CalibrationObjective

/-- Composite calibration objective $Z(\boldsymbol{\beta})$ (Equation `\label{eq_opt}`):
sum of squared OD exit-flow errors over $\mathcal{W} \times \mathcal{T}$ plus $\eta$ times
the sum of journey-time KL divergences over $\mathcal{WT}^*$. -/
noncomputable def calibrationObjective {Station T Bin : Type*} [Fintype Bin] {d : ℕ}
    (odPairs : Finset (Station × Station)) (times : Finset T)
    (obsFlow : Station × Station → T → ℝ) (qKL eta : ℝ)
    (obsDist : Station × Station → T → Bin → ℝ)
    (simFlow : CLogitParams d → Station × Station → T → ℝ)
    (simDist : CLogitParams d → Station × Station → T → Bin → ℝ)
    (β : CLogitParams d) : ℝ :=
  ∑ w ∈ odPairs, ∑ t ∈ times, (simFlow β w t - obsFlow w t) ^ 2 +
    eta * ∑ wt ∈ thresholdSet odPairs times obsFlow qKL,
      discreteKL (simDist β wt.1 wt.2) (obsDist wt.1 wt.2)

lemma calibrationObjective_def {Station T Bin : Type*} [Fintype Bin] {d : ℕ}
    (odPairs : Finset (Station × Station)) (times : Finset T)
    (obsFlow : Station × Station → T → ℝ) (qKL eta : ℝ)
    (obsDist : Station × Station → T → Bin → ℝ)
    (simFlow : CLogitParams d → Station × Station → T → ℝ)
    (simDist : CLogitParams d → Station × Station → T → Bin → ℝ)
    (β : CLogitParams d) :
    calibrationObjective odPairs times obsFlow qKL eta obsDist simFlow simDist β =
      ∑ w ∈ odPairs, ∑ t ∈ times, (simFlow β w t - obsFlow w t) ^ 2 +
        eta * ∑ wt ∈ thresholdSet odPairs times obsFlow qKL,
          discreteKL (simDist β wt.1 wt.2) (obsDist wt.1 wt.2) :=
  rfl

/-- Nonnegativity of `calibrationObjective` under `0 ≤ eta` and valid probability distributions
with strictly positive observed probabilities on $\mathcal{WT}^*$. -/
theorem calibrationObjective_nonneg {Station T Bin : Type*} [Fintype Bin] {d : ℕ}
    {odPairs : Finset (Station × Station)} {times : Finset T}
    {obsFlow : Station × Station → T → ℝ} {qKL eta : ℝ} (heta : 0 ≤ eta)
    {obsDist : Station × Station → T → Bin → ℝ}
    {simFlow : CLogitParams d → Station × Station → T → ℝ}
    {simDist : CLogitParams d → Station × Station → T → Bin → ℝ}
    {β : CLogitParams d}
    (hsim : ∀ wt ∈ thresholdSet odPairs times obsFlow qKL,
      ProbabilityTheory.IsProbDist (simDist β wt.1 wt.2))
    (hobs : ∀ wt ∈ thresholdSet odPairs times obsFlow qKL,
      ProbabilityTheory.IsProbDist (obsDist wt.1 wt.2))
    (hobs_pos : ∀ wt ∈ thresholdSet odPairs times obsFlow qKL,
      ∀ x, 0 < obsDist wt.1 wt.2 x) :
    0 ≤ calibrationObjective odPairs times obsFlow qKL eta obsDist simFlow simDist β := by
  rw [calibrationObjective_def]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
  refine mul_nonneg heta (Finset.sum_nonneg fun wt hwt ↦ ?_)
  exact discreteKL_nonneg (hsim wt hwt) (hobs wt hwt) (hobs_pos wt hwt)

/-- Self-calibration zero attainment: when observed AFC data is synthetically generated by
`simFlow βStar` and `simDist βStar`, the calibration objective vanishes identically at
`βStar`. -/
theorem calibrationObjective_self_eq_zero {Station T Bin : Type*} [Fintype Bin] {d : ℕ}
    (odPairs : Finset (Station × Station)) (times : Finset T) (qKL eta : ℝ)
    (simFlow : CLogitParams d → Station × Station → T → ℝ)
    (simDist : CLogitParams d → Station × Station → T → Bin → ℝ)
    (βStar : CLogitParams d) :
    calibrationObjective odPairs times (simFlow βStar) qKL eta (simDist βStar)
      simFlow simDist βStar = 0 := by
  rw [calibrationObjective_def]
  have h1 : ∑ w ∈ odPairs, ∑ t ∈ times, (simFlow βStar w t - simFlow βStar w t) ^ 2 = 0 := by
    simp
  have h2 :
      ∑ wt ∈ thresholdSet odPairs times (simFlow βStar) qKL,
        discreteKL (simDist βStar wt.1 wt.2) (simDist βStar wt.1 wt.2) = 0 := by
    simp
  rw [h1, h2, mul_zero, add_zero]

/-- Global optimality at synthetic ground-truth parameters $\boldsymbol{\beta}^*$: `βStar`
is a global minimizer (`IsMinOn · Set.univ βStar`) of `calibrationObjective` whenever `0 ≤ eta`
and simulated/observed journey-time distributions are valid positive-support distributions. -/
theorem isMinOn_synthetic_groundTruth {Station T Bin : Type*} [Fintype Bin] {d : ℕ}
    (odPairs : Finset (Station × Station)) (times : Finset T) (qKL : ℝ) {eta : ℝ}
    (heta : 0 ≤ eta)
    (simFlow : CLogitParams d → Station × Station → T → ℝ)
    (simDist : CLogitParams d → Station × Station → T → Bin → ℝ)
    (βStar : CLogitParams d)
    (hsim : ∀ β, ∀ wt ∈ thresholdSet odPairs times (simFlow βStar) qKL,
      ProbabilityTheory.IsProbDist (simDist β wt.1 wt.2))
    (hobs_pos : ∀ wt ∈ thresholdSet odPairs times (simFlow βStar) qKL,
      ∀ x, 0 < simDist βStar wt.1 wt.2 x) :
    IsMinOn
      (calibrationObjective odPairs times (simFlow βStar) qKL eta (simDist βStar)
        simFlow simDist)
      Set.univ βStar := by
  intro β _
  change
    calibrationObjective odPairs times (simFlow βStar) qKL eta (simDist βStar)
        simFlow simDist βStar ≤
      calibrationObjective odPairs times (simFlow βStar) qKL eta (simDist βStar)
        simFlow simDist β
  rw [calibrationObjective_self_eq_zero]
  exact calibrationObjective_nonneg heta (hsim β) (hsim βStar) hobs_pos

/-- Characterization of zero calibration objective under `0 < eta`: `Z(β) = 0` holds iff
every OD exit flow matches `obsFlow` on `odPairs × times` and every journey-time distribution
matches `obsDist` on $\mathcal{WT}^*$. -/
theorem calibrationObjective_eq_zero_iff {Station T Bin : Type*} [Fintype Bin] {d : ℕ}
    {odPairs : Finset (Station × Station)} {times : Finset T}
    {obsFlow : Station × Station → T → ℝ} {qKL eta : ℝ} (heta : 0 < eta)
    {obsDist : Station × Station → T → Bin → ℝ}
    {simFlow : CLogitParams d → Station × Station → T → ℝ}
    {simDist : CLogitParams d → Station × Station → T → Bin → ℝ}
    {β : CLogitParams d}
    (hsim : ∀ wt ∈ thresholdSet odPairs times obsFlow qKL,
      ProbabilityTheory.IsProbDist (simDist β wt.1 wt.2))
    (hobs : ∀ wt ∈ thresholdSet odPairs times obsFlow qKL,
      ProbabilityTheory.IsProbDist (obsDist wt.1 wt.2))
    (hobs_pos : ∀ wt ∈ thresholdSet odPairs times obsFlow qKL,
      ∀ x, 0 < obsDist wt.1 wt.2 x) :
    calibrationObjective odPairs times obsFlow qKL eta obsDist simFlow simDist β = 0 ↔
      (∀ w ∈ odPairs, ∀ t ∈ times, simFlow β w t = obsFlow w t) ∧
      (∀ wt ∈ thresholdSet odPairs times obsFlow qKL,
        simDist β wt.1 wt.2 = obsDist wt.1 wt.2) := by
  rw [calibrationObjective_def]
  have hflow_nn :
      0 ≤ ∑ w ∈ odPairs, ∑ t ∈ times, (simFlow β w t - obsFlow w t) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hkl_nn :
      0 ≤ eta * ∑ wt ∈ thresholdSet odPairs times obsFlow qKL,
        discreteKL (simDist β wt.1 wt.2) (obsDist wt.1 wt.2) :=
    mul_nonneg heta.le (Finset.sum_nonneg fun wt hwt ↦
      discreteKL_nonneg (hsim wt hwt) (hobs wt hwt) (hobs_pos wt hwt))
  rw [add_eq_zero_iff_of_nonneg hflow_nn hkl_nn,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    mul_eq_zero, or_iff_right heta.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun wt hwt ↦
      discreteKL_nonneg (hsim wt hwt) (hobs wt hwt) (hobs_pos wt hwt))]
  constructor
  · rintro ⟨hf, hk⟩
    refine ⟨fun w hw t ht ↦ ?_, fun wt hwt ↦ ?_⟩
    · have hwt := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (hf w hw) t ht
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hwt)
    · exact (discreteKL_eq_zero_iff (hsim wt hwt) (hobs wt hwt) (hobs_pos wt hwt)).mp (hk wt hwt)
  · rintro ⟨hf, hk⟩
    refine ⟨fun w hw ↦ Finset.sum_eq_zero fun t ht ↦ ?_, fun wt hwt ↦ ?_⟩
    · rw [hf w hw t ht, sub_self, zero_pow two_ne_zero]
    · rw [hk wt hwt, discreteKL_self]

end CalibrationObjective

/-! ### Coupling C-Logit Path Choice with `stochasticSimPMF` -/

section SimulatorCoupling

/-- Expected OD exit flow produced by `stochasticSimPMF` under C-logit parameters `β` when each
demand entry chooses from its OD alternative set according to `cLogitPMF`. -/
noncomputable def expectedSimExitFlow {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train] [Fintype Path] {d : ℕ}
    (ops : TransitOps Station Platform Train Path)
    (demand : List (DemandEntry Station))
    (events : List (TransitEvent Train Platform))
    (grid : TimeGrid)
    (odAlts : Station × Station → Finset Path)
    (hOD : ∀ i : Fin demand.length, (odAlts (demand[i].origin, demand[i].dest)).Nonempty)
    (attr : Path → EuclideanSpace ℝ (Fin d))
    (cf : Path → ℝ)
    (β : CLogitParams d)
    (w : Station × Station)
    (t : Fin grid.numIntervals) : ℝ :=
  let choice : Fin demand.length → PMF Path := fun i ↦
    (cLogitPMF (hOD i) β attr cf).map Subtype.val
  ∑ assign : Fin demand.length → Path,
    (jointPathPMF demand.length choice assign).toReal *
      (odExitFlow
        (runSimulation ops (initialSimState (attachPaths demand assign)) events).completed
        grid w.1 w.2 t : ℝ)

/-- Simulated discrete journey-time bin distribution induced by `stochasticSimPMF` via a
bin classifier `classifyBin : CompletedTrip Station Path → Option Bin`. -/
noncomputable def expectedSimJourneyDist {Station Platform Train Path Bin : Type*}
    [DecidableEq Platform] [DecidableEq Train] [Fintype Path] [Fintype Bin]
    {d : ℕ}
    (ops : TransitOps Station Platform Train Path)
    (demand : List (DemandEntry Station))
    (events : List (TransitEvent Train Platform))
    (grid : TimeGrid)
    (odAlts : Station × Station → Finset Path)
    (hOD : ∀ i : Fin demand.length, (odAlts (demand[i].origin, demand[i].dest)).Nonempty)
    (attr : Path → EuclideanSpace ℝ (Fin d))
    (cf : Path → ℝ)
    (classifyBin : CompletedTrip Station Path → Option Bin)
    (β : CLogitParams d)
    (fallback : Bin → ℝ)
    (w : Station × Station)
    (t : Fin grid.numIntervals) : Bin → ℝ :=
  let choice : Fin demand.length → PMF Path := fun i ↦
    (cLogitPMF (hOD i) β attr cf).map Subtype.val
  let rawCount (assign : Fin demand.length → Path) (b : Bin) : ℝ :=
    ((runSimulation ops (initialSimState (attachPaths demand assign)) events).completed.countP
      fun c ↦ @decide
        (c.origin = w.1 ∧ c.dest = w.2 ∧ intervalContains grid t c.tapInTime ∧
          classifyBin c = some b)
        (Classical.propDecidable _) : ℝ)
  let totalWeight (b : Bin) : ℝ :=
    ∑ assign : Fin demand.length → Path,
      (jointPathPMF demand.length choice assign).toReal * rawCount assign b
  let totalMass : ℝ := ∑ b : Bin, totalWeight b
  fun b ↦ if totalMass = 0 then fallback b else totalWeight b / totalMass

lemma expectedSimExitFlow_def {Station Platform Train Path : Type*}
    [DecidableEq Platform] [DecidableEq Train] [Fintype Path] {d : ℕ}
    (ops : TransitOps Station Platform Train Path)
    (demand : List (DemandEntry Station))
    (events : List (TransitEvent Train Platform))
    (grid : TimeGrid)
    (odAlts : Station × Station → Finset Path)
    (hOD : ∀ i : Fin demand.length, (odAlts (demand[i].origin, demand[i].dest)).Nonempty)
    (attr : Path → EuclideanSpace ℝ (Fin d))
    (cf : Path → ℝ)
    (β : CLogitParams d)
    (w : Station × Station)
    (t : Fin grid.numIntervals) :
    expectedSimExitFlow ops demand events grid odAlts hOD attr cf β w t =
      let choice : Fin demand.length → PMF Path := fun i ↦
        (cLogitPMF (hOD i) β attr cf).map Subtype.val
      ∑ assign : Fin demand.length → Path,
        (jointPathPMF demand.length choice assign).toReal *
          (odExitFlow
            (runSimulation ops (initialSimState (attachPaths demand assign)) events).completed
            grid w.1 w.2 t : ℝ) :=
  rfl

lemma expectedSimJourneyDist_def {Station Platform Train Path Bin : Type*}
    [DecidableEq Platform] [DecidableEq Train] [Fintype Path] [Fintype Bin]
    {d : ℕ}
    (ops : TransitOps Station Platform Train Path)
    (demand : List (DemandEntry Station))
    (events : List (TransitEvent Train Platform))
    (grid : TimeGrid)
    (odAlts : Station × Station → Finset Path)
    (hOD : ∀ i : Fin demand.length, (odAlts (demand[i].origin, demand[i].dest)).Nonempty)
    (attr : Path → EuclideanSpace ℝ (Fin d))
    (cf : Path → ℝ)
    (classifyBin : CompletedTrip Station Path → Option Bin)
    (β : CLogitParams d)
    (fallback : Bin → ℝ)
    (w : Station × Station)
    (t : Fin grid.numIntervals) :
    expectedSimJourneyDist ops demand events grid odAlts hOD attr cf classifyBin β fallback w t =
      let choice : Fin demand.length → PMF Path := fun i ↦
        (cLogitPMF (hOD i) β attr cf).map Subtype.val
      let rawCount (assign : Fin demand.length → Path) (b : Bin) : ℝ :=
        ((runSimulation ops (initialSimState (attachPaths demand assign)) events).completed.countP
          fun c ↦ @decide
            (c.origin = w.1 ∧ c.dest = w.2 ∧ intervalContains grid t c.tapInTime ∧
              classifyBin c = some b)
            (Classical.propDecidable _) : ℝ)
      let totalWeight (b : Bin) : ℝ :=
        ∑ assign : Fin demand.length → Path,
          (jointPathPMF demand.length choice assign).toReal * rawCount assign b
      let totalMass : ℝ := ∑ b : Bin, totalWeight b
      fun b ↦ if totalMass = 0 then fallback b else totalWeight b / totalMass :=
  rfl

/-- `expectedSimJourneyDist` defines a valid finite probability distribution whenever `fallback`
is a probability distribution. -/
theorem expectedSimJourneyDist_isProbDist {Station Platform Train Path Bin : Type*}
    [DecidableEq Platform] [DecidableEq Train] [Fintype Path] [Fintype Bin]
    {d : ℕ}
    (ops : TransitOps Station Platform Train Path)
    (demand : List (DemandEntry Station))
    (events : List (TransitEvent Train Platform))
    (grid : TimeGrid)
    (odAlts : Station × Station → Finset Path)
    (hOD : ∀ i : Fin demand.length, (odAlts (demand[i].origin, demand[i].dest)).Nonempty)
    (attr : Path → EuclideanSpace ℝ (Fin d))
    (cf : Path → ℝ)
    (classifyBin : CompletedTrip Station Path → Option Bin)
    (β : CLogitParams d)
    {fallback : Bin → ℝ} (hfb : ProbabilityTheory.IsProbDist fallback)
    (w : Station × Station)
    (t : Fin grid.numIntervals) :
    ProbabilityTheory.IsProbDist
      (expectedSimJourneyDist ops demand events grid odAlts hOD attr cf classifyBin
        β fallback w t) := by
  rw [expectedSimJourneyDist_def]
  let choice : Fin demand.length → PMF Path := fun i ↦
    (cLogitPMF (hOD i) β attr cf).map Subtype.val
  let rawCount (assign : Fin demand.length → Path) (b : Bin) : ℝ :=
    ((runSimulation ops (initialSimState (attachPaths demand assign)) events).completed.countP
      fun c ↦ @decide
        (c.origin = w.1 ∧ c.dest = w.2 ∧ intervalContains grid t c.tapInTime ∧
          classifyBin c = some b)
        (Classical.propDecidable _) : ℝ)
  let totalWeight (b : Bin) : ℝ :=
    ∑ assign : Fin demand.length → Path,
      (jointPathPMF demand.length choice assign).toReal * rawCount assign b
  let totalMass : ℝ := ∑ b : Bin, totalWeight b
  have hwt_nn (b : Bin) : 0 ≤ totalWeight b :=
    Finset.sum_nonneg fun assign _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hmass_nn : 0 ≤ totalMass := Finset.sum_nonneg fun b _ ↦ hwt_nn b
  change ProbabilityTheory.IsProbDist
    (fun b ↦ if totalMass = 0 then fallback b else totalWeight b / totalMass)
  by_cases h0 : totalMass = 0
  · simp only [h0, ite_true]
    exact hfb
  · simp only [h0, ite_false]
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun b ↦ div_nonneg (hwt_nn b) hmass_nn, ?_⟩
    rw [← Finset.sum_div]
    exact div_self h0

/-- Full simulator-coupled calibration objective (Equations `\label{eq_MNL}`): substitutes
`expectedSimExitFlow` and
`expectedSimJourneyDist` into `calibrationObjective`. -/
noncomputable def transitCalibrationObjective {Station Platform Train Path Bin : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    [Fintype Path] [Fintype Bin] {d : ℕ}
    (ops : TransitOps Station Platform Train Path)
    (demand : List (DemandEntry Station))
    (events : List (TransitEvent Train Platform))
    (grid : TimeGrid)
    (odAlts : Station × Station → Finset Path)
    (hOD : ∀ i : Fin demand.length, (odAlts (demand[i].origin, demand[i].dest)).Nonempty)
    (attr : Path → EuclideanSpace ℝ (Fin d))
    (cf : Path → ℝ)
    (classifyBin : CompletedTrip Station Path → Option Bin)
    (fallback : Bin → ℝ)
    (odPairs : Finset (Station × Station))
    (times : Finset (Fin grid.numIntervals))
    (obsFlow : Station × Station → Fin grid.numIntervals → ℝ)
    (qKL eta : ℝ)
    (obsDist : Station × Station → Fin grid.numIntervals → Bin → ℝ)
    (β : CLogitParams d) : ℝ :=
  calibrationObjective odPairs times obsFlow qKL eta obsDist
    (expectedSimExitFlow ops demand events grid odAlts hOD attr cf)
    (fun p w t ↦ expectedSimJourneyDist ops demand events grid odAlts hOD attr cf
      classifyBin p fallback w t)
    β

lemma transitCalibrationObjective_def {Station Platform Train Path Bin : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    [Fintype Path] [Fintype Bin] {d : ℕ}
    (ops : TransitOps Station Platform Train Path)
    (demand : List (DemandEntry Station))
    (events : List (TransitEvent Train Platform))
    (grid : TimeGrid)
    (odAlts : Station × Station → Finset Path)
    (hOD : ∀ i : Fin demand.length, (odAlts (demand[i].origin, demand[i].dest)).Nonempty)
    (attr : Path → EuclideanSpace ℝ (Fin d))
    (cf : Path → ℝ)
    (classifyBin : CompletedTrip Station Path → Option Bin)
    (fallback : Bin → ℝ)
    (odPairs : Finset (Station × Station))
    (times : Finset (Fin grid.numIntervals))
    (obsFlow : Station × Station → Fin grid.numIntervals → ℝ)
    (qKL eta : ℝ)
    (obsDist : Station × Station → Fin grid.numIntervals → Bin → ℝ)
    (β : CLogitParams d) :
    transitCalibrationObjective ops demand events grid odAlts hOD attr cf classifyBin fallback
        odPairs times obsFlow qKL eta obsDist β =
      calibrationObjective odPairs times obsFlow qKL eta obsDist
        (expectedSimExitFlow ops demand events grid odAlts hOD attr cf)
        (fun p w t ↦ expectedSimJourneyDist ops demand events grid odAlts hOD attr cf
          classifyBin p fallback w t)
        β :=
  rfl

/-- Nonnegativity of `transitCalibrationObjective` under `0 ≤ eta`, valid fallback distribution,
and strictly positive observed journey-time distributions on $\mathcal{WT}^*$. -/
theorem transitCalibrationObjective_nonneg {Station Platform Train Path Bin : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    [Fintype Path] [Fintype Bin] {d : ℕ}
    (ops : TransitOps Station Platform Train Path)
    (demand : List (DemandEntry Station))
    (events : List (TransitEvent Train Platform))
    (grid : TimeGrid)
    (odAlts : Station × Station → Finset Path)
    (hOD : ∀ i : Fin demand.length, (odAlts (demand[i].origin, demand[i].dest)).Nonempty)
    (attr : Path → EuclideanSpace ℝ (Fin d))
    (cf : Path → ℝ)
    (classifyBin : CompletedTrip Station Path → Option Bin)
    {fallback : Bin → ℝ} (hfb : ProbabilityTheory.IsProbDist fallback)
    (odPairs : Finset (Station × Station))
    (times : Finset (Fin grid.numIntervals))
    (obsFlow : Station × Station → Fin grid.numIntervals → ℝ)
    (qKL : ℝ) {eta : ℝ} (heta : 0 ≤ eta)
    (obsDist : Station × Station → Fin grid.numIntervals → Bin → ℝ)
    (hobs : ∀ wt ∈ thresholdSet odPairs times obsFlow qKL,
      ProbabilityTheory.IsProbDist (obsDist wt.1 wt.2))
    (hobs_pos : ∀ wt ∈ thresholdSet odPairs times obsFlow qKL,
      ∀ x, 0 < obsDist wt.1 wt.2 x)
    (β : CLogitParams d) :
    0 ≤ transitCalibrationObjective ops demand events grid odAlts hOD attr cf classifyBin
      fallback odPairs times obsFlow qKL eta obsDist β := by
  rw [transitCalibrationObjective_def]
  exact calibrationObjective_nonneg heta
    (fun wt _ ↦ expectedSimJourneyDist_isProbDist ops demand events grid odAlts hOD attr cf
      classifyBin β hfb wt.1 wt.2)
    hobs hobs_pos

/-- Vanishing of `transitCalibrationObjective` at synthetic ground-truth parameters `βStar`. -/
theorem transitCalibrationObjective_self_eq_zero {Station Platform Train Path Bin : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    [Fintype Path] [Fintype Bin] {d : ℕ}
    (ops : TransitOps Station Platform Train Path)
    (demand : List (DemandEntry Station))
    (events : List (TransitEvent Train Platform))
    (grid : TimeGrid)
    (odAlts : Station × Station → Finset Path)
    (hOD : ∀ i : Fin demand.length, (odAlts (demand[i].origin, demand[i].dest)).Nonempty)
    (attr : Path → EuclideanSpace ℝ (Fin d))
    (cf : Path → ℝ)
    (classifyBin : CompletedTrip Station Path → Option Bin)
    (fallback : Bin → ℝ)
    (odPairs : Finset (Station × Station))
    (times : Finset (Fin grid.numIntervals))
    (qKL eta : ℝ)
    (βStar : CLogitParams d) :
    transitCalibrationObjective ops demand events grid odAlts hOD attr cf classifyBin fallback
      odPairs times
      (expectedSimExitFlow ops demand events grid odAlts hOD attr cf βStar)
      qKL eta
      (fun w t ↦ expectedSimJourneyDist ops demand events grid odAlts hOD attr cf
        classifyBin βStar fallback w t)
      βStar = 0 :=
  calibrationObjective_self_eq_zero odPairs times qKL eta
    (expectedSimExitFlow ops demand events grid odAlts hOD attr cf)
    (fun p w t ↦ expectedSimJourneyDist ops demand events grid odAlts hOD attr cf
      classifyBin p fallback w t)
    βStar

/-- Global optimality of synthetic ground-truth parameters `βStar` for
`transitCalibrationObjective`. -/
theorem isMinOn_transitCalibrationObjective_synthetic_groundTruth
    {Station Platform Train Path Bin : Type*}
    [DecidableEq Platform] [DecidableEq Train]
    [Fintype Path] [Fintype Bin] {d : ℕ}
    (ops : TransitOps Station Platform Train Path)
    (demand : List (DemandEntry Station))
    (events : List (TransitEvent Train Platform))
    (grid : TimeGrid)
    (odAlts : Station × Station → Finset Path)
    (hOD : ∀ i : Fin demand.length, (odAlts (demand[i].origin, demand[i].dest)).Nonempty)
    (attr : Path → EuclideanSpace ℝ (Fin d))
    (cf : Path → ℝ)
    (classifyBin : CompletedTrip Station Path → Option Bin)
    {fallback : Bin → ℝ} (hfb : ProbabilityTheory.IsProbDist fallback)
    (odPairs : Finset (Station × Station))
    (times : Finset (Fin grid.numIntervals))
    (qKL : ℝ) {eta : ℝ} (heta : 0 ≤ eta)
    (βStar : CLogitParams d)
    (hobs_pos : ∀ wt ∈
      thresholdSet odPairs times
        (expectedSimExitFlow ops demand events grid odAlts hOD attr cf βStar) qKL,
      ∀ x, 0 < expectedSimJourneyDist ops demand events grid odAlts hOD attr cf
        classifyBin βStar fallback wt.1 wt.2 x) :
    IsMinOn
      (transitCalibrationObjective ops demand events grid odAlts hOD attr cf classifyBin fallback
        odPairs times
        (expectedSimExitFlow ops demand events grid odAlts hOD attr cf βStar)
        qKL eta
        (fun w t ↦ expectedSimJourneyDist ops demand events grid odAlts hOD attr cf
          classifyBin βStar fallback w t))
      Set.univ βStar := by
  refine isMinOn_synthetic_groundTruth odPairs times qKL heta
    (expectedSimExitFlow ops demand events grid odAlts hOD attr cf)
    (fun p w t ↦ expectedSimJourneyDist ops demand events grid odAlts hOD attr cf
      classifyBin p fallback w t)
    βStar ?_ hobs_pos
  intro β _ _
  exact expectedSimJourneyDist_isProbDist ops demand events grid odAlts hOD attr cf
    classifyBin β hfb _ _

end SimulatorCoupling

/-! ### CORS Radial-Basis Response Surface Surrogate $\hat{Z}(\boldsymbol{\beta})$ -/

section CORSSurrogate

/-- Flatten `CLogitParams d` into `EuclideanSpace ℝ (Fin (d + 1))` by appending `betaF` as the
last coordinate, for radial-basis surrogate interpolation in CORS (Section 3.4). -/
noncomputable def CLogitParams.toEuclidean {d : ℕ} (p : CLogitParams d) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc p.betaX.ofLp p.betaF)

lemma CLogitParams.toEuclidean_def {d : ℕ} (p : CLogitParams d) :
    p.toEuclidean = WithLp.toLp 2 (Fin.snoc p.betaX.ofLp p.betaF) :=
  rfl

/-- Inverse flattening embedding `EuclideanSpace ℝ (Fin (d + 1))` back into `CLogitParams d`. -/
noncomputable def CLogitParams.fromEuclidean {d : ℕ} (y : EuclideanSpace ℝ (Fin (d + 1))) :
    CLogitParams d where
  betaX := WithLp.toLp 2 (Fin.init y.ofLp)
  betaF := y.ofLp (Fin.last d)

@[simp]
lemma CLogitParams.toEuclidean_fromEuclidean {d : ℕ} (y : EuclideanSpace ℝ (Fin (d + 1))) :
    (CLogitParams.fromEuclidean y).toEuclidean = y := by
  ext k
  exact congrFun (Fin.snoc_init_self y.ofLp) k

@[simp]
lemma CLogitParams.fromEuclidean_toEuclidean {d : ℕ} (p : CLogitParams d) :
    CLogitParams.fromEuclidean p.toEuclidean = p := by
  ext k
  · simp [CLogitParams.fromEuclidean, CLogitParams.toEuclidean_def, Fin.init_snoc]
  · simp [CLogitParams.fromEuclidean, CLogitParams.toEuclidean_def, Fin.snoc_last]

/-- Sample data function mapping flattened node `βNodes i` to `zVals i` (0 elsewhere). -/
noncomputable def corsNodalData {d m : ℕ} (βNodes : Fin m → CLogitParams d)
    (zVals : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  @dite ℝ (∃ i, y = (βNodes i).toEuclidean) (Classical.propDecidable _)
    (fun h ↦ zVals (Classical.choose h)) (fun _ ↦ 0)

lemma corsNodalData_node {d m : ℕ} {βNodes : Fin m → CLogitParams d}
    (hinj : Function.Injective (fun i ↦ (βNodes i).toEuclidean))
    (zVals : Fin m → ℝ) (i : Fin m) :
    corsNodalData βNodes zVals (βNodes i).toEuclidean = zVals i := by
  classical
  dsimp [corsNodalData]
  split_ifs with h
  · congr 1
    exact (hinj (Classical.choose_spec h)).symm
  · exact False.elim (h ⟨i, rfl⟩)

/-- CORS radial-basis response surface surrogate $\hat{Z}(\boldsymbol{\beta})$ (Section 3.4),
constructed via polyharmonic spline interpolation (`RadialBasis.polyharmonicInterpolant`) at
evaluated parameter nodes `βNodes`. -/
noncomputable def corsSurrogate {d m : ℕ} (ℓ deg : ℕ)
    (βNodes : Fin m → CLogitParams d) (zVals : Fin m → ℝ) (β : CLogitParams d) : ℝ :=
  RadialBasis.polyharmonicInterpolant (d + 1) ℓ deg
    (fun i ↦ (βNodes i).toEuclidean) (corsNodalData βNodes zVals) β.toEuclidean

lemma corsSurrogate_def {d m : ℕ} (ℓ deg : ℕ)
    (βNodes : Fin m → CLogitParams d) (zVals : Fin m → ℝ) (β : CLogitParams d) :
    corsSurrogate ℓ deg βNodes zVals β =
      RadialBasis.polyharmonicInterpolant (d + 1) ℓ deg
        (fun i ↦ (βNodes i).toEuclidean) (corsNodalData βNodes zVals) β.toEuclidean :=
  rfl

/-- Exact nodal interpolation of the CORS surrogate: when the evaluated parameter nodes are
pairwise distinct and polynomial-unisolvent for degree `deg` with `1 ≤ ℓ` and `ℓ / 2 ≤ deg`,
$\hat{Z}(\boldsymbol{\beta}_i) = Z(\boldsymbol{\beta}_i)$ at every sample point `i`. -/
theorem corsSurrogate_interpolates {d m : ℕ} {ℓ deg : ℕ} (hℓ : 0 < ℓ) (hdeg : ℓ / 2 ≤ deg)
    {βNodes : Fin m → CLogitParams d}
    (hinj : Function.Injective (fun i ↦ (βNodes i).toEuclidean))
    (huni : RadialBasis.IsPolyUnisolventOn (d + 1) deg (fun i ↦ (βNodes i).toEuclidean))
    (zVals : Fin m → ℝ) (i : Fin m) :
    corsSurrogate ℓ deg βNodes zVals (βNodes i) = zVals i := by
  rw [corsSurrogate_def,
    RadialBasis.polyharmonicInterpolant_node_of_isPolyUnisolventOn hℓ hdeg hinj huni
      (corsNodalData βNodes zVals) i]
  exact corsNodalData_node hinj zVals i

/-- Global continuity of the CORS polyharmonic surrogate $\hat{Z}(\boldsymbol{\beta})$ with
respect to the flattened Euclidean parameter topology when `0 < ℓ`. -/
theorem continuous_corsSurrogate {d m : ℕ} {ℓ : ℕ} (hℓ : 0 < ℓ) (deg : ℕ)
    (βNodes : Fin m → CLogitParams d) (zVals : Fin m → ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
      corsSurrogate ℓ deg βNodes zVals (CLogitParams.fromEuclidean x)) := by
  simp only [corsSurrogate_def, CLogitParams.toEuclidean_fromEuclidean]
  exact RadialBasis.continuous_polyharmonicInterpolant hℓ _ _

/-- Off-node $C^\infty$ smoothness of the CORS polyharmonic surrogate away from the evaluated
parameter sample nodes. -/
theorem contDiffAt_corsSurrogate {d m : ℕ} (ℓ deg : ℕ)
    (βNodes : Fin m → CLogitParams d) (zVals : Fin m → ℝ)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : ∀ i, x ≠ (βNodes i).toEuclidean) :
    ContDiffAt ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
      corsSurrogate ℓ deg βNodes zVals (CLogitParams.fromEuclidean y)) x := by
  simp only [corsSurrogate_def, CLogitParams.toEuclidean_fromEuclidean]
  exact RadialBasis.contDiffAt_polyharmonicInterpolant ⊤ _ _
    (by rintro ⟨i, rfl⟩; exact hx i rfl)

end CORSSurrogate

end Papers.arxiv_2401_03121
