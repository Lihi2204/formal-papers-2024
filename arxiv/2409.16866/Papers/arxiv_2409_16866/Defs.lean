module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Wang, Zifan Wang, Karl Henrik
   Johansson, Sandra Hirche, "Risk-averse learning with delayed feedback", arXiv:2409.16866
   (v3), https://arxiv.org/abs/2409.16866. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.16866/README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import PaperLib.Optimization.NonsmoothOptimization.RandomizedSmoothing
public import PaperLib.Optimization.OnlineConvex.DynamicRegret
public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Algorithms for Risk-Averse Learning with Delayed Feedback

This module defines the mathematical objects, delayed-feedback arrival and virtual-timeline maps,
empirical Conditional Value-at-Risk (CVaR) gradient estimators, and online projected zeroth-order
learning algorithms studied in S. Wang, Z. Wang, S. Hirche, and K. H. Johansson,
*Risk-Averse Learning with Delayed Feedback* (`arXiv:2409.16866v3`).

## Main declarations

- `Papers.«arxiv-2409.16866».shrunkenSet`, `Papers.«arxiv-2409.16866».shrunkenPoint`: shrunken
  projection set $\mathcal{X}^\delta = \{x \in \mathcal{X} \mid (1 - \delta / r)^{-1} x \in
  \mathcal{X}\}$ and scaled comparator $(1 - \delta / r) x$.
- `Papers.«arxiv-2409.16866».cvarMeasure`, `Papers.«arxiv-2409.16866».cvar`,
  `Papers.«arxiv-2409.16866».cvarCost`, `Papers.«arxiv-2409.16866».smoothedCvar`:
  Rockafellar–Uryasev $\alpha$-tail CVaR, cost CVaR objective $C_t(x)$, and ball-smoothed
  approximation $C_t^\delta(x)$.
- `Papers.«arxiv-2409.16866».empiricalSampleMeasure`,
  `Papers.«arxiv-2409.16866».empiricalSampleCdf`, `Papers.«arxiv-2409.16866».empiricalCvar`,
  `Papers.«arxiv-2409.16866».onePointGradEst`, `Papers.«arxiv-2409.16866».twoPointGradEst`:
  empirical batch distribution $\hat{F}$, empirical CVaR, and one-point / two-point zeroth-order
  CVaR gradient estimators.
- `Papers.«arxiv-2409.16866».sortedArrivals`, `Papers.«arxiv-2409.16866».arrivalCount`,
  `Papers.«arxiv-2409.16866».cumArrivals`, `Papers.«arxiv-2409.16866».totalArrivals`,
  `Papers.«arxiv-2409.16866».virtualTimeline`, `Papers.«arxiv-2409.16866».virtualToReal`,
  `Papers.«arxiv-2409.16866».virtualDelayShift`, `Papers.«arxiv-2409.16866».cumulativeDelay`,
  `Papers.«arxiv-2409.16866».cumulativeDelayUpper`: delayed-feedback batch arrivals sorted by
  generation time, virtual-to-real timeline map $\mu(\tau)$, auxiliary shift $\tilde{s}_\tau$,
  cumulative virtual delay $D_T = \sum_{\tau=1}^{L_T} \tilde{s}_\tau$, and Lemma 4(2) upper bound
  $\bar{D}_T$.
- `Papers.«arxiv-2409.16866».onePointIterate`, `Papers.«arxiv-2409.16866».onePointPlayed`,
  `Papers.«arxiv-2409.16866».onePointDynamicRegret`,
  `Papers.«arxiv-2409.16866».twoPointIterate`, `Papers.«arxiv-2409.16866».twoPointPlayedPlus`,
  `Papers.«arxiv-2409.16866».twoPointPlayedMinus`,
  `Papers.«arxiv-2409.16866».twoPointDynamicRegret`,
  `Papers.«arxiv-2409.16866».comparatorPathLength`: Algorithm 1 (one-point) and Algorithm 2
  (two-point) state trajectories, played actions, dynamic regrets $\mathrm{DR}_1(T)$ and
  $\mathrm{DR}_2(T)$, and comparator path length $P_T$.

## Source correspondence

Corresponds to `2prelim.tex`, `3one-point.tex`, and `3two-point.tex` in `arXiv:2409.16866v3`:
- `2prelim.tex` (`\label{eq:CVaR def}`, `\label{sec:delay}`, `\label{ass:max delay}`,
  `\label{assumption:convex}`, `\label{assumption:Lipschitz}`,
  `\label{eq:dynamic regret definition}`): decision geometry, CVaR objective, delay arrivals, and
  dynamic regret.
- `3one-point.tex` (`\label{eq:smoothed cvar}`, `\label{eq:sampling requirement}`,
  `\label{eq:sampling example}`, `\label{eq:EDF}`, `\label{eq:estimated gradient}`,
  `\label{eq:gradient descent}`, `\label{alg: one-point}`, `\label{lemma:delay}`,
  `\label{definition:comparator}`): smoothed CVaR, empirical CVaR gradient estimator, Algorithm 1,
  virtual timeline, cumulative virtual delay $D_T$, Lemma 4(2) upper bound $\bar{D}_T$, and
  comparator path length $P_T$.
- `3two-point.tex` (`\label{eq:DR 2}`, `\label{eq:EDF 2}`, `\label{eq:estimated gradient 2}`,
  `\label{alg: two-point}`): two-point empirical CVaR gradient estimator, Algorithm 2, and
  two-point dynamic regret.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16866

open MeasureTheory Filter Set PaperLib
open scoped Pointwise ENNReal NNReal ProbabilityTheory Topology RealInnerProductSpace

/-! ### 1. Decision Set Geometry and Shrunken Projection Domain -/

section DecisionGeometry

variable {d : ℕ}

/-- Shrunken projection domain $\mathcal{X}^\delta = \{x \in \mathcal{X} \mid
(1 - \delta / r)^{-1} x \in \mathcal{X}\}$ ensuring perturbed queries $x \pm \delta u$ remain in
$\mathcal{X}$. -/
def shrunkenSet (X : Set (EuclideanSpace ℝ (Fin d))) (r δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ X | (1 - δ / r)⁻¹ • x ∈ X}

lemma shrunkenSet_def (X : Set (EuclideanSpace ℝ (Fin d))) (r δ : ℝ) :
    shrunkenSet X r δ = {x ∈ X | (1 - δ / r)⁻¹ • x ∈ X} := by
  rfl

@[simp]
theorem mem_shrunkenSet_iff {X : Set (EuclideanSpace ℝ (Fin d))} {r δ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ shrunkenSet X r δ ↔ x ∈ X ∧ (1 - δ / r)⁻¹ • x ∈ X := by
  rfl

/-- Scaled comparator point $(1 - \delta / r) x$ associated with $x \in \mathcal{X}$. -/
def shrunkenPoint (r δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 - δ / r) • x

lemma shrunkenPoint_def (r δ : ℝ) :
    shrunkenPoint (d := d) r δ = fun x ↦ (1 - δ / r) • x := by
  rfl

@[simp]
theorem shrunkenPoint_apply (r δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    shrunkenPoint r δ x = (1 - δ / r) • x := by
  rfl

/-- Every point of `shrunkenSet X r δ` lies in `X`. -/
theorem shrunkenSet_subset (X : Set (EuclideanSpace ℝ (Fin d))) (r δ : ℝ) :
    shrunkenSet X r δ ⊆ X :=
  fun _ hx ↦ hx.1

/-- When $0 \in \mathcal{X}$, $\mathcal{X}$ is convex, $0 < r$, and $0 \le \delta < r$, scaling by
$1 - \delta / r$ maps $\mathcal{X}$ into $\mathcal{X}^\delta$. -/
theorem shrunkenPoint_mem_shrunkenSet {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX_conv : Convex ℝ X) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X)
    {r δ : ℝ} (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδr : δ < r)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    shrunkenPoint r δ x ∈ shrunkenSet X r δ := by
  have h1pos : 0 < 1 - δ / r := by linarith [(div_lt_one hr).mpr hδr]
  refine ⟨?_, ?_⟩
  · have hcomb := hX_conv hx h0 h1pos.le (div_nonneg hδ0 hr.le) (by ring)
    simpa [shrunkenPoint_apply] using hcomb
  · rw [shrunkenPoint_apply, inv_smul_smul₀ h1pos.ne']
    exact hx

/-- Identification $\mathcal{X}^\delta = (1 - \delta / r) \mathcal{X}$ for convex $\mathcal{X}$
containing the origin when $0 \le \delta < r$. -/
theorem shrunkenSet_eq_smul {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX_conv : Convex ℝ X) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X)
    {r δ : ℝ} (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδr : δ < r) :
    shrunkenSet X r δ = (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 - δ / r) • y) '' X := by
  have h1pos : 0 < 1 - δ / r := by linarith [(div_lt_one hr).mpr hδr]
  ext x
  constructor
  · intro hx
    exact ⟨(1 - δ / r)⁻¹ • x, hx.2, smul_inv_smul₀ h1pos.ne' x⟩
  · rintro ⟨y, hy, rfl⟩
    exact shrunkenPoint_mem_shrunkenSet hX_conv h0 hr hδ0 hδr hy

/-- The origin belongs to $\mathcal{X}^\delta$ whenever $0 \in \mathcal{X}$. -/
theorem zero_mem_shrunkenSet {X : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X) (r δ : ℝ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ shrunkenSet X r δ := by
  simp [h0]

/-- Nonemptiness of $\mathcal{X}^\delta$ whenever $0 \in \mathcal{X}$. -/
theorem shrunkenSet_nonempty {X : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X) (r δ : ℝ) :
    (shrunkenSet X r δ).Nonempty :=
  ⟨0, zero_mem_shrunkenSet h0 r δ⟩

/-- Convexity of $\mathcal{X}^\delta$ when $\mathcal{X}$ is convex. -/
theorem convex_shrunkenSet {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX_conv : Convex ℝ X) (r δ : ℝ) :
    Convex ℝ (shrunkenSet X r δ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hX_conv hx.1 hy.1 ha hb hab, ?_⟩
  rw [smul_add, smul_comm _ a, smul_comm _ b]
  exact hX_conv hx.2 hy.2 ha hb hab

/-- Closedness of $\mathcal{X}^\delta$ when $\mathcal{X}$ is closed. -/
theorem isClosed_shrunkenSet {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX_cl : IsClosed X) (r δ : ℝ) :
    IsClosed (shrunkenSet X r δ) :=
  hX_cl.inter (hX_cl.preimage (continuous_const_smul _))

/-- Compactness of $\mathcal{X}^\delta$ when $\mathcal{X}$ is compact. -/
theorem isCompact_shrunkenSet {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX_comp : IsCompact X) (r δ : ℝ) :
    IsCompact (shrunkenSet X r δ) :=
  hX_comp.of_isClosed_subset (isClosed_shrunkenSet hX_comp.isClosed r δ) (shrunkenSet_subset X r δ)

/-- Minkowski safety (`3one-point.tex:97-101`): if $r \mathbb{B} \subseteq \mathcal{X}$ and
$\mathcal{X}$ is convex with $0 < r$ and $0 \le \delta < r$, then $x + \delta u \in \mathcal{X}$
for every $x \in \mathcal{X}^\delta$ and $\|u\| \le 1$. -/
theorem add_smul_mem_of_mem_shrunkenSet {X : Set (EuclideanSpace ℝ (Fin d))} {r δ : ℝ}
    (hX_conv : Convex ℝ X) (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδr : δ < r)
    {x u : EuclideanSpace ℝ (Fin d)} (hx : x ∈ shrunkenSet X r δ) (hu : ‖u‖ ≤ 1) :
    x + δ • u ∈ X := by
  have h1pos : 0 < 1 - δ / r := by linarith [(div_lt_one hr).mpr hδr]
  have hru_mem : r • u ∈ X := by
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hu
  have heq : x + δ • u = (1 - δ / r) • ((1 - δ / r)⁻¹ • x) + (δ / r) • (r • u) := by
    rw [smul_inv_smul₀ h1pos.ne', smul_smul, div_mul_cancel₀ δ hr.ne']
  rw [heq]
  exact hX_conv hx.2 hru_mem h1pos.le (div_nonneg hδ0 hr.le) (by ring)

/-- Antithetic Minkowski safety: $x - \delta u \in \mathcal{X}$ for every $x \in \mathcal{X}^\delta$
and $\|u\| \le 1$. -/
theorem sub_smul_mem_of_mem_shrunkenSet {X : Set (EuclideanSpace ℝ (Fin d))} {r δ : ℝ}
    (hX_conv : Convex ℝ X) (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδr : δ < r)
    {x u : EuclideanSpace ℝ (Fin d)} (hx : x ∈ shrunkenSet X r δ) (hu : ‖u‖ ≤ 1) :
    x - δ • u ∈ X := by
  have hneg : x - δ • u = x + δ • (-u) := by rw [smul_neg, sub_eq_add_neg]
  rw [hneg]
  exact add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0 hδr hx (by simpa using hu)

end DecisionGeometry

/-! ### 2. CVaR, Smoothed CVaR, Empirical CDF, and Zeroth-Order Gradient Estimators -/

section RiskAndEstimators

/-- Measure-level $\mathrm{CVaR}_\alpha(\mu)$ at tail probability $\alpha \in (0, 1]$, defined as
`ProbabilityTheory.expectedShortfall μ (1 - α)`. -/
def cvarMeasure (μ : Measure ℝ) (α : ℝ) : ℝ :=
  ProbabilityTheory.expectedShortfall μ (1 - α)

lemma cvarMeasure_def (μ : Measure ℝ) :
    cvarMeasure μ = fun α ↦ ProbabilityTheory.expectedShortfall μ (1 - α) := by
  rfl

@[simp]
theorem cvarMeasure_apply (μ : Measure ℝ) (α : ℝ) :
    cvarMeasure μ α = ProbabilityTheory.expectedShortfall μ (1 - α) := by
  rfl

/-- Random-variable $\mathrm{CVaR}_\alpha[Z]$ on $(\Xi, \mathbb{P})$ at tail probability
$\alpha \in (0, 1]$. -/
def cvar {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (α : ℝ) (Z : Ξ → ℝ) : ℝ :=
  ProbabilityTheory.rvExpectedShortfall P (1 - α) Z

lemma cvar_def {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (α : ℝ) :
    cvar P α = ProbabilityTheory.rvExpectedShortfall P (1 - α) := by
  rfl

@[simp]
theorem cvar_apply {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (α : ℝ) (Z : Ξ → ℝ) :
    cvar P α Z = ProbabilityTheory.rvExpectedShortfall P (1 - α) Z := by
  rfl

/-- Pushforward characterization `cvar P α Z = cvarMeasure (P.map Z) α`. -/
theorem cvar_eq_cvarMeasure_map {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) (α : ℝ) (Z : Ξ → ℝ) :
    cvar P α Z = cvarMeasure (P.map Z) α := by
  rw [cvar_apply, ProbabilityTheory.rvExpectedShortfall_apply, cvarMeasure_apply]

/-- Risk-averse objective $C(x) = \mathrm{CVaR}_\alpha[J(x, \xi)]$ (`\label{eq:CVaR def}`). -/
def cvarCost {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (α : ℝ)
    (J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cvar P α (J x)

lemma cvarCost_def {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (α : ℝ)
    (J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) :
    cvarCost P α J = fun x ↦ cvar P α (J x) := by
  rfl

@[simp]
theorem cvarCost_apply {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (α : ℝ)
    (J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cvarCost P α J x = cvar P α (J x) := by
  rfl

/-- Ball-smoothed CVaR objective $C^\delta(x) = \mathbb{E}_{v \sim \mathbb{B}^d}[C(x + \delta v)]$
satisfying the Flaxman–Kalai–McMahan spherical gradient identity (`\label{eq:smoothed cvar}`). -/
def smoothedCvar {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (α δ : ℝ)
    (J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  NonsmoothOptimization.ballSmoothedFun δ (cvarCost P α J) x

lemma smoothedCvar_def {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (α δ : ℝ)
    (J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) :
    smoothedCvar P α δ J = NonsmoothOptimization.ballSmoothedFun δ (cvarCost P α J) := by
  rfl

@[simp]
theorem smoothedCvar_apply {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (α δ : ℝ)
    (J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    smoothedCvar P α δ J x = NonsmoothOptimization.ballSmoothedFun δ (cvarCost P α J) x := by
  rfl

/-- Empirical probability measure $\hat{P} = \frac{1}{m} \sum_{i=1}^m \delta_{v_i}$ of a finite
cost batch `vals : Fin m → ℝ` (totalized to `0` when `m = 0`). -/
def empiricalSampleMeasure {m : ℕ} (vals : Fin m → ℝ) : Measure ℝ :=
  if hm : 0 < m then
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    (TauCeti.Probability.empiricalMeasureOfFintype vals : Measure ℝ)
  else 0

lemma empiricalSampleMeasure_def {m : ℕ} (vals : Fin m → ℝ) :
    empiricalSampleMeasure vals =
      if hm : 0 < m then
        let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        (TauCeti.Probability.empiricalMeasureOfFintype vals : Measure ℝ)
      else 0 := by
  rfl

/-- Evaluation of `empiricalSampleMeasure` for nonempty batches `0 < m`. -/
theorem empiricalSampleMeasure_of_pos {m : ℕ} (hm : 0 < m) (vals : Fin m → ℝ) :
    empiricalSampleMeasure vals =
      (let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
       (TauCeti.Probability.empiricalMeasureOfFintype vals : Measure ℝ)) := by
  rw [empiricalSampleMeasure_def, dite_eq_left hm]

/-- Empirical cumulative distribution function $\hat{F}(y) = \frac{1}{m} \sum_{i=1}^m
\mathbf{1}\{v_i \le y\}$ (`\label{eq:EDF}`, `\label{eq:EDF 2}`). -/
def empiricalSampleCdf {m : ℕ} (vals : Fin m → ℝ) (y : ℝ) : ℝ :=
  ProbabilityTheory.cdf (empiricalSampleMeasure vals) y

lemma empiricalSampleCdf_def {m : ℕ} (vals : Fin m → ℝ) (y : ℝ) :
    empiricalSampleCdf vals y = ProbabilityTheory.cdf (empiricalSampleMeasure vals) y := by
  rfl

/-- Explicit normalized indicator-sum formula for `empiricalSampleCdf` when `0 < m`. -/
theorem empiricalSampleCdf_eq_sum {m : ℕ} (hm : 0 < m) (vals : Fin m → ℝ) (y : ℝ) :
    empiricalSampleCdf vals y =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (Set.Iic y).indicator (1 : ℝ → ℝ) (vals i) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [empiricalSampleCdf_def, empiricalSampleMeasure_of_pos hm]
  simpa [ProbabilityTheory.empiricalCdfOfFintype_def, Fintype.card_fin] using
    ProbabilityTheory.empiricalCdfOfFintype_apply vals y

/-- Empirical CVaR estimate $\mathrm{CVaR}_\alpha[\hat{F}]$ of a finite sample batch `vals`. -/
def empiricalCvar {m : ℕ} (α : ℝ) (vals : Fin m → ℝ) : ℝ :=
  cvarMeasure (empiricalSampleMeasure vals) α

lemma empiricalCvar_def {m : ℕ} (α : ℝ) :
    empiricalCvar (m := m) α = fun vals ↦ cvarMeasure (empiricalSampleMeasure vals) α := by
  rfl

@[simp]
theorem empiricalCvar_apply {m : ℕ} (α : ℝ) (vals : Fin m → ℝ) :
    empiricalCvar α vals =
      ProbabilityTheory.expectedShortfall (empiricalSampleMeasure vals) (1 - α) := by
  rfl

/-- One-point zeroth-order CVaR gradient estimator $\hat{g} = \frac{d}{\delta}
\mathrm{CVaR}_\alpha[\hat{F}] u$ (`\label{eq:estimated gradient}`). -/
def onePointGradEst {d m : ℕ} (α δ : ℝ) (vals : Fin m → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((d : ℝ) / δ * empiricalCvar α vals) • u

lemma onePointGradEst_def {d m : ℕ} (α δ : ℝ) (vals : Fin m → ℝ) :
    onePointGradEst (d := d) α δ vals = fun u ↦ ((d : ℝ) / δ * empiricalCvar α vals) • u := by
  rfl

@[simp]
theorem onePointGradEst_apply {d m : ℕ} (α δ : ℝ) (vals : Fin m → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    onePointGradEst α δ vals u = ((d : ℝ) / δ * empiricalCvar α vals) • u := by
  rfl

/-- Two-point zeroth-order CVaR gradient estimator $\bar{g} = \frac{d}{2\delta}
(\mathrm{CVaR}_\alpha[\hat{F}^1] - \mathrm{CVaR}_\alpha[\hat{F}^2]) u$
(`\label{eq:estimated gradient 2}`). -/
def twoPointGradEst {d m : ℕ} (α δ : ℝ) (vals₁ vals₂ : Fin m → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((d : ℝ) / (2 * δ) * (empiricalCvar α vals₁ - empiricalCvar α vals₂)) • u

lemma twoPointGradEst_def {d m : ℕ} (α δ : ℝ) (vals₁ vals₂ : Fin m → ℝ) :
    twoPointGradEst (d := d) α δ vals₁ vals₂ =
      fun u ↦ ((d : ℝ) / (2 * δ) * (empiricalCvar α vals₁ - empiricalCvar α vals₂)) • u := by
  rfl

@[simp]
theorem twoPointGradEst_apply {d m : ℕ} (α δ : ℝ) (vals₁ vals₂ : Fin m → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    twoPointGradEst α δ vals₁ vals₂ u =
      ((d : ℝ) / (2 * δ) * (empiricalCvar α vals₁ - empiricalCvar α vals₂)) • u := by
  rfl

/-- Polynomial sampling schedule $m_t = \lceil b (T - t)^a \rceil$ (0-indexed version of
`\label{eq:sampling example}`). -/
def polySamplingSchedule (b a : ℝ) (T : ℕ) (t : Fin T) : ℕ :=
  ⌈b * ((T - t.val : ℕ) : ℝ) ^ a⌉₊

lemma polySamplingSchedule_def (b a : ℝ) (T : ℕ) (t : Fin T) :
    polySamplingSchedule b a T t = ⌈b * ((T - t.val : ℕ) : ℝ) ^ a⌉₊ := by
  rfl

end RiskAndEstimators

/-! ### 3. Delayed Feedback Arrival Batches and Virtual Timeline -/

section DelayModel

/-- Generation slots arriving at slot `t : Fin T`, sorted in strictly increasing order of their
generating time (`2prelim.tex:41-45`). -/
def sortedArrivals {T : ℕ} (delays : Fin T → ℕ) (t : Fin T) : List (Fin T) :=
  (List.finRange T).filter fun s ↦ decide (s.val + delays s = t.val)

lemma sortedArrivals_def {T : ℕ} (delays : Fin T → ℕ) (t : Fin T) :
    sortedArrivals delays t =
      (List.finRange T).filter fun s ↦ decide (s.val + delays s = t.val) := by
  rfl

@[simp]
theorem mem_sortedArrivals_iff {T : ℕ} {delays : Fin T → ℕ} {t s : Fin T} :
    s ∈ sortedArrivals delays t ↔ s.val + delays s = t.val := by
  simp [sortedArrivals_def]

/-- Every slot arriving at time `t` was generated at or before time `t` (`s ≤ t`). -/
theorem le_of_mem_sortedArrivals {T : ℕ} {delays : Fin T → ℕ} {t s : Fin T}
    (hs : s ∈ sortedArrivals delays t) : s.val ≤ t.val := by
  have h := mem_sortedArrivals_iff.mp hs
  omega

/-- Number of feedback batches $\Delta_t$ arriving at real time slot `t`. -/
def arrivalCount {T : ℕ} (delays : Fin T → ℕ) (t : Fin T) : ℕ :=
  (sortedArrivals delays t).length

lemma arrivalCount_def {T : ℕ} (delays : Fin T → ℕ) (t : Fin T) :
    arrivalCount delays t = (sortedArrivals delays t).length := by
  rfl

/-- Concatenated virtual timeline of all feedback batches utilized over the horizon
`0, ..., T - 1` (`3one-point.tex:134-164`). -/
def virtualTimeline {T : ℕ} (delays : Fin T → ℕ) : List (Fin T) :=
  (List.finRange T).flatMap (sortedArrivals delays)

lemma virtualTimeline_def {T : ℕ} (delays : Fin T → ℕ) :
    virtualTimeline delays = (List.finRange T).flatMap (sortedArrivals delays) := by
  rfl

/-- Cumulative number of feedback batches $L_k = \sum_{j < k} \Delta_j$ received during the first
`k` real slots (`k = 0` gives $L_0 = 0$; `k = T` gives $L_T$). -/
def cumArrivals {T : ℕ} (delays : Fin T → ℕ) (k : ℕ) : ℕ :=
  (((List.finRange T).take k).flatMap (sortedArrivals delays)).length

lemma cumArrivals_def {T : ℕ} (delays : Fin T → ℕ) (k : ℕ) :
    cumArrivals delays k =
      (((List.finRange T).take k).flatMap (sortedArrivals delays)).length := by
  rfl

@[simp]
theorem cumArrivals_zero {T : ℕ} (delays : Fin T → ℕ) :
    cumArrivals delays 0 = 0 := by
  simp [cumArrivals_def]

/-- Total number of feedback batches $L_T$ received over the horizon `T`. -/
def totalArrivals {T : ℕ} (delays : Fin T → ℕ) : ℕ :=
  (virtualTimeline delays).length

lemma totalArrivals_def {T : ℕ} (delays : Fin T → ℕ) :
    totalArrivals delays = (virtualTimeline delays).length := by
  rfl

@[simp]
theorem cumArrivals_horizon {T : ℕ} (delays : Fin T → ℕ) :
    cumArrivals delays T = totalArrivals delays := by
  rw [cumArrivals_def, totalArrivals_def, virtualTimeline_def,
    List.take_of_length_le (by simp)]

/-- Virtual-to-real timeline map $\mu : \{0, \dots, L_T - 1\} \to \{0, \dots, T - 1\}$ sending the
$\tau$-th utilized batch to its generating real slot (`3one-point.tex:146`). -/
def virtualToReal {T : ℕ} (delays : Fin T → ℕ) (τ : Fin (totalArrivals delays)) : Fin T :=
  (virtualTimeline delays)[τ.val]'(by exact τ.isLt)

lemma virtualToReal_def {T : ℕ} (delays : Fin T → ℕ) (τ : Fin (totalArrivals delays)) :
    virtualToReal delays τ = (virtualTimeline delays)[τ.val]'(by exact τ.isLt) := by
  rfl

/-- Auxiliary virtual delay shift $\tilde{s}_\tau = \tau - L_{\mu(\tau)}$ (0-indexed form of
$\tilde{s}_\tau = \tau - 1 - L_{\mu(\tau) - 1}$ in `3one-point.tex:160`). -/
def virtualDelayShift {T : ℕ} (delays : Fin T → ℕ) (τ : Fin (totalArrivals delays)) : ℤ :=
  (τ.val : ℤ) - (cumArrivals delays (virtualToReal delays τ).val : ℤ)

lemma virtualDelayShift_def {T : ℕ} (delays : Fin T → ℕ) :
    virtualDelayShift delays =
      fun τ ↦ (τ.val : ℤ) - (cumArrivals delays (virtualToReal delays τ).val : ℤ) := by
  rfl

@[simp]
theorem virtualDelayShift_apply {T : ℕ} (delays : Fin T → ℕ) (τ : Fin (totalArrivals delays)) :
    virtualDelayShift delays τ =
      (τ.val : ℤ) - (cumArrivals delays (virtualToReal delays τ).val : ℤ) := by
  rfl

/-- Actual cumulative virtual delay $D_T = \sum_{\tau=1}^{L_T} \tilde{s}_\tau$
(`3one-point.tex:163, 239`, `3two-point.tex:103`). -/
def cumulativeDelay {T : ℕ} (delays : Fin T → ℕ) : ℝ :=
  ∑ τ : Fin (totalArrivals delays), (virtualDelayShift delays τ : ℝ)

lemma cumulativeDelay_def {T : ℕ} (delays : Fin T → ℕ) :
    cumulativeDelay delays =
      ∑ τ : Fin (totalArrivals delays), (virtualDelayShift delays τ : ℝ) := by
  rfl

/-- Lemma 4(2) cumulative-delay upper bound $\bar{D}_T = \sum_{t=1}^{L_T - 2\bar{d} - 1} d_t +
\bar{d} L_T - \frac{\bar{d}^2 + \bar{d}}{2}$ (`\label{lemma:delay}`, `3one-point.tex:240`). -/
def cumulativeDelayUpper {T : ℕ} (delays : Fin T → ℕ) (dBar : ℕ) : ℝ :=
  (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val + 2 * dBar + 1 < totalArrivals delays),
      (delays s : ℝ)) +
    (dBar : ℝ) * (totalArrivals delays : ℝ) - ((dBar : ℝ) ^ 2 + (dBar : ℝ)) / 2

lemma cumulativeDelayUpper_def {T : ℕ} (delays : Fin T → ℕ) (dBar : ℕ) :
    cumulativeDelayUpper delays dBar =
      (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val + 2 * dBar + 1 < totalArrivals delays),
          (delays s : ℝ)) +
        (dBar : ℝ) * (totalArrivals delays : ℝ) - ((dBar : ℝ) ^ 2 + (dBar : ℝ)) / 2 := by
  rfl

end DelayModel

/-! ### 4. Algorithms 1 & 2, Comparator Path Length, and Dynamic Regret -/

section AlgorithmsAndRegret

/-- Comparator path length $\mathcal{P}_T = \sum_{t=1}^{T-1} \|x_t^\ast - x_{t+1}^\ast\|$
(`\label{definition:comparator}`), expressed via `Optimization.pathLength`. -/
def comparatorPathLength {d : ℕ} (T : ℕ) (xStar : ℕ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Optimization.pathLength xStar T

lemma comparatorPathLength_def {d : ℕ} (T : ℕ) (xStar : ℕ → EuclideanSpace ℝ (Fin d)) :
    comparatorPathLength T xStar = Optimization.pathLength xStar T := by
  rfl

@[simp]
theorem comparatorPathLength_apply {d : ℕ} (T : ℕ) (xStar : ℕ → EuclideanSpace ℝ (Fin d)) :
    comparatorPathLength T xStar = ∑ t ∈ Finset.range (T - 1), ‖xStar (t + 1) - xStar t‖ :=
  Optimization.pathLength_def xStar T

/-- Real-slot decision sequence $x_0, x_1, \dots, x_T$ produced by Algorithm 1
(one-point risk-averse learning with delayed feedback, `\label{alg: one-point}`). -/
def onePointIterate {d T : ℕ} {Ξ : Type*}
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : Fin T → ℕ) (delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ : ∀ t : Fin T, Fin (m t) → Ξ) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | t + 1 =>
    if ht : t < T then
      ((sortedArrivals delays ⟨t, ht⟩).attach).foldl
        (fun cur s ↦
          let xGen := onePointIterate X r δ α η x₀ m delays J u ξ s.1.val
          let xHat := xGen + δ • (u s.1 : EuclideanSpace ℝ (Fin d))
          let gHat := onePointGradEst α δ (fun i ↦ J s.1 xHat (ξ s.1 i))
            (u s.1 : EuclideanSpace ℝ (Fin d))
          Optimization.convexProj (shrunkenSet X r δ) (cur - η • gHat))
        (onePointIterate X r δ α η x₀ m delays J u ξ t)
    else
      onePointIterate X r δ α η x₀ m delays J u ξ t
termination_by k => k
decreasing_by
  all_goals first | omega | exact Nat.lt_succ_of_le (le_of_mem_sortedArrivals s.2)

@[simp]
theorem onePointIterate_zero {d T : ℕ} {Ξ : Type*}
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : Fin T → ℕ) (delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ : ∀ t : Fin T, Fin (m t) → Ξ) :
    onePointIterate X r δ α η x₀ m delays J u ξ 0 = x₀ := by
  rw [onePointIterate]

/-- One-step unfolding of `onePointIterate` at real slot `t < T`. -/
theorem onePointIterate_succ_of_lt {d T : ℕ} {Ξ : Type*}
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : Fin T → ℕ) (delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ : ∀ t : Fin T, Fin (m t) → Ξ) {t : ℕ} (ht : t < T) :
    onePointIterate X r δ α η x₀ m delays J u ξ (t + 1) =
      (sortedArrivals delays ⟨t, ht⟩).foldl
        (fun cur s ↦
          let xGen := onePointIterate X r δ α η x₀ m delays J u ξ s.val
          let xHat := xGen + δ • (u s : EuclideanSpace ℝ (Fin d))
          let gHat := onePointGradEst α δ (fun i ↦ J s xHat (ξ s i))
            (u s : EuclideanSpace ℝ (Fin d))
          Optimization.convexProj (shrunkenSet X r δ) (cur - η • gHat))
        (onePointIterate X r δ α η x₀ m delays J u ξ t) := by
  conv_lhs => rw [onePointIterate]
  rw [dite_eq_left ht]
  simp

/-- Perturbed action $\hat{x}_t = x_t + \delta u_t$ played by Algorithm 1 at slot `t : Fin T`. -/
def onePointPlayed {d T : ℕ} {Ξ : Type*}
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : Fin T → ℕ) (delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ : ∀ t : Fin T, Fin (m t) → Ξ) (t : Fin T) : EuclideanSpace ℝ (Fin d) :=
  onePointIterate X r δ α η x₀ m delays J u ξ t.val + δ • (u t : EuclideanSpace ℝ (Fin d))

lemma onePointPlayed_def {d T : ℕ} {Ξ : Type*}
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : Fin T → ℕ) (delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ : ∀ t : Fin T, Fin (m t) → Ξ) (t : Fin T) :
    onePointPlayed X r δ α η x₀ m delays J u ξ t =
      onePointIterate X r δ α η x₀ m delays J u ξ t.val + δ • (u t : EuclideanSpace ℝ (Fin d)) := by
  rfl

/-- One-point dynamic regret $\mathrm{DR}_1(T) = \sum_{t=1}^T C_t(\hat{x}_t) -
\sum_{t=1}^T C_t(x_t^\ast)$ (`\label{eq:dynamic regret definition}`). -/
def onePointDynamicRegret {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : Fin T → ℕ) (delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ : ∀ t : Fin T, Fin (m t) → Ξ) : ℝ :=
  ∑ t : Fin T,
    (cvarCost P α (J t) (onePointPlayed X r δ α η x₀ m delays J u ξ t) -
      cvarCost P α (J t) (xStar t.val))

lemma onePointDynamicRegret_def {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : Fin T → ℕ) (delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ : ∀ t : Fin T, Fin (m t) → Ξ) :
    onePointDynamicRegret P X r δ α η x₀ m delays J xStar u ξ =
      ∑ t : Fin T,
        (cvarCost P α (J t) (onePointPlayed X r δ α η x₀ m delays J u ξ t) -
          cvarCost P α (J t) (xStar t.val)) := by
  rfl

/-- Real-slot decision sequence $x_0, x_1, \dots, x_T$ produced by Algorithm 2
(two-point risk-averse learning with delayed feedback, `\label{alg: two-point}`). -/
def twoPointIterate {d T : ℕ} {Ξ : Type*}
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : Fin T → ℕ) (delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | t + 1 =>
    if ht : t < T then
      ((sortedArrivals delays ⟨t, ht⟩).attach).foldl
        (fun cur s ↦
          let xGen := twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂ s.1.val
          let xPlus := xGen + δ • (u s.1 : EuclideanSpace ℝ (Fin d))
          let xMinus := xGen - δ • (u s.1 : EuclideanSpace ℝ (Fin d))
          let gBar := twoPointGradEst α δ
            (fun i ↦ J s.1 xPlus (ξ₁ s.1 i)) (fun i ↦ J s.1 xMinus (ξ₂ s.1 i))
            (u s.1 : EuclideanSpace ℝ (Fin d))
          Optimization.convexProj (shrunkenSet X r δ) (cur - η • gBar))
        (twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂ t)
    else
      twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂ t
termination_by k => k
decreasing_by
  all_goals first | omega | exact Nat.lt_succ_of_le (le_of_mem_sortedArrivals s.2)

@[simp]
theorem twoPointIterate_zero {d T : ℕ} {Ξ : Type*}
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : Fin T → ℕ) (delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) :
    twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂ 0 = x₀ := by
  rw [twoPointIterate]

/-- One-step unfolding of `twoPointIterate` at real slot `t < T`. -/
theorem twoPointIterate_succ_of_lt {d T : ℕ} {Ξ : Type*}
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : Fin T → ℕ) (delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) {t : ℕ} (ht : t < T) :
    twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂ (t + 1) =
      (sortedArrivals delays ⟨t, ht⟩).foldl
        (fun cur s ↦
          let xGen := twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂ s.val
          let xPlus := xGen + δ • (u s : EuclideanSpace ℝ (Fin d))
          let xMinus := xGen - δ • (u s : EuclideanSpace ℝ (Fin d))
          let gBar := twoPointGradEst α δ
            (fun i ↦ J s xPlus (ξ₁ s i)) (fun i ↦ J s xMinus (ξ₂ s i))
            (u s : EuclideanSpace ℝ (Fin d))
          Optimization.convexProj (shrunkenSet X r δ) (cur - η • gBar))
        (twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂ t) := by
  conv_lhs => rw [twoPointIterate]
  rw [dite_eq_left ht]
  simp

/-- Positive perturbed action $\hat{x}_t^1 = x_t + \delta u_t$ played by Algorithm 2. -/
def twoPointPlayedPlus {d T : ℕ} {Ξ : Type*}
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : Fin T → ℕ) (delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) (t : Fin T) : EuclideanSpace ℝ (Fin d) :=
  twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂ t.val + δ • (u t : EuclideanSpace ℝ (Fin d))

lemma twoPointPlayedPlus_def {d T : ℕ} {Ξ : Type*}
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : Fin T → ℕ) (delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) (t : Fin T) :
    twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ t =
      twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂ t.val +
        δ • (u t : EuclideanSpace ℝ (Fin d)) := by
  rfl

/-- Negative perturbed action $\hat{x}_t^2 = x_t - \delta u_t$ played by Algorithm 2. -/
def twoPointPlayedMinus {d T : ℕ} {Ξ : Type*}
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : Fin T → ℕ) (delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) (t : Fin T) : EuclideanSpace ℝ (Fin d) :=
  twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂ t.val - δ • (u t : EuclideanSpace ℝ (Fin d))

lemma twoPointPlayedMinus_def {d T : ℕ} {Ξ : Type*}
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : Fin T → ℕ) (delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) (t : Fin T) :
    twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ t =
      twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂ t.val -
        δ • (u t : EuclideanSpace ℝ (Fin d)) := by
  rfl

/-- Two-point dynamic regret $\mathrm{DR}_2(T) = \sum_{t=1}^T \frac{1}{2}(C_t(\hat{x}_t^1) +
C_t(\hat{x}_t^2)) - \sum_{t=1}^T C_t(x_t^\ast)$ (`\label{eq:DR 2}` at `3two-point.tex:95`). -/
def twoPointDynamicRegret {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : Fin T → ℕ) (delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) : ℝ :=
  ∑ t : Fin T,
    ((cvarCost P α (J t) (twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ t) +
        cvarCost P α (J t) (twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ t)) / 2 -
      cvarCost P α (J t) (xStar t.val))

lemma twoPointDynamicRegret_def {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : Fin T → ℕ) (delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) :
    twoPointDynamicRegret P X r δ α η x₀ m delays J xStar u ξ₁ ξ₂ =
      ∑ t : Fin T,
        ((cvarCost P α (J t) (twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ t) +
            cvarCost P α (J t) (twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ t)) / 2 -
          cvarCost P α (J t) (xStar t.val)) := by
  rfl

end AlgorithmsAndRegret

end Papers.arxiv_2409_16866
