module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinzi Zhang, Ashok Cutkosky, "Random
   Scaling and Momentum for Non-smooth Non-convex Optimization", arXiv:2405.09742 (v1),
   https://arxiv.org/abs/2405.09742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions and Standing Optimization Framework for arXiv:2405.09742v1

This module establishes the foundational definitions and algorithmic recursions for the
formalization of *Random Scaling and Momentum for Non-smooth Non-convex Optimization*
(`arXiv:2405.09742v1`).

## Main declarations

- `stationarityNorm`, `IsCStationary`: the `(c, ε)`-stationarity norm `‖∇F(x)‖_c` and predicate
  from Definition 2.2 (`\label{def:stationary-point}`), together with unfolding lemmas,
  nonnegativity, infimum witness bounds, continuity/measurability for differentiable Lipschitz
  objectives (`continuous_stationarityNorm`, `measurable_stationarityNorm`), and a concrete
  quadratic witness.
- `IsGoldsteinStationary`: the `(δ, ε)`-Goldstein stationarity criterion requiring a zero-mean
  perturbation supported in `closedBall x δ`.
- `IsLipschitzObjective`, `HasBoundedSuboptimality`, `HasStochasticGradOracle`: standing
  assumptions for differentiable `G`-Lipschitz objectives with bounded suboptimality gap and
  unbiased bounded-variance stochastic gradients (`\label{as:optimization}`).
- `integral_gradient_line_eq_sub`: fundamental theorem of calculus along line segments for any
  differentiable `G`-Lipschitz objective, repairing the sign reversal in `\label{as:optimization}`.
- `gradient_measurable_of_differentiable`: Borel measurability of `gradient F` on finite-dimensional
  real inner product spaces for any differentiable `F`.
- `ocoRegret`: cumulative online convex optimization regret (`\label{sec:pre}`).
- `expO2NCTrace`, `expO2NCIterate`, `expO2NCAction`, `expO2NCGrad`, `expO2NCWeight`,
  `expO2NCAvg`, `expO2NCOutputDist`, `expO2NCComparator`, `expO2NCLoss`: the Exponentiated O2NC
  algorithm (`\label{alg:O2NC-exp-avg}`), weighted average equivalence, and comparator/loss.
- `o2ncOriginalIterate`, `o2ncOriginalMidpoint`, `o2ncOriginalBlockAvg`: original O2NC
  recursion (`\label{alg:o2nc-original}`).
- `omdCompositeObjective`, `ogdImplicitObjective`, `ogdImplicitUpdate`, `ogdExplicitUpdate`,
  `sgdmExpMomentum`, `sgdmExpIterate`: composite OMD and SGDM update definitions
  (`\label{eq:omd-update}`, `\label{thm:OGD-brief}`, `\label{eq:ogd-explicit}`,
  `\label{eq:sgdm-1}`).

## Source correspondence

- `preliminary.tex`: `\label{as:optimization}`, online learning regret `\label{sec:pre}`.
- `pre_nonsmooth.tex`: Goldstein stationarity, `\label{def:stationary-point}`.
- `pre_o2nc.tex`: `\label{alg:o2nc-original}`.
- `o2nc.tex`: `\label{alg:O2NC-exp-avg}`, `\label{eq:eo2nc-u}`.
- `sgdm.tex`: `\label{eq:omd-update}`, `\label{thm:OGD-brief}`, `\label{eq:ogd-explicit}`,
  `\label{eq:sgdm-1}`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2405_09742

/-! ### Non-smooth stationarity criteria (`Definition \ref{def:stationary-point}`) -/

section Stationarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The `(c, ·)`-stationarity functional `‖∇F(x)‖_c` defined as the infimum of
`‖𝔼[∇F(y)]‖ + c * 𝔼‖y - x‖ ^ 2` over Borel probability distributions `P` on `E` with
`𝔼[y] = x` for which `id`, `gradient F`, and `fun y ↦ ‖y - x‖ ^ 2` are `P`-integrable. -/
def stationarityNorm [MeasurableSpace E] (F : E → ℝ) (c : ℝ) (x : E) : ℝ :=
  sInf {v : ℝ | ∃ P : Measure E, IsProbabilityMeasure P ∧
    Integrable id P ∧ Integrable (gradient F) P ∧
    Integrable (fun y : E ↦ ‖y - x‖ ^ 2) P ∧
    (∫ y : E, y ∂P) = x ∧
    v = ‖∫ y : E, gradient F y ∂P‖ + c * ∫ y : E, ‖y - x‖ ^ 2 ∂P}

/-- Definitional unfolding of `stationarityNorm`. -/
theorem stationarityNorm_def [MeasurableSpace E] (F : E → ℝ) (c : ℝ) (x : E) :
    stationarityNorm F c x =
      sInf {v : ℝ | ∃ P : Measure E, IsProbabilityMeasure P ∧
        Integrable id P ∧ Integrable (gradient F) P ∧
        Integrable (fun y : E ↦ ‖y - x‖ ^ 2) P ∧
        (∫ y : E, y ∂P) = x ∧
        v = ‖∫ y : E, gradient F y ∂P‖ + c * ∫ y : E, ‖y - x‖ ^ 2 ∂P} := by
  unfold stationarityNorm; rfl

/-- Point `x` is `(c, ε)`-stationary for `F` if `0 ≤ c` and `stationarityNorm F c x ≤ ε`. -/
def IsCStationary [MeasurableSpace E] (F : E → ℝ) (c ε : ℝ) (x : E) : Prop :=
  0 ≤ c ∧ stationarityNorm F c x ≤ ε

/-- Definitional unfolding of `IsCStationary`. -/
theorem isCStationary_def [MeasurableSpace E] (F : E → ℝ) (c ε : ℝ) (x : E) :
    IsCStationary F c ε x = (0 ≤ c ∧ stationarityNorm F c x ≤ ε) := by
  unfold IsCStationary; rfl

/-- Characterization of `IsCStationary`. -/
@[simp]
theorem isCStationary_iff [MeasurableSpace E] {F : E → ℝ} {c ε : ℝ} {x : E} :
    IsCStationary F c ε x ↔ 0 ≤ c ∧ stationarityNorm F c x ≤ ε := by
  rw [isCStationary_def]

private def stationarityValueSet [MeasurableSpace E] (F : E → ℝ) (c : ℝ) (x : E) : Set ℝ :=
  {v : ℝ | ∃ P : Measure E, IsProbabilityMeasure P ∧
    Integrable id P ∧ Integrable (gradient F) P ∧
    Integrable (fun y : E ↦ ‖y - x‖ ^ 2) P ∧
    (∫ y : E, y ∂P) = x ∧
    v = ‖∫ y : E, gradient F y ∂P‖ + c * ∫ y : E, ‖y - x‖ ^ 2 ∂P}

private lemma stationarityNorm_eq_sInf [MeasurableSpace E] (F : E → ℝ) (c : ℝ) (x : E) :
    stationarityNorm F c x = sInf (stationarityValueSet F c x) := by
  rw [stationarityNorm_def]
  rfl

private lemma dirac_mem_stationarityValueSet [MeasurableSpace E] [OpensMeasurableSpace E]
    (F : E → ℝ) (c : ℝ) (x : E) :
    ‖gradient F x‖ ∈ stationarityValueSet F c x := by
  refine ⟨Measure.dirac x, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · exact integrable_dirac (by simp)
  · exact integrable_dirac (by simp)
  · exact integrable_dirac (by simp)
  · simp [integral_dirac]
  · simp [integral_dirac]

private lemma stationarityValueSet_bddBelow [MeasurableSpace E] (F : E → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (x : E) :
    BddBelow (stationarityValueSet F c x) := by
  refine ⟨0, fun v hv ↦ ?_⟩
  rcases hv with ⟨P, _, _, _, _, _, rfl⟩
  exact add_nonneg (norm_nonneg _)
    (mul_nonneg hc (integral_nonneg fun _ ↦ sq_nonneg _))

/-- `stationarityNorm F c x` is nonnegative whenever `0 ≤ c`. -/
theorem stationarityNorm_nonneg [MeasurableSpace E]
    (F : E → ℝ) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    0 ≤ stationarityNorm F c x := by
  rw [stationarityNorm_eq_sInf]
  refine Real.sInf_nonneg fun v hv ↦ ?_
  rcases hv with ⟨P, _, _, _, _, _, rfl⟩
  exact add_nonneg (norm_nonneg _)
    (mul_nonneg hc (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Taking the Dirac mass at `x` gives `stationarityNorm F c x ≤ ‖gradient F x‖`. -/
theorem stationarityNorm_le_norm_gradient [MeasurableSpace E] [OpensMeasurableSpace E]
    (F : E → ℝ) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    stationarityNorm F c x ≤ ‖gradient F x‖ := by
  rw [stationarityNorm_eq_sInf]
  exact csInf_le (stationarityValueSet_bddBelow F hc x) (dirac_mem_stationarityValueSet F c x)

/-- Upper bound on `stationarityNorm F c x` from an explicit probability measure witness `P`. -/
theorem stationarityNorm_le_of_measure [MeasurableSpace E]
    {F : E → ℝ} {c : ℝ} (hc : 0 ≤ c) {x : E} {P : Measure E}
    (hP : IsProbabilityMeasure P) (hid : Integrable id P) (hg : Integrable (gradient F) P)
    (hvar : Integrable (fun y : E ↦ ‖y - x‖ ^ 2) P) (hmean : (∫ y : E, y ∂P) = x) :
    stationarityNorm F c x ≤ ‖∫ y : E, gradient F y ∂P‖ + c * ∫ y : E, ‖y - x‖ ^ 2 ∂P := by
  rw [stationarityNorm_eq_sInf]
  exact csInf_le (stationarityValueSet_bddBelow F hc x) ⟨P, hP, hid, hg, hvar, hmean, rfl⟩

/-- Any strict upper bound on `stationarityNorm F c x` yields a witnessing probability measure. -/
theorem exists_measure_of_stationarityNorm_lt [MeasurableSpace E] [OpensMeasurableSpace E]
    {F : E → ℝ} {c b : ℝ} {x : E} (hlt : stationarityNorm F c x < b) :
    ∃ P : Measure E, IsProbabilityMeasure P ∧
      Integrable id P ∧ Integrable (gradient F) P ∧
      Integrable (fun y : E ↦ ‖y - x‖ ^ 2) P ∧
      (∫ y : E, y ∂P) = x ∧
      ‖∫ y : E, gradient F y ∂P‖ + c * ∫ y : E, ‖y - x‖ ^ 2 ∂P < b := by
  rw [stationarityNorm_eq_sInf] at hlt
  have hne : (stationarityValueSet F c x).Nonempty :=
    ⟨‖gradient F x‖, dirac_mem_stationarityValueSet F c x⟩
  rcases exists_lt_of_csInf_lt hne hlt with ⟨v, hv, hvb⟩
  rcases hv with ⟨P, hP, hid, hg, hvar, hmean, rfl⟩
  exact ⟨P, hP, hid, hg, hvar, hmean, hvb⟩

/-- For `(c, ε)`-stationary `x` and any `η > 0`, there exists a witnessing probability
distribution achieving objective `< ε + η` without assuming infimum attainment. -/
theorem exists_measure_of_isCStationary [MeasurableSpace E] [OpensMeasurableSpace E]
    {F : E → ℝ} {c ε η : ℝ} {x : E} (hx : IsCStationary F c ε x) (hη : 0 < η) :
    ∃ P : Measure E, IsProbabilityMeasure P ∧
      Integrable id P ∧ Integrable (gradient F) P ∧
      Integrable (fun y : E ↦ ‖y - x‖ ^ 2) P ∧
      (∫ y : E, y ∂P) = x ∧
      ‖∫ y : E, gradient F y ∂P‖ + c * ∫ y : E, ‖y - x‖ ^ 2 ∂P < ε + η := by
  rw [isCStationary_def] at hx
  exact exists_measure_of_stationarityNorm_lt (lt_of_le_of_lt hx.2 (lt_add_of_pos_right ε hη))

/-- Point `x` is `(δ, ε)`-Goldstein stationary for `F` if there exists a Borel probability
measure `P` with `𝔼[y] = x`, `‖y - x‖ ≤ δ` almost surely, and `‖𝔼[∇F(y)]‖ ≤ ε`. -/
def IsGoldsteinStationary [MeasurableSpace E] (F : E → ℝ) (δ ε : ℝ) (x : E) : Prop :=
  ∃ P : Measure E, IsProbabilityMeasure P ∧
    Integrable id P ∧ Integrable (gradient F) P ∧
    (∫ y : E, y ∂P) = x ∧
    (∀ᵐ y ∂P, ‖y - x‖ ≤ δ) ∧
    ‖∫ y : E, gradient F y ∂P‖ ≤ ε

/-- Definitional unfolding of `IsGoldsteinStationary`. -/
theorem isGoldsteinStationary_def [MeasurableSpace E] (F : E → ℝ) (δ ε : ℝ) (x : E) :
    IsGoldsteinStationary F δ ε x =
      (∃ P : Measure E, IsProbabilityMeasure P ∧
        Integrable id P ∧ Integrable (gradient F) P ∧
        (∫ y : E, y ∂P) = x ∧
        (∀ᵐ y ∂P, ‖y - x‖ ≤ δ) ∧
        ‖∫ y : E, gradient F y ∂P‖ ≤ ε) := by
  unfold IsGoldsteinStationary; rfl

/-- Nonnegativity of `δ` and `ε` from `IsGoldsteinStationary`. -/
theorem IsGoldsteinStationary.nonneg [MeasurableSpace E]
    {F : E → ℝ} {δ ε : ℝ} {x : E} (h : IsGoldsteinStationary F δ ε x) :
    0 ≤ δ ∧ 0 ≤ ε := by
  rw [isGoldsteinStationary_def] at h
  rcases h with ⟨P, _, _, _, _, hae, hgrad⟩
  have hex : ∃ y : E, ‖y - x‖ ≤ δ := hae.exists
  rcases hex with ⟨y, hy⟩
  exact ⟨(norm_nonneg _).trans hy, (norm_nonneg _).trans hgrad⟩

private lemma innerSL_eq_toDual (v : E) : innerSL ℝ v = InnerProductSpace.toDual ℝ E v := by
  ext y
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

private lemma gradient_half_norm_sq_zero :
    gradient (fun y : E ↦ ‖y‖ ^ 2 / 2) 0 = (0 : E) := by
  have hfd : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2 / 2) (innerSL ℝ (0 : E)) 0 :=
    TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt 0
  rw [gradient, hfd.fderiv, innerSL_eq_toDual, LinearIsometryEquiv.symm_apply_apply]

/-- Monotonicity of `stationarityNorm F c x` in the parameter `c ≥ 0`. -/
theorem stationarityNorm_mono_c [MeasurableSpace E] (F : E → ℝ) {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) (x : E) :
    stationarityNorm F c₁ x ≤ stationarityNorm F c₂ x := by
  rw [stationarityNorm_eq_sInf, stationarityNorm_eq_sInf]
  by_cases ht : (stationarityValueSet F c₂ x).Nonempty
  · refine le_csInf ht fun v hv ↦ ?_
    rcases hv with ⟨P, hP, hid, hg, hvar, hmean, rfl⟩
    have hv_nn : 0 ≤ ∫ y : E, ‖y - x‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    exact (csInf_le (stationarityValueSet_bddBelow F hc₁ x)
      ⟨P, hP, hid, hg, hvar, hmean, rfl⟩).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right hc hv_nn) _)
  · have hs : stationarityValueSet F c₁ x = ∅ := Set.eq_empty_of_forall_notMem fun _ hw ↦ by
      rcases hw with ⟨P, hP, hid, hg, hvar, hmean, rfl⟩
      exact ht ⟨_, ⟨P, hP, hid, hg, hvar, hmean, rfl⟩⟩
    rw [Set.not_nonempty_iff_eq_empty.mp ht, hs]

/-- Monotonicity of `(c, ε)`-stationarity: decreasing `c` (staying nonnegative) and increasing `ε`
preserves `IsCStationary`. -/
theorem IsCStationary.mono [MeasurableSpace E] {F : E → ℝ} {c₁ c₂ ε₁ ε₂ : ℝ} {x : E}
    (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) (hε : ε₁ ≤ ε₂) (hx : IsCStationary F c₂ ε₁ x) :
    IsCStationary F c₁ ε₂ x := by
  rw [isCStationary_def] at hx ⊢
  exact ⟨hc₁, (stationarityNorm_mono_c F hc₁ hc x).trans (hx.2.trans hε)⟩

/-- Non-vacuity witness: the origin is `(c, 0)`-stationary for `x ↦ ‖x‖ ^ 2 / 2` for every
`c ≥ 0`. -/
theorem isCStationary_half_norm_sq_zero [MeasurableSpace E] [OpensMeasurableSpace E]
    {c : ℝ} (hc : 0 ≤ c) :
    IsCStationary (fun y : E ↦ ‖y‖ ^ 2 / 2) c 0 0 := by
  rw [isCStationary_def]
  refine ⟨hc, ?_⟩
  have hle := stationarityNorm_le_norm_gradient (fun y : E ↦ ‖y‖ ^ 2 / 2) hc 0
  simpa [gradient_half_norm_sq_zero] using hle

/-- Non-vacuity witness: the origin is `(δ, ε)`-Goldstein stationary for `x ↦ ‖x‖ ^ 2 / 2`
whenever `0 ≤ δ` and `0 ≤ ε`. -/
theorem isGoldsteinStationary_half_norm_sq_zero [MeasurableSpace E] [OpensMeasurableSpace E]
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    IsGoldsteinStationary (fun y : E ↦ ‖y‖ ^ 2 / 2) δ ε 0 := by
  rw [isGoldsteinStationary_def]
  refine ⟨Measure.dirac 0, inferInstance, integrable_dirac (by simp),
    integrable_dirac (by simp), by simp [integral_dirac], ?_, ?_⟩
  · have hmeas : MeasurableSet {y : E | ‖y - 0‖ ≤ δ} :=
      measurableSet_le (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
        measurable_const
    rw [ae_dirac_iff hmeas]
    simpa using hδ
  · rw [integral_dirac, gradient_half_norm_sq_zero, norm_zero]; exact hε

end Stationarity

/-! ### Standing stochastic optimization assumptions (`Assumption \ref{as:optimization}`) -/

section Assumptions

/-- Global `G`-Lipschitz continuity of an objective `F : E → ℝ` (`0 ≤ G`). -/
def IsLipschitzObjective {E : Type*} [NormedAddCommGroup E] (G : ℝ) (F : E → ℝ) : Prop :=
  0 ≤ G ∧ ∀ x y : E, |F x - F y| ≤ G * ‖x - y‖

/-- Definitional unfolding of `IsLipschitzObjective`. -/
theorem isLipschitzObjective_def {E : Type*} [NormedAddCommGroup E] (G : ℝ) (F : E → ℝ) :
    IsLipschitzObjective G F = (0 ≤ G ∧ ∀ x y : E, |F x - F y| ≤ G * ‖x - y‖) := by
  unfold IsLipschitzObjective; rfl

/-- Characterization of `IsLipschitzObjective`. -/
@[simp]
theorem isLipschitzObjective_iff {E : Type*} [NormedAddCommGroup E] {G : ℝ} {F : E → ℝ} :
    IsLipschitzObjective G F ↔ 0 ≤ G ∧ ∀ x y : E, |F x - F y| ≤ G * ‖x - y‖ := by
  rw [isLipschitzObjective_def]

/-- Nonnegativity of `G` from `IsLipschitzObjective`. -/
theorem IsLipschitzObjective.nonneg {E : Type*} [NormedAddCommGroup E] {G : ℝ} {F : E → ℝ}
    (h : IsLipschitzObjective G F) : 0 ≤ G := by
  rw [isLipschitzObjective_def] at h; exact h.1

/-- Lipschitz inequality from `IsLipschitzObjective`. -/
theorem IsLipschitzObjective.lipschitz {E : Type*} [NormedAddCommGroup E] {G : ℝ} {F : E → ℝ}
    (h : IsLipschitzObjective G F) (x y : E) : |F x - F y| ≤ G * ‖x - y‖ := by
  rw [isLipschitzObjective_def] at h; exact h.2 x y

/-- An `IsLipschitzObjective G F` function is continuous. -/
theorem IsLipschitzObjective.continuous {E : Type*} [NormedAddCommGroup E]
    {G : ℝ} {F : E → ℝ} (h : IsLipschitzObjective G F) :
    Continuous F := by
  rw [isLipschitzObjective_def] at h
  have hlip : LipschitzWith (Real.toNNReal G) F := fun x y ↦ by
    rw [edist_dist, edist_dist]
    change ENNReal.ofReal (dist (F x) (F y)) ≤ ENNReal.ofReal G * ENNReal.ofReal (dist x y)
    rw [← ENNReal.ofReal_mul h.1]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [Real.dist_eq, dist_eq_norm] using h.2 x y
  exact hlip.continuous

/-- Bounded suboptimality gap `F x₀ - F x ≤ FStar` for all `x : E`. -/
def HasBoundedSuboptimality {E : Type*} (F : E → ℝ) (x₀ : E) (FStar : ℝ) : Prop :=
  ∀ x : E, F x₀ - F x ≤ FStar

/-- Definitional unfolding of `HasBoundedSuboptimality`. -/
theorem hasBoundedSuboptimality_def {E : Type*} (F : E → ℝ) (x₀ : E) (FStar : ℝ) :
    HasBoundedSuboptimality F x₀ FStar = ∀ x : E, F x₀ - F x ≤ FStar := by
  unfold HasBoundedSuboptimality; rfl

/-- Characterization of `HasBoundedSuboptimality`. -/
@[simp]
theorem hasBoundedSuboptimality_iff {E : Type*} {F : E → ℝ} {x₀ : E} {FStar : ℝ} :
    HasBoundedSuboptimality F x₀ FStar ↔ ∀ x : E, F x₀ - F x ≤ FStar := by
  rw [hasBoundedSuboptimality_def]

/-- Bounded suboptimality implies `0 ≤ FStar`. -/
theorem HasBoundedSuboptimality.nonneg {E : Type*} {F : E → ℝ} {x₀ : E} {FStar : ℝ}
    (h : HasBoundedSuboptimality F x₀ FStar) : 0 ≤ FStar := by
  rw [hasBoundedSuboptimality_def] at h
  simpa using h x₀

/-- Bounded suboptimality implies `Set.range F` is bounded below. -/
theorem HasBoundedSuboptimality.bddBelow {E : Type*}
    {F : E → ℝ} {x₀ : E} {FStar : ℝ}
    (h : HasBoundedSuboptimality F x₀ FStar) : BddBelow (Set.range F) := by
  rw [hasBoundedSuboptimality_def] at h
  refine ⟨F x₀ - FStar, ?_⟩
  rintro _ ⟨x, rfl⟩
  linarith [h x]

/-- Suboptimality relative to the true infimum `sInf (Set.range F)`. -/
theorem HasBoundedSuboptimality.sub_sInf_le {E : Type*} [Nonempty E]
    {F : E → ℝ} {x₀ : E} {FStar : ℝ}
    (h : HasBoundedSuboptimality F x₀ FStar) :
    F x₀ - sInf (Set.range F) ≤ FStar := by
  rw [hasBoundedSuboptimality_def] at h
  have hle : F x₀ - FStar ≤ sInf (Set.range F) :=
    le_csInf (Set.range_nonempty F) fun _ ⟨x, hx⟩ ↦ by subst hx; linarith [h x]
  linarith

/-- Equivalence between `HasBoundedSuboptimality` and boundedness below together with
`F x₀ - sInf (Set.range F) ≤ FStar`. -/
theorem hasBoundedSuboptimality_iff_sub_sInf_le {E : Type*} [Nonempty E]
    {F : E → ℝ} {x₀ : E} {FStar : ℝ} :
    HasBoundedSuboptimality F x₀ FStar ↔
      BddBelow (Set.range F) ∧ F x₀ - sInf (Set.range F) ≤ FStar := by
  refine ⟨fun h ↦ ⟨h.bddBelow, h.sub_sInf_le⟩, ?_⟩
  rintro ⟨hbdd, hle⟩
  rw [hasBoundedSuboptimality_def]
  intro x
  have hx : sInf (Set.range F) ≤ F x := csInf_le hbdd ⟨x, rfl⟩
  linarith

end Assumptions

section GradientBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A differentiable function is `G`-Lipschitz if and only if `0 ≤ G` and `‖gradient F x‖ ≤ G`
for every `x : E`. -/
theorem isLipschitzObjective_iff_norm_gradient_le {G : ℝ} {F : E → ℝ}
    (hF : Differentiable ℝ F) :
    IsLipschitzObjective G F ↔ 0 ≤ G ∧ ∀ x : E, ‖gradient F x‖ ≤ G := by
  rw [isLipschitzObjective_def]
  constructor
  · rintro ⟨hG, hlip⟩
    refine ⟨hG, fun x ↦ ?_⟩
    by_cases hzero : gradient F x = 0
    · simpa [hzero] using hG
    · have hfd : HasFDerivAt F (innerSL ℝ (gradient F x)) x := by
        rw [innerSL_eq_toDual]
        exact (hF x).hasGradientAt.hasFDerivAt
      have hfd0 : HasFDerivAt F (innerSL ℝ (gradient F x)) (x + (0 : ℝ) • gradient F x) := by
        simpa using hfd
      have hslope : Tendsto
          (fun t : ℝ ↦ |F (x + t • gradient F x) - F x| / |t|) (𝓝[>] 0)
          (𝓝 (‖gradient F x‖ ^ 2)) := by
        have hderiv : HasDerivAt (fun t : ℝ ↦ F (x + t • gradient F x))
            (⟪gradient F x, gradient F x⟫_ℝ) 0 := by
          have hline : HasDerivAt (fun t : ℝ ↦ x + t • gradient F x) (gradient F x) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (gradient F x)).const_add x
          simpa [Function.comp_def] using hfd0.comp_hasDerivAt 0 hline
        have hten0 := ((hasDerivWithinAt_iff_tendsto_slope'
          (by simp : (0 : ℝ) ∉ Ioi (0 : ℝ))).1 hderiv.hasDerivWithinAt)
        have hten : Tendsto
            (fun t : ℝ ↦ (F (x + t • gradient F x) - F x) / t) (𝓝[>] 0)
            (𝓝 ⟪gradient F x, gradient F x⟫_ℝ) :=
          hten0.congr fun t ↦ by simp [slope_def_field]
        have hnorm := hten.norm
        simpa [Real.norm_eq_abs, abs_div, real_inner_self_eq_norm_sq,
          abs_of_nonneg (sq_nonneg ‖gradient F x‖)] using hnorm
      have hle : ∀ᶠ t : ℝ in 𝓝[>] 0,
          |F (x + t • gradient F x) - F x| / |t| ≤ G * ‖gradient F x‖ := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : t ≠ 0 := ne_of_gt ht
        have hbound := hlip (x + t • gradient F x) x
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hbound
        rw [div_le_iff₀ (abs_pos.mpr ht0)]
        linarith [hbound]
      have hsq : ‖gradient F x‖ ^ 2 ≤ G * ‖gradient F x‖ := le_of_tendsto hslope hle
      nlinarith
  · rintro ⟨hG, hgrad⟩
    refine ⟨hG, fun x y ↦ ?_⟩
    have hnorm : ∀ z : E, ‖fderiv ℝ F z‖ ≤ G := fun z ↦ by
      have hfd : HasFDerivAt F (innerSL ℝ (gradient F z)) z := by
        rw [innerSL_eq_toDual]
        exact (hF z).hasGradientAt.hasFDerivAt
      rw [hfd.fderiv]
      simpa [innerSL_apply_norm] using hgrad z
    have hbound := Convex.norm_image_sub_le_of_norm_fderiv_le (f := F)
      (fun z _ ↦ hF z) (fun z _ ↦ hnorm z) convex_univ (mem_univ y) (mem_univ x)
    simpa [Real.norm_eq_abs, dist_eq_norm, norm_sub_rev] using hbound

/-- For any differentiable `G`-Lipschitz function `F`, `‖gradient F x‖ ≤ G` everywhere. -/
theorem IsLipschitzObjective.norm_gradient_le {G : ℝ} {F : E → ℝ}
    (h : IsLipschitzObjective G F) (hF : Differentiable ℝ F) (x : E) :
    ‖gradient F x‖ ≤ G :=
  ((isLipschitzObjective_iff_norm_gradient_le hF).1 h).2 x

private lemma stationarityNorm_le_add_of_dist_lt_one
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {G c : ℝ} {F : E → ℝ}
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F) (hc : 0 ≤ c)
    {a b : E} (hdist : ‖b - a‖ < 1) :
    stationarityNorm F c b ≤ stationarityNorm F c a + (G + 2 * c) * Real.sqrt ‖b - a‖ := by
  by_cases hab : b = a
  · subst hab
    simp
  · have hd_pos : 0 < ‖b - a‖ := norm_sub_pos_iff.mpr hab
    set t : ℝ := Real.sqrt ‖b - a‖
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hd_pos
    have ht_lt1 : t < 1 := by
      dsimp only [t]
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hd_pos.le hdist
    have ht_sq : t ^ 2 = ‖b - a‖ := Real.sq_sqrt hd_pos.le
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    rcases exists_measure_of_stationarityNorm_lt (lt_add_of_pos_right (stationarityNorm F c a) hη)
      with ⟨P, hP, hidP, hgP, hvarP, hmeanP, hobjP⟩
    let z : E := a + t⁻¹ • (b - a)
    let Q : Measure E := ENNReal.ofReal (1 - t) • P + ENNReal.ofReal t • Measure.dirac z
    have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht_lt1.le
    have hQ : IsProbabilityMeasure Q := by
      refine ⟨?_⟩
      have : IsProbabilityMeasure P := hP
      dsimp only [Q]
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add h1t_nn ht_pos.le]
      simp
    have hidP' : Integrable (fun y : E ↦ y) P := hidP
    have hidQ : Integrable id Q :=
      (hidP.smul_measure ENNReal.ofReal_ne_top).add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    have hgQ : Integrable (gradient F) Q :=
      (hgP.smul_measure ENNReal.ofReal_ne_top).add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    have hsubIntP : Integrable (fun y : E ↦ y - a) P := hidP'.sub (integrable_const a)
    have hcrossP : Integrable (fun y : E ↦ ⟪y - a, a - b⟫_ℝ) P := by
      have heq : (fun y : E ↦ ⟪y - a, a - b⟫_ℝ) = fun y ↦ innerSL ℝ (a - b) (y - a) := by
        ext y; rw [innerSL_apply_apply, real_inner_comm]
      rw [heq]
      exact (innerSL ℝ (a - b)).integrable_comp hsubIntP
    have hvarb_eq : ∀ y : E,
        ‖y - b‖ ^ 2 = ‖y - a‖ ^ 2 + 2 * ⟪y - a, a - b⟫_ℝ + ‖a - b‖ ^ 2 := fun y ↦ by
      have hvec : y - b = (y - a) + (a - b) := by abel
      rw [hvec, norm_add_sq_real]
    have hvarb_fun : (fun y : E ↦ ‖y - b‖ ^ 2) =
        fun y : E ↦ ‖y - a‖ ^ 2 + 2 * ⟪y - a, a - b⟫_ℝ + ‖a - b‖ ^ 2 := funext hvarb_eq
    have hvarbP : Integrable (fun y : E ↦ ‖y - b‖ ^ 2) P := by
      rw [hvarb_fun]
      exact (hvarP.add (hcrossP.const_mul 2)).add (integrable_const _)
    have hvarQ : Integrable (fun y : E ↦ ‖y - b‖ ^ 2) Q :=
      (hvarbP.smul_measure ENNReal.ofReal_ne_top).add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    have hmeanQ : (∫ y : E, y ∂Q) = b := by
      dsimp only [Q]
      rw [integral_add_measure (hidP'.smul_measure ENNReal.ofReal_ne_top)
          ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal h1t_nn, ENNReal.toReal_ofReal ht_pos.le, hmeanP]
      dsimp only [z]
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
        mul_inv_cancel₀ ht_pos.ne', one_smul, add_sub_cancel]
    have hgradQ : ‖∫ y : E, gradient F y ∂Q‖ ≤ ‖∫ y : E, gradient F y ∂P‖ + t * G := by
      dsimp only [Q]
      rw [integral_add_measure (hgP.smul_measure ENNReal.ofReal_ne_top)
          ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal h1t_nn, ENNReal.toReal_ofReal ht_pos.le]
      calc ‖(1 - t) • ∫ y : E, gradient F y ∂P + t • gradient F z‖
          ≤ ‖(1 - t) • ∫ y : E, gradient F y ∂P‖ + ‖t • gradient F z‖ := norm_add_le _ _
        _ = (1 - t) * ‖∫ y : E, gradient F y ∂P‖ + t * ‖gradient F z‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t_nn, Real.norm_of_nonneg ht_pos.le]
        _ ≤ 1 * ‖∫ y : E, gradient F y ∂P‖ + t * G :=
            add_le_add (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (hG.norm_gradient_le hF z) ht_pos.le)
        _ = ‖∫ y : E, gradient F y ∂P‖ + t * G := by rw [one_mul]
    have hcross_int : ∫ y : E, ⟪y - a, a - b⟫_ℝ ∂P = 0 := by
      have heq : (fun y : E ↦ ⟪y - a, a - b⟫_ℝ) = fun y ↦ innerSL ℝ (a - b) (y - a) := by
        ext y; rw [innerSL_apply_apply, real_inner_comm]
      have hcomm := (innerSL ℝ (a - b)).integral_comp_comm hsubIntP
      have hzero : ∫ y : E, (y - a) ∂P = 0 := by
        have : IsProbabilityMeasure P := hP
        rw [integral_sub hidP' (integrable_const a), hmeanP, integral_const]
        simp [Measure.real]
      rw [heq, hcomm, hzero, map_zero]
    have hvarP_eq : ∫ y : E, ‖y - b‖ ^ 2 ∂P = (∫ y : E, ‖y - a‖ ^ 2 ∂P) + ‖b - a‖ ^ 2 := by
      have : IsProbabilityMeasure P := hP
      have h12 : Integrable (fun y : E ↦ ‖y - a‖ ^ 2 + 2 * ⟪y - a, a - b⟫_ℝ) P :=
        hvarP.add (hcrossP.const_mul 2)
      rw [hvarb_fun, integral_add h12 (integrable_const (‖a - b‖ ^ 2)),
        integral_add hvarP (hcrossP.const_mul 2), integral_const_mul, hcross_int,
        integral_const, smul_eq_mul, mul_zero, add_zero, norm_sub_rev]
      simp [Measure.real]
    have hzb_eq : z - b = (t⁻¹ - 1) • (b - a) := by
      dsimp only [z]
      rw [sub_smul, one_smul]
      abel
    have hzb_bd : t * ‖z - b‖ ^ 2 ≤ t := by
      have h1t_inv_nn : 0 ≤ t⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ ht_pos).mpr ht_lt1.le)
      rw [hzb_eq, norm_smul, Real.norm_of_nonneg h1t_inv_nn, mul_pow]
      have hcalc : t * ((t⁻¹ - 1) ^ 2 * ‖b - a‖ ^ 2) = t ^ 3 * (1 - t) ^ 2 := by
        rw [← ht_sq]
        field_simp [ht_pos.ne']
      rw [hcalc]
      have ht3 : t ^ 3 ≤ t := by nlinarith [ht_pos.le, ht_lt1.le, sq_nonneg t]
      have h1t2 : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht_pos.le, ht_lt1.le]
      calc t ^ 3 * (1 - t) ^ 2 ≤ t * 1 :=
          mul_le_mul ht3 h1t2 (sq_nonneg _) ht_pos.le
        _ = t := mul_one t
    have hd2_le : ‖b - a‖ ^ 2 ≤ t := by
      rw [← ht_sq]
      nlinarith [ht_pos.le, ht_lt1.le, sq_nonneg t]
    have hvarQ_bd : ∫ y : E, ‖y - b‖ ^ 2 ∂Q ≤ (∫ y : E, ‖y - a‖ ^ 2 ∂P) + 2 * t := by
      dsimp only [Q]
      rw [integral_add_measure (hvarbP.smul_measure ENNReal.ofReal_ne_top)
          ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal h1t_nn, ENNReal.toReal_ofReal ht_pos.le, smul_eq_mul, smul_eq_mul,
        hvarP_eq]
      have hvar_nn : 0 ≤ ∫ y : E, ‖y - a‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have hfirst : (1 - t) * ((∫ y : E, ‖y - a‖ ^ 2 ∂P) + ‖b - a‖ ^ 2) ≤
          (∫ y : E, ‖y - a‖ ^ 2 ∂P) + t := by
        nlinarith
      linarith [hzb_bd]
    have hle_Q := stationarityNorm_le_of_measure hc hQ hidQ hgQ hvarQ hmeanQ
    nlinarith

/-- Continuity of `stationarityNorm F c` for any differentiable `G`-Lipschitz objective `F` and
`0 ≤ c`. -/
theorem continuous_stationarityNorm [MeasurableSpace E] [OpensMeasurableSpace E]
    {G c : ℝ} {F : E → ℝ}
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F) (hc : 0 ≤ c) :
    Continuous (stationarityNorm F c) := by
  rw [Metric.continuous_iff]
  intro a ε hε
  let M : ℝ := G + 2 * c + 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith [hG.nonneg]
  refine ⟨min (1 / 2) ((ε / (2 * M)) ^ 2), lt_min (by norm_num) (by positivity), fun b hb ↦ ?_⟩
  have hdist1 : dist b a < 1 := lt_of_lt_of_le (lt_of_lt_of_le hb (min_le_left _ _)) (by norm_num)
  have hba1 : ‖b - a‖ < 1 := by simpa [dist_eq_norm] using hdist1
  have hab1 : ‖a - b‖ < 1 := by rwa [norm_sub_rev]
  have h1 := stationarityNorm_le_add_of_dist_lt_one hF hG hc hba1
  have h2 := stationarityNorm_le_add_of_dist_lt_one hF hG hc hab1
  rw [norm_sub_rev] at h2
  have hsqrt_lt : Real.sqrt ‖b - a‖ < ε / (2 * M) := by
    have hsq_lt : ‖b - a‖ < (ε / (2 * M)) ^ 2 := by
      simpa [dist_eq_norm] using lt_of_lt_of_le hb (min_le_right _ _)
    have h := Real.sqrt_lt_sqrt (norm_nonneg _) hsq_lt
    rwa [Real.sqrt_sq (by positivity)] at h
  have hmul_lt : (G + 2 * c) * Real.sqrt ‖b - a‖ < ε := by
    have hnn : 0 ≤ G + 2 * c := by linarith [hG.nonneg]
    calc (G + 2 * c) * Real.sqrt ‖b - a‖
        ≤ M * Real.sqrt ‖b - a‖ := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith)
          (Real.sqrt_nonneg _)
      _ ≤ M * (ε / (2 * M)) := mul_le_mul_of_nonneg_left hsqrt_lt.le hM_pos.le
      _ = ε / 2 := by field_simp [hM_pos.ne']
      _ < ε := half_lt_self hε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Borel measurability of `stationarityNorm F c` for any differentiable `G`-Lipschitz objective
`F` and `0 ≤ c`. -/
theorem measurable_stationarityNorm [MeasurableSpace E] [OpensMeasurableSpace E]
    {G c : ℝ} {F : E → ℝ}
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F) (hc : 0 ≤ c) :
    Measurable (stationarityNorm F c) :=
  (continuous_stationarityNorm hF hG hc).measurable

/-- **Repaired fundamental theorem of calculus along line segments**: for every differentiable
`G`-Lipschitz objective `F : E → ℝ` and any `x, y : E`,
`F y - F x = ∫ t in (0 : ℝ)..1, ⟪gradient F (x + t • (y - x)), y - x⟫_ℝ`. -/
theorem integral_gradient_line_eq_sub {G : ℝ} {F : E → ℝ}
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F) (x y : E) :
    F y - F x = ∫ t in (0 : ℝ)..1, ⟪gradient F (x + t • (y - x)), y - x⟫_ℝ := by
  let g : ℝ → ℝ := fun t ↦ F (x + t • (y - x))
  let g' : ℝ → ℝ := fun t ↦ ⟪gradient F (x + t • (y - x)), y - x⟫_ℝ
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hfd : HasFDerivAt F (innerSL ℝ (gradient F (x + t • (y - x))))
        (x + t • (y - x)) := by
      rw [innerSL_eq_toDual]
      exact (hF (x + t • (y - x))).hasGradientAt.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    simpa [g, g', Function.comp_def] using hfd.comp_hasDerivAt t hline
  have hderiv_eq : g' = deriv g := funext fun t ↦ (hderiv t).deriv.symm
  have hmeas : Measurable g' := by
    rw [hderiv_eq]
    exact measurable_deriv g
  have hbound : ∀ t : ℝ, ‖g' t‖ ≤ G * ‖y - x‖ := fun t ↦ by
    rw [Real.norm_eq_abs]
    calc |⟪gradient F (x + t • (y - x)), y - x⟫_ℝ|
        ≤ ‖gradient F (x + t • (y - x))‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
      _ ≤ G * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (hG.norm_gradient_le hF _) (norm_nonneg _)
  have hint : IntervalIntegrable g' volume 0 1 :=
    (intervalIntegrable_const (c := G * ‖y - x‖)).mono_fun' hmeas.aestronglyMeasurable
      (Eventually.of_forall hbound)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hderiv t) hint
  simpa [g, g'] using hftc.symm

/-- For any differentiable `F` on a finite-dimensional real inner product space, `gradient F` is
Borel measurable. -/
theorem gradient_measurable_of_differentiable [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {F : E → ℝ} (hF : Differentiable ℝ F) :
    Measurable (gradient F) := by
  let b := stdOrthonormalBasis ℝ E
  have hcont : Continuous F := hF.continuous
  have hcoord : ∀ i, Measurable (fun x : E ↦ ⟪gradient F x, b i⟫_ℝ) := fun i ↦ by
    have hlim : Tendsto
        (fun n : ℕ ↦ fun x : E ↦ ((n : ℝ) + 1) * (F (x + ((n : ℝ) + 1)⁻¹ • b i) - F x))
        atTop (𝓝 (fun x : E ↦ ⟪gradient F x, b i⟫_ℝ)) := by
      rw [tendsto_pi_nhds]
      intro x
      have hfd : HasFDerivAt F (innerSL ℝ (gradient F x)) x := by
        rw [innerSL_eq_toDual]
        exact (hF x).hasGradientAt.hasFDerivAt
      have hfd0 : HasFDerivAt F (innerSL ℝ (gradient F x)) (x + (0 : ℝ) • b i) := by
        simpa using hfd
      have hderiv : HasDerivAt (fun t : ℝ ↦ F (x + t • b i)) ⟪gradient F x, b i⟫_ℝ 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ x + t • b i) (b i) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b i)).const_add x
        simpa [Function.comp_def] using hfd0.comp_hasDerivAt 0 hline
      have hten0 := ((hasDerivWithinAt_iff_tendsto_slope'
        (by simp : (0 : ℝ) ∉ Ioi (0 : ℝ))).1 hderiv.hasDerivWithinAt)
      have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (F (x + t • b i) - F x)) (𝓝[>] 0)
          (𝓝 ⟪gradient F x, b i⟫_ℝ) :=
        hten0.congr fun t ↦ by simp [slope_def_field, div_eq_inv_mul]
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds), ?_⟩
        exact Eventually.of_forall fun n ↦ inv_pos.mpr (by positivity)
      have hcomp := hslope.comp hinv
      simpa [Function.comp_def, inv_inv] using hcomp
    refine measurable_of_tendsto_metrizable (fun n ↦ ?_) hlim
    refine (measurable_const.mul ((hcont.comp (continuous_id.add
      (continuous_const.smul continuous_const))).sub hcont).measurable)
  have hsum : gradient F = fun x : E ↦ ∑ i, ⟪gradient F x, b i⟫_ℝ • b i := by
    ext x
    simpa [real_inner_comm] using (b.sum_repr' (gradient F x)).symm
  rw [hsum]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (hcoord i).smul_const (b i)

/-- Stochastic gradient oracle assumptions (`Assumption \ref{as:optimization}`):
`gradEst` is jointly measurable, integrable, unbiased (`𝔼[∇f(x, z)] = ∇F(x)`), and has variance
bounded by `σ ^ 2` for every `x : E`. -/
def HasStochasticGradOracle {Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
    (F : E → ℝ) (gradEst : E → Z → E) (μZ : Measure Z) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ IsProbabilityMeasure μZ ∧
    Measurable (Function.uncurry gradEst) ∧
    (∀ x : E, Integrable (gradEst x) μZ) ∧
    (∀ x : E, (∫ z : Z, gradEst x z ∂μZ) = gradient F x) ∧
    (∀ x : E, Integrable (fun z : Z ↦ ‖gradient F x - gradEst x z‖ ^ 2) μZ) ∧
    (∀ x : E, ∫ z : Z, ‖gradient F x - gradEst x z‖ ^ 2 ∂μZ ≤ σ ^ 2)

/-- Definitional unfolding of `HasStochasticGradOracle`. -/
theorem hasStochasticGradOracle_def {Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
    (F : E → ℝ) (gradEst : E → Z → E) (μZ : Measure Z) (σ : ℝ) :
    HasStochasticGradOracle F gradEst μZ σ =
      (0 ≤ σ ∧ IsProbabilityMeasure μZ ∧
        Measurable (Function.uncurry gradEst) ∧
        (∀ x : E, Integrable (gradEst x) μZ) ∧
        (∀ x : E, (∫ z : Z, gradEst x z ∂μZ) = gradient F x) ∧
        (∀ x : E, Integrable (fun z : Z ↦ ‖gradient F x - gradEst x z‖ ^ 2) μZ) ∧
        (∀ x : E, ∫ z : Z, ‖gradient F x - gradEst x z‖ ^ 2 ∂μZ ≤ σ ^ 2)) := by
  unfold HasStochasticGradOracle; rfl

/-- Bounded expected squared norm of a stochastic gradient: `𝔼‖∇f(x, z)‖ ^ 2 ≤ G ^ 2 + σ ^ 2`. -/
theorem HasStochasticGradOracle.integral_norm_sq_le {Z : Type*}
    [MeasurableSpace E] [MeasurableSpace Z]
    {G σ : ℝ} {F : E → ℝ} {gradEst : E → Z → E} {μZ : Measure Z}
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (horacle : HasStochasticGradOracle F gradEst μZ σ) (x : E) :
    Integrable (fun z : Z ↦ ‖gradEst x z‖ ^ 2) μZ ∧
      ∫ z : Z, ‖gradEst x z‖ ^ 2 ∂μZ ≤ G ^ 2 + σ ^ 2 := by
  rw [hasStochasticGradOracle_def] at horacle
  rcases horacle with ⟨hσ, hμZ, _, hint, hunb, hvar_int, hvar⟩
  have hsq_id : (fun z : Z ↦ ‖gradEst x z‖ ^ 2) = fun z : Z ↦
      ‖gradient F x‖ ^ 2 + ‖gradient F x - gradEst x z‖ ^ 2 -
        2 * ⟪gradient F x, gradient F x - gradEst x z⟫_ℝ := by
    ext z
    have h : gradEst x z = gradient F x - (gradient F x - gradEst x z) := by abel
    conv_lhs => rw [h, norm_sub_sq_real]
    ring
  have hint_inner : Integrable (fun z : Z ↦ ⟪gradient F x, gradient F x - gradEst x z⟫_ℝ) μZ :=
    ((integrable_const (gradient F x)).sub (hint x)).const_inner (gradient F x)
  have hint_sq : Integrable (fun z : Z ↦ ‖gradEst x z‖ ^ 2) μZ := by
    rw [hsq_id]
    exact ((integrable_const (‖gradient F x‖ ^ 2)).add (hvar_int x)).sub
      (hint_inner.const_mul 2)
  refine ⟨hint_sq, ?_⟩
  rw [hsq_id]
  have hzero : ∫ z : Z, ⟪gradient F x, gradient F x - gradEst x z⟫_ℝ ∂μZ = 0 := by
    have hdiff_int : Integrable (fun z : Z ↦ gradient F x - gradEst x z) μZ :=
      (integrable_const (gradient F x)).sub (hint x)
    have hcomm := integral_inner (μ := μZ) (𝕜 := ℝ) (c := gradient F x) hdiff_int
    have hmean0 : ∫ z : Z, gradient F x - gradEst x z ∂μZ = 0 := by
      rw [integral_sub (integrable_const _) (hint x), integral_const]
      simp [Measure.real, hunb x]
    rw [hmean0, inner_zero_right] at hcomm
    exact hcomm
  have hconst_sq : Integrable (fun _ : Z ↦ ‖gradient F x‖ ^ 2) μZ :=
    integrable_const (‖gradient F x‖ ^ 2)
  rw [integral_sub
      (f := fun z ↦ ‖gradient F x‖ ^ 2 + ‖gradient F x - gradEst x z‖ ^ 2)
      (g := fun z ↦ 2 * ⟪gradient F x, gradient F x - gradEst x z⟫_ℝ)
      (hconst_sq.add (hvar_int x)) (hint_inner.const_mul 2),
    integral_add (f := fun _ ↦ ‖gradient F x‖ ^ 2)
      (g := fun z ↦ ‖gradient F x - gradEst x z‖ ^ 2) hconst_sq (hvar_int x),
    integral_const, smul_eq_mul, integral_const_mul, hzero]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul, mul_zero, sub_zero]
  have hg_sq : ‖gradient F x‖ ^ 2 ≤ G ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (gradient F x), hG.nonneg]) (hG.norm_gradient_le hF x)
  linarith [hvar x]

/-- Bounded expected norm of a stochastic gradient: `𝔼‖∇f(x, z)‖ ≤ G + σ`. -/
theorem HasStochasticGradOracle.integral_norm_le {Z : Type*}
    [MeasurableSpace E] [MeasurableSpace Z]
    {G σ : ℝ} {F : E → ℝ} {gradEst : E → Z → E} {μZ : Measure Z}
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (horacle : HasStochasticGradOracle F gradEst μZ σ) (x : E) :
    ∫ z : Z, ‖gradEst x z‖ ∂μZ ≤ G + σ := by
  rw [hasStochasticGradOracle_def] at horacle
  rcases horacle with ⟨hσ, hμZ, _, hint, _, hvar_int, hvar⟩
  have htri : ∀ z : Z, ‖gradEst x z‖ ≤ ‖gradient F x‖ + ‖gradient F x - gradEst x z‖ := fun z ↦ by
    have h := norm_add_le (gradient F x) (gradEst x z - gradient F x)
    simpa [norm_sub_rev] using h
  have hint_diff : Integrable (fun z : Z ↦ ‖gradient F x - gradEst x z‖) μZ :=
    ((integrable_const (gradient F x)).sub (hint x)).norm
  have hint_norm : Integrable (fun z : Z ↦ ‖gradEst x z‖) μZ := (hint x).norm
  have hle1 : ∫ z : Z, ‖gradEst x z‖ ∂μZ ≤
      ∫ z : Z, (‖gradient F x‖ + ‖gradient F x - gradEst x z‖) ∂μZ :=
    integral_mono hint_norm ((integrable_const _).add hint_diff) htri
  have hcs : (∫ z : Z, ‖gradient F x - gradEst x z‖ ∂μZ) ^ 2 ≤
      ∫ z : Z, ‖gradient F x - gradEst x z‖ ^ 2 ∂μZ := by
    have hsub : 0 ≤ ∫ z : Z, (‖gradient F x - gradEst x z‖ -
        ∫ w : Z, ‖gradient F x - gradEst x w‖ ∂μZ) ^ 2 ∂μZ :=
      integral_nonneg fun z : Z ↦ sq_nonneg _
    set m : ℝ := ∫ w : Z, ‖gradient F x - gradEst x w‖ ∂μZ
    have hint1 : Integrable (fun z : Z ↦ ‖gradient F x - gradEst x z‖ ^ 2 -
        2 * m * ‖gradient F x - gradEst x z‖) μZ :=
      (hvar_int x).sub (hint_diff.const_mul (2 * m))
    have hexpand : (fun z : Z ↦ (‖gradient F x - gradEst x z‖ - m) ^ 2) =
        fun z : Z ↦ (‖gradient F x - gradEst x z‖ ^ 2 - 2 * m * ‖gradient F x - gradEst x z‖) +
          m ^ 2 := by
      ext z; ring
    rw [hexpand, integral_add hint1 (integrable_const (m ^ 2)),
      integral_sub (hvar_int x) (hint_diff.const_mul (2 * m)), integral_const_mul,
      integral_const, smul_eq_mul] at hsub
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hsub
    change 0 ≤ ∫ z : Z, ‖gradient F x - gradEst x z‖ ^ 2 ∂μZ - 2 * m * m + m ^ 2 at hsub
    linarith
  have hdiff_le : ∫ z : Z, ‖gradient F x - gradEst x z‖ ∂μZ ≤ σ := by
    have hsq : (∫ z : Z, ‖gradient F x - gradEst x z‖ ∂μZ) ^ 2 ≤ σ ^ 2 := hcs.trans (hvar x)
    have hnn : 0 ≤ ∫ z : Z, ‖gradient F x - gradEst x z‖ ∂μZ :=
      integral_nonneg fun z : Z ↦ norm_nonneg _
    nlinarith
  calc ∫ z : Z, ‖gradEst x z‖ ∂μZ
      ≤ ∫ z : Z, (‖gradient F x‖ + ‖gradient F x - gradEst x z‖) ∂μZ := hle1
    _ = ‖gradient F x‖ + ∫ z : Z, ‖gradient F x - gradEst x z‖ ∂μZ := by
          rw [integral_add (integrable_const _) hint_diff, integral_const, smul_eq_mul]
          simp [Measure.real]
    _ ≤ G + σ := add_le_add (hG.norm_gradient_le hF x) hdiff_le

/-- Monotonicity of `HasStochasticGradOracle` in the variance bound `σ`. -/
theorem HasStochasticGradOracle.mono {Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
    {σ₁ σ₂ : ℝ} {F : E → ℝ} {gradEst : E → Z → E} {μZ : Measure Z}
    (h : HasStochasticGradOracle F gradEst μZ σ₁) (hσ : σ₁ ≤ σ₂) :
    HasStochasticGradOracle F gradEst μZ σ₂ := by
  rw [hasStochasticGradOracle_def] at h ⊢
  rcases h with ⟨hσ₁, hμZ, hmeas, hint, hunb, hvar_int, hvar⟩
  refine ⟨hσ₁.trans hσ, hμZ, hmeas, hint, hunb, hvar_int, fun x ↦ (hvar x).trans ?_⟩
  exact sq_le_sq' (by linarith) hσ

/-- Unconditional non-degenerate joint-hypothesis witness for smooth Lipschitz stochastic
optimization (`\label{as:optimization}`). -/
theorem exists_admissible_stochasticGradOracle_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradEst : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1))
      (μZ : Measure Bool),
      Differentiable ℝ F ∧ IsLipschitzObjective 1 F ∧
        HasBoundedSuboptimality F 0 2 ∧ HasStochasticGradOracle F gradEst μZ 1 ∧
        (∀ x, gradEst x true ≠ gradEst x false) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - Real.cos (x 0)
  let gradEst : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1) :=
    fun x b ↦ gradient F x + (if b then (1 : ℝ) else -1) • e₀
  let μZ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have hproj : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiable
  have hF : Differentiable ℝ F :=
    (differentiable_const 1).sub (Real.differentiable_cos.comp hproj)
  have hgrad : ∀ x, gradient F x = Real.sin (x 0) • e₀ := by
    intro x
    have hc : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin (x 0)) (x 0) := by
      convert (hasDerivAt_const (x 0) (1 : ℝ)).sub (Real.hasDerivAt_cos (x 0)) using 1
      simp
    have hfd : HasFDerivAt F
        (Real.sin (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
      simpa [F, Function.comp_def] using
        hc.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    have hga : HasGradientAt F (Real.sin (x 0) • e₀) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hfd using 1
      ext v
      simp [e₀, EuclideanSpace.inner_single_left]
    exact hga.gradient
  have hlip : IsLipschitzObjective 1 F := by
    rw [isLipschitzObjective_iff_norm_gradient_le hF]
    refine ⟨zero_le_one, fun x ↦ ?_⟩
    rw [hgrad x, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
    exact Real.abs_sin_le_one (x 0)
  have hsub : HasBoundedSuboptimality F 0 2 := by
    rw [hasBoundedSuboptimality_def]
    intro x
    dsimp only [F]
    simp only [PiLp.zero_apply, Real.cos_zero]
    linarith [Real.cos_le_one (x 0)]
  have hprob : IsProbabilityMeasure μZ := ⟨by
    dsimp only [μZ]
    rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool,
      smul_eq_mul, one_div, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hcont_grad : Continuous (gradient F) := by
    rw [show gradient F = fun x ↦ Real.sin (x 0) • e₀ from funext hgrad]
    exact (Real.continuous_sin.comp hproj.continuous).smul continuous_const
  have hcont_est : Continuous (Function.uncurry gradEst) :=
    (hcont_grad.comp continuous_fst).add
      (((continuous_of_discreteTopology (f := fun b : Bool ↦ if b = true then (1 : ℝ) else -1)).comp
        continuous_snd).smul continuous_const)
  have hmeas : Measurable (Function.uncurry gradEst) := hcont_est.measurable
  have hμ_sing : ∀ b : Bool, μZ.real {b} = 1 / 2 := fun b ↦ by
    simp [Measure.real, μZ]
  have horacle : HasStochasticGradOracle F gradEst μZ 1 := by
    rw [hasStochasticGradOracle_def]
    refine ⟨zero_le_one, hprob, hmeas, fun _ ↦ Integrable.of_finite, fun x ↦ ?_,
      fun _ ↦ Integrable.of_finite, fun x ↦ ?_⟩
    · rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, hμ_sing true, hμ_sing false]
      dsimp only [gradEst]
      simp only [↓reduceIte, Bool.false_eq_true]
      module
    · rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, hμ_sing true, hμ_sing false]
      have hv : ∀ b : Bool, ‖gradient F x - gradEst x b‖ ^ 2 = 1 := fun b ↦ by
        dsimp only [gradEst]
        rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
        cases b <;> norm_num
      rw [hv true, hv false]
      norm_num
  refine ⟨F, gradEst, μZ, hF, hlip, hsub, horacle, fun x h ↦ ?_⟩
  have h1 : (2 : ℝ) • e₀ = 0 := by
    have hsub' := congrArg (fun v ↦ v - gradient F x) h
    dsimp only [gradEst] at hsub'
    simp only [↓reduceIte, Bool.false_eq_true, add_sub_cancel_left] at hsub'
    rw [← sub_eq_zero, ← sub_smul] at hsub'
    convert hsub' using 2
    norm_num
  have h2 := congrArg norm h1
  simp [norm_smul, he₀_norm] at h2

end GradientBounds

/-! ### Online convex optimization regret and O2NC algorithms -/

section Algorithms

/-- Cumulative online convex optimization regret over `n` rounds against comparator `u`:
`∑ t < n, (ℓ t (Δ t) - ℓ t u)`. -/
def ocoRegret {E : Type*} (ℓ : ℕ → E → ℝ) (Δ : ℕ → E) (n : ℕ) (u : E) : ℝ :=
  ∑ t ∈ Finset.range n, (ℓ t (Δ t) - ℓ t u)

/-- Definitional unfolding of `ocoRegret`. -/
theorem ocoRegret_def {E : Type*} (ℓ : ℕ → E → ℝ) (Δ : ℕ → E) (n : ℕ) (u : E) :
    ocoRegret ℓ Δ n u = ∑ t ∈ Finset.range n, (ℓ t (Δ t) - ℓ t u) := by
  unfold ocoRegret; rfl

@[simp]
theorem ocoRegret_zero {E : Type*} (ℓ : ℕ → E → ℝ) (Δ : ℕ → E) (u : E) :
    ocoRegret ℓ Δ 0 u = 0 := by
  simp [ocoRegret]

@[simp]
theorem ocoRegret_succ {E : Type*} (ℓ : ℕ → E → ℝ) (Δ : ℕ → E) (n : ℕ) (u : E) :
    ocoRegret ℓ Δ (n + 1) u = ocoRegret ℓ Δ n u + (ℓ n (Δ n) - ℓ n u) := by
  simp only [ocoRegret, Finset.sum_range_succ, Finset.sum_sub_distrib]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Original O2NC (`Algorithm \ref{alg:o2nc-original}`) state recursion given OCO step maps
`ocoStep`, stochastic gradient oracle `gradEst`, initial point `x₀`, uniform scalings `s`, and
noise seeds `z`: produces `(x_t, (g_0, ..., g_{t-1}))` at stage `t`. -/
def o2ncOriginalTrace {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) :
    (t : ℕ) → E × (Fin t → E)
  | 0 => (x₀, Fin.elim0)
  | t + 1 =>
      let prev := o2ncOriginalTrace ocoStep gradEst x₀ s z t
      let Δ := ocoStep t prev.2
      let w := prev.1 + s t • Δ
      let xNext := prev.1 + Δ
      let g := gradEst w (z t)
      (xNext, Fin.snoc prev.2 g)

/-- Iterate `x_t` of original O2NC (`Algorithm \ref{alg:o2nc-original}`). -/
def o2ncOriginalIterate {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) (t : ℕ) : E :=
  (o2ncOriginalTrace ocoStep gradEst x₀ s z t).1

/-- Interpolated evaluation point `w_t = x_t + s_t • Δ_t` of original O2NC. -/
def o2ncOriginalMidpoint {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) (t : ℕ) : E :=
  let prev := o2ncOriginalTrace ocoStep gradEst x₀ s z t
  prev.1 + s t • ocoStep t prev.2

/-- Block average `w̄_k = T⁻¹ ∑_{t < T} w_{kT + t}` of original O2NC (`Algorithm 1`). -/
def o2ncOriginalBlockAvg {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) (T k : ℕ) : E :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T,
    o2ncOriginalMidpoint ocoStep gradEst x₀ s z (k * T + t)

/-- Trace of Exponentiated O2NC (`Algorithm \ref{alg:O2NC-exp-avg}`), returning
`(x_t, (g_0, ..., g_{t-1}))` where `x_0 = x₀` and `x_{t+1} = x_t + s_t • Δ_t`,
`g_t = gradEst x_{t+1} (z_t)`. -/
def expO2NCTrace {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) :
    (t : ℕ) → E × (Fin t → E)
  | 0 => (x₀, Fin.elim0)
  | t + 1 =>
      let prev := expO2NCTrace ocoStep gradEst x₀ s z t
      let Δ := ocoStep t prev.2
      let xNext := prev.1 + s t • Δ
      let g := gradEst xNext (z t)
      (xNext, Fin.snoc prev.2 g)

/-- Iterate `x_t` of Exponentiated O2NC (`x_0 = x₀`, `x_{t+1} = x_t + s_t • Δ_t`). -/
def expO2NCIterate {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) (t : ℕ) : E :=
  (expO2NCTrace ocoStep gradEst x₀ s z t).1

/-- OCO action `Δ_t` of Exponentiated O2NC at round `t` (`0`-indexed, matching `Δ_{t+1}`). -/
def expO2NCAction {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) (t : ℕ) : E :=
  ocoStep t (expO2NCTrace ocoStep gradEst x₀ s z t).2

/-- Stochastic gradient `g_t = gradEst x_{t+1} (z_t)` of Exponentiated O2NC (`0`-indexed). -/
def expO2NCGrad {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) (t : ℕ) : E :=
  gradEst (expO2NCIterate ocoStep gradEst x₀ s z (t + 1)) (z t)

/-- Definitional unfolding of `expO2NCAction`. -/
theorem expO2NCAction_def {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) (t : ℕ) :
    expO2NCAction ocoStep gradEst x₀ s z t =
      ocoStep t (expO2NCTrace ocoStep gradEst x₀ s z t).2 := by
  unfold expO2NCAction; rfl

/-- Definitional unfolding of `expO2NCGrad`. -/
theorem expO2NCGrad_def {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) (t : ℕ) :
    expO2NCGrad ocoStep gradEst x₀ s z t =
      gradEst (expO2NCIterate ocoStep gradEst x₀ s z (t + 1)) (z t) := by
  unfold expO2NCGrad; rfl

@[simp]
theorem expO2NCIterate_zero {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) :
    expO2NCIterate ocoStep gradEst x₀ s z 0 = x₀ := by
  unfold expO2NCIterate expO2NCTrace; rfl

@[simp]
theorem expO2NCIterate_succ {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) (t : ℕ) :
    expO2NCIterate ocoStep gradEst x₀ s z (t + 1) =
      expO2NCIterate ocoStep gradEst x₀ s z t +
        s t • expO2NCAction ocoStep gradEst x₀ s z t := by
  simp only [expO2NCIterate, expO2NCAction, expO2NCTrace]

/-- The recorded gradient history `(expO2NCTrace ... t).2` agrees entrywise with `expO2NCGrad`. -/
@[simp]
theorem expO2NCTrace_snd_apply {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) (t : ℕ) (i : Fin t) :
    (expO2NCTrace ocoStep gradEst x₀ s z t).2 i =
      expO2NCGrad ocoStep gradEst x₀ s z i.1 := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
      refine Fin.lastCases ?_ ?_ i
      · simp [expO2NCTrace, expO2NCGrad, expO2NCIterate]
      · intro j
        simpa [expO2NCTrace] using ih j

/-- Congruence of `expO2NCTrace` when `s` and `z` agree strictly before step `t`. -/
theorem expO2NCTrace_congr_lt {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) {s s' : ℕ → ℝ} {z z' : ℕ → Z} {t : ℕ}
    (h : ∀ i < t, s i = s' i ∧ z i = z' i) :
    expO2NCTrace ocoStep gradEst x₀ s z t =
      expO2NCTrace ocoStep gradEst x₀ s' z' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hprev := ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
      have hlast := h t (Nat.lt_succ_self t)
      simp only [expO2NCTrace, hprev, hlast.1, hlast.2]

/-- Congruence of `expO2NCAction` when `s` and `z` agree strictly before step `t`. -/
theorem expO2NCAction_congr_lt {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) {s s' : ℕ → ℝ} {z z' : ℕ → Z} {t : ℕ}
    (h : ∀ i < t, s i = s' i ∧ z i = z' i) :
    expO2NCAction ocoStep gradEst x₀ s z t =
      expO2NCAction ocoStep gradEst x₀ s' z' t := by
  simp only [expO2NCAction, expO2NCTrace_congr_lt ocoStep gradEst x₀ h]

/-- Congruence of `expO2NCIterate ... (t + 1)` when `s` agrees up to `t` and `z` agrees strictly
before `t`. -/
theorem expO2NCIterate_succ_congr {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) {s s' : ℕ → ℝ} {z z' : ℕ → Z} {t : ℕ}
    (hs : ∀ i ≤ t, s i = s' i) (hz : ∀ i < t, z i = z' i) :
    expO2NCIterate ocoStep gradEst x₀ s z (t + 1) =
      expO2NCIterate ocoStep gradEst x₀ s' z' (t + 1) := by
  have hprev := expO2NCTrace_congr_lt ocoStep gradEst x₀ (s := s) (s' := s') (z := z) (z' := z')
    fun i hi ↦ ⟨hs i hi.le, hz i hi⟩
  simp only [expO2NCIterate, expO2NCTrace, hprev, hs t (le_refl t)]

/-- Exponentially decaying normalized weight `p_{n, t} = β^(n - t) * (1 - β) / (1 - β^(n + 1))`
for `0 ≤ t ≤ n` (`0`-indexed). -/
def expO2NCWeight (β : ℝ) (n t : ℕ) : ℝ :=
  if t ≤ n then β ^ (n - t) * (1 - β) / (1 - β ^ (n + 1)) else 0

/-- Definitional unfolding of `expO2NCWeight`. -/
theorem expO2NCWeight_def (β : ℝ) (n t : ℕ) :
    expO2NCWeight β n t =
      if t ≤ n then β ^ (n - t) * (1 - β) / (1 - β ^ (n + 1)) else 0 := by
  unfold expO2NCWeight; rfl

@[simp]
theorem expO2NCWeight_of_le (β : ℝ) {n t : ℕ} (ht : t ≤ n) :
    expO2NCWeight β n t = β ^ (n - t) * (1 - β) / (1 - β ^ (n + 1)) := by
  rw [expO2NCWeight_def, ite_eq_left]
  exact ht

@[simp]
theorem expO2NCWeight_of_gt (β : ℝ) {n t : ℕ} (ht : n < t) :
    expO2NCWeight β n t = 0 := by
  rw [expO2NCWeight_def, ite_eq_right]
  intro h; exact absurd h (not_le_of_gt ht)

/-- Nonnegativity of `expO2NCWeight β n t` for `0 ≤ β < 1`. -/
theorem expO2NCWeight_nonneg {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n t : ℕ) :
    0 ≤ expO2NCWeight β n t := by
  by_cases ht : t ≤ n
  · rw [expO2NCWeight_of_le β ht]
    have hpow : β ^ (n + 1) < 1 := pow_lt_one₀ hβ0 hβ1 (Nat.succ_ne_zero n)
    exact div_nonneg (mul_nonneg (pow_nonneg hβ0 _) (sub_nonneg.mpr hβ1.le))
      (sub_nonneg.mpr hpow.le)
  · simp [expO2NCWeight_of_gt β (lt_of_not_ge ht)]

/-- The normalized weights `expO2NCWeight β n t` sum to `1` over `t ∈ range (n + 1)`
whenever `0 ≤ β < 1`. -/
theorem sum_expO2NCWeight {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) :
    ∑ t ∈ Finset.range (n + 1), expO2NCWeight β n t = 1 := by
  have hpow : β ^ (n + 1) < 1 := pow_lt_one₀ hβ0 hβ1 (Nat.succ_ne_zero n)
  have h1β : 1 - β ^ (n + 1) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpow)
  have hcongr : ∑ t ∈ Finset.range (n + 1), expO2NCWeight β n t =
      ∑ t ∈ Finset.range (n + 1), β ^ (n - t) * (1 - β) / (1 - β ^ (n + 1)) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    exact expO2NCWeight_of_le β (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
  rw [hcongr, ← Finset.sum_div, ← Finset.sum_mul]
  have hrev : ∑ t ∈ Finset.range (n + 1), β ^ (n - t) = ∑ t ∈ Finset.range (n + 1), β ^ t :=
    Finset.sum_range_reflect (fun k ↦ β ^ k) (n + 1)
  rw [hrev]
  have hgeom : (∑ t ∈ Finset.range (n + 1), β ^ t) * (1 - β) = 1 - β ^ (n + 1) := by
    have h := geom_sum_mul β (n + 1)
    linarith
  rw [hgeom, div_self h1β]

/-- Exponentially weighted average output iterate `x̄_n` (`0`-indexed, corresponding to `n + 1`)
in Algorithm `\ref{alg:O2NC-exp-avg}`:
`x̄_n = ∑ t ≤ n, expO2NCWeight β n t • x_{t+1}`. -/
def expO2NCAvg {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) (β : ℝ) (s : ℕ → ℝ) (z : ℕ → Z) (n : ℕ) : E :=
  ∑ t ∈ Finset.range (n + 1),
    expO2NCWeight β n t • expO2NCIterate ocoStep gradEst x₀ s z (t + 1)

/-- Definitional unfolding of `expO2NCAvg`. -/
theorem expO2NCAvg_def {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) (β : ℝ) (s : ℕ → ℝ) (z : ℕ → Z) (n : ℕ) :
    expO2NCAvg ocoStep gradEst x₀ β s z n =
      ∑ t ∈ Finset.range (n + 1),
        expO2NCWeight β n t • expO2NCIterate ocoStep gradEst x₀ s z (t + 1) := by
  unfold expO2NCAvg; rfl

@[simp]
theorem expO2NCAvg_zero {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) {β : ℝ} (hβ : β ≠ 1) (s : ℕ → ℝ) (z : ℕ → Z) :
    expO2NCAvg ocoStep gradEst x₀ β s z 0 =
      expO2NCIterate ocoStep gradEst x₀ s z 1 := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  simp [expO2NCAvg, div_self h1β]

/-- Equivalence between the closed-form weighted sum `expO2NCAvg` and the recursive update
formula in Algorithm `\ref{alg:O2NC-exp-avg}` line 17 (`\label{alg:O2NC-exp-avg}`). -/
theorem expO2NCAvg_succ {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (s : ℕ → ℝ) (z : ℕ → Z) (n : ℕ) :
    expO2NCAvg ocoStep gradEst x₀ β s z (n + 1) =
      ((β - β ^ (n + 2)) / (1 - β ^ (n + 2))) • expO2NCAvg ocoStep gradEst x₀ β s z n +
        ((1 - β) / (1 - β ^ (n + 2))) • expO2NCIterate ocoStep gradEst x₀ s z (n + 2) := by
  have hpow1 : 1 - β ^ (n + 1) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ hβ0 hβ1 (Nat.succ_ne_zero n)))
  have hpow2 : 1 - β ^ (n + 2) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ hβ0 hβ1 (Nat.succ_ne_zero (n + 1))))
  unfold expO2NCAvg
  rw [Finset.sum_range_succ, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_le : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have ht_le1 : t ≤ n + 1 := ht_le.trans (Nat.le_succ n)
    rw [expO2NCWeight_of_le β ht_le1, expO2NCWeight_of_le β ht_le, smul_smul]
    congr 1
    have hexp : n + 1 - t = (n - t) + 1 := by omega
    rw [hexp, pow_succ', pow_succ β (n + 1)]
    field_simp [hpow1, hpow2]
  · rw [expO2NCWeight_of_le β (le_refl (n + 1)), Nat.sub_self, pow_zero, one_mul]

/-- The discrete probability distribution `P_n` supported on `{x_1, ..., x_{n+1}}` with
probabilities `p_{n, t} = expO2NCWeight β n t` (`o2nc.tex:80`). -/
def expO2NCOutputDist {E : Type*} [MeasurableSpace E]
    (xSeq : ℕ → E) (β : ℝ) (n : ℕ) : Measure E :=
  ∑ t ∈ Finset.range (n + 1), ENNReal.ofReal (expO2NCWeight β n t) • Measure.dirac (xSeq t)

/-- Definitional unfolding of `expO2NCOutputDist`. -/
theorem expO2NCOutputDist_def {E : Type*} [MeasurableSpace E]
    (xSeq : ℕ → E) (β : ℝ) (n : ℕ) :
    expO2NCOutputDist xSeq β n =
      ∑ t ∈ Finset.range (n + 1),
        ENNReal.ofReal (expO2NCWeight β n t) • Measure.dirac (xSeq t) := by
  unfold expO2NCOutputDist; rfl

/-- `expO2NCOutputDist xSeq β n` is a probability measure whenever `0 ≤ β < 1`. -/
theorem isProbabilityMeasure_expO2NCOutputDist {E : Type*} [MeasurableSpace E]
    (xSeq : ℕ → E) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) :
    IsProbabilityMeasure (expO2NCOutputDist xSeq β n) := by
  refine ⟨?_⟩
  rw [expO2NCOutputDist_def]
  have hsum_apply : ∀ (s : Finset ℕ) (μ : ℕ → Measure E) (S : Set E),
      (∑ t ∈ s, μ t) S = ∑ t ∈ s, μ t S := by
    intro s μ S
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_apply]
  have hterm : ∀ t ∈ Finset.range (n + 1),
      (ENNReal.ofReal (expO2NCWeight β n t) • Measure.dirac (xSeq t)) Set.univ =
        ENNReal.ofReal (expO2NCWeight β n t) := fun t _ ↦ by
    rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl hterm,
    ← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ expO2NCWeight_nonneg hβ0 hβ1 n t),
    sum_expO2NCWeight hβ0 hβ1 n, ENNReal.ofReal_one]

/-- Integrability of any function against the finite-support measure `expO2NCOutputDist`. -/
theorem integrable_expO2NCOutputDist {E F : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [NormedAddCommGroup F]
    (xSeq : ℕ → E) (β : ℝ) (n : ℕ) (f : E → F) :
    Integrable f (expO2NCOutputDist xSeq β n) := by
  rw [expO2NCOutputDist_def]
  exact integrable_finsetSum_measure.mpr fun t _ ↦
    Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top

/-- Exact expectation formula under `expO2NCOutputDist` when `0 ≤ β < 1`. -/
theorem integral_expO2NCOutputDist {E F : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (xSeq : ℕ → E) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) (f : E → F) :
    ∫ y : E, f y ∂(expO2NCOutputDist xSeq β n) =
      ∑ t ∈ Finset.range (n + 1), expO2NCWeight β n t • f (xSeq t) := by
  rw [expO2NCOutputDist_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
      (expO2NCWeight_nonneg hβ0 hβ1 n t)]
  · intro t _
    exact Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top

/-- The comparator `u_n` from `\eqref{eq:eo2nc-u}` (`o2nc.tex:120`, `o2nc_proof.tex:11`),
guarded by real division totalization so `u_n = 0` when the weighted average gradient vanishes. -/
def expO2NCComparator (D β : ℝ) (gradSeq : ℕ → E) (n : ℕ) : E :=
  let v := ∑ t ∈ Finset.range (n + 1), expO2NCWeight β n t • gradSeq t
  (-D / ‖v‖) • v

/-- Definitional unfolding of `expO2NCComparator`. -/
theorem expO2NCComparator_def (D β : ℝ) (gradSeq : ℕ → E) (n : ℕ) :
    expO2NCComparator D β gradSeq n =
      let v := ∑ t ∈ Finset.range (n + 1), expO2NCWeight β n t • gradSeq t
      (-D / ‖v‖) • v := by
  unfold expO2NCComparator; rfl

/-- Norm bound `‖expO2NCComparator D β gradSeq n‖ ≤ D` for `0 ≤ D`. -/
theorem norm_expO2NCComparator_le {D : ℝ} (hD : 0 ≤ D) (β : ℝ) (gradSeq : ℕ → E) (n : ℕ) :
    ‖expO2NCComparator D β gradSeq n‖ ≤ D := by
  rw [expO2NCComparator_def]
  dsimp only
  set v := ∑ t ∈ Finset.range (n + 1), expO2NCWeight β n t • gradSeq t
  by_cases hv : v = 0
  · simpa [hv] using hD
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hD,
      abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne']

/-- Exact inner-product pairing with the weighted average gradient (`o2nc.tex:127`):
`⟪∑ t ≤ n, p_{n,t} • gradSeq t, u_n⟫ = -D * ‖∑ t ≤ n, p_{n,t} • gradSeq t‖`. -/
theorem inner_expO2NCComparator (D β : ℝ) (gradSeq : ℕ → E) (n : ℕ) :
    ⟪∑ t ∈ Finset.range (n + 1), expO2NCWeight β n t • gradSeq t,
      expO2NCComparator D β gradSeq n⟫_ℝ =
      -D * ‖∑ t ∈ Finset.range (n + 1), expO2NCWeight β n t • gradSeq t‖ := by
  rw [expO2NCComparator_def]
  dsimp only
  set v := ∑ t ∈ Finset.range (n + 1), expO2NCWeight β n t • gradSeq t
  by_cases hv : v = 0
  · simp [hv]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_eq_mul_div,
      sq, ← mul_assoc, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hv)]

/-- Regularized exponentiated loss `ℓ_t(Δ) = ⟨β^{-(t+1)} g_t, Δ⟩ + (μ_{t+1}/2) ‖Δ‖^2`
(`o2nc.tex:13,173`, `o2nc_proof.tex:14`). -/
def expO2NCLoss (β : ℝ) (μ : ℕ → ℝ) (g : ℕ → E) (t : ℕ) (Δ : E) : ℝ :=
  ⟪β ^ (-(t + 1 : ℤ)) • g t, Δ⟫_ℝ + (μ t / 2) * ‖Δ‖ ^ 2

/-- Definitional unfolding of `expO2NCLoss`. -/
theorem expO2NCLoss_def (β : ℝ) (μ : ℕ → ℝ) (g : ℕ → E) (t : ℕ) (Δ : E) :
    expO2NCLoss β μ g t Δ = ⟪β ^ (-(t + 1 : ℤ)) • g t, Δ⟫_ℝ + (μ t / 2) * ‖Δ‖ ^ 2 := by
  unfold expO2NCLoss; rfl

end Algorithms

/-! ### Composite OMD and SGDM update definitions (`\label{sec:sgdm}`) -/

section OMDAndSGDM

/-- Composite OMD per-step objective `w ↦ ⟨g̃, w⟩ + D_ψ(w, w_t) + φ(w)` (`\label{eq:omd-update}`,
`lem:OMD-one-step`), parameterized by explicit Bregman divergence `dΨ`. -/
def omdCompositeObjective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gTilde : E) (dΨ : E → E → ℝ) (wPrev : E) (φ : E → ℝ) (w : E) : ℝ :=
  ⟪gTilde, w⟫_ℝ + dΨ w wPrev + φ w

/-- Definitional unfolding of `omdCompositeObjective`. -/
theorem omdCompositeObjective_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gTilde : E) (dΨ : E → E → ℝ) (wPrev : E) (φ : E → ℝ) (w : E) :
    omdCompositeObjective gTilde dΨ wPrev φ w = ⟪gTilde, w⟫_ℝ + dΨ w wPrev + φ w := by
  unfold omdCompositeObjective; rfl

/-- The implicit OGD subproblem objective in `thm:OGD-brief` and `thm:OGD-formal`:
`Δ ↦ ⟨g̃, Δ⟩ + (1/(2 η_t)) ‖Δ - Δ_t‖^2 + (μ_{t+1}/2) ‖Δ‖^2 + (1/η_{t+1} - 1/η_t) ‖Δ‖^2`. -/
def ogdImplicitObjective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ηCurr ηNext μNext : ℝ) (ΔCurr gTilde Δ : E) : ℝ :=
  ⟪gTilde, Δ⟫_ℝ + (1 / (2 * ηCurr)) * ‖Δ - ΔCurr‖ ^ 2 +
    (μNext / 2) * ‖Δ‖ ^ 2 + (1 / ηNext - 1 / ηCurr) * ‖Δ‖ ^ 2

/-- Definitional unfolding of `ogdImplicitObjective`. -/
theorem ogdImplicitObjective_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ηCurr ηNext μNext : ℝ) (ΔCurr gTilde Δ : E) :
    ogdImplicitObjective ηCurr ηNext μNext ΔCurr gTilde Δ =
      ⟪gTilde, Δ⟫_ℝ + (1 / (2 * ηCurr)) * ‖Δ - ΔCurr‖ ^ 2 +
        (μNext / 2) * ‖Δ‖ ^ 2 + (1 / ηNext - 1 / ηCurr) * ‖Δ‖ ^ 2 := by
  unfold ogdImplicitObjective; rfl

/-- Exact unique minimizer of `ogdImplicitObjective`:
`(1 + η_t μ_{t+1} + 2 η_t (1/η_{t+1} - 1/η_t))⁻¹ • (Δ_t - η_t g̃)`. -/
def ogdImplicitUpdate {E : Type*} [Sub E] [SMul ℝ E]
    (ηCurr ηNext μNext : ℝ) (ΔCurr gTilde : E) : E :=
  (1 + ηCurr * μNext + 2 * ηCurr * (1 / ηNext - 1 / ηCurr))⁻¹ •
    (ΔCurr - ηCurr • gTilde)

/-- Definitional unfolding of `ogdImplicitUpdate`. -/
theorem ogdImplicitUpdate_def {E : Type*} [Sub E] [SMul ℝ E]
    (ηCurr ηNext μNext : ℝ) (ΔCurr gTilde : E) :
    ogdImplicitUpdate ηCurr ηNext μNext ΔCurr gTilde =
      (1 + ηCurr * μNext + 2 * ηCurr * (1 / ηNext - 1 / ηCurr))⁻¹ •
        (ΔCurr - ηCurr • gTilde) := by
  unfold ogdImplicitUpdate; rfl

/-- Explicit update formula from `\eqref{eq:ogd-explicit}` (`sgdm.tex:36,51`):
`(Δ_t - η_t g̃_t) / (1 + η_t μ_{t+1} + η_t (1/η_{t+1} - 1/η_t))`. -/
def ogdExplicitUpdate {E : Type*} [Sub E] [SMul ℝ E]
    (ηCurr ηNext μNext : ℝ) (ΔCurr gTilde : E) : E :=
  (1 + ηCurr * μNext + ηCurr * (1 / ηNext - 1 / ηCurr))⁻¹ •
    (ΔCurr - ηCurr • gTilde)

/-- Definitional unfolding of `ogdExplicitUpdate`. -/
theorem ogdExplicitUpdate_def {E : Type*} [Sub E] [SMul ℝ E]
    (ηCurr ηNext μNext : ℝ) (ΔCurr gTilde : E) :
    ogdExplicitUpdate ηCurr ηNext μNext ΔCurr gTilde =
      (1 + ηCurr * μNext + ηCurr * (1 / ηNext - 1 / ηCurr))⁻¹ •
        (ΔCurr - ηCurr • gTilde) := by
  unfold ogdExplicitUpdate; rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Momentum sequence `m_t` for SGDM with random scaling (`\eqref{eq:sgdm-1}`, `sgdm.tex:77-85`):
`m_0 = 0`, `m_{t+1} = (β/(1+ημ)) m_t + ((1 - β + ημ)/(1+ημ)) g_t`. -/
def sgdmExpMomentum (β η μ : ℝ) (g : ℕ → E) : ℕ → E
  | 0 => 0
  | t + 1 =>
      (β / (1 + η * μ)) • sgdmExpMomentum β η μ g t +
        ((1 - β + η * μ) / (1 + η * μ)) • g t

/-- Iterate sequence `x_t` for SGDM with random scaling (`\eqref{eq:sgdm-1}`):
`x_{t+1} = x_t - s_t • ((β η / (η μ + 1 - β)) • m_{t+1})`. -/
def sgdmExpIterate (β η μ : ℝ) (x₀ : E) (s : ℕ → ℝ) (g : ℕ → E) : ℕ → E
  | 0 => x₀
  | t + 1 =>
      sgdmExpIterate β η μ x₀ s g t -
        s t • ((β * η / (η * μ + (1 - β))) • sgdmExpMomentum β η μ g (t + 1))

@[simp]
theorem sgdmExpMomentum_zero (β η μ : ℝ) (g : ℕ → E) :
    sgdmExpMomentum β η μ g 0 = 0 := by
  simp [sgdmExpMomentum]

@[simp]
theorem sgdmExpMomentum_succ (β η μ : ℝ) (g : ℕ → E) (t : ℕ) :
    sgdmExpMomentum β η μ g (t + 1) =
      (β / (1 + η * μ)) • sgdmExpMomentum β η μ g t +
        ((1 - β + η * μ) / (1 + η * μ)) • g t := by
  simp [sgdmExpMomentum]

@[simp]
theorem sgdmExpIterate_zero (β η μ : ℝ) (x₀ : E) (s : ℕ → ℝ) (g : ℕ → E) :
    sgdmExpIterate β η μ x₀ s g 0 = x₀ := by
  simp [sgdmExpIterate]

@[simp]
theorem sgdmExpIterate_succ (β η μ : ℝ) (x₀ : E) (s : ℕ → ℝ) (g : ℕ → E) (t : ℕ) :
    sgdmExpIterate β η μ x₀ s g (t + 1) =
      sgdmExpIterate β η μ x₀ s g t -
        s t • ((β * η / (η * μ + (1 - β))) • sgdmExpMomentum β η μ g (t + 1)) := by
  simp [sgdmExpIterate]

variable {Z : Type*}

/-- Standalone state trace `(x_t, m_t)` for SGDM with exponential random scaling
(`\eqref{eq:sgdm-1}`, `sgdm.tex:77-85`). -/
def sgdmRandomTrace (β η μ : ℝ) (gradEst : E → Z → E)
    (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) : ℕ → E × E
  | 0 => (x₀, 0)
  | t + 1 =>
      let prev := sgdmRandomTrace β η μ gradEst x₀ s z t
      let g := gradEst prev.1 (z t)
      let mNext := (β / (1 + η * μ)) • prev.2 +
        ((1 - β + η * μ) / (1 + η * μ)) • g
      let xNext := prev.1 -
        s t • ((β * η / (η * μ + (1 - β))) • mNext)
      (xNext, mNext)

/-- Iterate `x_t` of standalone SGDM with exponential random scaling (`\eqref{eq:sgdm-1}`). -/
def sgdmRandomIterate (β η μ : ℝ) (gradEst : E → Z → E)
    (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) (t : ℕ) : E :=
  (sgdmRandomTrace β η μ gradEst x₀ s z t).1

/-- Momentum `m_t` of standalone SGDM with exponential random scaling (`\eqref{eq:sgdm-1}`). -/
def sgdmRandomMom (β η μ : ℝ) (gradEst : E → Z → E)
    (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) (t : ℕ) : E :=
  (sgdmRandomTrace β η μ gradEst x₀ s z t).2

@[simp]
theorem sgdmRandomMom_zero (β η μ : ℝ) (gradEst : E → Z → E)
    (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) :
    sgdmRandomMom β η μ gradEst x₀ s z 0 = 0 := by
  simp [sgdmRandomMom, sgdmRandomTrace]

@[simp]
theorem sgdmRandomMom_succ (β η μ : ℝ) (gradEst : E → Z → E)
    (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) (t : ℕ) :
    sgdmRandomMom β η μ gradEst x₀ s z (t + 1) =
      (β / (1 + η * μ)) • sgdmRandomMom β η μ gradEst x₀ s z t +
        ((1 - β + η * μ) / (1 + η * μ)) •
          gradEst (sgdmRandomIterate β η μ gradEst x₀ s z t) (z t) := by
  simp [sgdmRandomMom, sgdmRandomIterate, sgdmRandomTrace]

@[simp]
theorem sgdmRandomIterate_zero (β η μ : ℝ) (gradEst : E → Z → E)
    (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) :
    sgdmRandomIterate β η μ gradEst x₀ s z 0 = x₀ := by
  simp [sgdmRandomIterate, sgdmRandomTrace]

@[simp]
theorem sgdmRandomIterate_succ (β η μ : ℝ) (gradEst : E → Z → E)
    (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) (t : ℕ) :
    sgdmRandomIterate β η μ gradEst x₀ s z (t + 1) =
      sgdmRandomIterate β η μ gradEst x₀ s z t -
        s t • ((β * η / (η * μ + (1 - β))) •
          sgdmRandomMom β η μ gradEst x₀ s z (t + 1)) := by
  simp [sgdmRandomIterate, sgdmRandomMom, sgdmRandomTrace]

end OMDAndSGDM

end Papers.arxiv_2405_09742

end

end

