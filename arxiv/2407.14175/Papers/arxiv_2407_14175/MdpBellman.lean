module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On Policy Evaluation Algorithms in Distributional Reinforcement Learning",
   arXiv:2407.14175 (v1), https://arxiv.org/abs/2407.14175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Cdf

/-!
# Markov Decision Processes, Reward Moment Assumptions, and Distributional Bellman Operator

This module formalizes the foundational distributional Markov Decision Process (MDP) model, the
moment assumptions `(A1)`, `(A1.P\alpha)`, `(A1.E\lambda)`, `(A1.B)`, and `(A2.Fin)` together with
their implication hierarchy, and the Distributional Bellman Operator (DBO) along with its mixture,
CDF, finite-Dirac, and probabilistic representations.

## Main declarations

- `Papers.«arxiv-2407.14175».DistributionalMDP`: discrete-time discounted MDP with fixed stationary
  policy, transition probabilities `PMF S`, policy `PMF A`, discount factor `\gamma \in (0, 1)`, and
  real-valued reward distributions `ProbabilityMeasure ℝ`.
- `Papers.«arxiv-2407.14175».DistributionalMDP.HasLogMoment`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.HasPolyMoment`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.HasExpMoment`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.HasBoundedRewards`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.HasFiniteSupportRewards`: reward tail/moment
  conditions and their implication hierarchy.
- `Papers.«arxiv-2407.14175».DistributionalMDP.dbo`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.dbo_apply_measure`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.cdf_dbo_eq_integral`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.dbo_eq_sum_dirac`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.dbo_eq_law_of_indep`: the Distributional Bellman
  Operator and its mixture, CDF, finite-Dirac, and independent random-variable formulas.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.14175v1`, Section 1.1 and
Section 2, `\label{sec:mdp}`):
- `\label{rem:moment}` (immediate-reward moment hierarchy): `HasLogMoment`, `HasPolyMoment`,
  `HasExpMoment`, `HasBoundedRewards`, `HasFiniteSupportRewards`,
  `exists_hasBoundedRewards_of_hasFiniteSupportRewards`, `hasExpMoment_of_hasBoundedRewards`,
  `hasPolyMoment_of_hasExpMoment`, `hasLogMoment_of_hasPolyMoment`, `hasPolyMoment_mono`.
- `\label{def:dbo}`, `\label{eq:bellmanoperator-mixture}`, `\label{eq:bellmanoperator-integral}`,
  `\label{eq:Teta-cat}`, `\label{eq:Teta-cdf}`: `dbo`, `dbo_apply_measure`,
  `cdf_dbo_apply`, `cdf_dbo_eq_integral`, `dbo_eq_sum_dirac`, `dbo_eq_law_of_indep`.

## Formalization notes

None for Section 1.1 and Section 2.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2407_14175

/-! ### 1. Distributional Markov Decision Processes and Moment Assumptions -/

/-- A discrete-time discounted Markov Decision Process with a fixed stationary policy
$(\mathcal{S}, \mathcal{A}, p, \pi, \gamma, r)$ over finite state and action spaces. -/
structure DistributionalMDP (S A : Type*) [Fintype S] [Fintype A] where
  /-- State-action-state transition probabilities $p(\cdot \mid s, a)$. -/
  p : S → A → PMF S
  /-- Fixed stationary policy $\pi(\cdot \mid s)$. -/
  π : S → PMF A
  /-- Discount factor $\gamma \in (0, 1)$. -/
  γ : ℝ
  /-- Positivity of the discount factor: $0 < \gamma$. -/
  γ_pos : 0 < γ
  /-- Strict contractivity of the discount factor: $\gamma < 1$. -/
  γ_lt_one : γ < 1
  /-- Immediate real-valued reward distributions $r(\cdot \mid s, a, \bar{s})$. -/
  r : S → A → S → ProbabilityMeasure ℝ

namespace DistributionalMDP

section Core

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

/-- The nonnegativity of `mdp.γ`. -/
lemma γ_nonneg : 0 ≤ mdp.γ := mdp.γ_pos.le

/-- The underlying Borel probability measure on `ℝ` for transition `(s, a, s')`. -/
def rewardMeasure (s : S) (a : A) (s' : S) : Measure ℝ :=
  (mdp.r s a s' : Measure ℝ)

/-- Unfolding lemma for `rewardMeasure`. -/
lemma rewardMeasure_def (s : S) (a : A) (s' : S) :
    mdp.rewardMeasure s a s' = (mdp.r s a s' : Measure ℝ) := by
  unfold rewardMeasure
  rfl

instance instIsProbabilityMeasure_rewardMeasure (s : S) (a : A) (s' : S) :
    IsProbabilityMeasure (mdp.rewardMeasure s a s') := by
  rw [rewardMeasure_def]
  infer_instance

/-- Cumulative distribution function $F_{sa\bar{s}}$ of the reward distribution
$r(\cdot \mid s, a, \bar{s})$. -/
def rewardCdf (s : S) (a : A) (s' : S) : StieltjesFunction ℝ :=
  ProbabilityTheory.cdf (mdp.r s a s' : Measure ℝ)

/-- Unfolding lemma for `rewardCdf`. -/
lemma rewardCdf_def (s : S) (a : A) (s' : S) :
    mdp.rewardCdf s a s' = ProbabilityTheory.cdf (mdp.r s a s' : Measure ℝ) := by
  unfold rewardCdf
  rfl

/-- Evaluation formula for `rewardCdf`. -/
@[simp]
lemma rewardCdf_apply (s : S) (a : A) (s' : S) (x : ℝ) :
    mdp.rewardCdf s a s' x = ProbabilityTheory.cdf (mdp.r s a s' : Measure ℝ) x := by
  rw [rewardCdf_def]

/-- Quantile function $F_{sa\bar{s}}^{-1}$ of $r(\cdot \mid s, a, \bar{s})$. -/
def rewardQuantile (s : S) (a : A) (s' : S) : ℝ → ℝ :=
  MeasureTheory.Measure.quantile (mdp.r s a s' : Measure ℝ)

/-- Unfolding lemma for `rewardQuantile`. -/
lemma rewardQuantile_def (s : S) (a : A) (s' : S) :
    mdp.rewardQuantile s a s' = MeasureTheory.Measure.quantile (mdp.r s a s' : Measure ℝ) := by
  unfold rewardQuantile
  rfl

/-- Evaluation formula for `rewardQuantile`. -/
@[simp]
lemma rewardQuantile_apply (s : S) (a : A) (s' : S) (u : ℝ) :
    mdp.rewardQuantile s a s' u =
      MeasureTheory.Measure.quantile (mdp.r s a s' : Measure ℝ) u := by
  rw [rewardQuantile_def]

/-- Joint transition probability weight $\pi(a \mid s) p(\bar{s} \mid s, a)$ in `ℝ`. -/
def transitionWeight (s : S) (a : A) (s' : S) : ℝ :=
  (mdp.π s a).toReal * (mdp.p s a s').toReal

/-- Unfolding lemma for `transitionWeight`. -/
lemma transitionWeight_def (s : S) (a : A) (s' : S) :
    mdp.transitionWeight s a s' = (mdp.π s a).toReal * (mdp.p s a s').toReal := by
  unfold transitionWeight
  rfl

/-- Joint transition probability weight in `ℝ≥0∞`. -/
def transitionEWeight (s : S) (a : A) (s' : S) : ℝ≥0∞ :=
  mdp.π s a * mdp.p s a s'

/-- Unfolding lemma for `transitionEWeight`. -/
lemma transitionEWeight_def (s : S) (a : A) (s' : S) :
    mdp.transitionEWeight s a s' = mdp.π s a * mdp.p s a s' := by
  unfold transitionEWeight
  rfl

lemma transitionWeight_nonneg (s : S) (a : A) (s' : S) :
    0 ≤ mdp.transitionWeight s a s' := by
  rw [transitionWeight_def]
  exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma transitionEWeight_ne_top (s : S) (a : A) (s' : S) :
    mdp.transitionEWeight s a s' ≠ ∞ := by
  rw [transitionEWeight_def]
  exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

@[simp]
lemma toReal_transitionEWeight (s : S) (a : A) (s' : S) :
    (mdp.transitionEWeight s a s').toReal = mdp.transitionWeight s a s' := by
  simp [transitionEWeight_def, transitionWeight_def, ENNReal.toReal_mul]

@[simp]
lemma ofReal_transitionWeight (s : S) (a : A) (s' : S) :
    ENNReal.ofReal (mdp.transitionWeight s a s') = mdp.transitionEWeight s a s' := by
  rw [← mdp.toReal_transitionEWeight s a s',
    ENNReal.ofReal_toReal (mdp.transitionEWeight_ne_top s a s')]

@[simp]
lemma sum_transitionEWeight (s : S) :
    ∑ a : A, ∑ s' : S, mdp.transitionEWeight s a s' = 1 := by
  have hp : ∀ a : A, ∑ s' : S, mdp.p s a s' = 1 := fun a ↦ by
    simpa [tsum_fintype] using (mdp.p s a).tsum_coe
  have hpi : ∑ a : A, mdp.π s a = 1 := by
    simpa [tsum_fintype] using (mdp.π s).tsum_coe
  simp_rw [transitionEWeight_def, ← Finset.mul_sum, hp, mul_one, hpi]

@[simp]
lemma sum_transitionWeight (s : S) :
    ∑ a : A, ∑ s' : S, mdp.transitionWeight s a s' = 1 := by
  have h := congrArg ENNReal.toReal (mdp.sum_transitionEWeight s)
  rw [ENNReal.toReal_sum (fun a _ ↦ ENNReal.sum_ne_top.mpr fun s' _ ↦
    mdp.transitionEWeight_ne_top s a s')] at h
  simp_rw [ENNReal.toReal_sum (fun s' _ ↦ mdp.transitionEWeight_ne_top s _ s'),
    toReal_transitionEWeight] at h
  simpa using h

lemma exists_pos_transitionWeight (s : S) :
    ∃ a : A, ∃ s' : S, 0 < mdp.transitionWeight s a s' := by
  by_contra h
  push Not at h
  have hle : ∑ a : A, ∑ s' : S, mdp.transitionWeight s a s' ≤ 0 :=
    Finset.sum_nonpos fun a _ ↦ Finset.sum_nonpos fun s' _ ↦ h a s'
  linarith [mdp.sum_transitionWeight s]

/-- Assumption `(A1)`: every reward distribution has finite logarithmic moment
$\mathbb{E}[\log(1 \vee |R_{sa\bar{s}}|)] < \infty$. -/
def HasLogMoment : Prop :=
  ∀ s a s', Integrable (fun x : ℝ ↦ Real.log (max 1 |x|)) (mdp.r s a s' : Measure ℝ)

lemma hasLogMoment_def :
    mdp.HasLogMoment =
      (∀ s a s', Integrable (fun x : ℝ ↦ Real.log (max 1 |x|)) (mdp.r s a s' : Measure ℝ)) := by
  unfold HasLogMoment
  rfl

@[simp]
lemma hasLogMoment_iff :
    mdp.HasLogMoment ↔
      ∀ s a s', Integrable (fun x : ℝ ↦ Real.log (max 1 |x|)) (mdp.r s a s' : Measure ℝ) := by
  rw [hasLogMoment_def]

/-- Assumption `(A1.P\alpha)`: every reward distribution has finite $\alpha$-th moment
$\mathbb{E}[|R_{sa\bar{s}}|^\alpha] < \infty$. -/
def HasPolyMoment (α : ℝ) : Prop :=
  ∀ s a s', TauCeti.HasFiniteMoment (ENNReal.ofReal α) (mdp.r s a s' : Measure ℝ)

lemma hasPolyMoment_def (α : ℝ) :
    mdp.HasPolyMoment α =
      (∀ s a s', TauCeti.HasFiniteMoment (ENNReal.ofReal α) (mdp.r s a s' : Measure ℝ)) := by
  unfold HasPolyMoment
  rfl

lemma hasPolyMoment_iff_integrable {α : ℝ} (hα : 0 < α) :
    mdp.HasPolyMoment α ↔
      ∀ s a s', Integrable (fun x : ℝ ↦ |x| ^ α) (mdp.r s a s' : Measure ℝ) := by
  have hp0 : ENNReal.ofReal α ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hα
  have hp_top : ENNReal.ofReal α ≠ ∞ := ENNReal.ofReal_ne_top
  simp only [hasPolyMoment_def,
    TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp_top (0 : ℝ)]
  refine forall₃_congr fun s a s' ↦ ?_
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ α) (mdp.r s a s' : Measure ℝ) := by
    fun_prop
  rw [ENNReal.toReal_ofReal hα.le]
  have heq :
      (∫⁻ y : ℝ, edist (0 : ℝ) y ^ α ∂(mdp.r s a s' : Measure ℝ)) =
        ∫⁻ x : ℝ, ‖|x| ^ α‖ₑ ∂(mdp.r s a s' : Measure ℝ) := by
    refine lintegral_congr fun x ↦ ?_
    rw [edist_dist, Real.dist_eq, zero_sub, abs_neg,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) hα.le, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  rw [heq]
  constructor
  · intro h
    exact ⟨hmeas, h.lt_top⟩
  · intro h
    exact h.2.ne

/-- Assumption `(A1.E\lambda)`: every reward distribution has finite exponential moment
$\mathbb{E}[\exp(\lambda |R_{sa\bar{s}}|)] < \infty$. -/
def HasExpMoment (lam : ℝ) : Prop :=
  ∀ s a s', Integrable (fun x : ℝ ↦ Real.exp (lam * |x|)) (mdp.r s a s' : Measure ℝ)

lemma hasExpMoment_def (lam : ℝ) :
    mdp.HasExpMoment lam =
      (∀ s a s', Integrable (fun x : ℝ ↦ Real.exp (lam * |x|)) (mdp.r s a s' : Measure ℝ)) := by
  unfold HasExpMoment
  rfl

/-- Assumption `(A1.B)`: all reward distributions are almost surely supported on `[rmin, rmax]`. -/
def HasBoundedRewards (rmin rmax : ℝ) : Prop :=
  rmin ≤ rmax ∧ ∀ s a s', ∀ᵐ x ∂(mdp.r s a s' : Measure ℝ), x ∈ Set.Icc rmin rmax

lemma hasBoundedRewards_def (rmin rmax : ℝ) :
    mdp.HasBoundedRewards rmin rmax =
      (rmin ≤ rmax ∧ ∀ s a s', ∀ᵐ x ∂(mdp.r s a s' : Measure ℝ), x ∈ Set.Icc rmin rmax) := by
  unfold HasBoundedRewards
  rfl

/-- Assumption `(A2.Fin)`: every reward distribution is finitely supported. -/
def HasFiniteSupportRewards : Prop :=
  ∀ s a s', ∃ pts : Finset ℝ, (mdp.r s a s' : Measure ℝ) ((pts : Set ℝ)ᶜ) = 0

lemma hasFiniteSupportRewards_def :
    mdp.HasFiniteSupportRewards =
      (∀ s a s', ∃ pts : Finset ℝ, (mdp.r s a s' : Measure ℝ) ((pts : Set ℝ)ᶜ) = 0) := by
  unfold HasFiniteSupportRewards
  rfl

/-- `(A2.Fin)` implies `(A1.B)`: finitely supported reward distributions over finite `(S, A)` admit
a common compact bounding interval `[rmin, rmax]`. -/
theorem exists_hasBoundedRewards_of_hasFiniteSupportRewards
    (hfin : mdp.HasFiniteSupportRewards) :
    ∃ rmin rmax : ℝ, mdp.HasBoundedRewards rmin rmax := by
  classical
  rw [hasFiniteSupportRewards_def] at hfin
  choose pts hpts using hfin
  let allPts : Finset ℝ :=
    insert (0 : ℝ) (Finset.univ.biUnion fun k : S × A × S ↦ pts k.1 k.2.1 k.2.2)
  have hne : allPts.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨allPts.min' hne, allPts.max' hne, ?_⟩
  rw [hasBoundedRewards_def]
  refine ⟨(Finset.min'_le _ 0 (Finset.mem_insert_self _ _)).trans
    (Finset.le_max' _ 0 (Finset.mem_insert_self _ _)), ?_⟩
  intro s a s'
  have hsub : (pts s a s' : Set ℝ) ⊆ Set.Icc (allPts.min' hne) (allPts.max' hne) := by
    intro x hx
    have hmem : x ∈ allPts := Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨(s, a, s'), Finset.mem_univ _, hx⟩)
    exact ⟨Finset.min'_le _ _ hmem, Finset.le_max' _ _ hmem⟩
  have hae : ∀ᵐ x ∂(mdp.r s a s' : Measure ℝ), x ∈ (pts s a s' : Set ℝ) :=
    ae_iff.mpr (hpts s a s')
  exact hae.mono fun _ hx ↦ hsub hx

/-- `(A1.B)` implies `(A1.E\lambda)` for every `\lambda \ge 0`. -/
theorem hasExpMoment_of_hasBoundedRewards {rmin rmax lam : ℝ}
    (hbdd : mdp.HasBoundedRewards rmin rmax) (hlam : 0 ≤ lam) :
    mdp.HasExpMoment lam := by
  rw [hasBoundedRewards_def] at hbdd
  rw [hasExpMoment_def]
  intro s a s'
  let B : ℝ := max |rmin| |rmax|
  refine Integrable.of_bound (by fun_prop) (Real.exp (lam * B)) ?_
  filter_upwards [hbdd.2 s a s'] with x hx
  have hax : |x| ≤ B := abs_le.mpr
    ⟨by linarith [hx.1, neg_abs_le rmin, le_max_left |rmin| |rmax|],
     by linarith [hx.2, le_abs_self rmax, le_max_right |rmin| |rmax|]⟩
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hax hlam)

/-- `(A1.E\lambda)` with `\lambda > 0` implies `(A1.P\alpha)` for every `\alpha > 0`. -/
theorem hasPolyMoment_of_hasExpMoment {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (hexp : mdp.HasExpMoment lam) :
    mdp.HasPolyMoment α := by
  rw [hasExpMoment_def] at hexp
  rw [mdp.hasPolyMoment_iff_integrable hα]
  intro s a s'
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ α) (mdp.r s a s' : Measure ℝ) := by
    fun_prop
  have hbound : ∀ x : ℝ, |x| ^ α ≤ (α / lam) ^ α * Real.exp (lam * |x|) := by
    intro x
    have hex : (lam / α) * |x| ≤ Real.exp ((lam / α) * |x|) :=
      le_trans (by linarith) (Real.add_one_le_exp ((lam / α) * |x|))
    have hax : |x| ≤ (α / lam) * Real.exp ((lam / α) * |x|) := by
      calc |x| = (α / lam) * ((lam / α) * |x|) := by field_simp
        _ ≤ (α / lam) * Real.exp ((lam / α) * |x|) :=
          mul_le_mul_of_nonneg_left hex (by positivity)
    have hpow := Real.rpow_le_rpow (abs_nonneg x) hax hα.le
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul] at hpow
    have heq : (lam / α) * |x| * α = lam * |x| := by field_simp
    simpa [heq] using hpow
  refine ((hexp s a s').const_mul ((α / lam) ^ α)).mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  exact hbound x

/-- `(A1.P\alpha)` with `\alpha > 0` implies `(A1)`. -/
theorem hasLogMoment_of_hasPolyMoment {α : ℝ} (hα : 0 < α) (hpoly : mdp.HasPolyMoment α) :
    mdp.HasLogMoment := by
  rw [mdp.hasPolyMoment_iff_integrable hα] at hpoly
  rw [hasLogMoment_def]
  intro s a s'
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.log (max 1 |x|))
      (mdp.r s a s' : Measure ℝ) :=
    (Measurable.log (measurable_const.max continuous_abs.measurable)).aestronglyMeasurable
  have hdom : Integrable (fun x : ℝ ↦ (|x| ^ α + 1) / α) (mdp.r s a s' : Measure ℝ) :=
    ((hpoly s a s').add (integrable_const 1)).div_const α
  refine hdom.mono' hmeas (.of_forall fun x ↦ ?_)
  have hmax_pos : 0 < max 1 |x| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlog_nn : 0 ≤ Real.log (max 1 |x|) := Real.log_nonneg (le_max_left _ _)
  rw [Real.norm_of_nonneg hlog_nn]
  have h1 : α * Real.log (max 1 |x|) = Real.log ((max 1 |x|) ^ α) := by
    rw [Real.log_rpow hmax_pos]
  have h2 : Real.log ((max 1 |x|) ^ α) ≤ (max 1 |x|) ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hmax_pos _)
  have h3 : (max 1 |x|) ^ α ≤ |x| ^ α + 1 := by
    rcases le_total 1 |x| with hx | hx
    · rw [max_eq_right hx]
      linarith
    · rw [max_eq_left hx, Real.one_rpow]
      linarith [Real.rpow_nonneg (abs_nonneg x) α]
  rw [le_div_iff₀ hα, mul_comm]
  linarith

/-- Monotonicity of polynomial moments: `\beta \le \alpha` and `(A1.P\alpha)` imply `(A1.P\beta)`.
-/
theorem hasPolyMoment_mono {α β : ℝ} (hβ : 0 < β) (hβα : β ≤ α) (hpoly : mdp.HasPolyMoment α) :
    mdp.HasPolyMoment β := by
  have hα : 0 < α := hβ.trans_le hβα
  rw [mdp.hasPolyMoment_iff_integrable hα] at hpoly
  rw [mdp.hasPolyMoment_iff_integrable hβ]
  intro s a s'
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ β) (mdp.r s a s' : Measure ℝ) := by
    fun_prop
  refine ((hpoly s a s').add (integrable_const 1)).mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), Pi.add_apply]
  rcases le_total 1 |x| with hx | hx
  · have := Real.rpow_le_rpow_of_exponent_le hx hβα
    linarith
  · have := Real.rpow_le_one (abs_nonneg x) hx hβ.le
    linarith [Real.rpow_nonneg (abs_nonneg x) α]

/-! ### 2. The Distributional Bellman Operator (DBO) -/

/-- Underlying measure of the Distributional Bellman Operator `\mathcal{T}_s \eta`. -/
def dboMeasure (η : S → Measure ℝ) (s : S) : Measure ℝ :=
  ∑ a : A, ∑ s' : S,
    mdp.transitionEWeight s a s' • ((mdp.r s a s' : Measure ℝ) ∗ ((η s').map (fun y ↦ mdp.γ * y)))

lemma dboMeasure_def (η : S → Measure ℝ) (s : S) :
    mdp.dboMeasure η s = ∑ a : A, ∑ s' : S,
      mdp.transitionEWeight s a s' •
        ((mdp.r s a s' : Measure ℝ) ∗ ((η s').map (fun y ↦ mdp.γ * y))) := by
  unfold dboMeasure
  rfl

instance instIsProbabilityMeasure_dboMeasure (η : S → ProbabilityMeasure ℝ) (s : S) :
    IsProbabilityMeasure (mdp.dboMeasure (fun s' ↦ (η s' : Measure ℝ)) s) := by
  refine ⟨?_⟩
  rw [dboMeasure_def]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  have hprob : ∀ a s', IsProbabilityMeasure
      ((mdp.r s a s' : Measure ℝ) ∗ ((η s' : Measure ℝ).map (fun y ↦ mdp.γ * y))) := by
    intro a s'
    have hmeas : Measurable (fun y : ℝ ↦ mdp.γ * y) := by fun_prop
    infer_instance
  simp_rw [fun a s' ↦ (hprob a s').measure_univ, mul_one]
  exact mdp.sum_transitionEWeight s

/-- **Definition 1 (`def:dbo`)**: The Distributional Bellman Operator
`\mathcal{T} : \mathscr{P}(\mathbb{R})^{\mathcal{S}} \to \mathscr{P}(\mathbb{R})^{\mathcal{S}}`.
-/
def dbo (η : S → ProbabilityMeasure ℝ) (s : S) : ProbabilityMeasure ℝ :=
  ⟨mdp.dboMeasure (fun s' ↦ (η s' : Measure ℝ)) s, inferInstance⟩

lemma dbo_def (η : S → ProbabilityMeasure ℝ) (s : S) :
    mdp.dbo η s = ⟨mdp.dboMeasure (fun s' ↦ (η s' : Measure ℝ)) s, inferInstance⟩ := by
  unfold dbo
  rfl

/-- Mixture-convolution formula (`eq:bellmanoperator-mixture`) for `(mdp.dbo \eta s : Measure ℝ)`.
-/
@[simp]
lemma dbo_apply_measure (η : S → ProbabilityMeasure ℝ) (s : S) :
    (mdp.dbo η s : Measure ℝ) =
      ∑ a : A, ∑ s' : S, mdp.transitionEWeight s a s' •
        ((mdp.r s a s' : Measure ℝ) ∗ ((η s' : Measure ℝ).map (fun y ↦ mdp.γ * y))) := by
  unfold dbo dboMeasure
  rfl

lemma dbo_apply_set (η : S → ProbabilityMeasure ℝ) (s : S) {B : Set ℝ} :
    (mdp.dbo η s : Measure ℝ) B =
      ∑ a : A, ∑ s' : S, mdp.transitionEWeight s a s' *
        ((mdp.r s a s' : Measure ℝ) ∗ ((η s' : Measure ℝ).map (fun y ↦ mdp.γ * y))) B := by
  simp [dbo_apply_measure]

/-- CDF mixture formula (`eq:Teta-cdf`) for `mdp.dbo \eta s` at `x`. -/
lemma cdf_dbo_apply (η : S → ProbabilityMeasure ℝ) (s : S) (x : ℝ) :
    ProbabilityTheory.cdf (mdp.dbo η s : Measure ℝ) x =
      ∑ a : A, ∑ s' : S, mdp.transitionWeight s a s' *
        ProbabilityTheory.cdf
          ((mdp.r s a s' : Measure ℝ) ∗ ((η s' : Measure ℝ).map (fun y ↦ mdp.γ * y))) x := by
  have hprob : ∀ a s', IsProbabilityMeasure
      ((mdp.r s a s' : Measure ℝ) ∗ ((η s' : Measure ℝ).map (fun y ↦ mdp.γ * y))) := by
    intro a s'
    have hmeas : Measurable (fun y : ℝ ↦ mdp.γ * y) := by fun_prop
    infer_instance
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, dbo_apply_set]
  rw [ENNReal.toReal_sum (fun a _ ↦ ENNReal.sum_ne_top.mpr fun s' _ ↦
    ENNReal.mul_ne_top (mdp.transitionEWeight_ne_top s a s') (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.toReal_sum (fun s' _ ↦
    ENNReal.mul_ne_top (mdp.transitionEWeight_ne_top s a s') (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [ENNReal.toReal_mul, toReal_transitionEWeight, ← measureReal_def,
    ← ProbabilityTheory.cdf_eq_real]

/-- Integral representation (`eq:bellmanoperator-integral`) of the CDF of `mdp.dbo \eta s`. -/
theorem cdf_dbo_eq_integral (η : S → ProbabilityMeasure ℝ) (s : S) (x : ℝ) :
    ProbabilityTheory.cdf (mdp.dbo η s : Measure ℝ) x =
      ∑ a : A, ∑ s' : S, mdp.transitionWeight s a s' *
        ∫ z : ℝ, mdp.rewardCdf s a s' (x - mdp.γ * z) ∂(η s' : Measure ℝ) := by
  rw [cdf_dbo_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
  congr 1
  have hmeas : Measurable (fun y : ℝ ↦ mdp.γ * y) := by fun_prop
  rw [Measure.conv_comm, Measure.cdf_conv]
  have hae : AEStronglyMeasurable
      (fun y : ℝ ↦ ProbabilityTheory.cdf (mdp.r s a s' : Measure ℝ) (x - y))
      ((η s' : Measure ℝ).map (fun y ↦ mdp.γ * y)) :=
    ((ProbabilityTheory.cdf (mdp.r s a s' : Measure ℝ)).mono.measurable.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  rw [integral_map hmeas.aemeasurable hae]
  simp [rewardCdf_apply]

private lemma sfinite_finset_sum {ι : Type*} (I : Finset ι) (μ : ι → Measure ℝ)
    [∀ i, SFinite (μ i)] : SFinite (∑ i ∈ I, μ i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    infer_instance
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha]
    infer_instance

private lemma finset_sum_conv {ι : Type*} (I : Finset ι) (μ : ι → Measure ℝ) (ν : Measure ℝ)
    [∀ i, SFinite (μ i)] [SFinite ν] :
    (∑ i ∈ I, μ i) ∗ ν = ∑ i ∈ I, μ i ∗ ν := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have := sfinite_finset_sum I μ
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_conv, ih]

private lemma conv_finset_sum {ι : Type*} (I : Finset ι) (μ : Measure ℝ) (ν : ι → Measure ℝ)
    [SFinite μ] [∀ i, SFinite (ν i)] :
    μ ∗ (∑ i ∈ I, ν i) = ∑ i ∈ I, μ ∗ ν i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have := sfinite_finset_sum I ν
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.conv_add, ih]

private lemma conv_smul_right (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (c : ℝ≥0∞) :
    μ ∗ (c • ν) = c • (μ ∗ ν) := by
  rw [Measure.conv_comm, Measure.conv_smul_left, Measure.conv_comm]

/-- When all components of `\eta` and all reward distributions are finite combinations of Diracs,
`mdp.dbo \eta s` reduces to the explicit finite combination of Diracs (`eq:Teta-cat`). -/
theorem dbo_eq_sum_dirac {ι κ : Type*} (I : S → Finset ι) (w : S → ι → ℝ≥0∞) (z : S → ι → ℝ)
    (J : S → A → S → Finset κ) (q : S → A → S → κ → ℝ≥0∞) (rv : S → A → S → κ → ℝ)
    (η : S → ProbabilityMeasure ℝ)
    (hη : ∀ s', (η s' : Measure ℝ) = ∑ i ∈ I s', w s' i • Measure.dirac (z s' i))
    (hr : ∀ s a s', (mdp.r s a s' : Measure ℝ) =
      ∑ l ∈ J s a s', q s a s' l • Measure.dirac (rv s a s' l))
    (hw : ∀ s' i, w s' i ≠ ∞) (hq : ∀ s a s' l, q s a s' l ≠ ∞) (s : S) :
    (mdp.dbo η s : Measure ℝ) =
      ∑ a : A, ∑ s' : S, ∑ i ∈ I s', ∑ l ∈ J s a s',
        (mdp.transitionEWeight s a s' * w s' i * q s a s' l) •
          Measure.dirac (rv s a s' l + mdp.γ * z s' i) := by
  rw [dbo_apply_measure]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
  have hsf_η : ∀ i : ι, SFinite (w s' i • Measure.dirac (mdp.γ * z s' i)) := fun i ↦ by
    have : IsFiniteMeasure (w s' i • Measure.dirac (mdp.γ * z s' i)) := by
      refine ⟨?_⟩
      simpa [smul_apply, smul_eq_mul] using (hw s' i).lt_top
    infer_instance
  have hsf_r : ∀ l : κ, SFinite (q s a s' l • Measure.dirac (rv s a s' l)) := fun l ↦ by
    have : IsFiniteMeasure (q s a s' l • Measure.dirac (rv s a s' l)) := by
      refine ⟨?_⟩
      simpa [smul_apply, smul_eq_mul] using (hq s a s' l).lt_top
    infer_instance
  have hsf_sum_η : SFinite (∑ i ∈ I s', w s' i • Measure.dirac (mdp.γ * z s' i)) :=
    sfinite_finset_sum (I s') _
  rw [hη s', hr s a s', Measure.map_finset_sum (by fun_prop)]
  have hmap_sum :
      (∑ i ∈ I s', Measure.map (fun y ↦ mdp.γ * y) (w s' i • Measure.dirac (z s' i))) =
        ∑ i ∈ I s', w s' i • Measure.dirac (mdp.γ * z s' i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.map_smul _ (by fun_prop), Measure.map_dirac' (by fun_prop)]
  rw [hmap_sum, finset_sum_conv, Finset.smul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [conv_finset_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Measure.conv_smul_left, conv_smul_right, Measure.dirac_conv_dirac, smul_smul, smul_smul]
  congr 1
  ac_rfl

/-- Probabilistic definition (`def:dbo`) of `dbo`: for `(A₀, S₁)` distributed according to
`transitionEWeight s`, independent `R_{sa s'} ~ r(\cdot | s, a, s')` and `G_{s'} ~ \eta_{s'}`,
the law of `R_{s, A₀, S₁} + \gamma G_{S₁}` equals `dbo \eta s`. -/
theorem dbo_eq_law_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (η : S → ProbabilityMeasure ℝ) (s : S)
    {A₀ : Ω → A} {S₁ : Ω → S} {R : A → S → Ω → ℝ} {G : S → Ω → ℝ}
    (hA₀_meas : ∀ a, MeasurableSet (A₀ ⁻¹' {a}))
    (hS₁_meas : ∀ s', MeasurableSet (S₁ ⁻¹' {s'}))
    (hAS_joint : ∀ a s', P {ω | A₀ ω = a ∧ S₁ ω = s'} = mdp.transitionEWeight s a s')
    (hR_meas : ∀ a s', Measurable (R a s'))
    (hG_meas : ∀ s', Measurable (G s'))
    (hR_law : ∀ a s', P.map (R a s') = (mdp.r s a s' : Measure ℝ))
    (hG_law : ∀ s', P.map (G s') = (η s' : Measure ℝ))
    (hindep : ∀ a s', ∀ B : Set ℝ, MeasurableSet B →
      P ({ω | A₀ ω = a ∧ S₁ ω = s'} ∩ {ω | R a s' ω + mdp.γ * G s' ω ∈ B}) =
        P {ω | A₀ ω = a ∧ S₁ ω = s'} * P {ω | R a s' ω + mdp.γ * G s' ω ∈ B})
    (hRG_indep : ∀ a s', IndepFun (R a s') (G s') P) :
    P.map (fun ω ↦ R (A₀ ω) (S₁ ω) ω + mdp.γ * G (S₁ ω) ω) = (mdp.dbo η s : Measure ℝ) := by
  let E : A → S → Set Ω := fun a s' ↦ {ω | A₀ ω = a ∧ S₁ ω = s'}
  have hE_m : ∀ a s', MeasurableSet (E a s') := fun a s' ↦
    (hA₀_meas a).inter (hS₁_meas s')
  have hdisj : Pairwise fun p q : A × S ↦ Disjoint (E p.1 p.2) (E q.1 q.2) := by
    rintro ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ hne
    rw [Set.disjoint_left]
    rintro ω ⟨ha₁, hs₁⟩ ⟨ha₂, hs₂⟩
    exact hne (Prod.ext (ha₁.symm.trans ha₂) (hs₁.symm.trans hs₂))
  have hpre_eq : ∀ B : Set ℝ,
      (fun ω ↦ R (A₀ ω) (S₁ ω) ω + mdp.γ * G (S₁ ω) ω) ⁻¹' B =
        ⋃ p : A × S, E p.1 p.2 ∩ {ω | R p.1 p.2 ω + mdp.γ * G p.2 ω ∈ B} := by
    intro B
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, E]
    constructor
    · intro hω
      exact ⟨(A₀ ω, S₁ ω), ⟨rfl, rfl⟩, hω⟩
    · rintro ⟨⟨a, s'⟩, ⟨ha, hs'⟩, hω⟩
      simpa [ha, hs'] using hω
  have hsum_meas : Measurable (fun ω ↦ R (A₀ ω) (S₁ ω) ω + mdp.γ * G (S₁ ω) ω) := by
    intro B hB
    rw [hpre_eq B]
    refine MeasurableSet.iUnion fun p ↦ (hE_m p.1 p.2).inter ?_
    exact hB.preimage ((hR_meas p.1 p.2).add (measurable_const.mul (hG_meas p.2)))
  ext B hB
  rw [Measure.map_apply hsum_meas hB, dbo_apply_set]
  have hdisj_inter : Pairwise fun p q : A × S ↦
      Disjoint (E p.1 p.2 ∩ {ω | R p.1 p.2 ω + mdp.γ * G p.2 ω ∈ B})
        (E q.1 q.2 ∩ {ω | R q.1 q.2 ω + mdp.γ * G q.2 ω ∈ B}) :=
    fun _ _ hne ↦ (hdisj hne).mono Set.inter_subset_left Set.inter_subset_left
  have hm_inter : ∀ p : A × S,
      MeasurableSet (E p.1 p.2 ∩ {ω | R p.1 p.2 ω + mdp.γ * G p.2 ω ∈ B}) :=
    fun p ↦ (hE_m p.1 p.2).inter
      (hB.preimage ((hR_meas p.1 p.2).add (measurable_const.mul (hG_meas p.2))))
  rw [hpre_eq B, measure_iUnion hdisj_inter hm_inter, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [hindep a s' B hB, hAS_joint a s']
  congr 1
  have hG_scale : HasLaw (fun ω ↦ mdp.γ * G s' ω)
      ((η s' : Measure ℝ).map (fun y ↦ mdp.γ * y)) P := by
    refine ⟨(measurable_const.mul (hG_meas s')).aemeasurable, ?_⟩
    rw [← hG_law s', Measure.map_map (by fun_prop) (hG_meas s')]
    rfl
  have hR_hasLaw : HasLaw (R a s') (mdp.r s a s' : Measure ℝ) P :=
    ⟨(hR_meas a s').aemeasurable, hR_law a s'⟩
  have hindep_scale : IndepFun (R a s') (fun ω ↦ mdp.γ * G s' ω) P :=
    (hRG_indep a s').comp measurable_id (measurable_const.mul measurable_id)
  have hlaw := hindep_scale.hasLaw_add hR_hasLaw hG_scale
  have hmeas_add : Measurable (R a s' + fun ω ↦ mdp.γ * G s' ω) :=
    (hR_meas a s').add (measurable_const.mul (hG_meas s'))
  rw [← hlaw.map_eq, Measure.map_apply hmeas_add hB]
  rfl

end Core

end DistributionalMDP

end Papers.arxiv_2407_14175
