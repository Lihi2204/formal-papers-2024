module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2409_19129.GaussianChernoff
public import Papers.arxiv_2409_19129.Notation
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Product-Measure Pairwise Union Bounds, Metric/Riemannian Tails, and Gaussian Fréchet Means

This module formalizes the product-measure coordinate independence and pairwise union-bound
machinery, metric-space and bi-Lipschitz Riemannian triangle-inequality tail bounds, and
concrete one-dimensional Gaussian Fréchet mean and sharp tail witnesses from Yu Zheng, Leo L.
Duan, and Arkaprava Roy, *"Consistency of Graphical Model-based Clustering: Robust Clustering
using Bayesian Spanning Forest"* (`arXiv:2409.19129`, `CC0 1.0`).

## Main declarations

* `iIndepFun_eval_measurePi`, `indepFun_eval_measurePi`, `hasLaw_eval_measurePi`,
  `hasLaw_eval_pair_measurePi`: coordinate independence and marginal/pair laws under a finite
  product probability measure `Measure.pi G`.
* `pairwiseDistanceEvent`, `pairwiseDistanceEvent_def`, `mem_pairwiseDistanceEvent_iff`,
  `measureReal_compl_pairwiseDistanceEvent_le`, `measureReal_pair_bad_event_le_sq`:
  the high-probability pairwise distance separation event and its `n²` pairwise union bound.
* `measurableSet_pairwiseDistanceEvent`, `measurableSet_pairwiseDistanceEvent_of_continuous`,
  `measurableSet_pairwiseDistEvent`, `measurable_of_continuous_pi`,
  `integrable_of_continuous_of_bounded_pi`, `integral_le_mul_measureReal_compl_add_mul`,
  `integral_le_mul_measureReal_compl_add`: measurability and expectation-splitting tools on
  finite product spaces.
* `setOf_dist_sq_lt_subset_union_dist_gt`, `metric_betweenCluster_dist_sq_tail_le_add`,
  `metric_betweenCluster_dist_sq_tail_le`, `metric_betweenCluster_dist_sq_tail_le_quarter`,
  `setOf_lt_dist_sq_subset_union_dist_gt`, `metric_withinCluster_dist_sq_tail_le_add`,
  `metric_withinCluster_dist_sq_tail_le`, `measureReal_dist_gt_eq_of_hasLaw`: metric-space
  triangle-inequality tail bounds and law-pushforward distance tail identity.
* `setOf_dist_comp_sq_lt_subset`, `setOf_lt_dist_comp_sq_subset`,
  `bilipschitz_betweenCluster_dist_sq_tail_le`,
  `bilipschitz_betweenCluster_dist_sq_tail_le_quarter`,
  `bilipschitz_withinCluster_dist_sq_tail_le`, `riemannian_setOf_dist_comp_sq_lt_subset`,
  `riemannian_setOf_lt_dist_comp_sq_subset`: bi-Lipschitz lifting through ambient metric and
  Riemannian geodesic distances.
* `frechetPower_two_gaussianReal`, `frechetRadius_two_gaussianReal_ne_top`,
  `isFrechetBarycenter_gaussianReal_iff`, `isFrechetBarycenter_gaussianReal_unique`,
  `measureReal_gaussianReal_abs_sub_gt_le_exp_var`, `measureReal_gaussianReal_abs_sub_gt_le_exp`:
  uniqueness of the 2-Fréchet barycenter of `gaussianReal μ v` and the sharp factor-one
  two-sided Gaussian tail bound for all `R ≥ 0`.

## Source correspondence

* Section 3.1 (`main_bj.tex` lines 385–390): `iIndepFun_eval_measurePi`,
  `indepFun_eval_measurePi`, `hasLaw_eval_measurePi`, `hasLaw_eval_pair_measurePi`.
* Section 4.1 (`main_bj.tex` lines 704–707, `\label{assmp:mani}`):
  `setOf_dist_comp_sq_lt_subset`, `setOf_lt_dist_comp_sq_subset`,
  `riemannian_setOf_dist_comp_sq_lt_subset`, `riemannian_setOf_lt_dist_comp_sq_subset`.
* Supplementary Section S2, Proof of Lemma 3.5 (`main_bj.tex` lines 1683–1696):
  `pairwiseDistanceEvent`, `measureReal_compl_pairwiseDistanceEvent_le`,
  `measureReal_pair_bad_event_le_sq`.
* Supplementary Section S2, Proof of Theorem 3.7 (`main_bj.tex` lines 1726–1735):
  `integral_le_mul_measureReal_compl_add_mul`, `integral_le_mul_measureReal_compl_add`.
* Supplementary Section S2, Proof of Theorem 4.4 (`main_bj.tex` lines 1835–1878):
  `metric_betweenCluster_dist_sq_tail_le`, `metric_betweenCluster_dist_sq_tail_le_quarter`,
  `metric_withinCluster_dist_sq_tail_le`, `bilipschitz_betweenCluster_dist_sq_tail_le`,
  `bilipschitz_withinCluster_dist_sq_tail_le`.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization notes

None.
-/

public section

open Bundle Filter Manifold MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology Manifold

namespace Papers.arxiv_2409_19129

/-! ### 1. Independent Product-Measure Coordinates and Pairwise Union Bounds -/

section ProductMeasureCoordinates

variable {ι 𝒴 : Type*} [Fintype ι] [MeasurableSpace 𝒴]

/-- Coordinate projections on a finite product of probability measures are mutually
independent. -/
theorem iIndepFun_eval_measurePi (G : ι → Measure 𝒴) [∀ i, IsProbabilityMeasure (G i)] :
    iIndepFun (fun i (y : ι → 𝒴) ↦ y i) (Measure.pi G) :=
  iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

/-- Distinct coordinate projections `y ↦ y s` and `y ↦ y t` (`s ≠ t`) are independent under the
product probability measure `Measure.pi G`. -/
theorem indepFun_eval_measurePi (G : ι → Measure 𝒴) [∀ i, IsProbabilityMeasure (G i)]
    {s t : ι} (hst : s ≠ t) :
    IndepFun (fun y : ι → 𝒴 ↦ y s) (fun y : ι → 𝒴 ↦ y t) (Measure.pi G) :=
  (iIndepFun_eval_measurePi G).indepFun hst

/-- The `s`-th coordinate projection `y ↦ y s` has law `G s` under `Measure.pi G`. -/
theorem hasLaw_eval_measurePi (G : ι → Measure 𝒴) [∀ i, IsProbabilityMeasure (G i)] (s : ι) :
    HasLaw (fun y : ι → 𝒴 ↦ y s) (G s) (Measure.pi G) :=
  (measurePreserving_eval G s).hasLaw

/-- For distinct indices `s ≠ t`, the pair projection `y ↦ (y s, y t)` has product law
`(G s).prod (G t)` under `Measure.pi G`. -/
theorem hasLaw_eval_pair_measurePi (G : ι → Measure 𝒴) [∀ i, IsProbabilityMeasure (G i)]
    {s t : ι} (hst : s ≠ t) :
    HasLaw (fun y : ι → 𝒴 ↦ (y s, y t)) ((G s).prod (G t)) (Measure.pi G) :=
  (TauCeti.measurePreserving_eval_pair G hst).hasLaw

end ProductMeasureCoordinates

section PairwiseUnionBounds

variable {α 𝒴 : Type*} [Fintype α] [DecidableEq α]

/-- The high-probability pairwise distance separation event for a partition `P₀`, distance-like
function `d`, between-cluster lower threshold `a`, and within-cluster upper threshold `b`:
all between-cluster squared distances are at least `a`, and all distinct within-cluster squared
distances are at most `b`. -/
def pairwiseDistanceEvent (P₀ : Finpartition (Finset.univ : Finset α))
    (d : 𝒴 → 𝒴 → ℝ) (a b : ℝ) : Set (α → 𝒴) :=
  {y | (∀ s t, ¬ sameClusterPartition P₀ s t → a ≤ d (y s) (y t) ^ 2) ∧
    (∀ s t, sameClusterPartition P₀ s t → s ≠ t → d (y s) (y t) ^ 2 ≤ b)}

theorem pairwiseDistanceEvent_def (P₀ : Finpartition (Finset.univ : Finset α))
    (d : 𝒴 → 𝒴 → ℝ) (a b : ℝ) :
    pairwiseDistanceEvent P₀ d a b =
      {y | (∀ s t, ¬ sameClusterPartition P₀ s t → a ≤ d (y s) (y t) ^ 2) ∧
        (∀ s t, sameClusterPartition P₀ s t → s ≠ t → d (y s) (y t) ^ 2 ≤ b)} := by
  rfl

@[simp, grind =]
theorem mem_pairwiseDistanceEvent_iff {P₀ : Finpartition (Finset.univ : Finset α)}
    {d : 𝒴 → 𝒴 → ℝ} {a b : ℝ} {y : α → 𝒴} :
    y ∈ pairwiseDistanceEvent P₀ d a b ↔
      (∀ s t, ¬ sameClusterPartition P₀ s t → a ≤ d (y s) (y t) ^ 2) ∧
        (∀ s t, sameClusterPartition P₀ s t → s ≠ t → d (y s) (y t) ^ 2 ≤ b) := by
  rfl

/-- Pairwise union bound for the complement of `pairwiseDistanceEvent` under any finite measure
on `α → 𝒴`: if every between-cluster pair fails `a ≤ d^2` with probability at most `pBetween`
and every distinct within-cluster pair fails `d^2 ≤ b` with probability at most `pWithin`, then
the failure probability is at most `|α|² * pBetween + |α|² * pWithin`. -/
theorem measureReal_compl_pairwiseDistanceEvent_le [MeasurableSpace 𝒴]
    {P : Measure (α → 𝒴)} [IsFiniteMeasure P]
    (P₀ : Finpartition (Finset.univ : Finset α)) (d : 𝒴 → 𝒴 → ℝ)
    {a b pBetween pWithin : ℝ}
    (hpB : 0 ≤ pBetween) (hpW : 0 ≤ pWithin)
    (hBetween : ∀ s t : α, ¬ sameClusterPartition P₀ s t →
      P.real {y | d (y s) (y t) ^ 2 < a} ≤ pBetween)
    (hWithin : ∀ s t : α, sameClusterPartition P₀ s t → s ≠ t →
      P.real {y | b < d (y s) (y t) ^ 2} ≤ pWithin) :
    P.real (pairwiseDistanceEvent P₀ d a b)ᶜ ≤
      (Fintype.card α : ℝ) ^ 2 * pBetween + (Fintype.card α : ℝ) ^ 2 * pWithin := by
  let S₁ : Finset (α × α) :=
    Finset.univ.filter fun p : α × α ↦ ¬ sameClusterPartition P₀ p.1 p.2
  let S₂ : Finset (α × α) :=
    Finset.univ.filter fun p : α × α ↦ sameClusterPartition P₀ p.1 p.2 ∧ p.1 ≠ p.2
  have hsub : (pairwiseDistanceEvent P₀ d a b)ᶜ ⊆
      (⋃ p ∈ S₁, {y : α → 𝒴 | d (y p.1) (y p.2) ^ 2 < a}) ∪
        (⋃ p ∈ S₂, {y : α → 𝒴 | b < d (y p.1) (y p.2) ^ 2}) := by
    intro y hy
    simp only [Set.mem_compl_iff, mem_pairwiseDistanceEvent_iff] at hy
    push Not at hy
    by_cases h₁ : ∀ s t, ¬ sameClusterPartition P₀ s t → a ≤ d (y s) (y t) ^ 2
    · obtain ⟨s, t, hsc, hne, hgt⟩ := hy h₁
      exact Or.inr
        (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (s, t), hsc, hne⟩) hgt)
    · push Not at h₁
      obtain ⟨s, t, hnot, hlt⟩ := h₁
      exact Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (s, t), hnot⟩) hlt)
  have hmono := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  have hfin : ∀ (S : Finset (α × α)) (E : α × α → Set (α → 𝒴)) (c : ℝ),
      0 ≤ c → (∀ p ∈ S, P.real (E p) ≤ c) →
        P.real (⋃ p ∈ S, E p) ≤ (Fintype.card α : ℝ) ^ 2 * c := fun S E c hc hE ↦ by
    calc P.real (⋃ p ∈ S, E p)
        ≤ ∑ p ∈ S, P.real (E p) := measureReal_biUnion_finset_le S E
      _ ≤ ∑ _p ∈ S, c := Finset.sum_le_sum hE
      _ = (S.card : ℝ) * c := by simp
      _ ≤ (Fintype.card α : ℝ) ^ 2 * c := by
          refine mul_le_mul_of_nonneg_right ?_ hc
          have hcast : (S.card : ℝ) ≤ ((Finset.univ : Finset (α × α)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ S))
          simpa [Finset.card_univ, Fintype.card_prod, sq] using hcast
  have hB₁ := hfin S₁ (fun p ↦ {y : α → 𝒴 | d (y p.1) (y p.2) ^ 2 < a}) pBetween hpB
    fun p hp ↦ hBetween p.1 p.2 (Finset.mem_filter.mp hp).2
  have hB₂ := hfin S₂ (fun p ↦ {y : α → 𝒴 | b < d (y p.1) (y p.2) ^ 2}) pWithin hpW
    fun p hp ↦ hWithin p.1 p.2 (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
  linarith

/-- Pairwise union bound on `Fin n → 𝒴`: if between-cluster pairs satisfy
`P(d(y_s, y_t)² < a) ≤ pBetween` and distinct within-cluster pairs satisfy
`P(d(y_s, y_t)² > b) ≤ pWithin`, then the bad pairwise event has probability at most
`n² * pBetween + n² * pWithin`. -/
theorem measureReal_pair_bad_event_le_sq {n : ℕ} [MeasurableSpace 𝒴]
    {P : Measure (Fin n → 𝒴)} [IsFiniteMeasure P]
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) (d : 𝒴 → 𝒴 → ℝ)
    {a b pBetween pWithin : ℝ}
    (hpB : 0 ≤ pBetween) (hpW : 0 ≤ pWithin)
    (hBetween : ∀ s t : Fin n, ¬ sameClusterPartition P₀ s t →
      P.real {y | d (y s) (y t) ^ 2 < a} ≤ pBetween)
    (hWithin : ∀ s t : Fin n, sameClusterPartition P₀ s t → s ≠ t →
      P.real {y | b < d (y s) (y t) ^ 2} ≤ pWithin) :
    P.real {y | ¬ ((∀ s t, ¬ sameClusterPartition P₀ s t → a ≤ d (y s) (y t) ^ 2) ∧
        (∀ s t, sameClusterPartition P₀ s t → s ≠ t → d (y s) (y t) ^ 2 ≤ b))} ≤
      (n : ℝ) ^ 2 * pBetween + (n : ℝ) ^ 2 * pWithin := by
  have h := measureReal_compl_pairwiseDistanceEvent_le P₀ d hpB hpW hBetween hWithin
  simpa only [pairwiseDistanceEvent_def, Set.compl_ofPred, Fintype.card_fin] using h

/-- `pairwiseDistanceEvent P₀ d a b` is measurable whenever `Function.uncurry d` is measurable
on `𝒴 × 𝒴`. -/
theorem measurableSet_pairwiseDistanceEvent [MeasurableSpace 𝒴]
    (P₀ : Finpartition (Finset.univ : Finset α)) {d : 𝒴 → 𝒴 → ℝ}
    (hd : Measurable (Function.uncurry d)) (a b : ℝ) :
    MeasurableSet (pairwiseDistanceEvent P₀ d a b) := by
  rw [pairwiseDistanceEvent_def]
  have heq :
      {y : α → 𝒴 | (∀ s t, ¬ sameClusterPartition P₀ s t → a ≤ d (y s) (y t) ^ 2) ∧
          (∀ s t, sameClusterPartition P₀ s t → s ≠ t → d (y s) (y t) ^ 2 ≤ b)} =
        (⋂ s : α, ⋂ t : α, ⋂ (_ : ¬ sameClusterPartition P₀ s t),
          {y : α → 𝒴 | a ≤ d (y s) (y t) ^ 2}) ∩
        (⋂ s : α, ⋂ t : α, ⋂ (_ : sameClusterPartition P₀ s t), ⋂ (_ : s ≠ t),
          {y : α → 𝒴 | d (y s) (y t) ^ 2 ≤ b}) := by
    ext y
    simp
  rw [heq]
  have hpair : ∀ s t : α, Measurable (fun y : α → 𝒴 ↦ d (y s) (y t) ^ 2) := fun s t ↦ by
    have hcomp : Measurable (fun y : α → 𝒴 ↦ Function.uncurry d (y s, y t)) :=
      hd.comp ((measurable_pi_apply s).prodMk (measurable_pi_apply t))
    exact hcomp.pow_const 2
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun t ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_le measurable_const (hpair s t)
  · refine MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun t ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (hpair s t) measurable_const

/-- `pairwiseDistanceEvent P₀ d a b` is measurable when `d` is jointly continuous on a
second-countable Borel space `𝒴`. -/
theorem measurableSet_pairwiseDistanceEvent_of_continuous
    [TopologicalSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴] [SecondCountableTopology 𝒴]
    (P₀ : Finpartition (Finset.univ : Finset α)) {d : 𝒴 → 𝒴 → ℝ}
    (hd : Continuous (Function.uncurry d)) (a b : ℝ) :
    MeasurableSet (pairwiseDistanceEvent P₀ d a b) :=
  measurableSet_pairwiseDistanceEvent P₀ hd.measurable a b

/-- `pairwiseDistanceEvent P₀ dist a b` is measurable on any second-countable Borel
pseudometric space `𝒴`. -/
theorem measurableSet_pairwiseDistEvent
    [PseudoMetricSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴] [SecondCountableTopology 𝒴]
    (P₀ : Finpartition (Finset.univ : Finset α)) (a b : ℝ) :
    MeasurableSet (pairwiseDistanceEvent P₀ (dist : 𝒴 → 𝒴 → ℝ) a b) :=
  measurableSet_pairwiseDistanceEvent_of_continuous P₀ (continuous_dist (α := 𝒴)) a b

end PairwiseUnionBounds

section ProductMeasurabilityAndExpectation

/-- Any continuous function on a countable product of a second-countable Borel space `𝒴` into
a Borel space `β` is measurable for the product σ-algebra. -/
theorem measurable_of_continuous_pi {ι 𝒴 β : Type*} [Countable ι]
    [TopologicalSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴] [SecondCountableTopology 𝒴]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    {F : (ι → 𝒴) → β} (hF : Continuous F) :
    Measurable F :=
  hF.measurable

/-- A bounded continuous real-valued function on a countable product `ι → 𝒴` is integrable under
any finite measure on a second-countable Borel space `𝒴`. -/
theorem integrable_of_continuous_of_bounded_pi {ι 𝒴 : Type*} [Countable ι]
    [TopologicalSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴] [SecondCountableTopology 𝒴]
    {P : Measure (ι → 𝒴)} [IsFiniteMeasure P]
    {F : (ι → 𝒴) → ℝ} (hF : Continuous F) {M : ℝ} (hbound : ∀ y, ‖F y‖ ≤ M) :
    Integrable F P :=
  Integrable.of_bound (measurable_of_continuous_pi hF).aestronglyMeasurable M
    (Filter.Eventually.of_forall hbound)

/-- Expectation splitting on a good measurable event `D`: if `0 ≤ F ≤ M` everywhere and `F ≤ ε`
on `D`, then `∫ F ∂P ≤ M * P.real Dᶜ + ε * P.real D`. -/
theorem integral_le_mul_measureReal_compl_add_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {D : Set Ω} (hD : MeasurableSet D)
    {F : Ω → ℝ} (hF_meas : AEStronglyMeasurable F P) {M ε : ℝ}
    (hF_nonneg : ∀ ω, 0 ≤ F ω) (hF_le : ∀ ω, F ω ≤ M) (hF_good : ∀ ω ∈ D, F ω ≤ ε) :
    ∫ ω, F ω ∂P ≤ M * P.real Dᶜ + ε * P.real D := by
  have hF_int : Integrable F P :=
    Integrable.of_bound hF_meas M (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg ω)]
      exact hF_le ω)
  have h1 : Integrable (fun ω ↦ Dᶜ.indicator (fun _ ↦ M) ω) P :=
    (integrable_const M).indicator hD.compl
  have h2 : Integrable (fun ω ↦ D.indicator (fun _ ↦ ε) ω) P :=
    (integrable_const ε).indicator hD
  have hpw : ∀ ω, F ω ≤ Dᶜ.indicator (fun _ ↦ M) ω + D.indicator (fun _ ↦ ε) ω := fun ω ↦ by
    by_cases hω : ω ∈ D
    · simp [Set.indicator_of_mem hω, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω),
        hF_good ω hω]
    · simp [Set.indicator_of_notMem hω, Set.indicator_of_mem (Set.mem_compl hω), hF_le ω]
  calc ∫ ω, F ω ∂P
      ≤ ∫ ω, (Dᶜ.indicator (fun _ ↦ M) ω + D.indicator (fun _ ↦ ε) ω) ∂P :=
        integral_mono hF_int (h1.add h2) hpw
    _ = (∫ ω, Dᶜ.indicator (fun _ ↦ M) ω ∂P) + ∫ ω, D.indicator (fun _ ↦ ε) ω ∂P :=
        integral_add h1 h2
    _ = M * P.real Dᶜ + ε * P.real D := by
        rw [integral_indicator_const _ hD.compl, integral_indicator_const _ hD,
          smul_eq_mul, smul_eq_mul, mul_comm (P.real Dᶜ) M, mul_comm (P.real D) ε]

/-- Probability-measure specialization of `integral_le_mul_measureReal_compl_add_mul`:
for `0 ≤ ε`, `∫ F ∂P ≤ M * P.real Dᶜ + ε`. -/
theorem integral_le_mul_measureReal_compl_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Set Ω} (hD : MeasurableSet D)
    {F : Ω → ℝ} (hF_meas : AEStronglyMeasurable F P) {M ε : ℝ} (hε : 0 ≤ ε)
    (hF_nonneg : ∀ ω, 0 ≤ F ω) (hF_le : ∀ ω, F ω ≤ M) (hF_good : ∀ ω ∈ D, F ω ≤ ε) :
    ∫ ω, F ω ∂P ≤ M * P.real Dᶜ + ε := by
  have hsplit := integral_le_mul_measureReal_compl_add_mul hD hF_meas hF_nonneg hF_le hF_good
  have hle1 : P.real D ≤ 1 := by
    simpa only [probReal_univ] using measureReal_mono (μ := P) (Set.subset_univ D)
  nlinarith

end ProductMeasurabilityAndExpectation

/-! ### 2. Metric-Space Triangle-Inequality Tail Bounds and Bi-Lipschitz Riemannian Lifting -/

section MetricTriangleTails

variable {Ω 𝒴 : Type*} [PseudoMetricSpace 𝒴]

/-- Between-cluster triangle-inequality set inclusion: if `D ≤ dist μ₁ μ₂` and
`dist (X₁ ω) (X₂ ω)² < a`, then at least one of `X₁ ω` or `X₂ ω` deviates from its center by
more than `(D - √a) / 2`. -/
theorem setOf_dist_sq_lt_subset_union_dist_gt
    {X₁ X₂ : Ω → 𝒴} {μ₁ μ₂ : 𝒴} {a D : ℝ} (hD : D ≤ dist μ₁ μ₂) :
    {ω | dist (X₁ ω) (X₂ ω) ^ 2 < a} ⊆
      {ω | (D - Real.sqrt a) / 2 < dist (X₁ ω) μ₁} ∪
        {ω | (D - Real.sqrt a) / 2 < dist (X₂ ω) μ₂} := by
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  have hlt : dist (X₁ ω) (X₂ ω) < Real.sqrt a := Real.lt_sqrt_of_sq_lt hω
  have htri : dist μ₁ μ₂ ≤ dist (X₁ ω) μ₁ + dist (X₁ ω) (X₂ ω) + dist (X₂ ω) μ₂ := by
    calc dist μ₁ μ₂
        ≤ dist μ₁ (X₁ ω) + dist (X₁ ω) μ₂ := dist_triangle _ _ _
      _ ≤ dist μ₁ (X₁ ω) + (dist (X₁ ω) (X₂ ω) + dist (X₂ ω) μ₂) :=
          add_le_add_right (dist_triangle _ _ _) _
      _ = dist (X₁ ω) μ₁ + dist (X₁ ω) (X₂ ω) + dist (X₂ ω) μ₂ := by
          rw [dist_comm μ₁ (X₁ ω)]; ring
  by_contra hnot
  push Not at hnot
  linarith

/-- Between-cluster pairwise squared-distance union bound via the triangle inequality. -/
theorem metric_betweenCluster_dist_sq_tail_le_add [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X₁ X₂ : Ω → 𝒴} {μ₁ μ₂ : 𝒴} {a D : ℝ} (hD : D ≤ dist μ₁ μ₂) :
    P.real {ω | dist (X₁ ω) (X₂ ω) ^ 2 < a} ≤
      P.real {ω | (D - Real.sqrt a) / 2 < dist (X₁ ω) μ₁} +
        P.real {ω | (D - Real.sqrt a) / 2 < dist (X₂ ω) μ₂} :=
  (measureReal_mono (setOf_dist_sq_lt_subset_union_dist_gt hD)).trans (measureReal_union_le _ _)

/-- Between-cluster exponential tail bound in a metric space from stretched-exponential
concentration of each component around its Fréchet mean. -/
theorem metric_betweenCluster_dist_sq_tail_le [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X₁ X₂ : Ω → 𝒴} {μ₁ μ₂ : 𝒴} {a D C ν : ℝ}
    (hD : D ≤ dist μ₁ μ₂)
    (h₁ : P.real {ω | (D - Real.sqrt a) / 2 < dist (X₁ ω) μ₁} ≤
      Real.exp (-C * ((D - Real.sqrt a) / 2) ^ ν))
    (h₂ : P.real {ω | (D - Real.sqrt a) / 2 < dist (X₂ ω) μ₂} ≤
      Real.exp (-C * ((D - Real.sqrt a) / 2) ^ ν)) :
    P.real {ω | dist (X₁ ω) (X₂ ω) ^ 2 < a} ≤
      2 * Real.exp (-C * ((D - Real.sqrt a) / 2) ^ ν) := by
  have hadd := metric_betweenCluster_dist_sq_tail_le_add (P := P) (X₁ := X₁) (X₂ := X₂)
    (a := a) hD
  linarith

/-- Quarter-separation specialization of `metric_betweenCluster_dist_sq_tail_le` when
`√a ≤ D / 2`, so `(D - √a) / 2 ≥ D / 4`. -/
theorem metric_betweenCluster_dist_sq_tail_le_quarter [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X₁ X₂ : Ω → 𝒴} {μ₁ μ₂ : 𝒴} {a D C ν : ℝ}
    (hD : D ≤ dist μ₁ μ₂) (ha : Real.sqrt a ≤ D / 2)
    (h₁ : P.real {ω | D / 4 < dist (X₁ ω) μ₁} ≤ Real.exp (-C * (D / 4) ^ ν))
    (h₂ : P.real {ω | D / 4 < dist (X₂ ω) μ₂} ≤ Real.exp (-C * (D / 4) ^ ν)) :
    P.real {ω | dist (X₁ ω) (X₂ ω) ^ 2 < a} ≤ 2 * Real.exp (-C * (D / 4) ^ ν) := by
  have hquarter : D / 4 ≤ (D - Real.sqrt a) / 2 := by linarith
  have hadd := metric_betweenCluster_dist_sq_tail_le_add (P := P) (X₁ := X₁) (X₂ := X₂)
    (a := a) hD
  have hm₁ : P.real {ω | (D - Real.sqrt a) / 2 < dist (X₁ ω) μ₁} ≤
      P.real {ω | D / 4 < dist (X₁ ω) μ₁} :=
    measureReal_mono fun ω hω ↦ hquarter.trans_lt hω
  have hm₂ : P.real {ω | (D - Real.sqrt a) / 2 < dist (X₂ ω) μ₂} ≤
      P.real {ω | D / 4 < dist (X₂ ω) μ₂} :=
    measureReal_mono fun ω hω ↦ hquarter.trans_lt hω
  linarith

/-- Within-cluster triangle-inequality set inclusion: if `0 ≤ b` and `b < dist (X₁ ω) (X₂ ω)²`,
then at least one of `X₁ ω` or `X₂ ω` deviates from `μ` by more than `√b / 2`. -/
theorem setOf_lt_dist_sq_subset_union_dist_gt
    {X₁ X₂ : Ω → 𝒴} {μ : 𝒴} {b : ℝ} (hb : 0 ≤ b) :
    {ω | b < dist (X₁ ω) (X₂ ω) ^ 2} ⊆
      {ω | Real.sqrt b / 2 < dist (X₁ ω) μ} ∪ {ω | Real.sqrt b / 2 < dist (X₂ ω) μ} := by
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  have hgt : Real.sqrt b < dist (X₁ ω) (X₂ ω) := by
    by_contra hle
    push Not at hle
    have hsq : dist (X₁ ω) (X₂ ω) ^ 2 ≤ (Real.sqrt b) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hle 2
    rw [Real.sq_sqrt hb] at hsq
    linarith
  have htri : dist (X₁ ω) (X₂ ω) ≤ dist (X₁ ω) μ + dist (X₂ ω) μ := by
    calc dist (X₁ ω) (X₂ ω)
        ≤ dist (X₁ ω) μ + dist μ (X₂ ω) := dist_triangle _ _ _
      _ = dist (X₁ ω) μ + dist (X₂ ω) μ := by rw [dist_comm μ (X₂ ω)]
  by_contra hnot
  push Not at hnot
  linarith

/-- Within-cluster pairwise squared-distance union bound via the triangle inequality. -/
theorem metric_withinCluster_dist_sq_tail_le_add [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X₁ X₂ : Ω → 𝒴} {μ : 𝒴} {b : ℝ} (hb : 0 ≤ b) :
    P.real {ω | b < dist (X₁ ω) (X₂ ω) ^ 2} ≤
      P.real {ω | Real.sqrt b / 2 < dist (X₁ ω) μ} +
        P.real {ω | Real.sqrt b / 2 < dist (X₂ ω) μ} :=
  (measureReal_mono (setOf_lt_dist_sq_subset_union_dist_gt hb)).trans (measureReal_union_le _ _)

/-- Within-cluster exponential tail bound in a metric space from stretched-exponential
concentration around a common Fréchet mean `μ`. -/
theorem metric_withinCluster_dist_sq_tail_le [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X₁ X₂ : Ω → 𝒴} {μ : 𝒴} {b C ν : ℝ} (hb : 0 ≤ b)
    (h₁ : P.real {ω | Real.sqrt b / 2 < dist (X₁ ω) μ} ≤
      Real.exp (-C * (Real.sqrt b / 2) ^ ν))
    (h₂ : P.real {ω | Real.sqrt b / 2 < dist (X₂ ω) μ} ≤
      Real.exp (-C * (Real.sqrt b / 2) ^ ν)) :
    P.real {ω | b < dist (X₁ ω) (X₂ ω) ^ 2} ≤
      2 * Real.exp (-C * (Real.sqrt b / 2) ^ ν) := by
  have hadd := metric_withinCluster_dist_sq_tail_le_add (P := P) (X₁ := X₁) (X₂ := X₂)
    (μ := μ) hb
  linarith

/-- Transfer a single-variable distance tail probability through `HasLaw`: if `X` has law `G`
under `P` on an open-measurable pseudometric space `𝒴`, then
`P.real {ω | R < dist (X ω) μ} = G.real {x | R < dist x μ}`. -/
theorem measureReal_dist_gt_eq_of_hasLaw [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [OpensMeasurableSpace 𝒴] {P : Measure Ω} {G : Measure 𝒴} {X : Ω → 𝒴}
    (hX : HasLaw X G P) (μ : 𝒴) (R : ℝ) :
    P.real {ω | R < dist (X ω) μ} = G.real {x | R < dist x μ} :=
  hX.measureReal_eq
    (measurableSet_lt measurable_const (continuous_id.dist continuous_const).measurable)

end MetricTriangleTails

section BiLipschitzRiemannianLifting

variable {Ω 𝒴 M : Type*} [PseudoMetricSpace 𝒴] [PseudoMetricSpace M]

/-- Bi-Lipschitz lower-bound lifting for small pairwise squared distances:
if `c * dist x y ≤ dist (ι x) (ι y)` with `0 < c`, then
`dist (ι (X₁ ω)) (ι (X₂ ω))² < a` implies `dist (X₁ ω) (X₂ ω)² < a / c²`. -/
theorem setOf_dist_comp_sq_lt_subset {ι : 𝒴 → M} {c a : ℝ} (hc : 0 < c)
    (hlower : ∀ x y : 𝒴, c * dist x y ≤ dist (ι x) (ι y)) (X₁ X₂ : Ω → 𝒴) :
    {ω | dist (ι (X₁ ω)) (ι (X₂ ω)) ^ 2 < a} ⊆
      {ω | dist (X₁ ω) (X₂ ω) ^ 2 < a / c ^ 2} := by
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsq : (c * dist (X₁ ω) (X₂ ω)) ^ 2 ≤ dist (ι (X₁ ω)) (ι (X₂ ω)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hc.le dist_nonneg) (hlower (X₁ ω) (X₂ ω)) 2
  have hlt : c ^ 2 * dist (X₁ ω) (X₂ ω) ^ 2 < a := by
    calc c ^ 2 * dist (X₁ ω) (X₂ ω) ^ 2
        = (c * dist (X₁ ω) (X₂ ω)) ^ 2 := by ring
      _ ≤ dist (ι (X₁ ω)) (ι (X₂ ω)) ^ 2 := hsq
      _ < a := hω
  exact (lt_div_iff₀ (sq_pos_of_pos hc)).mpr (by linarith)

/-- Bi-Lipschitz upper-bound lifting for large pairwise squared distances:
if `dist (ι x) (ι y) ≤ C_M * dist x y` with `0 < C_M`, then
`b < dist (ι (X₁ ω)) (ι (X₂ ω))²` implies `b / C_M² < dist (X₁ ω) (X₂ ω)²`. -/
theorem setOf_lt_dist_comp_sq_subset {ι : 𝒴 → M} {C_M b : ℝ} (hC : 0 < C_M)
    (hupper : ∀ x y : 𝒴, dist (ι x) (ι y) ≤ C_M * dist x y) (X₁ X₂ : Ω → 𝒴) :
    {ω | b < dist (ι (X₁ ω)) (ι (X₂ ω)) ^ 2} ⊆
      {ω | b / C_M ^ 2 < dist (X₁ ω) (X₂ ω) ^ 2} := by
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsq : dist (ι (X₁ ω)) (ι (X₂ ω)) ^ 2 ≤ (C_M * dist (X₁ ω) (X₂ ω)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (hupper (X₁ ω) (X₂ ω)) 2
  have hlt : b < C_M ^ 2 * dist (X₁ ω) (X₂ ω) ^ 2 := by
    calc b < dist (ι (X₁ ω)) (ι (X₂ ω)) ^ 2 := hω
      _ ≤ (C_M * dist (X₁ ω) (X₂ ω)) ^ 2 := hsq
      _ = C_M ^ 2 * dist (X₁ ω) (X₂ ω) ^ 2 := by ring
  exact (div_lt_iff₀ (sq_pos_of_pos hC)).mpr (by linarith)

/-- Bi-Lipschitz between-cluster squared-distance tail bound in the ambient metric space `M`. -/
theorem bilipschitz_betweenCluster_dist_sq_tail_le [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    {ι : 𝒴 → M} {c a D C ν : ℝ} (hc : 0 < c)
    (hlower : ∀ x y : 𝒴, c * dist x y ≤ dist (ι x) (ι y))
    {X₁ X₂ : Ω → 𝒴} {μ₁ μ₂ : 𝒴} (hD : D ≤ dist μ₁ μ₂)
    (h₁ : P.real {ω | (D - Real.sqrt (a / c ^ 2)) / 2 < dist (X₁ ω) μ₁} ≤
      Real.exp (-C * ((D - Real.sqrt (a / c ^ 2)) / 2) ^ ν))
    (h₂ : P.real {ω | (D - Real.sqrt (a / c ^ 2)) / 2 < dist (X₂ ω) μ₂} ≤
      Real.exp (-C * ((D - Real.sqrt (a / c ^ 2)) / 2) ^ ν)) :
    P.real {ω | dist (ι (X₁ ω)) (ι (X₂ ω)) ^ 2 < a} ≤
      2 * Real.exp (-C * ((D - Real.sqrt (a / c ^ 2)) / 2) ^ ν) :=
  (measureReal_mono (setOf_dist_comp_sq_lt_subset hc hlower X₁ X₂)).trans
    (metric_betweenCluster_dist_sq_tail_le hD h₁ h₂)

/-- Quarter-separation bi-Lipschitz between-cluster squared-distance tail bound in `M`. -/
theorem bilipschitz_betweenCluster_dist_sq_tail_le_quarter [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    {ι : 𝒴 → M} {c a D C ν : ℝ} (hc : 0 < c)
    (hlower : ∀ x y : 𝒴, c * dist x y ≤ dist (ι x) (ι y))
    {X₁ X₂ : Ω → 𝒴} {μ₁ μ₂ : 𝒴} (hD : D ≤ dist μ₁ μ₂)
    (ha : Real.sqrt (a / c ^ 2) ≤ D / 2)
    (h₁ : P.real {ω | D / 4 < dist (X₁ ω) μ₁} ≤ Real.exp (-C * (D / 4) ^ ν))
    (h₂ : P.real {ω | D / 4 < dist (X₂ ω) μ₂} ≤ Real.exp (-C * (D / 4) ^ ν)) :
    P.real {ω | dist (ι (X₁ ω)) (ι (X₂ ω)) ^ 2 < a} ≤ 2 * Real.exp (-C * (D / 4) ^ ν) :=
  (measureReal_mono (setOf_dist_comp_sq_lt_subset hc hlower X₁ X₂)).trans
    (metric_betweenCluster_dist_sq_tail_le_quarter hD ha h₁ h₂)

/-- Bi-Lipschitz within-cluster squared-distance tail bound in the ambient metric space `M`. -/
theorem bilipschitz_withinCluster_dist_sq_tail_le [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    {ι : 𝒴 → M} {C_M b C ν : ℝ} (hC : 0 < C_M) (hb : 0 ≤ b)
    (hupper : ∀ x y : 𝒴, dist (ι x) (ι y) ≤ C_M * dist x y)
    {X₁ X₂ : Ω → 𝒴} {μ : 𝒴}
    (h₁ : P.real {ω | Real.sqrt (b / C_M ^ 2) / 2 < dist (X₁ ω) μ} ≤
      Real.exp (-C * (Real.sqrt (b / C_M ^ 2) / 2) ^ ν))
    (h₂ : P.real {ω | Real.sqrt (b / C_M ^ 2) / 2 < dist (X₂ ω) μ} ≤
      Real.exp (-C * (Real.sqrt (b / C_M ^ 2) / 2) ^ ν)) :
    P.real {ω | b < dist (ι (X₁ ω)) (ι (X₂ ω)) ^ 2} ≤
      2 * Real.exp (-C * (Real.sqrt (b / C_M ^ 2) / 2) ^ ν) :=
  (measureReal_mono (setOf_lt_dist_comp_sq_subset hC hupper X₁ X₂)).trans
    (metric_withinCluster_dist_sq_tail_le (div_nonneg hb (sq_nonneg C_M)) h₁ h₂)

/-- Riemannian geodesic distance lower-bound lifting on an `IsRiemannianManifold I M`:
converts small squared geodesic distance `(riemannianEDist I (ι (X₁ ω)) (ι (X₂ ω))).toReal² < a`
into `dist (X₁ ω) (X₂ ω)² < a / c²`. -/
theorem riemannian_setOf_dist_comp_sq_lt_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {ι : 𝒴 → M} {c a : ℝ} (hc : 0 < c)
    (hlower : ∀ x y : 𝒴, c * dist x y ≤ (riemannianEDist I (ι x) (ι y)).toReal)
    (X₁ X₂ : Ω → 𝒴) :
    {ω | (riemannianEDist I (ι (X₁ ω)) (ι (X₂ ω))).toReal ^ 2 < a} ⊆
      {ω | dist (X₁ ω) (X₂ ω) ^ 2 < a / c ^ 2} := by
  have hlower' : ∀ x y : 𝒴, c * dist x y ≤ dist (ι x) (ι y) := fun x y ↦ by
    rw [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I (M := M)]
    exact hlower x y
  simpa only [← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I (M := M)] using
    setOf_dist_comp_sq_lt_subset hc hlower' X₁ X₂

/-- Riemannian geodesic distance upper-bound lifting on an `IsRiemannianManifold I M`:
converts large squared geodesic distance `b < (riemannianEDist I (ι (X₁ ω)) (ι (X₂ ω))).toReal²`
into `b / C_M² < dist (X₁ ω) (X₂ ω)²`. -/
theorem riemannian_setOf_lt_dist_comp_sq_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {ι : 𝒴 → M} {C_M b : ℝ} (hC : 0 < C_M)
    (hupper : ∀ x y : 𝒴, (riemannianEDist I (ι x) (ι y)).toReal ≤ C_M * dist x y)
    (X₁ X₂ : Ω → 𝒴) :
    {ω | b < (riemannianEDist I (ι (X₁ ω)) (ι (X₂ ω))).toReal ^ 2} ⊆
      {ω | b / C_M ^ 2 < dist (X₁ ω) (X₂ ω) ^ 2} := by
  have hupper' : ∀ x y : 𝒴, dist (ι x) (ι y) ≤ C_M * dist x y := fun x y ↦ by
    rw [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I (M := M)]
    exact hupper x y
  simpa only [← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I (M := M)] using
    setOf_lt_dist_comp_sq_subset hC hupper' X₁ X₂

end BiLipschitzRiemannianLifting

/-! ### 3. Concrete One-Dimensional Gaussian Fréchet Means and Sharp Tail Bounds -/

section GaussianRealFrechetMean

/-- Exact 2-Fréchet power functional for a one-dimensional Gaussian law `gaussianReal μ v`:
`∫⁻ x, edist z x ^ 2 ∂(gaussianReal μ v) = ENNReal.ofReal ((z - μ)² + v)`. -/
theorem frechetPower_two_gaussianReal (μ : ℝ) (v : ℝ≥0) (z : ℝ) :
    TauCeti.frechetPower 2 (gaussianReal μ v) z = ENNReal.ofReal ((z - μ) ^ 2 + (v : ℝ)) := by
  rw [TauCeti.frechetPower_def]
  have htwo : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
  rw [htwo]
  have hed : ∀ x : ℝ, edist z x ^ (2 : ℝ) = ENNReal.ofReal ((x - z) ^ 2) := fun x ↦ by
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]
    congr 1
    rw [Real.dist_eq, Real.rpow_two, sq_abs]
    ring
  simp_rw [hed]
  have hmem_id : MemLp (id : ℝ → ℝ) 2 (gaussianReal μ v) := memLp_id_gaussianReal 2
  have hmem_sub_z : MemLp (fun x : ℝ ↦ x - z) 2 (gaussianReal μ v) :=
    hmem_id.sub (memLp_const z)
  have hmem_sub_μ : MemLp (fun x : ℝ ↦ x - μ) 2 (gaussianReal μ v) :=
    hmem_id.sub (memLp_const μ)
  have hint_z : Integrable (fun x : ℝ ↦ (x - z) ^ 2) (gaussianReal μ v) :=
    hmem_sub_z.integrable_sq
  have hint_μ : Integrable (fun x : ℝ ↦ (x - μ) ^ 2) (gaussianReal μ v) :=
    hmem_sub_μ.integrable_sq
  have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal μ v) :=
    hmem_id.integrable one_le_two
  have hint_lin : Integrable (fun x : ℝ ↦ 2 * (μ - z) * (x - μ)) (gaussianReal μ v) :=
    (hint_id.sub (integrable_const μ)).const_mul (2 * (μ - z))
  have hint_sum : Integrable (fun x : ℝ ↦ (x - μ) ^ 2 + 2 * (μ - z) * (x - μ))
      (gaussianReal μ v) :=
    hint_μ.add hint_lin
  rw [← ofReal_integral_eq_lintegral_ofReal hint_z
    (Filter.Eventually.of_forall fun x ↦ sq_nonneg (x - z))]
  congr 1
  have hexpand : (fun x : ℝ ↦ (x - z) ^ 2) =
      fun x : ℝ ↦ ((x - μ) ^ 2 + 2 * (μ - z) * (x - μ)) + (z - μ) ^ 2 := by
    funext x; ring
  rw [hexpand, integral_add hint_sum (integrable_const _),
    integral_add hint_μ hint_lin, integral_const_mul, integral_sub hint_id (integrable_const μ),
    integral_const, integral_const, smul_eq_mul, smul_eq_mul,
    probReal_univ, one_mul, one_mul]
  have hmean : ∫ x, x ∂(gaussianReal μ v) = μ := integral_id_gaussianReal
  have hvar : ∫ x, (x - μ) ^ 2 ∂(gaussianReal μ v) = (v : ℝ) := by
    have hv := variance_id_gaussianReal (μ := μ) (v := v)
    rw [variance_eq_integral aemeasurable_id] at hv
    simpa only [id_eq, hmean] using hv
  rw [hvar, hmean]
  ring

/-- The 2-Fréchet radius of `gaussianReal μ v` is finite at every point `z : ℝ`. -/
theorem frechetRadius_two_gaussianReal_ne_top (μ : ℝ) (v : ℝ≥0) (z : ℝ) :
    TauCeti.frechetRadius 2 (gaussianReal μ v) z ≠ ⊤ := by
  intro htop
  have hpow := TauCeti.frechetRadius_rpow_eq_frechetPower (p := 2) (by norm_num) (by norm_num)
    (x := z) (μ := gaussianReal μ v) (by fun_prop)
  rw [htop, frechetPower_two_gaussianReal] at hpow
  have htwo : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
  rw [htwo, ENNReal.top_rpow_of_pos (by norm_num)] at hpow
  exact ENNReal.top_ne_ofReal hpow

/-- A point `z : ℝ` is a 2-Fréchet barycenter of `gaussianReal μ v` if and only if `z = μ`. -/
theorem isFrechetBarycenter_gaussianReal_iff (μ : ℝ) (v : ℝ≥0) (z : ℝ) :
    TauCeti.IsFrechetBarycenter 2 (gaussianReal μ v) z ↔ z = μ := by
  rw [TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le (p := 2) (by norm_num) (by norm_num)
    (fun w ↦ by fun_prop)]
  simp_rw [frechetPower_two_gaussianReal]
  constructor
  · rintro ⟨_, hmin⟩
    have hμ := hmin μ
    have hnonneg : 0 ≤ (μ - μ) ^ 2 + (v : ℝ) := by positivity
    rw [ENNReal.ofReal_le_ofReal_iff hnonneg] at hμ
    have hsq : (z - μ) ^ 2 ≤ 0 := by linarith
    have hzero : z - μ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    linarith
  · intro hz
    rw [hz]
    refine ⟨frechetRadius_two_gaussianReal_ne_top μ v μ, fun w ↦ ?_⟩
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (w - μ)])

/-- The mean `μ` is the unique 2-Fréchet barycenter of `gaussianReal μ v` for every `μ : ℝ`
and `v : ℝ≥0`. -/
theorem isFrechetBarycenter_gaussianReal_unique (μ : ℝ) (v : ℝ≥0) :
    TauCeti.IsFrechetBarycenter 2 (gaussianReal μ v) μ ∧
      ∀ z : ℝ, TauCeti.IsFrechetBarycenter 2 (gaussianReal μ v) z → z = μ :=
  ⟨(isFrechetBarycenter_gaussianReal_iff μ v μ).mpr rfl,
    fun z hz ↦ (isFrechetBarycenter_gaussianReal_iff μ v z).mp hz⟩

end GaussianRealFrechetMean

section GaussianRealSharpTail

private lemma gaussianPDFReal_zero_one_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  rw [gaussianPDFReal_def]
  simp

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  have heq : gaussianPDFReal 0 1 =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) :=
    funext gaussianPDFReal_zero_one_eq
  rw [heq]
  fun_prop

private lemma gaussianReal_zero_one_Ioi_eq_integral (R : ℝ) :
    (gaussianReal 0 1).real (Set.Ioi R) = ∫ t in Set.Ioi R, gaussianPDFReal 0 1 t := by
  rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioi R)]
  exact ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
    fun t _ ↦ gaussianPDFReal_nonneg 0 1 t)

private lemma gaussianReal_zero_one_Iio_neg_eq_Ioi (R : ℝ) :
    (gaussianReal 0 1).real (Set.Iio (-R)) = (gaussianReal 0 1).real (Set.Ioi R) := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi R = Set.Iio (-R) := by
    ext x
    simp
  conv_rhs => rw [← hmap]
  rw [map_measureReal_apply measurable_neg measurableSet_Ioi, hpre]

private lemma gaussianReal_zero_one_abs_gt_eq_two_mul_integral {R : ℝ} (hR : 0 ≤ R) :
    (gaussianReal 0 1).real {x : ℝ | R < |x|} =
      2 * ∫ t in Set.Ioi R, gaussianPDFReal 0 1 t := by
  have hset : {x : ℝ | R < |x|} = Set.Ioi R ∪ Set.Iio (-R) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs, lt_neg]
  have hdisj : Disjoint (Set.Ioi R) (Set.Iio (-R)) :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      simp only [Set.mem_Ioi, Set.mem_Iio] at hx₁ hx₂
      linarith
  rw [hset, measureReal_union hdisj measurableSet_Iio,
    gaussianReal_zero_one_Iio_neg_eq_Ioi R, two_mul, gaussianReal_zero_one_Ioi_eq_integral R]

private lemma two_mul_integral_Ioi_zero_gaussianPDFReal :
    2 * ∫ t in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 t = 1 := by
  rw [← gaussianReal_zero_one_abs_gt_eq_two_mul_integral le_rfl]
  have hset : {x : ℝ | (0 : ℝ) < |x|} = ({0} : Set ℝ)ᶜ := by
    ext x
    simp
  have hnull : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have h0 : (gaussianReal 0 1).real ({0} : Set ℝ) = 0 := by
    rw [Measure.real, measure_singleton]
    simp
  rw [hset, measureReal_compl (measurableSet_singleton 0), h0]
  simp

private lemma integral_Ioi_gaussianPDFReal_eq_sub (R : ℝ) :
    ∫ t in Set.Ioi R, gaussianPDFReal 0 1 t =
      (∫ t in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 t) -
        ∫ t in (0 : ℝ)..R, gaussianPDFReal 0 1 t := by
  have hint : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
  rcases le_total 0 R with hR | hR
  · rw [intervalIntegral.integral_of_le hR]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 R ∪ Set.Ioi R :=
      (Set.Ioc_union_Ioi_eq_Ioi hR).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) R) (Set.Ioi R) :=
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ not_le_of_gt hx₂ hx₁.2
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
    ring
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hR]
    have hunion : Set.Ioi R = Set.Ioc R 0 ∪ Set.Ioi 0 :=
      (Set.Ioc_union_Ioi_eq_Ioi hR).symm
    have hdisj : Disjoint (Set.Ioc R 0) (Set.Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ not_le_of_gt hx₂ hx₁.2
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
    ring

private lemma measureReal_gaussianReal_zero_one_abs_gt_le_exp {R : ℝ} (hR : 0 ≤ R) :
    (gaussianReal 0 1).real {x : ℝ | R < |x|} ≤ Real.exp (-R ^ 2 / 2) := by
  rw [gaussianReal_zero_one_abs_gt_eq_two_mul_integral hR]
  let g : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2 / 2) - 2 * ∫ t in Set.Ioi r, gaussianPDFReal 0 1 t
  suffices hg : 0 ≤ g R by
    dsimp only [g] at hg
    linarith
  let c₀ : ℝ := Real.sqrt (2 / Real.pi)
  have hc₀_nonneg : 0 ≤ c₀ := Real.sqrt_nonneg _
  have hderiv : ∀ r : ℝ,
      HasDerivAt g (Real.exp (-r ^ 2 / 2) * (c₀ - r)) r := fun r ↦ by
    have hexp_deriv : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2))
        (Real.exp (-r ^ 2 / 2) * (-r)) r := by
      have hpoly : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-r) r :=
        (((hasDerivAt_pow 2 r).neg).div_const 2).congr_deriv (by ring)
      exact hpoly.exp
    have hint_deriv : HasDerivAt (fun x : ℝ ↦ ∫ t in Set.Ioi x, gaussianPDFReal 0 1 t)
        (-gaussianPDFReal 0 1 r) r := by
      have heq : (fun x : ℝ ↦ ∫ t in Set.Ioi x, gaussianPDFReal 0 1 t) =
          fun x : ℝ ↦ (∫ t in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 t) -
            ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 t :=
        funext integral_Ioi_gaussianPDFReal_eq_sub
      rw [heq]
      have hftc : HasDerivAt (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 t)
          (gaussianPDFReal 0 1 r) r :=
        intervalIntegral.integral_hasDerivAt_right
          (continuous_gaussianPDFReal_zero_one.intervalIntegrable 0 r)
          (continuous_gaussianPDFReal_zero_one.stronglyMeasurableAtFilter _ _)
          continuous_gaussianPDFReal_zero_one.continuousAt
      exact hftc.const_sub (∫ t in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 t)
    have hcomb := hexp_deriv.sub (hint_deriv.const_mul 2)
    refine hcomb.congr_deriv ?_
    rw [gaussianPDFReal_zero_one_eq]
    have hc₀_eq : 2 * (Real.sqrt (2 * Real.pi))⁻¹ = c₀ := by
      dsimp only [c₀]
      have hpi : 0 < Real.pi := Real.pi_pos
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hsq : (2 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 2 = 2 / Real.pi := by
        rw [mul_pow, inv_pow, Real.sq_sqrt h2pi.le]
        field_simp [hpi.ne']
      rw [← hsq, Real.sqrt_sq (by positivity)]
    calc Real.exp (-r ^ 2 / 2) * -r - 2 * -((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-r ^ 2 / 2))
        = Real.exp (-r ^ 2 / 2) * (2 * (Real.sqrt (2 * Real.pi))⁻¹ - r) := by ring
      _ = Real.exp (-r ^ 2 / 2) * (c₀ - r) := by rw [hc₀_eq]
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    rw [two_mul_integral_Ioi_zero_gaussianPDFReal]
    norm_num
  rcases le_or_gt R c₀ with hRc | hcR
  · have hmono : MonotoneOn g (Set.Icc 0 c₀) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 c₀)
        (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hderiv x).hasDerivWithinAt)
        (fun x hx ↦ by
          have hxle : x ≤ c₀ := (interior_subset hx).2
          exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr hxle))
    have h0le := hmono ⟨le_rfl, hc₀_nonneg⟩ ⟨hR, hRc⟩ hR
    rwa [hg0] at h0le
  · have hanti : AntitoneOn g (Set.Ici c₀) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici c₀)
        (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hderiv x).hasDerivWithinAt)
        (fun x hx ↦ by
          have hcx : c₀ ≤ x := interior_subset hx
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr hcx))
    have htend_exp : Tendsto (fun S : ℝ ↦ Real.exp (-S ^ 2 / 2)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      rw [Filter.tendsto_atBot]
      intro M
      filter_upwards [Filter.eventually_ge_atTop (max 1 (-2 * M))] with S hS
      have hS1 : 1 ≤ S := (le_max_left _ _).trans hS
      have hSM : -2 * M ≤ S := (le_max_right _ _).trans hS
      have hSsq : S ≤ S ^ 2 := by nlinarith
      linarith
    have htend_int : Tendsto (fun S : ℝ ↦ ∫ t in Set.Ioi S, gaussianPDFReal 0 1 t)
        atTop (𝓝 0) := by
      have heq : (fun S : ℝ ↦ ∫ t in Set.Ioi S, gaussianPDFReal 0 1 t) =
          fun S : ℝ ↦ (∫ t in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 t) -
            ∫ t in (0 : ℝ)..S, gaussianPDFReal 0 1 t :=
        funext integral_Ioi_gaussianPDFReal_eq_sub
      rw [heq]
      have hlim : Tendsto (fun S : ℝ ↦ ∫ t in (0 : ℝ)..S, gaussianPDFReal 0 1 t)
          atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 t)) :=
        MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
          (integrable_gaussianPDFReal 0 1).integrableOn tendsto_id
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∫ t in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 t)).sub hlim
    have htend_g : Tendsto g atTop (𝓝 0) := by
      simpa [g] using htend_exp.sub (htend_int.const_mul 2)
    refine le_of_tendsto htend_g ?_
    filter_upwards [Filter.eventually_ge_atTop R] with S hRS
    exact hanti hcR.le (hcR.le.trans hRS) hRS

/-- Sharp factor-one two-sided Gaussian tail bound for any mean `μ : ℝ`, variance `v : ℝ≥0`,
and radius `R ≥ 0`:
`(gaussianReal μ v).real {x | R < dist x μ} ≤ exp (-R² / (2 * v))`. -/
theorem measureReal_gaussianReal_abs_sub_gt_le_exp_var (μ : ℝ) (v : ℝ≥0) {R : ℝ} (hR : 0 ≤ R) :
    (gaussianReal μ v).real {x : ℝ | R < dist x μ} ≤ Real.exp (-R ^ 2 / (2 * (v : ℝ))) := by
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var]
    have hnot : μ ∉ {x : ℝ | R < dist x μ} := by
      simp [dist_self, not_lt.mpr hR]
    rw [Measure.real, Measure.dirac_apply' μ (measurableSet_lt measurable_const (by fun_prop)),
      Set.indicator_of_notMem hnot]
    simp
  · have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    let s : ℝ := Real.sqrt (v : ℝ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hv_pos
    have hmap : (gaussianReal μ v).map (fun x : ℝ ↦ (x - μ) / s) = gaussianReal 0 1 := by
      have hcomp : (fun x : ℝ ↦ (x - μ) / s) = (fun x : ℝ ↦ x / s) ∘ (fun x : ℝ ↦ x - μ) := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
        gaussianReal_map_sub_const, gaussianReal_map_div_const]
      congr 1
      · simp
      · apply NNReal.eq
        change (v : ℝ) / s ^ 2 = 1
        rw [Real.sq_sqrt hv_pos.le, div_self hv_pos.ne']
    have hpre : (fun x : ℝ ↦ (x - μ) / s) ⁻¹' {y : ℝ | R / s < |y|} =
        {x : ℝ | R < dist x μ} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Real.dist_eq, abs_div, abs_of_pos hs_pos]
      exact div_lt_div_iff_of_pos_right hs_pos
    have hmeas_set : MeasurableSet {y : ℝ | R / s < |y|} :=
      measurableSet_lt measurable_const (by fun_prop)
    have hprob : (gaussianReal μ v).real {x : ℝ | R < dist x μ} =
        (gaussianReal 0 1).real {y : ℝ | R / s < |y|} := by
      rw [← hmap, map_measureReal_apply (by fun_prop) hmeas_set, hpre]
    rw [hprob]
    have htail := measureReal_gaussianReal_zero_one_abs_gt_le_exp (div_nonneg hR hs_pos.le)
    have hexp_eq : -(R / s) ^ 2 / 2 = -R ^ 2 / (2 * (v : ℝ)) := by
      rw [div_pow, Real.sq_sqrt hv_pos.le]
      field_simp [hv_pos.ne']
    rwa [hexp_eq] at htail

/-- Sharp factor-one two-sided unit-variance Gaussian tail bound for any mean `μ : ℝ` and
radius `R ≥ 0`: `(gaussianReal μ 1).real {x | R < dist x μ} ≤ exp (-R² / 2)`. -/
theorem measureReal_gaussianReal_abs_sub_gt_le_exp (μ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (gaussianReal μ 1).real {x : ℝ | R < dist x μ} ≤ Real.exp (-R ^ 2 / 2) := by
  simpa using measureReal_gaussianReal_abs_sub_gt_le_exp_var μ 1 hR

end GaussianRealSharpTail

end Papers.arxiv_2409_19129
