/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bobbia, Matthias Picard, "Active
   Learning for Regression based on Wasserstein distance and GroupSort Neural Networks",
   arXiv:2403.15108 (v1), https://arxiv.org/abs/2403.15108v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_15108/README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Active Learning Framework, Strictly Convex Losses, and Risk Bounds

Formalization of the pool-based active regression framework, strictly convex loss functions,
Kantorovich--Rubinstein duality, expected-vs-empirical risk bounds, Lipschitz overfitting
protection, and Lipschitz rescaling from `WAR.tex`
(`arXiv:2403.15108v1`, §1.1–§1.2, §2.1, and Figure 1 `\label{courb:Wasserstein}`), under
standard Lean axioms.

## Main declarations (`Papers.arxiv_2403_15108`)
* Active regression setup: `expectedRisk`, `subsetEmpiricalMeasure`, `empiricalRisk`,
  `expectedRisk_subsetEmpiricalMeasure_eq_empiricalRisk`, `IsStrictlyConvexLoss`,
  `strictHuberRegLoss`, `isStrictlyConvexLoss_strictHuberRegLoss`.
* Wasserstein duality & risk bounds: `empirical_risk_bound_wasserstein_ennreal`,
  `empirical_risk_bound_wasserstein`, `lipschitz_robustness`, `lipschitz_overfitting_bound`,
  `lipschitzWith_loss_comp`, `empirical_risk_bound_wasserstein_rescaled`.
* Potential oscillation geometry: `kantorovich_potential_dist_margin`,
  `kantorovich_potential_labeled_envelope`.

## Source correspondence (`arXiv:2403.15108v1`, `WAR.tex`)
* §1.1 (`WAR.tex:34-57`) — `expectedRisk`, `subsetEmpiricalMeasure`, `empiricalRisk`,
  `expectedRisk_subsetEmpiricalMeasure_eq_empiricalRisk`, `IsStrictlyConvexLoss`.
* §1.2 Def. 1 & Prop. 1 (`WAR.tex:60-76`) — `TauCeti.wassersteinEDist`,
  `TauCeti.HasFiniteMoment`, `TauCeti.wassersteinEDist_one_eq_iSup`.
* §2.1 Thm. 1 (`WAR.tex:83-98`) —
  `empirical_risk_bound_wasserstein_ennreal`, `empirical_risk_bound_wasserstein`.
* §2.1 (`WAR.tex:104-105`) — `lipschitz_robustness`, `lipschitz_overfitting_bound`.
* §2.1 Remark 1 (`WAR.tex:107-116`) — `lipschitzWith_loss_comp`,
  `empirical_risk_bound_wasserstein_rescaled` (with corrected `λ (λ₁ + λ₂)` normalization).
* §2.2 Fig. 1 (`WAR.tex:190-198`) —
  `kantorovich_potential_dist_margin`, `kantorovich_potential_labeled_envelope`.

## Formalization Notes
None in this module (the Remark 1 rescaling factor `λ (λ₁ + λ₂)` is normalized directly).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2403_15108

/-! ### 1. Expected Risk, Empirical Measures, and Strictly Convex Losses -/

section Setup

/-- Expected risk $\mathcal{R}_{P}(\hat h) = \int l(\hat h(x), h(x))\, dP(x)$ under ground-truth
function `h`, estimator `hHat`, and loss `l`. -/
def expectedRisk {E : Type*} [MeasurableSpace E] (P : Measure E) (hHat h : E → ℝ)
    (l : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x, l (hHat x) (h x) ∂P

/-- Definitional equation for `expectedRisk`. -/
theorem expectedRisk_def {E : Type*} [MeasurableSpace E] (P : Measure E) (hHat h : E → ℝ)
    (l : ℝ → ℝ → ℝ) : expectedRisk P hHat h l = ∫ x, l (hHat x) (h x) ∂P := by rfl

/-- Empirical probability measure $\mathbb{P}_S = \frac{1}{|S|} \sum_{i \in S} \delta_{X_i}$
associated with a finite subset `S` of a pool `X : ι → E`. -/
def subsetEmpiricalMeasure {E : Type*} [MeasurableSpace E] {ι : Type*} (X : ι → E)
    (S : Finset ι) : Measure E :=
  (TauCeti.Probability.empiricalFiniteMeasure (fun s : S ↦ X s.1) : Measure E)

/-- Definitional equation for `subsetEmpiricalMeasure`. -/
theorem subsetEmpiricalMeasure_def {E : Type*} [MeasurableSpace E] {ι : Type*} (X : ι → E)
    (S : Finset ι) :
    subsetEmpiricalMeasure X S =
      (TauCeti.Probability.empiricalFiniteMeasure (fun s : S ↦ X s.1) : Measure E) := by
  rfl

/-- The empirical measure of the empty subset is zero. -/
@[simp] theorem subsetEmpiricalMeasure_empty {E : Type*} [MeasurableSpace E] {ι : Type*}
    (X : ι → E) : subsetEmpiricalMeasure X ∅ = 0 := by
  rw [subsetEmpiricalMeasure_def, TauCeti.Probability.empiricalFiniteMeasure_of_isEmpty,
    FiniteMeasure.toMeasure_zero]

/-- For any nonempty subset `S : Finset ι`, `subsetEmpiricalMeasure X S` is a probability
measure. -/
theorem isProbabilityMeasure_subsetEmpiricalMeasure {E : Type*} [MeasurableSpace E] {ι : Type*}
    (X : ι → E) {S : Finset ι} (hS : S.Nonempty) :
    IsProbabilityMeasure (subsetEmpiricalMeasure X S) := by
  have : Nonempty S := hS.to_subtype
  rw [subsetEmpiricalMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_empiricalFiniteMeasure _

/-- For any nonempty subset `S : Finset ι` in a pseudo-metric Borel space,
`subsetEmpiricalMeasure X S` has finite moment of every order `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_subsetEmpiricalMeasure {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} (X : ι → E) {S : Finset ι} (hS : S.Nonempty)
    (p : ℝ≥0∞) :
    TauCeti.HasFiniteMoment p (subsetEmpiricalMeasure X S) := by
  have : IsProbabilityMeasure (subsetEmpiricalMeasure X S) :=
    isProbabilityMeasure_subsetEmpiricalMeasure X hS
  let x₀ : E := X hS.choose
  let R : ℝ := ∑ i ∈ S, dist (X i) x₀
  refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ (s := Metric.closedBall x₀ R)
    Metric.isBounded_closedBall ?_
  rw [subsetEmpiricalMeasure_def, TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
    ae_finsetSum_measure_iff]
  intro s _
  have hmem : X s.1 ∈ Metric.closedBall x₀ R := by
    rw [Metric.mem_closedBall]
    exact Finset.single_le_sum (fun i _ ↦ dist_nonneg) s.2
  rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero]
  right
  change (Measure.dirac (X s.1)) (Metric.closedBall x₀ R)ᶜ = 0
  rw [Measure.dirac_apply' _ measurableSet_closedBall.compl, Set.indicator_of_notMem]
  simpa using hmem

/-- When `S = Finset.univ` on `[Fintype ι]`, `subsetEmpiricalMeasure X univ` agrees with
`TauCeti.Probability.empiricalFiniteMeasure X`. -/
theorem subsetEmpiricalMeasure_univ_finite {E : Type*} [MeasurableSpace E] {ι : Type*} [Fintype ι]
    (X : ι → E) :
    subsetEmpiricalMeasure X Finset.univ =
      (TauCeti.Probability.empiricalFiniteMeasure X : Measure E) := by
  rw [subsetEmpiricalMeasure_def]
  congr 1
  exact TauCeti.Probability.empiricalFiniteMeasure_comp_equiv
    (Equiv.subtypeUnivEquiv Finset.mem_univ) X

/-- When `S = Finset.univ` on `[Fintype ι] [Nonempty ι]`, `subsetEmpiricalMeasure X univ` agrees
with `TauCeti.Probability.empiricalMeasureOfFintype X`. -/
theorem subsetEmpiricalMeasure_univ {E : Type*} [MeasurableSpace E] {ι : Type*} [Fintype ι]
    [Nonempty ι] (X : ι → E) :
    subsetEmpiricalMeasure X Finset.univ =
      (TauCeti.Probability.empiricalMeasureOfFintype X : Measure E) := by
  rw [subsetEmpiricalMeasure_univ_finite,
    ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype]

/-- Empirical risk $\mathcal{R}_{\mathbb{P}_S}(\hat h) = \frac{1}{|S|} \sum_{i \in S}
l(\hat h(X_i), h(X_i))$ over a finite sample subset `S`. -/
def empiricalRisk {E ι : Type*} (X : ι → E) (S : Finset ι) (hHat h : E → ℝ)
    (l : ℝ → ℝ → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ i ∈ S, l (hHat (X i)) (h (X i))

/-- Definitional equation for `empiricalRisk`. -/
theorem empiricalRisk_def {E ι : Type*} (X : ι → E) (S : Finset ι) (hHat h : E → ℝ)
    (l : ℝ → ℝ → ℝ) :
    empiricalRisk X S hHat h l = (S.card : ℝ)⁻¹ * ∑ i ∈ S, l (hHat (X i)) (h (X i)) := by rfl

/-- Integrating the loss against `subsetEmpiricalMeasure X S` coincides with
`empiricalRisk X S hHat h l`. -/
theorem expectedRisk_subsetEmpiricalMeasure_eq_empiricalRisk {E : Type*} [MeasurableSpace E]
    {ι : Type*} (X : ι → E) (S : Finset ι) (hHat h : E → ℝ) (l : ℝ → ℝ → ℝ)
    (hm : StronglyMeasurable (fun x ↦ l (hHat x) (h x))) :
    expectedRisk (subsetEmpiricalMeasure X S) hHat h l = empiricalRisk X S hHat h l := by
  rw [expectedRisk_def, subsetEmpiricalMeasure_def, empiricalRisk_def,
    TauCeti.Probability.integral_empiricalFiniteMeasure hm]
  rw [Fintype.card_coe, smul_eq_mul, Finset.univ_eq_attach]
  congr 1
  simpa using (Finset.sum_attach S fun i ↦ l (hHat (X i)) (h (X i)))

/-- Predicate characterizing a nonnegative, strictly convex loss `l : ℝ → ℝ → ℝ` on `ℝ × ℝ`. -/
def IsStrictlyConvexLoss (l : ℝ → ℝ → ℝ) : Prop :=
  (∀ a b : ℝ, 0 ≤ l a b) ∧ StrictConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ l p.1 p.2)

/-- Characterization of `IsStrictlyConvexLoss`. -/
@[simp] theorem isStrictlyConvexLoss_iff (l : ℝ → ℝ → ℝ) :
    IsStrictlyConvexLoss l ↔
      (∀ a b : ℝ, 0 ≤ l a b) ∧ StrictConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ l p.1 p.2) := by
  rfl

private lemma one_le_sqrt_one_add_sq (t : ℝ) : 1 ≤ Real.sqrt (1 + t ^ 2) :=
  Real.one_le_sqrt.2 (by linarith [sq_nonneg t])

private lemma sqrt_one_add_sq_sub_le (x y : ℝ) :
    |Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2)| ≤ |x - y| := by
  have hx : 0 ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_nonneg _
  have hy : 0 ≤ Real.sqrt (1 + y ^ 2) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) ≥ 1 + x * y := by
    by_cases h : 1 + x * y ≤ 0
    · linarith [mul_nonneg hx hy]
    · have hpos : 0 ≤ 1 + x * y := le_of_not_ge h
      rw [ge_iff_le, ← sq_le_sq₀ hpos (mul_nonneg hx hy), mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (x - y)]
  rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity),
    Real.sq_sqrt (show 0 ≤ 1 + y ^ 2 by positivity), hsq]

private lemma strictConvexOn_sqrt_one_add_sq :
    StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2) - 1) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hx : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hy : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hcross : 1 + x * y < Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) := by
    by_cases hneg : 1 + x * y ≤ 0
    · exact hneg.trans_lt (mul_pos hx hy)
    · have hpos : 0 ≤ 1 + x * y := le_of_not_ge hneg
      have hsq : (1 + x * y) ^ 2 < (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hne : x - y ≠ 0 := sub_ne_zero.2 hxy
        nlinarith [sq_pos_iff.2 hne]
      exact (sq_lt_sq₀ hpos (mul_pos hx hy).le).1 hsq
  have hmain : Real.sqrt (1 + (a * x + b * y) ^ 2) <
      a * Real.sqrt (1 + x ^ 2) + b * Real.sqrt (1 + y ^ 2) := by
    have hrhs : 0 ≤ a * Real.sqrt (1 + x ^ 2) + b * Real.sqrt (1 + y ^ 2) := by positivity
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) hrhs, Real.sq_sqrt (by positivity)]
    have hquad : 1 + (a * x + b * y) ^ 2 =
        (a ^ 2 * (1 + x ^ 2) + b ^ 2 * (1 + y ^ 2)) + 2 * a * b * (1 + x * y) := by
      have h1 : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
      nlinarith
    have hlt_mul : 2 * a * b * (1 + x * y) <
        2 * a * b * (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) :=
      mul_lt_mul_of_pos_left hcross (by positivity)
    calc 1 + (a * x + b * y) ^ 2
        = a ^ 2 * (1 + x ^ 2) + b ^ 2 * (1 + y ^ 2) + 2 * a * b * (1 + x * y) := hquad
      _ < a ^ 2 * (1 + x ^ 2) + b ^ 2 * (1 + y ^ 2) +
          2 * a * b * (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) := by linarith
      _ = (a * Real.sqrt (1 + x ^ 2) + b * Real.sqrt (1 + y ^ 2)) ^ 2 := by
          rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          ring
  simp only [smul_eq_mul]
  linarith [show a * (Real.sqrt (1 + x ^ 2) - 1) + b * (Real.sqrt (1 + y ^ 2) - 1) =
    a * Real.sqrt (1 + x ^ 2) + b * Real.sqrt (1 + y ^ 2) - (a + b) by ring]

/-- Smooth pseudo-Huber-type jointly strictly convex and globally `1`-Lipschitz loss on `ℝ × ℝ`:
`l(a, b) = (1/4)(√(1 + (a - b)^2) - 1) + (1/4)(√(1 + a^2) - 1) + (1/4)(√(1 + b^2) - 1)`. -/
def strictHuberRegLoss (a b : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (Real.sqrt (1 + (a - b) ^ 2) - 1) +
    (1 / 4 : ℝ) * (Real.sqrt (1 + a ^ 2) - 1) +
    (1 / 4 : ℝ) * (Real.sqrt (1 + b ^ 2) - 1)

/-- Definitional equation for `strictHuberRegLoss`. -/
theorem strictHuberRegLoss_def (a b : ℝ) :
    strictHuberRegLoss a b =
      (1 / 4 : ℝ) * (Real.sqrt (1 + (a - b) ^ 2) - 1) +
        (1 / 4 : ℝ) * (Real.sqrt (1 + a ^ 2) - 1) +
        (1 / 4 : ℝ) * (Real.sqrt (1 + b ^ 2) - 1) := by rfl

/-- `strictHuberRegLoss` is nonnegative everywhere. -/
theorem strictHuberRegLoss_nonneg (a b : ℝ) : 0 ≤ strictHuberRegLoss a b := by
  rw [strictHuberRegLoss_def]
  linarith [one_le_sqrt_one_add_sq (a - b), one_le_sqrt_one_add_sq a, one_le_sqrt_one_add_sq b]

@[simp] theorem strictHuberRegLoss_zero_zero : strictHuberRegLoss 0 0 = 0 := by
  simp [strictHuberRegLoss_def]

/-- `strictHuberRegLoss` satisfies `IsStrictlyConvexLoss` jointly on `ℝ × ℝ`. -/
theorem isStrictlyConvexLoss_strictHuberRegLoss : IsStrictlyConvexLoss strictHuberRegLoss := by
  refine ⟨strictHuberRegLoss_nonneg, convex_univ, fun p _ q _ hpq a b ha hb hab ↦ ?_⟩
  have hsc := strictConvexOn_sqrt_one_add_sq
  have hconv := hsc.convexOn
  have h1 : Real.sqrt (1 + ((a * p.1 + b * q.1) - (a * p.2 + b * q.2)) ^ 2) - 1 ≤
      a * (Real.sqrt (1 + (p.1 - p.2) ^ 2) - 1) + b * (Real.sqrt (1 + (q.1 - q.2) ^ 2) - 1) := by
    have h := hconv.2 (mem_univ (p.1 - p.2)) (mem_univ (q.1 - q.2)) ha.le hb.le hab
    simp only [smul_eq_mul] at h
    rw [show (a * p.1 + b * q.1) - (a * p.2 + b * q.2) = a * (p.1 - p.2) + b * (q.1 - q.2) by ring]
    exact h
  have h2_le : Real.sqrt (1 + (a * p.1 + b * q.1) ^ 2) - 1 ≤
      a * (Real.sqrt (1 + p.1 ^ 2) - 1) + b * (Real.sqrt (1 + q.1 ^ 2) - 1) := by
    simpa [smul_eq_mul] using hconv.2 (mem_univ p.1) (mem_univ q.1) ha.le hb.le hab
  have h3_le : Real.sqrt (1 + (a * p.2 + b * q.2) ^ 2) - 1 ≤
      a * (Real.sqrt (1 + p.2 ^ 2) - 1) + b * (Real.sqrt (1 + q.2 ^ 2) - 1) := by
    simpa [smul_eq_mul] using hconv.2 (mem_univ p.2) (mem_univ q.2) ha.le hb.le hab
  have hstrict :
      (Real.sqrt (1 + (a * p.1 + b * q.1) ^ 2) - 1) +
        (Real.sqrt (1 + (a * p.2 + b * q.2) ^ 2) - 1) <
      (a * (Real.sqrt (1 + p.1 ^ 2) - 1) + b * (Real.sqrt (1 + q.1 ^ 2) - 1)) +
        (a * (Real.sqrt (1 + p.2 ^ 2) - 1) + b * (Real.sqrt (1 + q.2 ^ 2) - 1)) := by
    by_cases h1eq : p.1 = q.1
    · have h2ne : p.2 ≠ q.2 := fun h2eq ↦ hpq (Prod.ext h1eq h2eq)
      have h3_lt := hsc.2 (mem_univ p.2) (mem_univ q.2) h2ne ha hb hab
      simp only [smul_eq_mul] at h3_lt
      linarith
    · have h2_lt := hsc.2 (mem_univ p.1) (mem_univ q.1) h1eq ha hb hab
      simp only [smul_eq_mul] at h2_lt
      linarith
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    strictHuberRegLoss_def]
  linarith

/-- Product `ℓ₁` Lipschitz estimate for `strictHuberRegLoss`. -/
theorem abs_strictHuberRegLoss_sub_le (a₁ b₁ a₂ b₂ : ℝ) :
    |strictHuberRegLoss a₁ b₁ - strictHuberRegLoss a₂ b₂| ≤
      (1 / 2 : ℝ) * (|a₁ - a₂| + |b₁ - b₂|) := by
  rw [strictHuberRegLoss_def, strictHuberRegLoss_def]
  have h1 := sqrt_one_add_sq_sub_le (a₁ - b₁) (a₂ - b₂)
  have h2 := sqrt_one_add_sq_sub_le a₁ a₂
  have h3 := sqrt_one_add_sq_sub_le b₁ b₂
  have hd : |(a₁ - b₁) - (a₂ - b₂)| ≤ |a₁ - a₂| + |b₁ - b₂| := by
    rw [show (a₁ - b₁) - (a₂ - b₂) = (a₁ - a₂) - (b₁ - b₂) by ring]
    exact abs_sub _ _
  have heq :
      ((1 / 4 : ℝ) * (Real.sqrt (1 + (a₁ - b₁) ^ 2) - 1) +
        (1 / 4 : ℝ) * (Real.sqrt (1 + a₁ ^ 2) - 1) +
        (1 / 4 : ℝ) * (Real.sqrt (1 + b₁ ^ 2) - 1)) -
      ((1 / 4 : ℝ) * (Real.sqrt (1 + (a₂ - b₂) ^ 2) - 1) +
        (1 / 4 : ℝ) * (Real.sqrt (1 + a₂ ^ 2) - 1) +
        (1 / 4 : ℝ) * (Real.sqrt (1 + b₂ ^ 2) - 1)) =
      (1 / 4 : ℝ) * (Real.sqrt (1 + (a₁ - b₁) ^ 2) - Real.sqrt (1 + (a₂ - b₂) ^ 2)) +
        (1 / 4 : ℝ) * (Real.sqrt (1 + a₁ ^ 2) - Real.sqrt (1 + a₂ ^ 2)) +
        (1 / 4 : ℝ) * (Real.sqrt (1 + b₁ ^ 2) - Real.sqrt (1 + b₂ ^ 2)) := by ring
  rw [heq]
  have htri1 := abs_add_le
    ((1 / 4 : ℝ) * (Real.sqrt (1 + (a₁ - b₁) ^ 2) - Real.sqrt (1 + (a₂ - b₂) ^ 2)) +
      (1 / 4 : ℝ) * (Real.sqrt (1 + a₁ ^ 2) - Real.sqrt (1 + a₂ ^ 2)))
    ((1 / 4 : ℝ) * (Real.sqrt (1 + b₁ ^ 2) - Real.sqrt (1 + b₂ ^ 2)))
  have htri2 := abs_add_le
    ((1 / 4 : ℝ) * (Real.sqrt (1 + (a₁ - b₁) ^ 2) - Real.sqrt (1 + (a₂ - b₂) ^ 2)))
    ((1 / 4 : ℝ) * (Real.sqrt (1 + a₁ ^ 2) - Real.sqrt (1 + a₂ ^ 2)))
  simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num)] at htri1 htri2
  linarith [h1, h2, h3, hd, htri1, htri2]

end Setup

/-! ### 2. Kantorovich--Rubinstein Duality, Risk Bounds, and Lipschitz Rescaling -/

section RiskBounds

/-- Extended-real Wasserstein risk bound: when `x ↦ l (hHat x) (h x)` is `1`-Lipschitz,
`|expectedRisk P_X hHat h l - empiricalRisk X (K ∪ B) hHat h l|` is bounded in `ℝ≥0∞` by
`TauCeti.wassersteinEDist 1 P_X (subsetEmpiricalMeasure X (K ∪ B))`. -/
theorem empirical_risk_bound_wasserstein_ennreal {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} [DecidableEq ι] (P_X : Measure E)
    [IsProbabilityMeasure P_X] (hP : TauCeti.HasFiniteMoment 1 P_X) (X : ι → E)
    (K B : Finset ι) (hKB : (K ∪ B).Nonempty) (hHat h : E → ℝ) (l : ℝ → ℝ → ℝ)
    (hG : LipschitzWith 1 (fun x ↦ l (hHat x) (h x))) :
    ENNReal.ofReal |expectedRisk P_X hHat h l - empiricalRisk X (K ∪ B) hHat h l| ≤
      TauCeti.wassersteinEDist 1 P_X (subsetEmpiricalMeasure X (K ∪ B)) := by
  have : IsProbabilityMeasure (subsetEmpiricalMeasure X (K ∪ B)) :=
    isProbabilityMeasure_subsetEmpiricalMeasure X hKB
  have hQ : TauCeti.HasFiniteMoment 1 (subsetEmpiricalMeasure X (K ∪ B)) :=
    hasFiniteMoment_subsetEmpiricalMeasure X hKB 1
  have hG_intP : Integrable (fun x ↦ l (hHat x) (h x)) P_X :=
    hP.integrable_of_lipschitzWith hG
  have hG_intQ : Integrable (fun x ↦ l (hHat x) (h x)) (subsetEmpiricalMeasure X (K ∪ B)) :=
    hQ.integrable_of_lipschitzWith hG
  rw [← expectedRisk_subsetEmpiricalMeasure_eq_empiricalRisk X (K ∪ B) hHat h l
    hG.continuous.stronglyMeasurable, expectedRisk_def, expectedRisk_def]
  have hpos := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hG hG_intP hG_intQ
  have hneg := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hG.neg hG_intP.neg
    hG_intQ.neg
  simp only [Pi.neg_apply, integral_neg] at hneg
  rw [show
      -∫ x, l (hHat x) (h x) ∂P_X -
        -∫ x, l (hHat x) (h x) ∂(subsetEmpiricalMeasure X (K ∪ B)) =
      -(∫ x, l (hHat x) (h x) ∂P_X -
        ∫ x, l (hHat x) (h x) ∂(subsetEmpiricalMeasure X (K ∪ B))) by ring] at hneg
  rcases le_total 0
      (∫ x, l (hHat x) (h x) ∂P_X -
        ∫ x, l (hHat x) (h x) ∂(subsetEmpiricalMeasure X (K ∪ B))) with
    h0 | h0
  · simpa only [abs_of_nonneg h0] using hpos
  · simpa only [abs_of_nonpos h0] using hneg

/-- Real-valued Wasserstein risk bound: for a probability measure `P_X` with finite first moment
and a `1`-Lipschitz composite loss `x ↦ l (hHat x) (h x)`, the `1`-Wasserstein distance between
`P_X` and `subsetEmpiricalMeasure X (K ∪ B)` is finite and bounds
`|expectedRisk P_X hHat h l - empiricalRisk X (K ∪ B) hHat h l|`. -/
theorem empirical_risk_bound_wasserstein {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {ι : Type*} [DecidableEq ι] (P_X : Measure E)
    [IsProbabilityMeasure P_X] (hP : TauCeti.HasFiniteMoment 1 P_X) (X : ι → E)
    (K B : Finset ι) (hKB : (K ∪ B).Nonempty) (hHat h : E → ℝ) (l : ℝ → ℝ → ℝ)
    (hG : LipschitzWith 1 (fun x ↦ l (hHat x) (h x))) :
    TauCeti.wassersteinEDist 1 P_X (subsetEmpiricalMeasure X (K ∪ B)) ≠ ⊤ ∧
      |expectedRisk P_X hHat h l - empiricalRisk X (K ∪ B) hHat h l| ≤
        (TauCeti.wassersteinEDist 1 P_X (subsetEmpiricalMeasure X (K ∪ B))).toReal := by
  have : IsProbabilityMeasure (subsetEmpiricalMeasure X (K ∪ B)) :=
    isProbabilityMeasure_subsetEmpiricalMeasure X hKB
  have hQ : TauCeti.HasFiniteMoment 1 (subsetEmpiricalMeasure X (K ∪ B)) :=
    hasFiniteMoment_subsetEmpiricalMeasure X hKB 1
  have hne : TauCeti.wassersteinEDist 1 P_X (subsetEmpiricalMeasure X (K ∪ B)) ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hP).mp hQ
  refine ⟨hne, (ENNReal.ofReal_le_iff_le_toReal hne).mp ?_⟩
  exact empirical_risk_bound_wasserstein_ennreal P_X hP X K B hKB hHat h l hG

/-- Lipschitz stability of a `1`-Lipschitz predictor `hHat`: if `dist x y ≤ ε`, then
`|hHat x - hHat y| ≤ ε`. -/
theorem lipschitz_robustness {E : Type*} [PseudoMetricSpace E] {hHat : E → ℝ}
    (hhHat : LipschitzWith 1 hHat) {x y : E} {ε : ℝ} (hxy : dist x y ≤ ε) :
    |hHat x - hHat y| ≤ ε := by
  have h := hhHat.dist_le_mul x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
  exact h.trans hxy

/-- Pointwise generalization bound for `1`-Lipschitz `h` and `hHat`: if `|h y - hHat y| ≤ δ` and
`dist x y ≤ ε`, then `|hHat x - h x| ≤ 2 * ε + δ`. -/
theorem lipschitz_overfitting_bound {E : Type*} [PseudoMetricSpace E] {h hHat : E → ℝ}
    (hh : LipschitzWith 1 h) (hhHat : LipschitzWith 1 hHat) {x y : E} {ε δ : ℝ}
    (hxy : dist x y ≤ ε) (hy : |h y - hHat y| ≤ δ) :
    |hHat x - h x| ≤ 2 * ε + δ := by
  have h1 := lipschitz_robustness hhHat hxy
  have h2 := lipschitz_robustness hh hxy
  have hsplit : hHat x - h x = (hHat x - hHat y) + (hHat y - h y) + (h y - h x) := by ring
  rw [hsplit]
  have htri1 := abs_add_le ((hHat x - hHat y) + (hHat y - h y)) (h y - h x)
  have htri2 := abs_add_le (hHat x - hHat y) (hHat y - h y)
  rw [abs_sub_comm (hHat y) (h y)] at htri2
  rw [abs_sub_comm (h y) (h x)] at htri1
  linarith

/-- Composition Lipschitz estimate: if `h` is `λ₁`-Lipschitz, `hHat` is `λ₂`-Lipschitz, and `l`
is `λ`-Lipschitz with respect to the `ℓ₁` product semi-metric on `ℝ × ℝ`, then
`x ↦ l (hHat x) (h x)` is `λ * (λ₁ + λ₂)`-Lipschitz. -/
theorem lipschitzWith_loss_comp {E : Type*} [PseudoMetricSpace E] {h hHat : E → ℝ}
    {l : ℝ → ℝ → ℝ} {lam1 lam2 lam : ℝ≥0} (hh : LipschitzWith lam1 h)
    (hhHat : LipschitzWith lam2 hHat)
    (hl : ∀ a₁ b₁ a₂ b₂ : ℝ, |l a₁ b₁ - l a₂ b₂| ≤ (lam : ℝ) * (|a₁ - a₂| + |b₁ - b₂|)) :
    LipschitzWith (lam * (lam1 + lam2)) (fun x ↦ l (hHat x) (h x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  have h1 : |hHat x - hHat y| ≤ (lam2 : ℝ) * dist x y := by
    simpa [Real.dist_eq] using hhHat.dist_le_mul x y
  have h2 : |h x - h y| ≤ (lam1 : ℝ) * dist x y := by
    simpa [Real.dist_eq] using hh.dist_le_mul x y
  calc |l (hHat x) (h x) - l (hHat y) (h y)|
      ≤ (lam : ℝ) * (|hHat x - hHat y| + |h x - h y|) := hl _ _ _ _
    _ ≤ (lam : ℝ) * ((lam2 : ℝ) * dist x y + (lam1 : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) lam.2
    _ = ((lam * (lam1 + lam2) : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

/-- Rescaled Wasserstein risk bound for `λ₁`-Lipschitz `h`, `λ₂`-Lipschitz `hHat`, and
`λ`-Lipschitz `l`, scaling the `1`-Wasserstein gap by `λ * (λ₁ + λ₂)`. -/
theorem empirical_risk_bound_wasserstein_rescaled {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {ι : Type*} [DecidableEq ι]
    (P_X : Measure E) [IsProbabilityMeasure P_X] (hP : TauCeti.HasFiniteMoment 1 P_X) (X : ι → E)
    (K B : Finset ι) (hKB : (K ∪ B).Nonempty) {hHat h : E → ℝ} {l : ℝ → ℝ → ℝ}
    {lam1 lam2 lam : ℝ≥0} (hh : LipschitzWith lam1 h) (hhHat : LipschitzWith lam2 hHat)
    (hl : ∀ a₁ b₁ a₂ b₂ : ℝ, |l a₁ b₁ - l a₂ b₂| ≤ (lam : ℝ) * (|a₁ - a₂| + |b₁ - b₂|)) :
    |expectedRisk P_X hHat h l - empiricalRisk X (K ∪ B) hHat h l| ≤
      ((lam * (lam1 + lam2) : ℝ≥0) : ℝ) *
        (TauCeti.wassersteinEDist 1 P_X (subsetEmpiricalMeasure X (K ∪ B))).toReal := by
  have hG := lipschitzWith_loss_comp hh hhHat hl
  let c : ℝ≥0 := lam * (lam1 + lam2)
  rcases eq_or_ne c 0 with hc0 | hcne
  · have hc_zero : ∀ x y : E, l (hHat x) (h x) = l (hHat y) (h y) := fun x y ↦ by
      have hd := hG.dist_le_mul x y
      have hc0r : (c : ℝ) = 0 := congrArg NNReal.toReal hc0
      rw [show ((lam * (lam1 + lam2) : ℝ≥0) : ℝ) = (c : ℝ) from rfl, hc0r, zero_mul] at hd
      exact dist_le_zero.1 hd
    obtain ⟨y, -⟩ := (⟨X hKB.choose, trivial⟩ : ∃ _ : E, True)
    have hconst : (fun x ↦ l (hHat x) (h x)) = fun _ ↦ l (hHat y) (h y) :=
      funext fun x ↦ hc_zero x y
    have hE : expectedRisk P_X hHat h l = l (hHat y) (h y) := by
      rw [expectedRisk_def, hconst, integral_const]; simp
    have hEmp : empiricalRisk X (K ∪ B) hHat h l = l (hHat y) (h y) := by
      rw [empiricalRisk_def]
      simp_rw [hc_zero (X _) y]
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hKB.card_pos.ne'), one_mul]
    rw [hE, hEmp, sub_self, abs_zero]
    exact mul_nonneg c.2 ENNReal.toReal_nonneg
  · have hcpos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hcne)
    let Gscaled : E → ℝ := fun x ↦ (c : ℝ)⁻¹ * l (hHat x) (h x)
    have hGscaled : LipschitzWith 1 Gscaled := by
      refine LipschitzWith.mk_one fun x y ↦ ?_
      rw [Real.dist_eq, show Gscaled x - Gscaled y = (c : ℝ)⁻¹ * (l (hHat x) (h x) -
        l (hHat y) (h y)) by dsimp only [Gscaled]; ring, abs_mul,
        abs_of_pos (inv_pos.2 hcpos)]
      have hd := hG.dist_le_mul x y
      rw [Real.dist_eq] at hd
      calc (c : ℝ)⁻¹ * |l (hHat x) (h x) - l (hHat y) (h y)|
          ≤ (c : ℝ)⁻¹ * ((c : ℝ) * dist x y) :=
            mul_le_mul_of_nonneg_left hd (inv_nonneg.2 hcpos.le)
        _ = dist x y := by rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
    have hbd := empirical_risk_bound_wasserstein P_X hP X K B hKB (fun _ ↦ 0) Gscaled
      (fun _ b ↦ b) hGscaled
    have hER : expectedRisk P_X (fun _ ↦ 0) Gscaled (fun _ b ↦ b) =
        (c : ℝ)⁻¹ * expectedRisk P_X hHat h l := by
      simp [expectedRisk_def, Gscaled, integral_const_mul]
    have hEmpR : empiricalRisk X (K ∪ B) (fun _ ↦ 0) Gscaled (fun _ b ↦ b) =
        (c : ℝ)⁻¹ * empiricalRisk X (K ∪ B) hHat h l := by
      simp only [empiricalRisk_def, Gscaled, ← Finset.mul_sum]; ring
    rw [hER, hEmpR, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hcpos)] at hbd
    have hmul := mul_le_mul_of_nonneg_left hbd.2 hcpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at hmul

end RiskBounds

/-! ### 3. Potential Oscillation and Cone Envelope Properties -/

section PotentialGeometry

/-- Two-sided cone bound for any `1`-Lipschitz potential `φ`:
`φ y - dist x y ≤ φ x ≤ φ y + dist x y`. -/
theorem kantorovich_potential_dist_margin {E : Type*} [PseudoMetricSpace E] {φ : E → ℝ}
    (hφ : LipschitzWith 1 φ) (x y : E) :
    φ y - dist x y ≤ φ x ∧ φ x ≤ φ y + dist x y := by
  have hd := hφ.dist_le_mul x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_le] at hd
  exact ⟨by linarith [hd.1], by linarith [hd.2]⟩

/-- Upper cone envelope over a labeled subset `K`: a `1`-Lipschitz potential `φ` bounded above
by `M` on `{X i : i ∈ K}` satisfies `φ x ≤ M + dist x (X i)` for every `i ∈ K`. -/
theorem kantorovich_potential_labeled_envelope {E : Type*} [PseudoMetricSpace E] {ι : Type*}
    (X : ι → E) (K : Finset ι) {φ : E → ℝ} (hφ : LipschitzWith 1 φ) {M : ℝ}
    (hK_bound : ∀ i ∈ K, φ (X i) ≤ M) {x : E} {i : ι} (hi : i ∈ K) :
    φ x ≤ M + dist x (X i) :=
  (kantorovich_potential_dist_margin hφ x (X i)).2.trans (add_le_add (hK_bound i hi) le_rfl)

end PotentialGeometry

end Papers.arxiv_2403_15108

end
