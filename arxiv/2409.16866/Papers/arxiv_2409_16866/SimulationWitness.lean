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

public import Papers.arxiv_2409_16866.OnePointRates
public import Papers.arxiv_2409_16866.TwoPointRates

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Parking-Pricing Non-Vacuity and Timeline Witnesses

This module formalizes the intended-domain dynamic parking-lot pricing model, joint non-vacuity
and Theorem 1 / Theorem 2 instantiations, and the 4-slot out-of-order delayed-feedback schedule
for S. Wang, Z. Wang, S. Hirche, and K. H. Johansson,
*Risk-Averse Learning with Delayed Feedback* (`arXiv:2409.16866v3`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2409.16866».parkingDecisionSet`,
  `Papers.«arxiv-2409.16866».parkingNoiseMeasure`,
  `Papers.«arxiv-2409.16866».parkingTargetOccupancy`,
  `Papers.«arxiv-2409.16866».parkingDelays`,
  `Papers.«arxiv-2409.16866».parkingClamp`,
  `Papers.«arxiv-2409.16866».parkingPricingCost`,
  `Papers.«arxiv-2409.16866».parkingComparator`,
  `Papers.«arxiv-2409.16866».parkingMultiStepComparator`: concrete dynamic parking-lot pricing
  model with uniform demand uncertainty on `[0.9, 1.1]`, bounded periodic feedback delays
  (`dBar = 5` on `T = 20`), step-changing comparator (`P_T = 1 / 3`), and multi-step comparator
  (`P_T = 2`).
- `Papers.«arxiv-2409.16866».parkingPricing_joint_nonvacuity_witness`: unconditional joint
  verification of all geometric, probabilistic, measurability, boundedness, convexity, Lipschitz,
  CVaR regularity, comparator path-length, smoothing-radius, polynomial batch-sampling, and
  out-of-order delayed-feedback hypotheses on the parking-pricing model.
- `Papers.«arxiv-2409.16866».parkingPricing_regret_theorems_witness`: unconditional probabilistic
  instantiation of the one-point and two-point dynamic regret theorems
  (`onePoint_expectedDynamicRegret_le`, `onePoint_dynamicRegret_highProb_le`,
  `theorem_onePoint_lt_one`, `theorem_onePoint_ge_one`, `theorem_onePoint_poly_lt_one`,
  `theorem_onePoint_poly_ge_one`, `twoPoint_expectedDynamicRegret_le`,
  `twoPoint_dynamicRegret_highProb_le`, `theorem_twoPoint_general`,
  `theorem_twoPoint_poly_general`, and `remark_commonRandomSamples`) at confidence `1 - γ = 3 / 4`.
- `Papers.«arxiv-2409.16866».parkingPricing_theorem_twoPoint_witness`: non-degenerate `P_T ≥ 1`
  instantiation of `theorem_twoPoint` and `theorem_twoPoint_poly` using
  `parkingMultiStepComparator` (`P_T = 2`).
- `Papers.«arxiv-2409.16866».fig1_outOfOrder_timeline_witness`: concrete 4-slot out-of-order
  delayed-feedback schedule illustrating non-monotonicity of the virtual-to-real map `μ`.

## Source correspondence

Corresponds to `2prelim.tex`, `3one-point.tex`, and `4simulation.tex` in `arXiv:2409.16866v3`:
- `2prelim.tex:46-120` (`\label{fig:delay illustration}`), `3one-point.tex:154-235`
  (`\label{fig:virtual mapping}`): 4-slot out-of-order arrival and real-to-virtual mapping example.
- `4simulation.tex:4-19`, `53-58` (`\label{eq:desired occupancy step}`): dynamic parking-lot
  pricing model with uniform demand uncertainty on `[0.9, 1.1]`, elasticity `A = -0.15`,
  regularization `ν = 0.001`, risk level `α = 0.5`, and step-changing target occupancy
  `0.65 → 0.70`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16866

open MeasureTheory Filter Set
open scoped Pointwise ENNReal NNReal ProbabilityTheory Topology RealInnerProductSpace

/-! ### 1. Dynamic Parking-Pricing Model and Joint Non-Vacuity Witness -/

section ParkingPricingWitness

private lemma norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simpa using Real.sqrt_sq_eq_abs (x 0)

/-- Centered parking-price decision set `[-2, 2]` in `EuclideanSpace ℝ (Fin 1)` (representing
parking prices `p = z 0 + 3 ∈ [1, 5]` with interior ball radius `r = 2` and diameter `D_x = 4`). -/
def parkingDecisionSet : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2

lemma parkingDecisionSet_def :
    parkingDecisionSet = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 := by rfl

@[simp]
theorem mem_parkingDecisionSet_iff {z : EuclideanSpace ℝ (Fin 1)} :
    z ∈ parkingDecisionSet ↔ ‖z‖ ≤ 2 := by simp [parkingDecisionSet_def]

/-- Continuous uniform demand-uncertainty law on `[0.9, 1.1]`. -/
def parkingNoiseMeasure : Measure ℝ :=
  (5 : ℝ≥0) • Measure.restrict volume (Set.Icc (9 / 10 : ℝ) (11 / 10 : ℝ))

lemma parkingNoiseMeasure_def :
    parkingNoiseMeasure =
      (5 : ℝ≥0) • Measure.restrict volume (Set.Icc (9 / 10 : ℝ) (11 / 10 : ℝ)) := by rfl

/-- Time-varying target parking occupancy schedule (`0.65` on the first half of the `T = 20`
horizon and `0.70` on the second half). -/
def parkingTargetOccupancy (t : ℕ) : ℝ := if t < 10 then 13 / 20 else 7 / 10

lemma parkingTargetOccupancy_def :
    parkingTargetOccupancy = fun t ↦ if t < 10 then (13 / 20 : ℝ) else 7 / 10 := by rfl

@[simp]
theorem parkingTargetOccupancy_apply (t : ℕ) :
    parkingTargetOccupancy t = if t < 10 then 13 / 20 else 7 / 10 := by rfl

/-- Bounded periodic feedback delay schedule in `{0, 1, 2, 3, 4, 5}` (`dBar = 5` on `T = 20`). -/
def parkingDelays (t : Fin 20) : ℕ := t.val % 6

lemma parkingDelays_def : parkingDelays = fun t : Fin 20 ↦ t.val % 6 := by rfl

@[simp]
theorem parkingDelays_apply (t : Fin 20) : parkingDelays t = t.val % 6 := by rfl

/-- Projection of environmental noise onto the support interval `[0.9, 1.1]`. -/
def parkingClamp (ξ : ℝ) : ℝ := max (9 / 10) (min (11 / 10) ξ)

lemma parkingClamp_def : parkingClamp = fun ξ ↦ max (9 / 10 : ℝ) (min (11 / 10) ξ) := by rfl

@[simp]
theorem parkingClamp_apply (ξ : ℝ) : parkingClamp ξ = max (9 / 10) (min (11 / 10) ξ) := by rfl

/-- Regularized quadratic occupancy-tracking loss in centered price coordinates `p = z 0 + 3` with
elasticity `A = -0.15` and regularization `ν = 0.001`. -/
def parkingPricingCost (t : Fin 20) (z : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ) : ℝ :=
  (parkingClamp ξ + (-3 / 20 : ℝ) * (z 0 + 3) - parkingTargetOccupancy t.val) ^ 2 +
    (1 / 2000 : ℝ) * (z 0 + 3) ^ 2

lemma parkingPricingCost_def (t : Fin 20) :
    parkingPricingCost t = fun z ξ ↦
      (parkingClamp ξ + (-3 / 20 : ℝ) * (z 0 + 3) - parkingTargetOccupancy t.val) ^ 2 +
        (1 / 2000 : ℝ) * (z 0 + 3) ^ 2 := by rfl

@[simp]
theorem parkingPricingCost_apply (t : Fin 20) (z : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ) :
    parkingPricingCost t z ξ =
      (parkingClamp ξ + (-3 / 20 : ℝ) * (z 0 + 3) - parkingTargetOccupancy t.val) ^ 2 +
        (1 / 2000 : ℝ) * (z 0 + 3) ^ 2 := by rfl

/-- Step-changing centered price comparator sequence (`z = -2 / 3`, i.e. price `7 / 3`, for
`t < 10`, and `z = -1`, i.e. price `2`, for `t ≥ 10`). -/
def parkingComparator (t : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  if t < 10 then EuclideanSpace.single 0 (-2 / 3 : ℝ) else EuclideanSpace.single 0 (-1 : ℝ)

lemma parkingComparator_def :
    parkingComparator = fun t ↦
      if t < 10 then EuclideanSpace.single 0 (-2 / 3 : ℝ)
      else EuclideanSpace.single 0 (-1 : ℝ) := by rfl

@[simp]
theorem parkingComparator_apply (t : ℕ) :
    parkingComparator t =
      if t < 10 then EuclideanSpace.single 0 (-2 / 3 : ℝ)
      else EuclideanSpace.single 0 (-1 : ℝ) := by rfl

/-- Multi-step centered price comparator sequence (`z = 0` for `t < 7`, `z = -1` for `7 ≤ t < 14`,
and `z = -2` for `14 ≤ t`, corresponding to prices `3 → 2 → 1`) with comparator path length
`P_T = 2 ≥ 1`. -/
def parkingMultiStepComparator (t : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  if t < 7 then 0
  else if t < 14 then EuclideanSpace.single 0 (-1 : ℝ)
  else EuclideanSpace.single 0 (-2 : ℝ)

lemma parkingMultiStepComparator_def :
    parkingMultiStepComparator = fun t ↦
      if t < 7 then 0
      else if t < 14 then EuclideanSpace.single 0 (-1 : ℝ)
      else EuclideanSpace.single 0 (-2 : ℝ) := by rfl

@[simp]
theorem parkingMultiStepComparator_apply (t : ℕ) :
    parkingMultiStepComparator t =
      if t < 7 then 0
      else if t < 14 then EuclideanSpace.single 0 (-1 : ℝ)
      else EuclideanSpace.single 0 (-2 : ℝ) := by rfl

private lemma parkingClamp_mem_Icc (ξ : ℝ) :
    parkingClamp ξ ∈ Set.Icc (9 / 10 : ℝ) (11 / 10 : ℝ) := by
  rw [parkingClamp_apply]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma parkingTargetOccupancy_mem_Icc (t : ℕ) :
    parkingTargetOccupancy t ∈ Set.Icc (13 / 20 : ℝ) (7 / 10 : ℝ) := by
  rw [parkingTargetOccupancy_apply]; split_ifs <;> constructor <;> norm_num

private lemma sq_convex_comb_le {u v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
  have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
        = (a * u ^ 2 + b * v ^ 2) * (a + b) - (a * u + b * v) ^ 2 := by rw [hab, mul_one]
      _ = a * b * (u - v) ^ 2 := by ring
  nlinarith [sq_nonneg (u - v), mul_nonneg ha hb]

private lemma isProbabilityMeasure_parkingNoiseMeasure :
    IsProbabilityMeasure parkingNoiseMeasure := by
  constructor
  rw [parkingNoiseMeasure_def, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
    ENNReal.smul_def, smul_eq_mul, show ((5 : ℝ≥0) : ℝ≥0∞) = 5 by rfl,
    show (11 / 10 : ℝ) - 9 / 10 = 1 / 5 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
    show ENNReal.ofReal (5 : ℝ) = (5 : ℝ≥0∞) by norm_num]
  exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

private lemma twenty_rpow_neg_quarter_le_half : (20 : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 / 2 := by
  have h16 : (2 : ℝ) ≤ (20 : ℝ) ^ (1 / 4 : ℝ) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
            Real.rpow_one]
      _ ≤ (20 : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg (by norm_num)]
  calc ((20 : ℝ) ^ (1 / 4 : ℝ))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h16
    _ = 1 / 2 := by norm_num

private lemma parkingPricing_reg_data :
    Convex ℝ parkingDecisionSet ∧ IsClosed parkingDecisionSet ∧
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 ⊆ parkingDecisionSet ∧
      (∀ x ∈ parkingDecisionSet, ∀ y ∈ parkingDecisionSet, ‖x - y‖ ≤ 4) ∧
      (∀ t : Fin 20, Measurable (Function.uncurry (parkingPricingCost t))) ∧
      (∀ t : Fin 20, ∀ z ∈ parkingDecisionSet, ∀ ξ : ℝ, |parkingPricingCost t z ξ| ≤ 1) ∧
      (∀ t : Fin 20, ∀ ξ : ℝ, ConvexOn ℝ parkingDecisionSet (fun z ↦ parkingPricingCost t z ξ)) ∧
      (∀ t : Fin 20, ∀ ξ : ℝ,
        LipschitzOnWith 1 (fun z ↦ parkingPricingCost t z ξ) parkingDecisionSet) ∧
      (∀ t : ℕ, t < 20 → parkingComparator t ∈ parkingDecisionSet) ∧
      comparatorPathLength 20 parkingComparator = 1 / 3 ∧
      (20 : ℝ) ^ (-1 / 4 : ℝ) *
        Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingComparator) < 2 ∧
      (∀ t : Fin 20, 0 < polySamplingSchedule 1 1 20 t) ∧
      (∑ t : Fin 20, 1 / Real.sqrt (polySamplingSchedule 1 1 20 t : ℝ) ≤
        2 * (20 : ℝ) ^ (1 - (1 : ℝ) / 2)) ∧
      (∀ t : Fin 20, parkingDelays t ≤ 5) := by
  have hX_conv : Convex ℝ parkingDecisionSet := convex_closedBall 0 2
  have hX_cl : IsClosed parkingDecisionSet := Metric.isClosed_closedBall
  have hX_diam : ∀ x ∈ parkingDecisionSet, ∀ y ∈ parkingDecisionSet, ‖x - y‖ ≤ 4 := by
    intro x hx y hy; rw [mem_parkingDecisionSet_iff] at hx hy
    exact (norm_sub_le x y).trans (by linarith)
  have hmeas : ∀ t : Fin 20, Measurable (Function.uncurry (parkingPricingCost t)) := fun t ↦ by
    have hclamp : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ parkingClamp p.2) :=
      continuous_const.max (continuous_const.min continuous_snd)
    have hcont : Continuous (Function.uncurry (parkingPricingCost t)) := by
      change Continuous fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        (parkingClamp p.2 + (-3 / 20 : ℝ) * (p.1 0 + 3) - parkingTargetOccupancy t.val) ^ 2 +
          (1 / 2000 : ℝ) * (p.1 0 + 3) ^ 2
      fun_prop
    exact hcont.measurable
  have hres_abs : ∀ (t : Fin 20) {z : EuclideanSpace ℝ (Fin 1)}, z ∈ parkingDecisionSet →
      ∀ ξ : ℝ, |parkingClamp ξ + (-3 / 20 : ℝ) * (z 0 + 3) - parkingTargetOccupancy t.val| ≤
        11 / 20 := fun t z hz ξ ↦ by
    rw [mem_parkingDecisionSet_iff, norm_fin_one, abs_le] at hz
    have hcl := parkingClamp_mem_Icc ξ
    have hrd := parkingTargetOccupancy_mem_Icc t.val
    exact abs_le.mpr ⟨by linarith [hcl.1, hrd.2, hz.2], by linarith [hcl.2, hrd.1, hz.1]⟩
  have hbdd : ∀ t : Fin 20, ∀ z ∈ parkingDecisionSet, ∀ ξ : ℝ, |parkingPricingCost t z ξ| ≤ 1 := by
    intro t z hz ξ
    have hq := hres_abs t hz ξ
    rw [mem_parkingDecisionSet_iff, norm_fin_one, abs_le] at hz
    have hp : |z 0 + 3| ≤ 5 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hq_sq : (parkingClamp ξ + (-3 / 20 : ℝ) * (z 0 + 3) -
        parkingTargetOccupancy t.val) ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by
      rw [sq_le_sq, abs_of_pos (by norm_num : (0 : ℝ) < 11 / 20)]; exact hq
    have hp_sq : (z 0 + 3) ^ 2 ≤ (5 : ℝ) ^ 2 := by
      rw [sq_le_sq, abs_of_pos (by norm_num : (0 : ℝ) < 5)]; exact hp
    rw [parkingPricingCost_apply, abs_of_nonneg (by positivity)]; linarith
  have hcost_conv : ∀ t : Fin 20, ∀ ξ : ℝ,
      ConvexOn ℝ parkingDecisionSet (fun z ↦ parkingPricingCost t z ξ) := fun t ξ ↦ by
    refine ⟨hX_conv, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    simp only [parkingPricingCost_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    set q₁ := parkingClamp ξ + (-3 / 20 : ℝ) * (z₁ 0 + 3) - parkingTargetOccupancy t.val
    set q₂ := parkingClamp ξ + (-3 / 20 : ℝ) * (z₂ 0 + 3) - parkingTargetOccupancy t.val
    have hq_aff : parkingClamp ξ + (-3 / 20 : ℝ) * (a * z₁ 0 + b * z₂ 0 + 3) -
        parkingTargetOccupancy t.val = a * q₁ + b * q₂ := by
      calc parkingClamp ξ + (-3 / 20 : ℝ) * (a * z₁ 0 + b * z₂ 0 + 3) -
            parkingTargetOccupancy t.val
          = (parkingClamp ξ - 9 / 20 - parkingTargetOccupancy t.val) * (a + b) +
              (-3 / 20 : ℝ) * (a * z₁ 0 + b * z₂ 0) := by rw [hab]; ring
        _ = a * q₁ + b * q₂ := by simp only [q₁, q₂]; ring
    have hp_aff : a * z₁ 0 + b * z₂ 0 + 3 = a * (z₁ 0 + 3) + b * (z₂ 0 + 3) := by
      linear_combination 3 * hab.symm
    rw [hq_aff, hp_aff]
    linarith [sq_convex_comb_le (u := q₁) (v := q₂) ha hb hab,
      sq_convex_comb_le (u := z₁ 0 + 3) (v := z₂ 0 + 3) ha hb hab]
  have hcost_lip : ∀ t : Fin 20, ∀ ξ : ℝ,
      LipschitzOnWith 1 (fun z ↦ parkingPricingCost t z ξ) parkingDecisionSet := fun t ξ ↦ by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, norm_fin_one, NNReal.coe_one, one_mul, PiLp.sub_apply]
    have hq₁ := abs_le.mp (hres_abs t hz₁ ξ)
    have hq₂ := abs_le.mp (hres_abs t hz₂ ξ)
    rw [mem_parkingDecisionSet_iff, norm_fin_one, abs_le] at hz₁ hz₂
    set q₁ := parkingClamp ξ + (-3 / 20 : ℝ) * (z₁ 0 + 3) - parkingTargetOccupancy t.val
    set q₂ := parkingClamp ξ + (-3 / 20 : ℝ) * (z₂ 0 + 3) - parkingTargetOccupancy t.val
    have hdiff : parkingPricingCost t z₁ ξ - parkingPricingCost t z₂ ξ =
        (-(3 / 20 : ℝ) * (q₁ + q₂) + (1 / 2000 : ℝ) * ((z₁ 0 + 3) + (z₂ 0 + 3))) *
          (z₁ 0 - z₂ 0) := by simp only [parkingPricingCost_apply, q₁, q₂]; ring
    have hslope : |-(3 / 20 : ℝ) * (q₁ + q₂) + (1 / 2000 : ℝ) * ((z₁ 0 + 3) + (z₂ 0 + 3))| ≤
        1 := abs_le.mpr ⟨by linarith [hq₁.2, hq₂.2, hz₁.1, hz₂.1],
          by linarith [hq₁.1, hq₂.1, hz₁.2, hz₂.2]⟩
    rw [hdiff, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hslope
  have hcomp_mem : ∀ t : ℕ, t < 20 → parkingComparator t ∈ parkingDecisionSet := fun t _ ↦ by
    rw [mem_parkingDecisionSet_iff, parkingComparator_apply]
    split_ifs <;> (rw [norm_fin_one]; norm_num)
  have hpath : comparatorPathLength 20 parkingComparator = 1 / 3 := by
    rw [comparatorPathLength_apply]
    have hterm : ∀ k ∈ Finset.range 19,
        ‖parkingComparator (k + 1) - parkingComparator k‖ =
          if 9 = k then (1 / 3 : ℝ) else 0 := fun k _ ↦ by
      split_ifs with hk9
      · subst hk9
        rw [parkingComparator_apply, parkingComparator_apply, norm_fin_one]; norm_num
      · by_cases hlt : k < 9
        · simp [parkingComparator_apply, show k < 10 by omega, show k + 1 < 10 by omega]
        · simp [parkingComparator_apply, show ¬ (k < 10) by omega, show ¬ (k + 1 < 10) by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq,
      ite_eq_left_iff.mpr fun h ↦ absurd (by simp : 9 ∈ Finset.range 19) h]
  have hδ_lt : (20 : ℝ) ^ (-1 / 4 : ℝ) *
      Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingComparator) < 2 := by
    rw [hpath]
    have hrpow_le : (20 : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have hsqrt_lt : Real.sqrt (1 + (5 : ℝ) * (1 / 3 : ℝ)) < 2 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    exact (mul_le_mul_of_nonneg_right hrpow_le (Real.sqrt_nonneg _)).trans_lt (by linarith)
  have hm_sum : ∑ t : Fin 20, 1 / Real.sqrt (polySamplingSchedule 1 1 20 t : ℝ) ≤
      2 * (20 : ℝ) ^ (1 - (1 : ℝ) / 2) := by
    refine (sum_inv_sqrt_polySamplingSchedule_le (b := 1) (a := 1)
      zero_lt_one zero_le_one (by norm_num) 20).trans_eq ?_
    rw [Real.sqrt_one]; norm_num
  exact ⟨hX_conv, hX_cl, Subset.rfl, hX_diam, hmeas, hbdd, hcost_conv, hcost_lip, hcomp_mem, hpath,
    hδ_lt, fun t ↦ polySamplingSchedule_pos zero_lt_one 1 t, hm_sum,
    fun t ↦ Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))⟩

/-- **Intended-domain joint non-vacuity witness for dynamic parking-lot pricing.**
Simultaneously verifies on a single concrete model all geometric, probabilistic, measurability,
uniform boundedness, convexity, Lipschitz, CVaR regularity, comparator path-length, smoothing
radius (`δ < r`), polynomial batch-sampling, and out-of-order delayed-feedback hypotheses of
`arXiv:2409.16866v3`. -/
theorem parkingPricing_joint_nonvacuity_witness :
    Convex ℝ parkingDecisionSet ∧ IsClosed parkingDecisionSet ∧
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 ⊆ parkingDecisionSet ∧
      (∀ x ∈ parkingDecisionSet, ∀ y ∈ parkingDecisionSet, ‖x - y‖ ≤ 4) ∧
      IsProbabilityMeasure parkingNoiseMeasure ∧ NullSingletonClass parkingNoiseMeasure ∧
      (∀ t : Fin 20, ∀ z : EuclideanSpace ℝ (Fin 1),
        (fun ξ ↦ parkingPricingCost t z ξ) =ᵐ[parkingNoiseMeasure]
          fun ξ ↦ (ξ + (-3 / 20 : ℝ) * (z 0 + 3) - parkingTargetOccupancy t.val) ^ 2 +
            (1 / 2000 : ℝ) * (z 0 + 3) ^ 2) ∧
      (∀ t : Fin 20, Measurable (Function.uncurry (parkingPricingCost t))) ∧
      (∀ t : Fin 20, ∀ z ∈ parkingDecisionSet, ∀ ξ : ℝ, |parkingPricingCost t z ξ| ≤ 1) ∧
      (∀ t : Fin 20, ∀ ξ : ℝ, ConvexOn ℝ parkingDecisionSet (fun z ↦ parkingPricingCost t z ξ)) ∧
      (∀ t : Fin 20, ∀ ξ : ℝ,
        LipschitzOnWith 1 (fun z ↦ parkingPricingCost t z ξ) parkingDecisionSet) ∧
      (∀ t : Fin 20,
        ConvexOn ℝ parkingDecisionSet
          (cvarCost parkingNoiseMeasure (1 / 2) (parkingPricingCost t)) ∧
        LipschitzOnWith 1
          (cvarCost parkingNoiseMeasure (1 / 2) (parkingPricingCost t)) parkingDecisionSet) ∧
      (∀ t : ℕ, t < 20 → parkingComparator t ∈ parkingDecisionSet) ∧
      comparatorPathLength 20 parkingComparator = 1 / 3 ∧
      0 < comparatorPathLength 20 parkingComparator ∧
      1 ≤ (5 : ℝ) * comparatorPathLength 20 parkingComparator ∧
      (20 : ℝ) ^ (-1 / 4 : ℝ) *
        Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingComparator) < 2 ∧
      (∀ t : Fin 20, 0 < polySamplingSchedule 1 1 20 t) ∧
      (∑ t : Fin 20, 1 / Real.sqrt (polySamplingSchedule 1 1 20 t : ℝ) ≤
        2 * (20 : ℝ) ^ (1 - (1 : ℝ) / 2)) ∧
      (∀ t : Fin 20, parkingDelays t ≤ 5) ∧ 3 * 5 ≤ 20 ∧
      ¬ Monotone (fun τ : Fin (totalArrivals parkingDelays) ↦
        (virtualToReal parkingDelays τ).val) := by
  obtain ⟨hX_conv, hX_cl, hball, hX_diam, hmeas, hbdd, hcost_conv, hcost_lip, hcomp_mem, hpath,
    hδ_lt, hm_pos, hm_sum, hd_le⟩ := parkingPricing_reg_data
  have hP_prob : IsProbabilityMeasure parkingNoiseMeasure :=
    isProbabilityMeasure_parkingNoiseMeasure
  have hP_noAtoms : NullSingletonClass parkingNoiseMeasure := ⟨fun x ↦ by
    rw [parkingNoiseMeasure_def, smul_apply, Measure.restrict_apply (measurableSet_singleton x),
      ENNReal.smul_def, smul_eq_mul]
    rw [measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]⟩
  have hP_ae_cost : ∀ t : Fin 20, ∀ z : EuclideanSpace ℝ (Fin 1),
      (fun ξ ↦ parkingPricingCost t z ξ) =ᵐ[parkingNoiseMeasure]
        fun ξ ↦ (ξ + (-3 / 20 : ℝ) * (z 0 + 3) - parkingTargetOccupancy t.val) ^ 2 +
          (1 / 2000 : ℝ) * (z 0 + 3) ^ 2 := fun t z ↦ by
    have hae_mem : ∀ᵐ ξ ∂parkingNoiseMeasure, ξ ∈ Set.Icc (9 / 10 : ℝ) (11 / 10 : ℝ) := by
      have hempty : {ξ : ℝ | ¬ ξ ∈ Set.Icc (9 / 10 : ℝ) (11 / 10 : ℝ)} ∩
          Set.Icc (9 / 10 : ℝ) (11 / 10 : ℝ) = ∅ := by ext; simp
      rw [ae_iff, parkingNoiseMeasure_def, smul_apply, Measure.restrict_apply' measurableSet_Icc,
        hempty, measure_empty, smul_zero]
    filter_upwards [hae_mem] with ξ hξ
    rw [parkingPricingCost_apply, parkingClamp_apply, min_eq_right hξ.2, max_eq_right hξ.1]
  have hcvar_reg : ∀ t : Fin 20,
      ConvexOn ℝ parkingDecisionSet
        (cvarCost parkingNoiseMeasure (1 / 2) (parkingPricingCost t)) ∧
      LipschitzOnWith 1
        (cvarCost parkingNoiseMeasure (1 / 2) (parkingPricingCost t)) parkingDecisionSet := by
    intro t
    have hα : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
    have hint : ∀ z ∈ parkingDecisionSet,
        Integrable (parkingPricingCost t z) parkingNoiseMeasure := fun z hz ↦
      Integrable.of_bound
        ((hmeas t).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ξ ↦ by simpa [Real.norm_eq_abs] using hbdd t z hz ξ)
    exact ⟨convexOn_cvarCost hX_conv hα hint (Filter.Eventually.of_forall (hcost_conv t)),
      lipschitzOnWith_cvarCost hα hint (Filter.Eventually.of_forall (hcost_lip t))⟩
  have hnot_mono : ¬ Monotone (fun τ : Fin (totalArrivals parkingDelays) ↦
      (virtualToReal parkingDelays τ).val) := by
    intro hmono
    let s₅ : Fin 20 := ⟨5, by omega⟩
    let s₆ : Fin 20 := ⟨6, by omega⟩
    obtain ⟨τ₅, hτ₅⟩ := (range_virtualToReal_eq parkingDelays).ge
      (show s₅ ∈ {s : Fin 20 | s.val + parkingDelays s < 20} by simp [s₅, parkingDelays])
    obtain ⟨τ₆, hτ₆⟩ := (range_virtualToReal_eq parkingDelays).ge
      (show s₆ ∈ {s : Fin 20 | s.val + parkingDelays s < 20} by simp [s₆, parkingDelays])
    have hlt : τ₆ < τ₅ := (virtualToReal_lt_iff parkingDelays τ₆ τ₅).mpr
      (Or.inl (by rw [hτ₆, hτ₅]; simp [s₅, s₆, parkingDelays]))
    have hle : (virtualToReal parkingDelays τ₆).val ≤ (virtualToReal parkingDelays τ₅).val :=
      hmono hlt.le
    rw [hτ₆, hτ₅] at hle; exact absurd hle (by decide)
  exact ⟨hX_conv, hX_cl, hball, hX_diam, hP_prob, hP_noAtoms, hP_ae_cost, hmeas, hbdd,
    hcost_conv, hcost_lip, hcvar_reg, hcomp_mem, hpath, by linarith, by linarith, hδ_lt,
    hm_pos, hm_sum, hd_le, by omega, hnot_mono⟩

private lemma iIndepFun_eval_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)] :
    ProbabilityTheory.iIndepFun (fun i (x : ∀ j, α j) ↦ x i) (Measure.pi ν) := by
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    fun i ↦ (measurable_pi_apply i).aemeasurable]
  have hid : (fun (x : ∀ j, α j) (i : ι) ↦ x i) = id := rfl
  rw [hid, Measure.map_id]
  exact congrArg Measure.pi (funext fun i ↦ (measurePreserving_eval ν i).map_eq.symm)

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ProbabilityTheory.IndepFun Prod.fst Prod.snd (μ.prod ν) := by
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    measurable_fst.aemeasurable measurable_snd.aemeasurable]
  have hid : (fun p : α × β ↦ (p.1, p.2)) = id := rfl
  rw [hid, Measure.map_id, Measure.map_fst_prod, Measure.map_snd_prod,
    measure_univ, measure_univ, one_smul, one_smul]

private lemma indepFun_of_map {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {g : Ω → Ω'} (hg : Measurable g) (hmap : μ.map g = μ')
    {f₁ : Ω' → α} {f₂ : Ω' → β} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (h : ProbabilityTheory.IndepFun f₁ f₂ μ') :
    ProbabilityTheory.IndepFun (fun ω ↦ f₁ (g ω)) (fun ω ↦ f₂ (g ω)) μ := by
  change ProbabilityTheory.IndepFun (f₁ ∘ g) (f₂ ∘ g) μ
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (hf₁.comp hg).aemeasurable (hf₂.comp hg).aemeasurable]
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    hf₁.aemeasurable hf₂.aemeasurable] at h
  have h12 : μ.map (f₁ ∘ g) = μ'.map f₁ := by
    rw [← hmap]; exact (Measure.map_map hf₁ hg).symm
  have h22 : μ.map (f₂ ∘ g) = μ'.map f₂ := by
    rw [← hmap]; exact (Measure.map_map hf₂ hg).symm
  have hprod : μ.map (fun ω ↦ ((f₁ ∘ g) ω, (f₂ ∘ g) ω)) = μ'.map (fun x ↦ (f₁ x, f₂ x)) := by
    rw [← hmap]; exact (Measure.map_map (hf₁.prodMk hf₂) hg).symm
  rw [hprod, h12, h22, h]

private lemma iIndepFun_of_map {Ω Ω' ι : Type*} [Finite ι] {α : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (α i)]
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {g : Ω → Ω'} (hg : Measurable g) (hmap : μ.map g = μ')
    {f : ∀ i, Ω' → α i} (hf : ∀ i, Measurable (f i)) (h : ProbabilityTheory.iIndepFun f μ') :
    ProbabilityTheory.iIndepFun (fun i ω ↦ f i (g ω)) μ := by
  have := Fintype.ofFinite ι
  change ProbabilityTheory.iIndepFun (fun i ↦ f i ∘ g) μ
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    fun i ↦ ((hf i).comp hg).aemeasurable]
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    fun i ↦ (hf i).aemeasurable] at h
  have hpi : μ.map (fun ω i ↦ (f i ∘ g) ω) = μ'.map (fun x i ↦ f i x) := by
    rw [← hmap]; exact (Measure.map_map (measurable_pi_iff.mpr hf) hg).symm
  have hi (i : ι) : μ'.map (f i) = μ.map (f i ∘ g) := by
    rw [← hmap]; exact Measure.map_map (hf i) hg
  rw [hpi, h]
  exact congrArg Measure.pi (funext hi)

private lemma onePointProdMeasure_laws_and_indep {d T : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P] (m : Fin T → ℕ) :
    let μ := onePointProdMeasure (d := d) P m
    (∀ t, Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦ (ω t).1)) ∧
    (∀ t i, Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦ (ω t).2 i)) ∧
    (∀ t, μ.map (fun ω : OnePointSampleSpace d T Ξ m ↦ (ω t).1) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ∧
    (∀ t i, μ.map (fun ω : OnePointSampleSpace d T Ξ m ↦ (ω t).2 i) = P) ∧
    ProbabilityTheory.iIndepFun
      (fun t (ω : OnePointSampleSpace d T Ξ m) ↦ ((ω t).1, fun i ↦ (ω t).2 i)) μ ∧
    (∀ t, ProbabilityTheory.IndepFun (fun ω : OnePointSampleSpace d T Ξ m ↦ (ω t).1)
      (fun ω i ↦ (ω t).2 i) μ) ∧
    (∀ t, ProbabilityTheory.iIndepFun
      (fun i (ω : OnePointSampleSpace d T Ξ m) ↦ (ω t).2 i) μ) := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  let μS := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let μB : ∀ t : Fin T, Measure (Fin (m t) → Ξ) := fun t ↦ Measure.pi fun _ : Fin (m t) ↦ P
  let νSlot : ∀ t : Fin T, Measure (OnePointSlotSpace d Ξ (m t)) :=
    fun t ↦ μS.prod (μB t)
  have _ (t : Fin T) : IsProbabilityMeasure (μB t) := by dsimp [μB]; infer_instance
  have _ (t : Fin T) : IsProbabilityMeasure (νSlot t) := by dsimp [νSlot]; infer_instance
  dsimp only
  rw [onePointProdMeasure_def]
  change (∀ t, Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦ (ω t).1)) ∧
    (∀ t i, Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦ (ω t).2 i)) ∧
    (∀ t, (Measure.pi νSlot).map (fun ω ↦ (ω t).1) = μS) ∧
    (∀ t i, (Measure.pi νSlot).map (fun ω ↦ (ω t).2 i) = P) ∧
    ProbabilityTheory.iIndepFun (fun t ω ↦ ((ω t).1, fun i ↦ (ω t).2 i)) (Measure.pi νSlot) ∧
    (∀ t, ProbabilityTheory.IndepFun (fun ω ↦ (ω t).1) (fun ω i ↦ (ω t).2 i)
      (Measure.pi νSlot)) ∧
    (∀ t, ProbabilityTheory.iIndepFun (fun i ω ↦ (ω t).2 i) (Measure.pi νSlot))
  have hu_meas : ∀ t, Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦ (ω t).1) :=
    fun t ↦ measurable_fst.comp (measurable_pi_apply t)
  have hξ_meas : ∀ t i, Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦ (ω t).2 i) :=
    fun t i ↦ (measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply t))
  have hslot_map (t : Fin T) : (Measure.pi νSlot).map (fun ω ↦ ω t) = νSlot t :=
    (measurePreserving_eval νSlot t).map_eq
  have hsnd_map (t : Fin T) : (Measure.pi νSlot).map (fun ω ↦ (ω t).2) = μB t := by
    calc (Measure.pi νSlot).map (fun ω ↦ (ω t).2)
        = ((Measure.pi νSlot).map (fun ω ↦ ω t)).map Prod.snd :=
          (Measure.map_map measurable_snd (measurable_pi_apply t)).symm
      _ = (νSlot t).map Prod.snd := by rw [hslot_map t]
      _ = μB t := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  refine ⟨hu_meas, hξ_meas, fun t ↦ ?_, fun t i ↦ ?_, iIndepFun_eval_pi νSlot, fun t ↦ ?_,
    fun t ↦ ?_⟩
  · calc (Measure.pi νSlot).map (fun ω ↦ (ω t).1)
        = ((Measure.pi νSlot).map (fun ω ↦ ω t)).map Prod.fst :=
          (Measure.map_map measurable_fst (measurable_pi_apply t)).symm
      _ = (νSlot t).map Prod.fst := by rw [hslot_map t]
      _ = μS := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  · calc (Measure.pi νSlot).map (fun ω ↦ (ω t).2 i)
        = ((Measure.pi νSlot).map (fun ω ↦ (ω t).2)).map (fun b ↦ b i) :=
          (Measure.map_map (measurable_pi_apply i)
            (measurable_snd.comp (measurable_pi_apply t))).symm
      _ = (μB t).map (fun b ↦ b i) := by rw [hsnd_map t]
      _ = P := (measurePreserving_eval (fun _ : Fin (m t) ↦ P) i).map_eq
  · exact indepFun_of_map (measurable_pi_apply t) (hslot_map t) measurable_fst measurable_snd
      (indepFun_fst_snd_prod μS (μB t))
  · exact iIndepFun_of_map (measurable_snd.comp (measurable_pi_apply t)) (hsnd_map t)
      measurable_pi_apply (iIndepFun_eval_pi (fun _ : Fin (m t) ↦ P))

private lemma twoPointProductMeasure_laws_and_indep {d T : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P] (m : Fin T → ℕ) :
    let μ := twoPointProductMeasure d P m
    (∀ t, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦ (w t).1)) ∧
    (∀ t, μ.map (fun w : twoPointSampleSpace d T Ξ m ↦ (w t).1) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ∧
    (∀ t i, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦ (w t).2.1 i)) ∧
    (∀ t i, μ.map (fun w : twoPointSampleSpace d T Ξ m ↦ (w t).2.1 i) = P) ∧
    (∀ t, ProbabilityTheory.iIndepFun
      (fun i (w : twoPointSampleSpace d T Ξ m) ↦ (w t).2.1 i) μ) ∧
    (∀ t i, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦ (w t).2.2 i)) ∧
    (∀ t i, μ.map (fun w : twoPointSampleSpace d T Ξ m ↦ (w t).2.2 i) = P) ∧
    (∀ t, ProbabilityTheory.iIndepFun
      (fun i (w : twoPointSampleSpace d T Ξ m) ↦ (w t).2.2 i) μ) ∧
    (∀ t, ProbabilityTheory.IndepFun (fun w : twoPointSampleSpace d T Ξ m ↦ (w t).2.1)
      (fun w ↦ (w t).2.2) μ) ∧
    (∀ t, ProbabilityTheory.IndepFun (fun w : twoPointSampleSpace d T Ξ m ↦ (w t).1)
      (fun w ↦ ((w t).2.1, (w t).2.2)) μ) ∧
    ProbabilityTheory.iIndepFun
      (fun t (w : twoPointSampleSpace d T Ξ m) ↦ ((w t).1, ((w t).2.1, (w t).2.2))) μ := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  let μS := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let μB : ∀ t : Fin T, Measure (Fin (m t) → Ξ) := fun t ↦ Measure.pi fun _ : Fin (m t) ↦ P
  let νSlot : ∀ t : Fin T, Measure (twoPointSlotSpace d Ξ (m t)) :=
    fun t ↦ μS.prod ((μB t).prod (μB t))
  have _ (t : Fin T) : IsProbabilityMeasure (μB t) := by dsimp [μB]; infer_instance
  have _ (t : Fin T) : IsProbabilityMeasure (νSlot t) := by dsimp [νSlot]; infer_instance
  dsimp only
  rw [twoPointProductMeasure_def]
  change (∀ t, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦ (w t).1)) ∧
    (∀ t, (Measure.pi νSlot).map (fun w ↦ (w t).1) = μS) ∧
    (∀ t i, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦ (w t).2.1 i)) ∧
    (∀ t i, (Measure.pi νSlot).map (fun w ↦ (w t).2.1 i) = P) ∧
    (∀ t, ProbabilityTheory.iIndepFun (fun i w ↦ (w t).2.1 i) (Measure.pi νSlot)) ∧
    (∀ t i, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦ (w t).2.2 i)) ∧
    (∀ t i, (Measure.pi νSlot).map (fun w ↦ (w t).2.2 i) = P) ∧
    (∀ t, ProbabilityTheory.iIndepFun (fun i w ↦ (w t).2.2 i) (Measure.pi νSlot)) ∧
    (∀ t, ProbabilityTheory.IndepFun (fun w ↦ (w t).2.1) (fun w ↦ (w t).2.2)
      (Measure.pi νSlot)) ∧
    (∀ t, ProbabilityTheory.IndepFun (fun w ↦ (w t).1) (fun w ↦ ((w t).2.1, (w t).2.2))
      (Measure.pi νSlot)) ∧
    ProbabilityTheory.iIndepFun (fun t w ↦ ((w t).1, ((w t).2.1, (w t).2.2))) (Measure.pi νSlot)
  have hu_meas : ∀ t, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦ (w t).1) :=
    fun t ↦ measurable_fst.comp (measurable_pi_apply t)
  have hξ₁_meas : ∀ t i, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦ (w t).2.1 i) :=
    fun t i ↦ (measurable_pi_apply i).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply t)))
  have hξ₂_meas : ∀ t i, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦ (w t).2.2 i) :=
    fun t i ↦ (measurable_pi_apply i).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply t)))
  have hslot_map (t : Fin T) : (Measure.pi νSlot).map (fun w ↦ w t) = νSlot t :=
    (measurePreserving_eval νSlot t).map_eq
  have hsnd_map (t : Fin T) :
      (Measure.pi νSlot).map (fun w ↦ (w t).2) = (μB t).prod (μB t) := by
    calc (Measure.pi νSlot).map (fun w ↦ (w t).2)
        = ((Measure.pi νSlot).map (fun w ↦ w t)).map Prod.snd :=
          (Measure.map_map measurable_snd (measurable_pi_apply t)).symm
      _ = (νSlot t).map Prod.snd := by rw [hslot_map t]
      _ = (μB t).prod (μB t) := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  have h1_map (t : Fin T) : (Measure.pi νSlot).map (fun w ↦ (w t).2.1) = μB t := by
    calc (Measure.pi νSlot).map (fun w ↦ (w t).2.1)
        = ((Measure.pi νSlot).map (fun w ↦ (w t).2)).map Prod.fst :=
          (Measure.map_map measurable_fst (measurable_snd.comp (measurable_pi_apply t))).symm
      _ = ((μB t).prod (μB t)).map Prod.fst := by rw [hsnd_map t]
      _ = μB t := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h2_map (t : Fin T) : (Measure.pi νSlot).map (fun w ↦ (w t).2.2) = μB t := by
    calc (Measure.pi νSlot).map (fun w ↦ (w t).2.2)
        = ((Measure.pi νSlot).map (fun w ↦ (w t).2)).map Prod.snd :=
          (Measure.map_map measurable_snd (measurable_snd.comp (measurable_pi_apply t))).symm
      _ = ((μB t).prod (μB t)).map Prod.snd := by rw [hsnd_map t]
      _ = μB t := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  refine ⟨hu_meas, fun t ↦ ?_, hξ₁_meas, fun t i ↦ ?_, fun t ↦ ?_,
    hξ₂_meas, fun t i ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, iIndepFun_eval_pi νSlot⟩
  · calc (Measure.pi νSlot).map (fun w ↦ (w t).1)
        = ((Measure.pi νSlot).map (fun w ↦ w t)).map Prod.fst :=
          (Measure.map_map measurable_fst (measurable_pi_apply t)).symm
      _ = (νSlot t).map Prod.fst := by rw [hslot_map t]
      _ = μS := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  · calc (Measure.pi νSlot).map (fun w ↦ (w t).2.1 i)
        = ((Measure.pi νSlot).map (fun w ↦ (w t).2.1)).map (fun b ↦ b i) :=
          (Measure.map_map (measurable_pi_apply i)
            (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply t)))).symm
      _ = (μB t).map (fun b ↦ b i) := by rw [h1_map t]
      _ = P := (measurePreserving_eval (fun _ : Fin (m t) ↦ P) i).map_eq
  · exact iIndepFun_of_map (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply t)))
      (h1_map t) measurable_pi_apply (iIndepFun_eval_pi (fun _ : Fin (m t) ↦ P))
  · calc (Measure.pi νSlot).map (fun w ↦ (w t).2.2 i)
        = ((Measure.pi νSlot).map (fun w ↦ (w t).2.2)).map (fun b ↦ b i) :=
          (Measure.map_map (measurable_pi_apply i)
            (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply t)))).symm
      _ = (μB t).map (fun b ↦ b i) := by rw [h2_map t]
      _ = P := (measurePreserving_eval (fun _ : Fin (m t) ↦ P) i).map_eq
  · exact iIndepFun_of_map (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply t)))
      (h2_map t) measurable_pi_apply (iIndepFun_eval_pi (fun _ : Fin (m t) ↦ P))
  · exact indepFun_of_map (measurable_snd.comp (measurable_pi_apply t)) (hsnd_map t)
      measurable_fst measurable_snd (indepFun_fst_snd_prod (μB t) (μB t))
  · exact indepFun_of_map (measurable_pi_apply t) (hslot_map t) measurable_fst measurable_snd
      (indepFun_fst_snd_prod μS ((μB t).prod (μB t)))

/-- **Probabilistic instantiation of Theorems 1 and 2 on dynamic parking-lot pricing.**
Constructs the canonical product probability spaces `(OnePointSampleSpace 1 20 ℝ m₀, μ₀)`,
`(OnePointSampleSpace 1 20 ℝ m₁, μ₁)`, and `(twoPointSampleSpace 1 20 ℝ m₁, μ₂)` for polynomial
batch schedules (`a = 1 / 2` and `a = 1`, `b = 1`) and verifies unconditionally all finite-sample
expected, finite-sample high-probability, tuned Theorem 1 (`0 < a < 1`, `1 ≤ a`, and polynomial
specializations), and general Theorem 2 (`theorem_twoPoint_general`) dynamic regret bounds at
confidence level `1 - γ = 3 / 4`. -/
theorem parkingPricing_regret_theorems_witness :
    let m₀ := polySamplingSchedule 1 (1 / 2) 20
    let m₁ := polySamplingSchedule 1 1 20
    let μ₀ := onePointProdMeasure parkingNoiseMeasure m₀
    let μ₁ := onePointProdMeasure parkingNoiseMeasure m₁
    let μ₂ := twoPointProductMeasure 1 parkingNoiseMeasure m₁
    let D : ℝ := cumulativeDelay parkingDelays
    let S₁ : ℝ := Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingComparator)
    let S₂ : ℝ := Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingComparator + (5 : ℝ))
    let δ₀ : ℝ := (20 : ℝ) ^ (-(1 / 2 : ℝ) / 4) * S₁
    let η₀ : ℝ := ((20 : ℝ) + D) ^ (-3 * (1 / 2 : ℝ) / 4) * S₁
    let δ₁ : ℝ := (20 : ℝ) ^ (-1 / 4 : ℝ) * S₁
    let η₁ : ℝ := ((20 : ℝ) + D) ^ (-3 / 4 : ℝ) * S₁
    let δ₂ : ℝ := (20 : ℝ) ^ (-(1 : ℝ) / 4) * S₂
    let η₂ : ℝ := ((20 : ℝ) + D) ^ (-1 / 2 : ℝ) * S₂
    let c₀Poly : ℝ := 1 / (Real.sqrt 1 * (1 - (1 / 2 : ℝ) / 2))
    let c₁Poly : ℝ := 1 / (Real.sqrt 1 * (1 - (1 : ℝ) / 2))
    IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      ((∫ ω : OnePointSampleSpace 1 20 ℝ m₁,
          onePointDynamicRegret parkingNoiseMeasure parkingDecisionSet 2 δ₁ (1 / 2) η₁ 0 m₁
            parkingDelays parkingPricingCost parkingComparator
            (fun t ↦ (ω t).1) (fun t i ↦ (ω t).2 i) ∂μ₁) ≤
        (3 + (4 : ℝ) / 2) * δ₁ * (1 : ℝ) * (20 : ℝ) + 2 * 1 * (5 : ℝ) +
        (η₁ * (1 : ℝ) * (1 : ℝ) * 1 / δ₁) * D +
        (η₁ * (1 : ℝ) ^ 2 * 1 ^ 2 / (2 * δ₁ ^ 2)) * (20 : ℝ) +
        (3 * (4 : ℝ) ^ 2 + 2 * 4 * (max 1 (2 * 5) : ℝ) *
          comparatorPathLength 20 parkingComparator) / (2 * η₁) +
        ∑ t : Fin 20, (8 * (1 : ℝ) * 1 * 4 / ((1 / 2 : ℝ) * δ₁)) / Real.sqrt (m₁ t : ℝ)) ∧
      (1 - (1 / 4 : ℝ) ≤ μ₁.real {ω : OnePointSampleSpace 1 20 ℝ m₁ |
        onePointDynamicRegret parkingNoiseMeasure parkingDecisionSet 2 δ₁ (1 / 2) η₁ 0 m₁
          parkingDelays parkingPricingCost parkingComparator
          (fun t ↦ (ω t).1) (fun t i ↦ (ω t).2 i) ≤
        (3 + (4 : ℝ) / 2) * δ₁ * (1 : ℝ) * (20 : ℝ) + 2 * 1 * (5 : ℝ) +
        (η₁ * (1 : ℝ) * (1 : ℝ) * 1 / δ₁) * D +
        (η₁ * (1 : ℝ) ^ 2 * 1 ^ 2 / (2 * δ₁ ^ 2)) * (20 : ℝ) +
        (3 * (4 : ℝ) ^ 2 + 2 * 4 * (max 1 (2 * 5) : ℝ) *
          comparatorPathLength 20 parkingComparator) / (2 * η₁) +
        (18 * 2 * (1 : ℝ) * 1 * 4 / ((1 / 2 : ℝ) * δ₁)) *
          Real.sqrt (Real.log (4 * (20 : ℝ) / (1 / 4)) / 2) * (20 : ℝ) ^ (1 - (1 : ℝ) / 2) +
        ((1 : ℝ) + (1 : ℝ) * 1 / δ₁) * 4 *
          Real.sqrt (2 * (20 : ℝ) * Real.log (2 / (1 / 4)))}) ∧
      (1 - (1 / 4 : ℝ) ≤ μ₀.real {ω : OnePointSampleSpace 1 20 ℝ m₀ |
        onePointDynamicRegret parkingNoiseMeasure parkingDecisionSet 2 δ₀ (1 / 2) η₀ 0 m₀
          parkingDelays parkingPricingCost parkingComparator
          (fun t ↦ (ω t).1) (fun t i ↦ (ω t).2 i) ≤
        onePointRegretConst 1 2 (1 / 2) 1 1 4 (4 / 3) *
          (1 + Real.sqrt (Real.log (4 * (20 : ℝ) / (1 / 4)))) *
          (((20 : ℝ) ^ (1 - (1 / 2 : ℝ) / 4) + ((20 : ℝ) + D) ^ (3 * (1 / 2 : ℝ) / 4)) * S₁ +
            ((20 : ℝ) + D) ^ (-3 * (1 / 2 : ℝ) / 4) * (20 : ℝ) ^ ((1 / 2 : ℝ) / 4) * D +
            (5 : ℝ))}) ∧
      (1 - (1 / 4 : ℝ) ≤ μ₁.real {ω : OnePointSampleSpace 1 20 ℝ m₁ |
        onePointDynamicRegret parkingNoiseMeasure parkingDecisionSet 2 δ₁ (1 / 2) η₁ 0 m₁
          parkingDelays parkingPricingCost parkingComparator
          (fun t ↦ (ω t).1) (fun t i ↦ (ω t).2 i) ≤
        onePointRegretConst 1 2 (1 / 2) 1 1 4 2 *
          (1 + Real.sqrt (Real.log (4 * (20 : ℝ) / (1 / 4)))) *
          (((20 : ℝ) + D) ^ (3 / 4 : ℝ) * S₁ + (5 : ℝ))}) ∧
      (1 - (1 / 4 : ℝ) ≤ μ₀.real {ω : OnePointSampleSpace 1 20 ℝ m₀ |
        onePointDynamicRegret parkingNoiseMeasure parkingDecisionSet 2 δ₀ (1 / 2) η₀ 0 m₀
          parkingDelays parkingPricingCost parkingComparator
          (fun t ↦ (ω t).1) (fun t i ↦ (ω t).2 i) ≤
        onePointRegretConst 1 2 (1 / 2) 1 1 4 c₀Poly *
          (1 + Real.sqrt (Real.log (4 * (20 : ℝ) / (1 / 4)))) *
          (((20 : ℝ) ^ (1 - (1 / 2 : ℝ) / 4) + ((20 : ℝ) + D) ^ (3 * (1 / 2 : ℝ) / 4)) * S₁ +
            ((20 : ℝ) + D) ^ (-3 * (1 / 2 : ℝ) / 4) * (20 : ℝ) ^ ((1 / 2 : ℝ) / 4) * D +
            (5 : ℝ))}) ∧
      (1 - (1 / 4 : ℝ) ≤ μ₁.real {ω : OnePointSampleSpace 1 20 ℝ m₁ |
        onePointDynamicRegret parkingNoiseMeasure parkingDecisionSet 2 δ₁ (1 / 2) η₁ 0 m₁
          parkingDelays parkingPricingCost parkingComparator
          (fun t ↦ (ω t).1) (fun t i ↦ (ω t).2 i) ≤
        onePointRegretConst 1 2 (1 / 2) 1 1 4 c₁Poly *
          (1 + Real.sqrt (Real.log (4 * (20 : ℝ) / (1 / 4)))) *
          (((20 : ℝ) + D) ^ (3 / 4 : ℝ) * S₁ + (5 : ℝ))}) ∧
      ((∫ w : twoPointSampleSpace 1 20 ℝ m₁,
          twoPointDynamicRegret parkingNoiseMeasure parkingDecisionSet 2 δ₂ (1 / 2) η₂ 0 m₁
            parkingDelays parkingPricingCost parkingComparator
            (fun t ↦ (w t).1) (fun t i ↦ (w t).2.1 i) (fun t i ↦ (w t).2.2 i) ∂μ₂) ≤
        (3 + (4 : ℝ) / 2) * δ₂ * (1 : ℝ) * (20 : ℝ) + 2 * 1 * (5 : ℝ) +
        (1 : ℝ) ^ 2 * (1 : ℝ) * η₂ * D +
        ((1 : ℝ) * (1 : ℝ) * η₂ / (2 * δ₂)) *
          Real.sqrt (2 * (5 : ℝ) * D *
            ∑ t : Fin 20, (64 * 1 ^ 2 / (1 / 2 : ℝ)) / Real.sqrt (m₁ t : ℝ)) +
        (3 * (4 : ℝ) ^ 2 + 2 * 4 * (max 1 (2 * 5) : ℝ) *
          comparatorPathLength 20 parkingComparator) / (2 * η₂) +
        η₂ * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (20 : ℝ) +
        ∑ t : Fin 20,
          (8 * (1 : ℝ) * 1 * 4 / ((1 / 2 : ℝ) * δ₂) +
            16 * (1 : ℝ) ^ 2 * 1 ^ 2 * η₂ / ((1 / 2 : ℝ) * δ₂ ^ 2)) / Real.sqrt (m₁ t : ℝ)) ∧
      (1 - (1 / 4 : ℝ) ≤ μ₂.real {w : twoPointSampleSpace 1 20 ℝ m₁ |
        twoPointDynamicRegret parkingNoiseMeasure parkingDecisionSet 2 δ₂ (1 / 2) η₂ 0 m₁
          parkingDelays parkingPricingCost parkingComparator
          (fun t ↦ (w t).1) (fun t i ↦ (w t).2.1 i) (fun t i ↦ (w t).2.2 i) ≤
        (3 + (4 : ℝ) / 2) * δ₂ * (1 : ℝ) * (20 : ℝ) + 2 * 1 * (5 : ℝ) +
        (1 : ℝ) ^ 2 * (1 : ℝ) * η₂ * D +
        (18 * (1 : ℝ) * (1 : ℝ) * 1 / (1 / 2 : ℝ)) * (η₂ / δ₂) *
          Real.sqrt (2 * (5 : ℝ) * D * Real.log (8 * (20 : ℝ) / (1 / 4))) *
          (20 : ℝ) ^ ((2 - (1 : ℝ)) / 4) +
        (3 * (4 : ℝ) ^ 2 + 2 * 4 * (max 1 (2 * 5) : ℝ) *
          comparatorPathLength 20 parkingComparator) / (2 * η₂) +
        η₂ * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (20 : ℝ) +
        (18 * 2 * (1 : ℝ) * 1 * 4 / ((1 / 2 : ℝ) * δ₂) +
          36 * 2 * (1 : ℝ) ^ 2 * 1 ^ 2 * η₂ / ((1 / 2 : ℝ) * δ₂ ^ 2)) *
          Real.sqrt (Real.log (8 * (20 : ℝ) / (1 / 4)) / 2) * (20 : ℝ) ^ (1 - (1 : ℝ) / 2) +
        (1 + (1 : ℝ)) * (1 : ℝ) * 4 *
          Real.sqrt (2 * (20 : ℝ) * Real.log (2 / (1 / 4)))}) ∧
      (1 - (1 / 4 : ℝ) ≤ μ₂.real {w : twoPointSampleSpace 1 20 ℝ m₁ |
        twoPointDynamicRegret parkingNoiseMeasure parkingDecisionSet 2 δ₂ (1 / 2) η₂ 0 m₁
          parkingDelays parkingPricingCost parkingComparator
          (fun t ↦ (w t).1) (fun t i ↦ (w t).2.1 i) (fun t i ↦ (w t).2.2 i) ≤
        twoPointRegretConst 1 2 (1 / 2) 1 1 4 2 *
          (1 + Real.sqrt (Real.log (8 * (20 : ℝ) / (1 / 4)))) *
          (((20 : ℝ) ^ (1 - (1 : ℝ) / 4) + ((20 : ℝ) + D) ^ (1 / 2 : ℝ)) * S₂ + (5 : ℝ))}) ∧
      (1 - (1 / 4 : ℝ) ≤ μ₂.real {w : twoPointSampleSpace 1 20 ℝ m₁ |
        twoPointDynamicRegret parkingNoiseMeasure parkingDecisionSet 2 δ₂ (1 / 2) η₂ 0 m₁
          parkingDelays parkingPricingCost parkingComparator
          (fun t ↦ (w t).1) (fun t i ↦ (w t).2.1 i) (fun t i ↦ (w t).2.2 i) ≤
        twoPointRegretConst 1 2 (1 / 2) 1 1 4 c₁Poly *
          (1 + Real.sqrt (Real.log (8 * (20 : ℝ) / (1 / 4)))) *
          (((20 : ℝ) ^ (1 - (1 : ℝ) / 4) + ((20 : ℝ) + D) ^ (1 / 2 : ℝ)) * S₂ + (5 : ℝ))}) ∧
      (1 - (1 / 4 : ℝ) ≤ μ₁.real {ω : OnePointSampleSpace 1 20 ℝ m₁ |
        twoPointDynamicRegret parkingNoiseMeasure parkingDecisionSet 2
          ((20 : ℝ) ^ (-(1 : ℝ) / 4) * S₁) (1 / 2) (((20 : ℝ) + D) ^ (-1 / 2 : ℝ) * S₁) 0 m₁
          parkingDelays parkingPricingCost parkingComparator
          (fun t ↦ (ω t).1) (fun t i ↦ (ω t).2 i) (fun t i ↦ (ω t).2 i) ≤
        twoPointCommonRegretConst 1 2 (1 / 2) 1 1 4 2 *
          (1 + Real.sqrt (Real.log (8 * (20 : ℝ) / (1 / 4)))) *
          (((20 : ℝ) ^ (1 - (1 : ℝ) / 4) + ((20 : ℝ) + D) ^ (1 / 2 : ℝ)) * S₁ + (5 : ℝ))}) := by
  dsimp only
  set m₀ := polySamplingSchedule 1 (1 / 2) 20
  set m₁ := polySamplingSchedule 1 1 20
  have hP_prob : IsProbabilityMeasure parkingNoiseMeasure :=
    isProbabilityMeasure_parkingNoiseMeasure
  have hμ₀_prob : IsProbabilityMeasure (onePointProdMeasure parkingNoiseMeasure m₀) :=
    isProbabilityMeasure_onePointProdMeasure le_rfl parkingNoiseMeasure m₀
  have hμ₁_prob : IsProbabilityMeasure (onePointProdMeasure parkingNoiseMeasure m₁) :=
    isProbabilityMeasure_onePointProdMeasure le_rfl parkingNoiseMeasure m₁
  have hμ₂_prob : IsProbabilityMeasure (twoPointProductMeasure 1 parkingNoiseMeasure m₁) :=
    isProbabilityMeasure_twoPointProductMeasure le_rfl parkingNoiseMeasure m₁
  obtain ⟨hX_conv, hX_cl, hball, hX_diam, hmeas, hbdd, hcost_conv, hcost_lip, hcomp_mem, hpath,
    hδ₁_lt, hm₁_pos, hm₁_sum, hd_le⟩ := parkingPricing_reg_data
  have hJ_meas : ∀ t : Fin 20, ∀ x ∈ parkingDecisionSet, Measurable (parkingPricingCost t x) :=
    fun t x _ ↦ (hmeas t).comp (measurable_const.prodMk measurable_id)
  have hm₀_pos : ∀ t : Fin 20, 0 < m₀ t := polySamplingSchedule_pos zero_lt_one (1 / 2)
  have hm₀_sum : ∑ t : Fin 20, 1 / Real.sqrt (m₀ t : ℝ) ≤
      (4 / 3 : ℝ) * (20 : ℝ) ^ (1 - (1 / 2 : ℝ) / 2) := by
    refine (sum_inv_sqrt_polySamplingSchedule_le (b := 1) (a := 1 / 2)
      zero_lt_one (by norm_num) (by norm_num) 20).trans_eq ?_
    rw [Real.sqrt_one]; norm_num
  have hδ₀_lt : (20 : ℝ) ^ (-(1 / 2 : ℝ) / 4) *
      Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingComparator) < 2 := by
    rw [hpath]
    have hrpow_le : (20 : ℝ) ^ (-(1 / 2 : ℝ) / 4) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have hsqrt_lt : Real.sqrt (1 + (5 : ℝ) * (1 / 3 : ℝ)) < 2 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    exact (mul_le_mul_of_nonneg_right hrpow_le (Real.sqrt_nonneg _)).trans_lt (by linarith)
  have hδ₂_lt : (20 : ℝ) ^ (-(1 : ℝ) / 4) *
      Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingComparator + (5 : ℝ)) < 2 := by
    rw [hpath, show (-(1 : ℝ) / 4) = (-1 / 4 : ℝ) by norm_num]
    have hsqrt_lt : Real.sqrt (1 + (5 : ℝ) * (1 / 3 : ℝ) + (5 : ℝ)) < 4 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hmul := mul_lt_mul' twenty_rpow_neg_quarter_le_half hsqrt_lt (Real.sqrt_nonneg _)
      (by norm_num)
    linarith
  have hx₀₀ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ shrunkenSet parkingDecisionSet 2
      ((20 : ℝ) ^ (-(1 / 2 : ℝ) / 4) *
        Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingComparator)) :=
    zero_mem_shrunkenSet (Metric.mem_closedBall_self (by norm_num)) 2 _
  have hx₀₁ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ shrunkenSet parkingDecisionSet 2
      ((20 : ℝ) ^ (-1 / 4 : ℝ) *
        Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingComparator)) :=
    zero_mem_shrunkenSet (Metric.mem_closedBall_self (by norm_num)) 2 _
  have hx₀₂ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ shrunkenSet parkingDecisionSet 2
      ((20 : ℝ) ^ (-(1 : ℝ) / 4) *
        Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingComparator + (5 : ℝ))) :=
    zero_mem_shrunkenSet (Metric.mem_closedBall_self (by norm_num)) 2 _
  have hD_nn : 0 ≤ cumulativeDelay parkingDelays := cumulativeDelay_nonneg parkingDelays
  have hTD_pos : 0 < (20 : ℝ) + cumulativeDelay parkingDelays := by
    linarith [horizon_add_cumulativeDelay_ge_one parkingDelays (by decide : 1 ≤ 20)]
  have hS₁_pos : 0 < Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingComparator) :=
    Real.sqrt_pos.mpr (by rw [hpath]; norm_num)
  have hS₂_pos :
      0 < Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingComparator + (5 : ℝ)) :=
    Real.sqrt_pos.mpr (by rw [hpath]; norm_num)
  have hδ₁_pos : 0 < (20 : ℝ) ^ (-1 / 4 : ℝ) *
      Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingComparator) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hS₁_pos
  have hη₁_pos : 0 < ((20 : ℝ) + cumulativeDelay parkingDelays) ^ (-3 / 4 : ℝ) *
      Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingComparator) :=
    mul_pos (Real.rpow_pos_of_pos hTD_pos _) hS₁_pos
  have hδ₂_pos : 0 < (20 : ℝ) ^ (-(1 : ℝ) / 4) *
      Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingComparator + (5 : ℝ)) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hS₂_pos
  have hη₂_pos : 0 < ((20 : ℝ) + cumulativeDelay parkingDelays) ^ (-1 / 2 : ℝ) *
      Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingComparator + (5 : ℝ)) :=
    mul_pos (Real.rpow_pos_of_pos hTD_pos _) hS₂_pos
  obtain ⟨hu₀_meas, hξ₀_meas, hu₀_law, hξ₀_law, hslot₀_indep, huξ₀_indep, hbatch₀_indep⟩ :=
    onePointProdMeasure_laws_and_indep (d := 1) le_rfl parkingNoiseMeasure m₀
  obtain ⟨hu₁_meas, hξ₁_meas, hu₁_law, hξ₁_law, hslot₁_indep, huξ₁_indep, hbatch₁_indep⟩ :=
    onePointProdMeasure_laws_and_indep (d := 1) le_rfl parkingNoiseMeasure m₁
  obtain ⟨hu₂_meas, hu₂_law, hξ₂₁_meas, hξ₂₁_law, hξ₂₁_indep, hξ₂₂_meas, hξ₂₂_law, hξ₂₂_indep,
    hbatch₂_indep, hu_batch₂_indep, hslot₂_indep⟩ :=
    twoPointProductMeasure_laws_and_indep (d := 1) le_rfl parkingNoiseMeasure m₁
  have hexp₁ := onePoint_expectedDynamicRegret_le (dBar := 5) (P := parkingNoiseMeasure)
    (X := parkingDecisionSet) (r := 2) (α := 1 / 2) (U := 1) (D_x := 4) (L₀ := 1) (x₀ := 0)
    (m := m₁) (delays := parkingDelays) (J := parkingPricingCost) (xStar := parkingComparator)
    (u := fun t (ω : OnePointSampleSpace 1 20 ℝ m₁) ↦ (ω t).1)
    (ξ := fun t i (ω : OnePointSampleSpace 1 20 ℝ m₁) ↦ (ω t).2 i)
    le_rfl hX_conv hX_cl hball (by norm_num) hδ₁_pos hδ₁_lt hη₁_pos ⟨by norm_num, by norm_num⟩
    zero_le_one hX_diam hx₀₁ hcomp_mem hm₁_pos hd_le hJ_meas hbdd hcost_conv hcost_lip
    hu₁_meas hξ₁_meas hu₁_law hξ₁_law hslot₁_indep huξ₁_indep hbatch₁_indep
  have hhp₁ := onePoint_dynamicRegret_highProb_le (dBar := 5) (P := parkingNoiseMeasure)
    (X := parkingDecisionSet) (r := 2) (α := 1 / 2) (U := 1) (D_x := 4) (γ := 1 / 4)
    (a := 1) (c := 2) (L₀ := 1) (x₀ := 0) (m := m₁) (delays := parkingDelays)
    (J := parkingPricingCost) (xStar := parkingComparator)
    (u := fun t (ω : OnePointSampleSpace 1 20 ℝ m₁) ↦ (ω t).1)
    (ξ := fun t i (ω : OnePointSampleSpace 1 20 ℝ m₁) ↦ (ω t).2 i)
    le_rfl hX_conv hX_cl hball (by norm_num) hδ₁_pos hδ₁_lt hη₁_pos ⟨by norm_num, by norm_num⟩
    zero_le_one hX_diam ⟨by norm_num, by norm_num⟩ (by norm_num) hx₀₁ hcomp_mem hm₁_pos hm₁_sum
    hd_le hJ_meas hbdd hcost_conv hcost_lip hu₁_meas hξ₁_meas hu₁_law hξ₁_law hslot₁_indep
    huξ₁_indep hbatch₁_indep
  have hthm1_lt := theorem_onePoint_lt_one (dBar := 5) (P := parkingNoiseMeasure)
    (X := parkingDecisionSet) (r := 2) (α := 1 / 2) (U := 1) (D_x := 4) (γ := 1 / 4)
    (a := 1 / 2) (c := 4 / 3) (L₀ := 1) (x₀ := 0) (m := m₀) (delays := parkingDelays)
    (J := parkingPricingCost) (xStar := parkingComparator)
    (u := fun t (ω : OnePointSampleSpace 1 20 ℝ m₀) ↦ (ω t).1)
    (ξ := fun t i (ω : OnePointSampleSpace 1 20 ℝ m₀) ↦ (ω t).2 i)
    le_rfl (by decide) (by decide) hX_conv hX_cl hball (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ zero_le_one hX_diam ⟨by norm_num, by norm_num⟩ hδ₀_lt hx₀₀
    hcomp_mem hm₀_pos hm₀_sum hd_le hJ_meas hbdd hcost_conv hcost_lip hu₀_meas hξ₀_meas hu₀_law
    hξ₀_law hslot₀_indep huξ₀_indep hbatch₀_indep
  have hthm1_ge := theorem_onePoint_ge_one (dBar := 5) (P := parkingNoiseMeasure)
    (X := parkingDecisionSet) (r := 2) (α := 1 / 2) (U := 1) (D_x := 4) (γ := 1 / 4)
    (a := 1) (c := 2) (L₀ := 1) (x₀ := 0) (m := m₁) (delays := parkingDelays)
    (J := parkingPricingCost) (xStar := parkingComparator)
    (u := fun t (ω : OnePointSampleSpace 1 20 ℝ m₁) ↦ (ω t).1)
    (ξ := fun t i (ω : OnePointSampleSpace 1 20 ℝ m₁) ↦ (ω t).2 i)
    le_rfl (by decide) (by decide) hX_conv hX_cl hball (by norm_num) le_rfl
    ⟨by norm_num, by norm_num⟩ zero_le_one hX_diam ⟨by norm_num, by norm_num⟩ hδ₁_lt hx₀₁
    hcomp_mem hm₁_pos hm₁_sum hd_le hJ_meas hbdd hcost_conv hcost_lip hu₁_meas hξ₁_meas hu₁_law
    hξ₁_law hslot₁_indep huξ₁_indep hbatch₁_indep
  have hpoly_lt := theorem_onePoint_poly_lt_one (dBar := 5) (P := parkingNoiseMeasure)
    (X := parkingDecisionSet) (r := 2) (α := 1 / 2) (U := 1) (D_x := 4) (γ := 1 / 4)
    (b := 1) (a := 1 / 2) (L₀ := 1) (x₀ := 0) (delays := parkingDelays)
    (J := parkingPricingCost) (xStar := parkingComparator)
    (u := fun t (ω : OnePointSampleSpace 1 20 ℝ m₀) ↦ (ω t).1)
    (ξ := fun t i (ω : OnePointSampleSpace 1 20 ℝ m₀) ↦ (ω t).2 i)
    le_rfl (by decide) (by decide) hX_conv hX_cl hball (by norm_num) zero_lt_one (by norm_num)
    (by norm_num) ⟨by norm_num, by norm_num⟩ zero_le_one hX_diam ⟨by norm_num, by norm_num⟩
    hδ₀_lt hx₀₀ hcomp_mem hd_le hJ_meas hbdd hcost_conv hcost_lip hu₀_meas hξ₀_meas hu₀_law
    hξ₀_law hslot₀_indep huξ₀_indep hbatch₀_indep
  have hpoly_ge := theorem_onePoint_poly_ge_one (dBar := 5) (P := parkingNoiseMeasure)
    (X := parkingDecisionSet) (r := 2) (α := 1 / 2) (U := 1) (D_x := 4) (γ := 1 / 4)
    (b := 1) (a := 1) (L₀ := 1) (x₀ := 0) (delays := parkingDelays)
    (J := parkingPricingCost) (xStar := parkingComparator)
    (u := fun t (ω : OnePointSampleSpace 1 20 ℝ m₁) ↦ (ω t).1)
    (ξ := fun t i (ω : OnePointSampleSpace 1 20 ℝ m₁) ↦ (ω t).2 i)
    le_rfl (by decide) (by decide) hX_conv hX_cl hball (by norm_num) zero_lt_one le_rfl
    (by norm_num) ⟨by norm_num, by norm_num⟩ zero_le_one hX_diam ⟨by norm_num, by norm_num⟩
    hδ₁_lt hx₀₁ hcomp_mem hd_le hJ_meas hbdd hcost_conv hcost_lip hu₁_meas hξ₁_meas hu₁_law
    hξ₁_law hslot₁_indep huξ₁_indep hbatch₁_indep
  have hexp₂ := twoPoint_expectedDynamicRegret_le (dBar := 5) (P := parkingNoiseMeasure)
    (X := parkingDecisionSet) (r := 2) (α := 1 / 2) (U := 1) (D_x := 4) (L₀ := 1) (x₀ := 0)
    (m := m₁) (delays := parkingDelays) (J := parkingPricingCost) (xStar := parkingComparator)
    (u := fun (w : twoPointSampleSpace 1 20 ℝ m₁) t ↦ (w t).1)
    (ξ₁ := fun (w : twoPointSampleSpace 1 20 ℝ m₁) t i ↦ (w t).2.1 i)
    (ξ₂ := fun (w : twoPointSampleSpace 1 20 ℝ m₁) t i ↦ (w t).2.2 i)
    le_rfl hX_conv hX_cl hball (by norm_num) hδ₂_pos hδ₂_lt hη₂_pos ⟨by norm_num, by norm_num⟩
    zero_le_one hX_diam hx₀₂ hcomp_mem hm₁_pos hd_le hJ_meas hbdd hcost_conv hcost_lip
    hu₂_meas hu₂_law hξ₂₁_meas hξ₂₁_law hξ₂₁_indep hξ₂₂_meas hξ₂₂_law hξ₂₂_indep hbatch₂_indep
    hu_batch₂_indep hslot₂_indep
  have hhp₂ := twoPoint_dynamicRegret_highProb_le (dBar := 5) (P := parkingNoiseMeasure)
    (X := parkingDecisionSet) (r := 2) (α := 1 / 2) (U := 1) (D_x := 4) (γ := 1 / 4)
    (a := 1) (c := 2) (L₀ := 1) (x₀ := 0) (m := m₁) (delays := parkingDelays)
    (J := parkingPricingCost) (xStar := parkingComparator)
    (u := fun (w : twoPointSampleSpace 1 20 ℝ m₁) t ↦ (w t).1)
    (ξ₁ := fun (w : twoPointSampleSpace 1 20 ℝ m₁) t i ↦ (w t).2.1 i)
    (ξ₂ := fun (w : twoPointSampleSpace 1 20 ℝ m₁) t i ↦ (w t).2.2 i)
    le_rfl hX_conv hX_cl hball (by norm_num) hδ₂_pos hδ₂_lt hη₂_pos ⟨by norm_num, by norm_num⟩
    zero_le_one hX_diam ⟨by norm_num, by norm_num⟩ (by norm_num) hx₀₂ hcomp_mem hm₁_pos hm₁_sum
    hd_le hJ_meas hbdd hcost_conv hcost_lip hu₂_meas hu₂_law hξ₂₁_meas hξ₂₁_law hξ₂₁_indep
    hξ₂₂_meas hξ₂₂_law hξ₂₂_indep hbatch₂_indep hu_batch₂_indep hslot₂_indep
  have hthm2_gen := theorem_twoPoint_general (dBar := 5) (P := parkingNoiseMeasure)
    (X := parkingDecisionSet) (r := 2) (α := 1 / 2) (U := 1) (D_x := 4) (γ := 1 / 4)
    (a := 1) (c := 2) (L₀ := 1) (x₀ := 0) (m := m₁) (delays := parkingDelays)
    (J := parkingPricingCost) (xStar := parkingComparator)
    (u := fun (w : twoPointSampleSpace 1 20 ℝ m₁) t ↦ (w t).1)
    (ξ₁ := fun (w : twoPointSampleSpace 1 20 ℝ m₁) t i ↦ (w t).2.1 i)
    (ξ₂ := fun (w : twoPointSampleSpace 1 20 ℝ m₁) t i ↦ (w t).2.2 i)
    le_rfl (by decide) (by decide) hX_conv hX_cl hball (by norm_num) ⟨by norm_num, by norm_num⟩
    zero_le_one hX_diam ⟨by norm_num, by norm_num⟩ hδ₂_lt hx₀₂ hcomp_mem hm₁_pos hm₁_sum hd_le
    hJ_meas hbdd hcost_conv hcost_lip hu₂_meas hu₂_law hξ₂₁_meas hξ₂₁_law hξ₂₁_indep hξ₂₂_meas
    hξ₂₂_law hξ₂₂_indep hbatch₂_indep hu_batch₂_indep hslot₂_indep
  have hthm2_poly_gen := theorem_twoPoint_poly_general (dBar := 5) (P := parkingNoiseMeasure)
    (X := parkingDecisionSet) (r := 2) (α := 1 / 2) (U := 1) (D_x := 4) (γ := 1 / 4)
    (b := 1) (a := 1) (L₀ := 1) (x₀ := 0) (delays := parkingDelays)
    (J := parkingPricingCost) (xStar := parkingComparator)
    (u := fun (w : twoPointSampleSpace 1 20 ℝ m₁) t ↦ (w t).1)
    (ξ₁ := fun (w : twoPointSampleSpace 1 20 ℝ m₁) t i ↦ (w t).2.1 i)
    (ξ₂ := fun (w : twoPointSampleSpace 1 20 ℝ m₁) t i ↦ (w t).2.2 i)
    le_rfl (by decide) (by decide) hX_conv hX_cl hball (by norm_num) zero_lt_one (by norm_num)
    (by norm_num) ⟨by norm_num, by norm_num⟩ zero_le_one hX_diam ⟨by norm_num, by norm_num⟩
    hδ₂_lt hx₀₂ hcomp_mem hd_le hJ_meas hbdd hcost_conv hcost_lip hu₂_meas hu₂_law hξ₂₁_meas
    hξ₂₁_law hξ₂₁_indep hξ₂₂_meas hξ₂₂_law hξ₂₂_indep hbatch₂_indep hu_batch₂_indep hslot₂_indep
  have hδ₁'_lt : (20 : ℝ) ^ (-(1 : ℝ) / 4) *
      Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingComparator) < 2 := by
    simpa [show (-(1 : ℝ) / 4) = (-1 / 4 : ℝ) by norm_num] using hδ₁_lt
  have hx₀₁' : (0 : EuclideanSpace ℝ (Fin 1)) ∈ shrunkenSet parkingDecisionSet 2
      ((20 : ℝ) ^ (-(1 : ℝ) / 4) *
        Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingComparator)) :=
    zero_mem_shrunkenSet (Metric.mem_closedBall_self (by norm_num)) 2 _
  have hcommon := remark_commonRandomSamples (dBar := 5) (P := parkingNoiseMeasure)
    (X := parkingDecisionSet) (r := 2) (α := 1 / 2) (U := 1) (D_x := 4) (γ := 1 / 4)
    (a := 1) (c := 2) (L₀ := 1) (x₀ := 0) (m := m₁) (delays := parkingDelays)
    (J := parkingPricingCost) (xStar := parkingComparator)
    (u := fun t (ω : OnePointSampleSpace 1 20 ℝ m₁) ↦ (ω t).1)
    (ξ := fun t i (ω : OnePointSampleSpace 1 20 ℝ m₁) ↦ (ω t).2 i)
    le_rfl (by decide) (by decide) hX_conv hX_cl hball (by norm_num) ⟨by norm_num, by norm_num⟩
    zero_le_one hX_diam ⟨by norm_num, by norm_num⟩ hδ₁'_lt hx₀₁' hcomp_mem hm₁_pos hm₁_sum hd_le
    hJ_meas hbdd hcost_conv hcost_lip hu₁_meas hξ₁_meas hu₁_law hξ₁_law hslot₁_indep huξ₁_indep
    hbatch₁_indep
  simp only [Nat.cast_one, Nat.cast_ofNat, NNReal.coe_one] at hexp₁ hhp₁ hexp₂ hhp₂
  exact ⟨hμ₀_prob, hμ₁_prob, hμ₂_prob, hexp₁, hhp₁, hthm1_lt, hthm1_ge, hpoly_lt, hpoly_ge,
    hexp₂, hhp₂, hthm2_gen, hthm2_poly_gen, hcommon⟩

/-- **Non-degenerate `P_T ≥ 1` instantiation of Theorem 2 (`theorem_twoPoint` and
`theorem_twoPoint_poly`).**
Verifies that `parkingMultiStepComparator` remains inside `parkingDecisionSet` with
`comparatorPathLength 20 parkingMultiStepComparator = 2 ≥ 1`, satisfies `δ < r`, and satisfies
the Theorem 2 high-probability bound (`S = √(1 + dBar * P_T)`) on
`(twoPointSampleSpace 1 20 ℝ m, μ₂)` at confidence level `1 - γ = 3 / 4`. -/
theorem parkingPricing_theorem_twoPoint_witness :
    let m := polySamplingSchedule 1 1 20
    let μ₂ := twoPointProductMeasure 1 parkingNoiseMeasure m
    let D : ℝ := cumulativeDelay parkingDelays
    let S : ℝ := Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingMultiStepComparator)
    let δ : ℝ := (20 : ℝ) ^ (-(1 : ℝ) / 4) * S
    let η : ℝ := ((20 : ℝ) + D) ^ (-1 / 2 : ℝ) * S
    let cPoly : ℝ := 1 / (Real.sqrt 1 * (1 - (1 : ℝ) / 2))
    IsProbabilityMeasure μ₂ ∧
      (∀ t : ℕ, t < 20 → parkingMultiStepComparator t ∈ parkingDecisionSet) ∧
      comparatorPathLength 20 parkingMultiStepComparator = 2 ∧
      1 ≤ comparatorPathLength 20 parkingMultiStepComparator ∧
      δ < 2 ∧
      (1 - (1 / 4 : ℝ) ≤ μ₂.real {w : twoPointSampleSpace 1 20 ℝ m |
        twoPointDynamicRegret parkingNoiseMeasure parkingDecisionSet 2 δ (1 / 2) η 0 m
          parkingDelays parkingPricingCost parkingMultiStepComparator
          (fun t ↦ (w t).1) (fun t i ↦ (w t).2.1 i) (fun t i ↦ (w t).2.2 i) ≤
        twoPointRegretConst 1 2 (1 / 2) 1 1 4 2 *
          (1 + Real.sqrt (Real.log (8 * (20 : ℝ) / (1 / 4)))) *
          (((20 : ℝ) ^ (1 - (1 : ℝ) / 4) + ((20 : ℝ) + D) ^ (1 / 2 : ℝ)) * S + (5 : ℝ))}) ∧
      (1 - (1 / 4 : ℝ) ≤ μ₂.real {w : twoPointSampleSpace 1 20 ℝ m |
        twoPointDynamicRegret parkingNoiseMeasure parkingDecisionSet 2 δ (1 / 2) η 0 m
          parkingDelays parkingPricingCost parkingMultiStepComparator
          (fun t ↦ (w t).1) (fun t i ↦ (w t).2.1 i) (fun t i ↦ (w t).2.2 i) ≤
        twoPointRegretConst 1 2 (1 / 2) 1 1 4 cPoly *
          (1 + Real.sqrt (Real.log (8 * (20 : ℝ) / (1 / 4)))) *
          (((20 : ℝ) ^ (1 - (1 : ℝ) / 4) + ((20 : ℝ) + D) ^ (1 / 2 : ℝ)) * S + (5 : ℝ))}) := by
  dsimp only
  set m := polySamplingSchedule 1 1 20
  have hP_prob : IsProbabilityMeasure parkingNoiseMeasure :=
    isProbabilityMeasure_parkingNoiseMeasure
  have hμ₂_prob : IsProbabilityMeasure (twoPointProductMeasure 1 parkingNoiseMeasure m) :=
    isProbabilityMeasure_twoPointProductMeasure le_rfl parkingNoiseMeasure m
  obtain ⟨hX_conv, hX_cl, hball, hX_diam, hmeas, hbdd, hcost_conv, hcost_lip, _, _, _, hm_pos,
    hm_sum, hd_le⟩ := parkingPricing_reg_data
  have hJ_meas : ∀ t : Fin 20, ∀ x ∈ parkingDecisionSet, Measurable (parkingPricingCost t x) :=
    fun t x _ ↦ (hmeas t).comp (measurable_const.prodMk measurable_id)
  have hcomp_mem : ∀ t : ℕ, t < 20 → parkingMultiStepComparator t ∈ parkingDecisionSet :=
    fun t _ ↦ by
      rw [mem_parkingDecisionSet_iff, parkingMultiStepComparator_apply]
      split_ifs <;> (rw [norm_fin_one]; norm_num)
  have hpath : comparatorPathLength 20 parkingMultiStepComparator = 2 := by
    rw [comparatorPathLength_apply]
    have hterm : ∀ k ∈ Finset.range 19,
        ‖parkingMultiStepComparator (k + 1) - parkingMultiStepComparator k‖ =
          (if 6 = k then (1 : ℝ) else 0) + (if 13 = k then 1 else 0) := fun k _ ↦ by
      by_cases hk6 : k = 6
      · subst hk6; simp [parkingMultiStepComparator_apply]
      · by_cases hk13 : k = 13
        · subst hk13; simp [parkingMultiStepComparator_apply, norm_fin_one]; norm_num
        · by_cases hlt6 : k < 6
          · simp [Ne.symm hk6, Ne.symm hk13, parkingMultiStepComparator_apply,
              show k < 7 by omega, show k + 1 < 7 by omega]
          · by_cases hlt13 : k < 13
            · simp [Ne.symm hk6, Ne.symm hk13, parkingMultiStepComparator_apply,
                show ¬ k < 7 by omega, show ¬ k + 1 < 7 by omega, show k < 14 by omega,
                show k + 1 < 14 by omega]
            · simp [Ne.symm hk6, Ne.symm hk13, parkingMultiStepComparator_apply,
                show ¬ k < 7 by omega, show ¬ k + 1 < 7 by omega, show ¬ k < 14 by omega,
                show ¬ k + 1 < 14 by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq,
      ite_eq_left_iff.mpr fun h ↦ absurd (by simp : 6 ∈ Finset.range 19) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by simp : 13 ∈ Finset.range 19) h]
    norm_num
  have hPT_ge1 : 1 ≤ comparatorPathLength 20 parkingMultiStepComparator := by rw [hpath]; norm_num
  have hδ_lt : (20 : ℝ) ^ (-(1 : ℝ) / 4) *
      Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingMultiStepComparator) < 2 := by
    rw [hpath, show (-(1 : ℝ) / 4) = (-1 / 4 : ℝ) by norm_num]
    have hsqrt_lt : Real.sqrt (1 + (5 : ℝ) * (2 : ℝ)) < 4 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hmul := mul_lt_mul' twenty_rpow_neg_quarter_le_half hsqrt_lt (Real.sqrt_nonneg _)
      (by norm_num)
    linarith
  have hx₀ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ shrunkenSet parkingDecisionSet 2
      ((20 : ℝ) ^ (-(1 : ℝ) / 4) *
        Real.sqrt (1 + (5 : ℝ) * comparatorPathLength 20 parkingMultiStepComparator)) :=
    zero_mem_shrunkenSet (Metric.mem_closedBall_self (by norm_num)) 2 _
  obtain ⟨hu₂_meas, hu₂_law, hξ₂₁_meas, hξ₂₁_law, hξ₂₁_indep, hξ₂₂_meas, hξ₂₂_law, hξ₂₂_indep,
    hbatch₂_indep, hu_batch₂_indep, hslot₂_indep⟩ :=
    twoPointProductMeasure_laws_and_indep (d := 1) le_rfl parkingNoiseMeasure m
  have hthm2 := theorem_twoPoint (dBar := 5) (P := parkingNoiseMeasure)
    (X := parkingDecisionSet) (r := 2) (α := 1 / 2) (U := 1) (D_x := 4) (γ := 1 / 4)
    (a := 1) (c := 2) (L₀ := 1) (x₀ := 0) (m := m) (delays := parkingDelays)
    (J := parkingPricingCost) (xStar := parkingMultiStepComparator)
    (u := fun (w : twoPointSampleSpace 1 20 ℝ m) t ↦ (w t).1)
    (ξ₁ := fun (w : twoPointSampleSpace 1 20 ℝ m) t i ↦ (w t).2.1 i)
    (ξ₂ := fun (w : twoPointSampleSpace 1 20 ℝ m) t i ↦ (w t).2.2 i)
    le_rfl (by decide) (by decide) hPT_ge1 hX_conv hX_cl hball (by norm_num)
    ⟨by norm_num, by norm_num⟩ zero_le_one hX_diam ⟨by norm_num, by norm_num⟩ hδ_lt hx₀ hcomp_mem
    hm_pos hm_sum hd_le hJ_meas hbdd hcost_conv hcost_lip hu₂_meas hu₂_law hξ₂₁_meas hξ₂₁_law
    hξ₂₁_indep hξ₂₂_meas hξ₂₂_law hξ₂₂_indep hbatch₂_indep hu_batch₂_indep hslot₂_indep
  have hthm2_poly := theorem_twoPoint_poly (dBar := 5) (P := parkingNoiseMeasure)
    (X := parkingDecisionSet) (r := 2) (α := 1 / 2) (U := 1) (D_x := 4) (γ := 1 / 4)
    (b := 1) (a := 1) (L₀ := 1) (x₀ := 0) (delays := parkingDelays)
    (J := parkingPricingCost) (xStar := parkingMultiStepComparator)
    (u := fun (w : twoPointSampleSpace 1 20 ℝ m) t ↦ (w t).1)
    (ξ₁ := fun (w : twoPointSampleSpace 1 20 ℝ m) t i ↦ (w t).2.1 i)
    (ξ₂ := fun (w : twoPointSampleSpace 1 20 ℝ m) t i ↦ (w t).2.2 i)
    le_rfl (by decide) (by decide) hPT_ge1 hX_conv hX_cl hball (by norm_num) zero_lt_one
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ zero_le_one hX_diam
    ⟨by norm_num, by norm_num⟩ hδ_lt hx₀ hcomp_mem hd_le hJ_meas hbdd hcost_conv hcost_lip
    hu₂_meas hu₂_law hξ₂₁_meas hξ₂₁_law hξ₂₁_indep hξ₂₂_meas hξ₂₂_law hξ₂₂_indep hbatch₂_indep
    hu_batch₂_indep hslot₂_indep
  exact ⟨hμ₂_prob, hcomp_mem, hpath, hPT_ge1, hδ_lt, hthm2, hthm2_poly⟩

end ParkingPricingWitness

/-! ### 2. Figure 1 / Figure 2 Four-Slot Out-of-Order Timeline Witness -/

section TimelineWitness

/-- Concrete 4-slot out-of-order delayed-feedback schedule from Figure 1 (`2prelim.tex:46-120`)
and Figure 2 (`3one-point.tex:154-235`): with `delays = ![2, 2, 0, 1]`, batches arrive at real
slots `t = 2` (slots `[0, 2]`) and `t = 3` (slot `[1]`), giving `totalArrivals = 3` and
non-monotone virtual-to-real map `(μ(0), μ(1), μ(2)) = (0, 2, 1)`. -/
theorem fig1_outOfOrder_timeline_witness :
    let delays : Fin 4 → ℕ := ![2, 2, 0, 1]
    sortedArrivals delays 0 = [] ∧
      sortedArrivals delays 1 = [] ∧
      sortedArrivals delays 2 = [0, 2] ∧
      sortedArrivals delays 3 = [1] ∧
      virtualTimeline delays = [0, 2, 1] ∧
      totalArrivals delays = 3 ∧
      (∃ hL : totalArrivals delays = 3,
        virtualToReal delays ⟨0, by omega⟩ = 0 ∧
        virtualToReal delays ⟨1, by omega⟩ = 2 ∧
        virtualToReal delays ⟨2, by omega⟩ = 1) ∧
      ¬ Monotone (fun τ : Fin (totalArrivals delays) ↦
        (virtualToReal delays τ).val) := by
  dsimp only
  set delays : Fin 4 → ℕ := ![2, 2, 0, 1]
  have hs0 : sortedArrivals delays 0 = [] := by
    simp [sortedArrivals_def, List.finRange, delays]
  have hs1 : sortedArrivals delays 1 = [] := by
    simp [sortedArrivals_def, List.finRange, delays]
  have hs2 : sortedArrivals delays 2 = [0, 2] := by
    simp [sortedArrivals_def, List.finRange, delays]
  have hs3 : sortedArrivals delays 3 = [1] := by
    simp [sortedArrivals_def, List.finRange, delays]
  have hvt : virtualTimeline delays = [0, 2, 1] := by
    rw [virtualTimeline_def, show List.finRange 4 = [0, 1, 2, 3] by simp [List.finRange]]
    simp [hs0, hs1, hs2, hs3]
  have hL : totalArrivals delays = 3 := by
    rw [totalArrivals_def, hvt]; simp
  have hv0 : virtualToReal delays ⟨0, by omega⟩ = 0 := by
    simp [virtualToReal_def, hvt]
  have hv1 : virtualToReal delays ⟨1, by omega⟩ = 2 := by
    simp [virtualToReal_def, hvt]
  have hv2 : virtualToReal delays ⟨2, by omega⟩ = 1 := by
    simp [virtualToReal_def, hvt]
  have hnot : ¬ Monotone (fun τ : Fin (totalArrivals delays) ↦
      (virtualToReal delays τ).val) := by
    intro hmono
    let τ₁ : Fin (totalArrivals delays) := ⟨1, by omega⟩
    let τ₂ : Fin (totalArrivals delays) := ⟨2, by omega⟩
    have hval := hmono (show τ₁ ≤ τ₂ by simp [Fin.le_def, τ₁, τ₂])
    dsimp only [τ₁, τ₂] at hval
    rw [hv1, hv2] at hval; omega
  exact ⟨hs0, hs1, hs2, hs3, hvt, hL, ⟨hL, hv0, hv1, hv2⟩, hnot⟩

end TimelineWitness

end Papers.arxiv_2409_16866
