module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cirkovic, Tiandong Wang, Daren B. H.
   Cline, "On tail inference in scale-free inhomogeneous random graphs", arXiv:2410.22703,
   https://arxiv.org/abs/2410.22703. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Kernel.Composition.CompProd
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Core Definitions for Scale-Free Inhomogeneous Random Graphs and Tail Estimators

This module defines the mathematical objects studied in Cirkovic, Wang, and Cline,
*"On tail inference in scale-free inhomogeneous random graphs"* (`arXiv:2410.22703`),
using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Order statistics, tail quantile function, and regular variation**:
   decreasing order statistics `decreasingOrderStat`, total weight `totalWeight`, tail quantile
   function `tailQuantile μ t = μ.quantile (1 - 1 / t)`, first-order regular variation
   `HasRegularlyVaryingTailQuantile`, second-order regular variation
   `HasSecondOrderRegularVariation`, and lower spacing condition `HasLowerQuantileSpacing`.
2. **Ordered and unordered inhomogeneous random graph models**:
   symmetric upper-triangular index type `UpperTriIdx`, vertex degree `adjDegree`, conditional
   Markov kernels and joint probability measures for the ordered and unordered Norros-Reittu and
   Chung-Lu models (`orderedNorrosReittuMeasure`, `orderedChungLuMeasure`,
   `unorderedNorrosReittuMeasure`, `unorderedChungLuMeasure`).
3. **Degree ranks and tail-index estimators**:
   degree rank `degreeRank`, upper-order-statistic alignment predicate `IsAlignedUpperDegrees`,
   Hill, Pickands, and probability-weighted moment (PWM) estimators (`hillEstimatorSeq`,
   `pickandsEstimatorSeq`, `pwmMomentSeq`, `pwmEstimatorSeq`), and their asymptotic variances.

## Main declarations

* `Papers.«arxiv-2410.22703».decreasingOrderStat`, `Papers.«arxiv-2410.22703».totalWeight`,
  `Papers.«arxiv-2410.22703».tailQuantile`.
* `Papers.«arxiv-2410.22703».HasRegularlyVaryingTailQuantile`,
  `Papers.«arxiv-2410.22703».HasSecondOrderRegularVariation`,
  `Papers.«arxiv-2410.22703».HasLowerQuantileSpacing`.
* `Papers.«arxiv-2410.22703».orderedNorrosReittuMeasure`,
  `Papers.«arxiv-2410.22703».orderedChungLuMeasure`,
  `Papers.«arxiv-2410.22703».unorderedNorrosReittuMeasure`,
  `Papers.«arxiv-2410.22703».unorderedChungLuMeasure`.
* `Papers.«arxiv-2410.22703».degreeRank`, `Papers.«arxiv-2410.22703».IsAlignedUpperDegrees`.
* `Papers.«arxiv-2410.22703».hillEstimatorSeq`, `Papers.«arxiv-2410.22703».pickandsEstimatorSeq`,
  `Papers.«arxiv-2410.22703».pwmMomentSeq`, `Papers.«arxiv-2410.22703».pwmEstimatorSeq`.

## Source correspondence

Corresponds to `InhomogeneousMRV2.tex` (`arXiv:2410.22703`,
Sections 2–4, `\label{sec:IRG}`, `\label{sec:orderstat}`, `\label{sec:application}`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_22703

/-! ### 1. Decreasing Order Statistics, Tail Quantile Function, and Regular Variation -/

section OrderStatsAndQuantiles

/-- The `(i + 1)`-st largest order statistic `W_{(i + 1)}(n)` of `w : Fin n → ℝ`, indexed by
`i : Fin n` (`i = 0` is the maximum and `i = n - 1` is the minimum). -/
noncomputable def decreasingOrderStat (n : ℕ) (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  TauCeti.orderStatistic i.rev w

/-- Function-level unfolding of `decreasingOrderStat`. -/
theorem decreasingOrderStat_def (n : ℕ) (w : Fin n → ℝ) :
    decreasingOrderStat n w = fun i : Fin n ↦ TauCeti.orderStatistic i.rev w :=
  rfl

/-- Pointwise evaluation of `decreasingOrderStat`. -/
@[simp, grind =]
theorem decreasingOrderStat_apply (n : ℕ) (w : Fin n → ℝ) (i : Fin n) :
    decreasingOrderStat n w i = TauCeti.orderStatistic i.rev w :=
  rfl

/-- `decreasingOrderStat n w` is antitone (`W_{(1)}(n) ≥ W_{(2)}(n) ≥ … ≥ W_{(n)}(n)`). -/
theorem decreasingOrderStat_antitone (n : ℕ) (w : Fin n → ℝ) :
    Antitone (decreasingOrderStat n w) := by
  intro i j hij
  simp only [decreasingOrderStat_apply, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort w (Fin.rev_le_rev.mpr hij)

/-- Measurability of `decreasingOrderStat n · i`. -/
@[fun_prop]
theorem measurable_decreasingOrderStat (n : ℕ) (i : Fin n) :
    Measurable (fun w : Fin n → ℝ ↦ decreasingOrderStat n w i) := by
  simp only [decreasingOrderStat_def]
  fun_prop

/-- Total node weight `L(n) = ∑_{i=1}^n w_i`. -/
def totalWeight (n : ℕ) (w : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, w i

/-- Function-level unfolding of `totalWeight`. -/
theorem totalWeight_def (n : ℕ) (w : Fin n → ℝ) :
    totalWeight n w = ∑ i : Fin n, w i :=
  rfl

/-- Pointwise evaluation of `totalWeight`. -/
@[simp, grind =]
theorem totalWeight_apply (n : ℕ) (w : Fin n → ℝ) :
    totalWeight n w = ∑ i : Fin n, w i :=
  rfl

/-- Measurability of `totalWeight n`. -/
@[fun_prop]
theorem measurable_totalWeight (n : ℕ) : Measurable (totalWeight n) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i

/-- The sum of the decreasing order statistics equals `totalWeight n w`. -/
theorem sum_decreasingOrderStat_eq_totalWeight (n : ℕ) (w : Fin n → ℝ) :
    ∑ i : Fin n, decreasingOrderStat n w i = totalWeight n w := by
  simp only [decreasingOrderStat_apply, TauCeti.orderStatistic_def, totalWeight_apply]
  calc
    ∑ i : Fin n, w (Tuple.sort w i.rev) = ∑ i : Fin n, w (Tuple.sort w i) :=
      Fintype.sum_bijective Fin.rev Fin.rev_bijective _ _ fun _ ↦ rfl
    _ = ∑ i : Fin n, w i := Equiv.sum_comp (Tuple.sort w) w

/-- Tail quantile function `U(t) = F^{\leftarrow}(1 - 1 / t)` for `t ≥ 1`, defined via
`MeasureTheory.Measure.quantile`. -/
noncomputable def tailQuantile (μ : Measure ℝ) (t : ℝ) : ℝ :=
  μ.quantile (1 - 1 / t)

/-- Function-level unfolding of `tailQuantile`. -/
theorem tailQuantile_def (μ : Measure ℝ) :
    tailQuantile μ = fun t : ℝ ↦ μ.quantile (1 - 1 / t) :=
  rfl

/-- Pointwise evaluation of `tailQuantile`. -/
@[simp, grind =]
theorem tailQuantile_apply (μ : Measure ℝ) (t : ℝ) :
    tailQuantile μ t = μ.quantile (1 - 1 / t) :=
  rfl

/-- `tailQuantile μ` is monotone on `(1, ∞)` for any measure `μ`. -/
theorem tailQuantile_monotoneOn (μ : Measure ℝ) :
    MonotoneOn (tailQuantile μ) (Set.Ioi (1 : ℝ)) := by
  intro s hs t ht hst
  simp only [Set.mem_Ioi] at hs ht
  simp only [tailQuantile_apply]
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have h1 : 1 - 1 / s ≤ 1 - 1 / t :=
    sub_le_sub_left (one_div_le_one_div_of_le hs_pos hst) 1
  have hs_gt0 : 0 < 1 - 1 / s := sub_pos.mpr ((div_lt_one hs_pos).mpr (by linarith))
  have ht_gt0 : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_one ht_pos).mpr (by linarith))
  have hs_lt1 : 1 - 1 / s < 1 := sub_lt_self 1 (one_div_pos.mpr hs_pos)
  have ht_lt1 : 1 - 1 / t < 1 := sub_lt_self 1 (one_div_pos.mpr ht_pos)
  exact μ.monotoneOn_quantile ⟨hs_gt0, hs_lt1⟩ ⟨ht_gt0, ht_lt1⟩ h1

/-- First-order regular variation of the tail quantile function (`eq:rv`): `U(tx)/U(t) → x^{1/α}`
as `t → ∞` for all `x > 0`, with tail index `α > 0`. -/
def HasRegularlyVaryingTailQuantile (μ : Measure ℝ) (α : ℝ) : Prop :=
  0 < α ∧ Asymptotics.IsRegularlyVarying (tailQuantile μ) α⁻¹

/-- Unfolding of `HasRegularlyVaryingTailQuantile`. -/
theorem hasRegularlyVaryingTailQuantile_def (μ : Measure ℝ) (α : ℝ) :
    HasRegularlyVaryingTailQuantile μ α =
      (0 < α ∧ Asymptotics.IsRegularlyVarying (tailQuantile μ) α⁻¹) :=
  rfl

/-- Equivalence characterization of `HasRegularlyVaryingTailQuantile`. -/
theorem hasRegularlyVaryingTailQuantile_iff {μ : Measure ℝ} {α : ℝ} :
    HasRegularlyVaryingTailQuantile μ α ↔
      0 < α ∧ Asymptotics.IsRegularlyVarying (tailQuantile μ) α⁻¹ :=
  Iff.rfl

/-- Limiting kernel `x^γ (x^ρ - 1) / ρ` (interpreted as `x^γ log x` when `ρ = 0`) in the
second-order regular variation condition (`eq:2rv`). -/
noncomputable def secondOrderLimit (γ ρ x : ℝ) : ℝ :=
  x ^ γ * if ρ = 0 then Real.log x else (x ^ ρ - 1) / ρ

/-- Unfolding of `secondOrderLimit`. -/
theorem secondOrderLimit_def (γ ρ x : ℝ) :
    secondOrderLimit γ ρ x = x ^ γ * if ρ = 0 then Real.log x else (x ^ ρ - 1) / ρ :=
  rfl

/-- Pointwise evaluation of `secondOrderLimit`. -/
@[simp, grind =]
theorem secondOrderLimit_apply (γ ρ x : ℝ) :
    secondOrderLimit γ ρ x = x ^ γ * if ρ = 0 then Real.log x else (x ^ ρ - 1) / ρ :=
  rfl

/-- Second-order regular variation of the tail quantile function (`eq:2rv`) with index `α > 0`,
second-order parameter `ρ ≤ 0`, and auxiliary function `A` of eventually constant sign
tending to `0` at infinity. -/
def HasSecondOrderRegularVariation (μ : Measure ℝ) (α ρ : ℝ) (A : ℝ → ℝ) : Prop :=
  0 < α ∧ ρ ≤ 0 ∧
    ((∀ᶠ t in atTop, 0 < A t) ∨ (∀ᶠ t in atTop, A t < 0)) ∧
    Tendsto A atTop (𝓝 0) ∧
    ∀ x > 0, Tendsto (fun t ↦ (tailQuantile μ (t * x) / tailQuantile μ t - x ^ α⁻¹) / A t)
      atTop (𝓝 (secondOrderLimit α⁻¹ ρ x))

/-- Unfolding of `HasSecondOrderRegularVariation`. -/
theorem hasSecondOrderRegularVariation_def (μ : Measure ℝ) (α ρ : ℝ) (A : ℝ → ℝ) :
    HasSecondOrderRegularVariation μ α ρ A =
      (0 < α ∧ ρ ≤ 0 ∧
        ((∀ᶠ t in atTop, 0 < A t) ∨ (∀ᶠ t in atTop, A t < 0)) ∧
        Tendsto A atTop (𝓝 0) ∧
        ∀ x > 0, Tendsto (fun t ↦ (tailQuantile μ (t * x) / tailQuantile μ t - x ^ α⁻¹) / A t)
          atTop (𝓝 (secondOrderLimit α⁻¹ ρ x))) :=
  rfl

/-- Lower spacing condition (`eq:Ulower`) on the tail quantile function: there exist `t₀ > 0` and
`η ∈ [0, 1)` such that `U(tx)/U(t) ≥ (1 - η) x^{1/α} + η` for all `t ≥ t₀` and `x ≥ 1`. -/
def HasLowerQuantileSpacing (μ : Measure ℝ) (α η t₀ : ℝ) : Prop :=
  0 < α ∧ 0 ≤ η ∧ η < 1 ∧ 0 < t₀ ∧
    ∀ t ≥ t₀, ∀ x ≥ 1, (1 - η) * x ^ α⁻¹ + η ≤ tailQuantile μ (t * x) / tailQuantile μ t

/-- Unfolding of `HasLowerQuantileSpacing`. -/
theorem hasLowerQuantileSpacing_def (μ : Measure ℝ) (α η t₀ : ℝ) :
    HasLowerQuantileSpacing μ α η t₀ =
      (0 < α ∧ 0 ≤ η ∧ η < 1 ∧ 0 < t₀ ∧
        ∀ t ≥ t₀, ∀ x ≥ 1, (1 - η) * x ^ α⁻¹ + η ≤ tailQuantile μ (t * x) / tailQuantile μ t) :=
  rfl

end OrderStatsAndQuantiles

/-! ### 2. Ordered and Unordered Inhomogeneous Random Network Models -/

section RandomNetworkModels

/-- Upper-triangular pair index `{(i, j) : Fin n × Fin n // i ≤ j}` parameterizing a
symmetric `n × n` adjacency matrix. -/
abbrev UpperTriIdx (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 ≤ p.2}

/-- Canonical upper-triangular representative `(min i j, max i j)` for `(i, j)`. -/
def upperTriPair (n : ℕ) (i j : Fin n) : UpperTriIdx n :=
  ⟨(min i j, max i j), min_le_max⟩

/-- Pointwise evaluation of `upperTriPair`. -/
@[simp, grind =]
theorem upperTriPair_apply (n : ℕ) (i j : Fin n) :
    upperTriPair n i j = ⟨(min i j, max i j), min_le_max⟩ :=
  rfl

/-- Symmetry of `upperTriPair`. -/
theorem upperTriPair_comm (n : ℕ) (i j : Fin n) :
    upperTriPair n i j = upperTriPair n j i := by
  ext <;> simp [min_comm, max_comm]

/-- Node degree `D_i(n) = ∑_{j=1}^n A_{ij}(n)` of vertex `i` in a symmetric adjacency configuration
`a : UpperTriIdx n → ℕ`. -/
def adjDegree (n : ℕ) (a : UpperTriIdx n → ℕ) (i : Fin n) : ℕ :=
  ∑ j : Fin n, a (upperTriPair n i j)

/-- Function-level unfolding of `adjDegree`. -/
theorem adjDegree_def (n : ℕ) (a : UpperTriIdx n → ℕ) :
    adjDegree n a = fun i : Fin n ↦ ∑ j : Fin n, a (upperTriPair n i j) :=
  rfl

/-- Pointwise evaluation of `adjDegree`. -/
@[simp, grind =]
theorem adjDegree_apply (n : ℕ) (a : UpperTriIdx n → ℕ) (i : Fin n) :
    adjDegree n a i = ∑ j : Fin n, a (upperTriPair n i j) :=
  rfl

/-- Ordered Norros-Reittu Poisson rate `W_{(i)}(n) W_{(j)}(n) / L(n)` (guarded to `0` when
`L(n) ≤ 0`). -/
noncomputable def norrosReittuRate (n : ℕ) (w : Fin n → ℝ) (e : UpperTriIdx n) : ℝ :=
  if 0 < totalWeight n w then
    decreasingOrderStat n w e.1.1 * decreasingOrderStat n w e.1.2 / totalWeight n w
  else 0

/-- Unordered Norros-Reittu Poisson rate `w_i w_j / L(n)` (guarded to `0` when `L(n) ≤ 0`). -/
noncomputable def unorderedNorrosReittuRate (n : ℕ) (w : Fin n → ℝ) (e : UpperTriIdx n) : ℝ :=
  if 0 < totalWeight n w then w e.1.1 * w e.1.2 / totalWeight n w else 0

/-- Ordered Chung-Lu edge probability `(W_{(i)}(n) W_{(j)}(n) / L(n)) ∧ 1` clamped to `[0, 1]`. -/
noncomputable def chungLuProb (n : ℕ) (w : Fin n → ℝ) (e : UpperTriIdx n) : unitInterval :=
  ⟨max 0 (min (norrosReittuRate n w e) 1), le_max_left _ _,
    max_le zero_le_one (min_le_right _ _)⟩

/-- Unordered Chung-Lu edge probability `(w_i w_j / L(n)) ∧ 1` clamped to `[0, 1]`. -/
noncomputable def unorderedChungLuProb (n : ℕ) (w : Fin n → ℝ) (e : UpperTriIdx n) :
    unitInterval :=
  ⟨max 0 (min (unorderedNorrosReittuRate n w e) 1), le_max_left _ _,
    max_le zero_le_one (min_le_right _ _)⟩

/-- Conditional law of the ordered Norros-Reittu adjacency matrix (`eq:NR`) given weight vector
`w : Fin n → ℝ`. -/
noncomputable def norrosReittuAdjMeasure (n : ℕ) (w : Fin n → ℝ) :
    Measure (UpperTriIdx n → ℕ) :=
  Measure.pi fun e : UpperTriIdx n ↦
    ProbabilityTheory.poissonMeasure (Real.toNNReal (norrosReittuRate n w e))

/-- Conditional law of the unordered Norros-Reittu adjacency matrix given weight vector `w`. -/
noncomputable def unorderedNorrosReittuAdjMeasure (n : ℕ) (w : Fin n → ℝ) :
    Measure (UpperTriIdx n → ℕ) :=
  Measure.pi fun e : UpperTriIdx n ↦
    ProbabilityTheory.poissonMeasure (Real.toNNReal (unorderedNorrosReittuRate n w e))

/-- Conditional law of the ordered Chung-Lu adjacency matrix (`eq:CL`) given weight vector `w`. -/
noncomputable def chungLuAdjMeasure (n : ℕ) (w : Fin n → ℝ) :
    Measure (UpperTriIdx n → ℕ) :=
  Measure.pi fun e : UpperTriIdx n ↦
    ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (chungLuProb n w e)

/-- Conditional law of the unordered Chung-Lu adjacency matrix given weight vector `w`. -/
noncomputable def unorderedChungLuAdjMeasure (n : ℕ) (w : Fin n → ℝ) :
    Measure (UpperTriIdx n → ℕ) :=
  Measure.pi fun e : UpperTriIdx n ↦
    ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (unorderedChungLuProb n w e)

instance instIsProbabilityMeasureNorrosReittuAdj (n : ℕ) (w : Fin n → ℝ) :
    IsProbabilityMeasure (norrosReittuAdjMeasure n w) :=
  Measure.pi.instIsProbabilityMeasure _

instance instIsProbabilityMeasureUnorderedNorrosReittuAdj (n : ℕ) (w : Fin n → ℝ) :
    IsProbabilityMeasure (unorderedNorrosReittuAdjMeasure n w) :=
  Measure.pi.instIsProbabilityMeasure _

instance instIsProbabilityMeasureChungLuAdj (n : ℕ) (w : Fin n → ℝ) :
    IsProbabilityMeasure (chungLuAdjMeasure n w) :=
  Measure.pi.instIsProbabilityMeasure _

instance instIsProbabilityMeasureUnorderedChungLuAdj (n : ℕ) (w : Fin n → ℝ) :
    IsProbabilityMeasure (unorderedChungLuAdjMeasure n w) :=
  Measure.pi.instIsProbabilityMeasure _

private lemma measurable_norrosReittuRate (n : ℕ) (e : UpperTriIdx n) :
    Measurable (fun w : Fin n → ℝ ↦ norrosReittuRate n w e) := by
  unfold norrosReittuRate
  refine Measurable.ite (measurableSet_lt measurable_const (measurable_totalWeight n)) ?_
    measurable_const
  exact ((measurable_decreasingOrderStat n e.1.1).mul
    (measurable_decreasingOrderStat n e.1.2)).div (measurable_totalWeight n)

private lemma measurable_unorderedNorrosReittuRate (n : ℕ) (e : UpperTriIdx n) :
    Measurable (fun w : Fin n → ℝ ↦ unorderedNorrosReittuRate n w e) := by
  unfold unorderedNorrosReittuRate
  refine Measurable.ite (measurableSet_lt measurable_const (measurable_totalWeight n)) ?_
    measurable_const
  exact ((measurable_pi_apply e.1.1).mul (measurable_pi_apply e.1.2)).div
    (measurable_totalWeight n)

private lemma measurable_poissonMeasure_nnreal :
    Measurable (fun r : ℝ≥0 ↦ ProbabilityTheory.poissonMeasure r) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  have hsum : (fun r : ℝ≥0 ↦ ProbabilityTheory.poissonMeasure r s) =
      fun r : ℝ≥0 ↦ ∑' k : ℕ, if k ∈ s then
        ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ k / k.factorial) else 0 := by
    funext r
    rw [← Measure.tsum_indicator_apply_singleton (ProbabilityTheory.poissonMeasure r) s
      MeasurableSet.of_discrete]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k ∈ s
    · simp [hk, ProbabilityTheory.poissonMeasure_singleton]
    · simp [hk]
  rw [hsum]
  refine Measurable.tsum fun k ↦ ?_
  by_cases hk : k ∈ s
  · simp only [hk, ↓reduceIte]
    fun_prop
  · simp [hk]

private lemma measurable_bernoulliMeasure_unitInterval :
    Measurable (fun p : unitInterval ↦ ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) p) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  have hsum : (fun p : unitInterval ↦ ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) p s) =
      fun p : unitInterval ↦ ∑' k : ℕ,
        if k ∈ s then ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) p {k} else 0 := by
    funext p
    rw [← Measure.tsum_indicator_apply_singleton
      (ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) p) s MeasurableSet.of_discrete]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k ∈ s <;> simp [hk]
  rw [hsum]
  refine Measurable.tsum fun k ↦ ?_
  by_cases hk : k ∈ s
  · simp only [hk, ↓reduceIte, ProbabilityTheory.bernoulliMeasure_def, add_apply,
      smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_apply, Set.mem_singleton_iff]
    by_cases hk1 : k = 1
    · subst hk1
      simp only [↓reduceIte, Pi.one_apply, ENNReal.smul_one, zero_ne_one, smul_zero, add_zero,
        measurable_coe_nnreal_ennreal_iff]
      fun_prop
    · by_cases hk0 : k = 0
      · subst hk0
        simp only [one_ne_zero, ↓reduceIte, smul_zero, Pi.one_apply, ENNReal.smul_one, zero_add,
          measurable_coe_nnreal_ennreal_iff]
        fun_prop
      · simp [Ne.symm hk1, Ne.symm hk0]
  · simp [hk]

private lemma measurable_pi_discrete_measure {α β : Type*} [MeasurableSpace α] [Fintype β]
    {f : α → β → Measure ℕ} [∀ a b, IsProbabilityMeasure (f a b)]
    (hf : ∀ b, Measurable (fun a ↦ f a b)) :
    Measurable (fun a ↦ Measure.pi fun b : β ↦ f a b) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  have hsum : (fun a ↦ (Measure.pi fun b : β ↦ f a b) s) =
      fun a ↦ ∑' x : β → ℕ, if x ∈ s then ∏ b : β, f a b {x b} else 0 := by
    funext a
    rw [← Measure.tsum_indicator_apply_singleton (Measure.pi fun b : β ↦ f a b) s
      MeasurableSet.of_discrete]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ s
    · simp only [hx, ↓reduceIte, Set.indicator_of_mem]
      have hsing : ({x} : Set (β → ℕ)) = Set.univ.pi fun b : β ↦ {x b} := by
        ext y; simp [funext_iff]
      rw [hsing, Measure.pi_pi]
    · simp [hx]
  rw [hsum]
  refine Measurable.tsum fun x ↦ ?_
  by_cases hx : x ∈ s
  · simp only [hx, ↓reduceIte]
    exact Finset.measurable_prod Finset.univ fun b _ ↦
      (Measure.measurable_coe MeasurableSet.of_discrete).comp (hf b)
  · simp [hx]

/-- Measurability of the ordered Norros-Reittu conditional adjacency measure in the weights. -/
theorem measurable_norrosReittuAdjMeasure (n : ℕ) :
    Measurable (norrosReittuAdjMeasure n) :=
  measurable_pi_discrete_measure fun e ↦
    measurable_poissonMeasure_nnreal.comp (measurable_norrosReittuRate n e).real_toNNReal

/-- Measurability of the unordered Norros-Reittu conditional adjacency measure in the weights. -/
theorem measurable_unorderedNorrosReittuAdjMeasure (n : ℕ) :
    Measurable (unorderedNorrosReittuAdjMeasure n) :=
  measurable_pi_discrete_measure fun e ↦
    measurable_poissonMeasure_nnreal.comp
      (measurable_unorderedNorrosReittuRate n e).real_toNNReal

/-- Measurability of the ordered Chung-Lu conditional adjacency measure in the weight vector. -/
theorem measurable_chungLuAdjMeasure (n : ℕ) :
    Measurable (chungLuAdjMeasure n) := by
  refine measurable_pi_discrete_measure fun e ↦
    measurable_bernoulliMeasure_unitInterval.comp ?_
  refine Measurable.subtype_mk ?_
  exact measurable_const.max ((measurable_norrosReittuRate n e).min measurable_const)

/-- Measurability of the unordered Chung-Lu conditional adjacency measure in the weight vector. -/
theorem measurable_unorderedChungLuAdjMeasure (n : ℕ) :
    Measurable (unorderedChungLuAdjMeasure n) := by
  refine measurable_pi_discrete_measure fun e ↦
    measurable_bernoulliMeasure_unitInterval.comp ?_
  refine Measurable.subtype_mk ?_
  exact measurable_const.max ((measurable_unorderedNorrosReittuRate n e).min measurable_const)

/-- Markov kernel from `n`-weight vectors to ordered Norros-Reittu adjacency matrices. -/
noncomputable def norrosReittuKernel (n : ℕ) :
    ProbabilityTheory.Kernel (Fin n → ℝ) (UpperTriIdx n → ℕ) where
  toFun := norrosReittuAdjMeasure n
  measurable' := measurable_norrosReittuAdjMeasure n

/-- Markov kernel from `n`-weight vectors to unordered Norros-Reittu adjacency matrices. -/
noncomputable def unorderedNorrosReittuKernel (n : ℕ) :
    ProbabilityTheory.Kernel (Fin n → ℝ) (UpperTriIdx n → ℕ) where
  toFun := unorderedNorrosReittuAdjMeasure n
  measurable' := measurable_unorderedNorrosReittuAdjMeasure n

/-- Markov kernel from `n`-weight vectors to ordered Chung-Lu adjacency matrices. -/
noncomputable def chungLuKernel (n : ℕ) :
    ProbabilityTheory.Kernel (Fin n → ℝ) (UpperTriIdx n → ℕ) where
  toFun := chungLuAdjMeasure n
  measurable' := measurable_chungLuAdjMeasure n

/-- Markov kernel from `n`-weight vectors to unordered Chung-Lu adjacency matrices. -/
noncomputable def unorderedChungLuKernel (n : ℕ) :
    ProbabilityTheory.Kernel (Fin n → ℝ) (UpperTriIdx n → ℕ) where
  toFun := unorderedChungLuAdjMeasure n
  measurable' := measurable_unorderedChungLuAdjMeasure n

instance instIsMarkovKernelNorrosReittu (n : ℕ) :
    ProbabilityTheory.IsMarkovKernel (norrosReittuKernel n) :=
  ⟨fun w ↦ instIsProbabilityMeasureNorrosReittuAdj n w⟩

instance instIsMarkovKernelUnorderedNorrosReittu (n : ℕ) :
    ProbabilityTheory.IsMarkovKernel (unorderedNorrosReittuKernel n) :=
  ⟨fun w ↦ instIsProbabilityMeasureUnorderedNorrosReittuAdj n w⟩

instance instIsMarkovKernelChungLu (n : ℕ) :
    ProbabilityTheory.IsMarkovKernel (chungLuKernel n) :=
  ⟨fun w ↦ instIsProbabilityMeasureChungLuAdj n w⟩

instance instIsMarkovKernelUnorderedChungLu (n : ℕ) :
    ProbabilityTheory.IsMarkovKernel (unorderedChungLuKernel n) :=
  ⟨fun w ↦ instIsProbabilityMeasureUnorderedChungLuAdj n w⟩

/-- Joint probability measure of i.i.d. `μ`-weights and ordered Norros-Reittu adjacency matrix. -/
noncomputable def orderedNorrosReittuMeasure (μ : Measure ℝ) (n : ℕ) :
    Measure ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) :=
  (Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ norrosReittuKernel n

/-- Joint probability measure of i.i.d. `μ`-weights and unordered Norros-Reittu adjacency matrix. -/
noncomputable def unorderedNorrosReittuMeasure (μ : Measure ℝ) (n : ℕ) :
    Measure ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) :=
  (Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ unorderedNorrosReittuKernel n

/-- Joint probability measure of i.i.d. `μ`-weights and ordered Chung-Lu adjacency matrix. -/
noncomputable def orderedChungLuMeasure (μ : Measure ℝ) (n : ℕ) :
    Measure ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) :=
  (Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ chungLuKernel n

/-- Joint probability measure of i.i.d. `μ`-weights and unordered Chung-Lu adjacency matrix. -/
noncomputable def unorderedChungLuMeasure (μ : Measure ℝ) (n : ℕ) :
    Measure ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) :=
  (Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ unorderedChungLuKernel n

instance instIsProbabilityMeasureOrderedNorrosReittu (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) : IsProbabilityMeasure (orderedNorrosReittuMeasure μ n) := by
  unfold orderedNorrosReittuMeasure; infer_instance

instance instIsProbabilityMeasureUnorderedNorrosReittu (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) : IsProbabilityMeasure (unorderedNorrosReittuMeasure μ n) := by
  unfold unorderedNorrosReittuMeasure; infer_instance

instance instIsProbabilityMeasureOrderedChungLu (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) : IsProbabilityMeasure (orderedChungLuMeasure μ n) := by
  unfold orderedChungLuMeasure; infer_instance

instance instIsProbabilityMeasureUnorderedChungLu (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) : IsProbabilityMeasure (unorderedChungLuMeasure μ n) := by
  unfold unorderedChungLuMeasure; infer_instance

end RandomNetworkModels

/-! ### 3. Degree Ranks, Upper-Order-Statistic Alignment, and Tail Estimators -/

section RanksAndEstimators

/-- Number of vertices `j : Fin n` with degree at least as large as `d i` (`R_i(n)`). -/
def degreeRank (n : ℕ) (d : Fin n → ℕ) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ d i ≤ d j).card

/-- Pointwise evaluation of `degreeRank`. -/
@[simp, grind =]
theorem degreeRank_apply (n : ℕ) (d : Fin n → ℕ) (i : Fin n) :
    degreeRank n d i = (Finset.univ.filter fun j : Fin n ↦ d i ≤ d j).card :=
  rfl

/-- Alignment of the upper `k` degree ranks (`eq:ord_aling`): `R_i(n) = i` for all `i ∈ [k]`. -/
def IsAlignedUpperDegrees (n k : ℕ) (d : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, i.val < k → degreeRank n d i = i.val + 1

/-- Unfolding of `IsAlignedUpperDegrees`. -/
theorem isAlignedUpperDegrees_def (n k : ℕ) (d : Fin n → ℕ) :
    IsAlignedUpperDegrees n k d = ∀ i : Fin n, i.val < k → degreeRank n d i = i.val + 1 :=
  rfl

/-- Hill tail-index estimator (`eq:hilld`) computed on the decreasing order statistics of `x`:
`(k - 1)⁻¹ ∑_{i=0}^{k-2} log(x_{(i+1)} / x_{(k)})` (guarded to `0` if `k ≤ 1` or `n < k`). -/
noncomputable def hillEstimatorSeq (n k : ℕ) (x : Fin n → ℝ) : ℝ :=
  if hk : 1 < k ∧ k ≤ n then
    ((k - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k - 1),
      Real.log (decreasingOrderStat n x ⟨i.val, by omega⟩ /
        decreasingOrderStat n x ⟨k - 1, by omega⟩)
  else 0

/-- Pickands tail-index estimator computed on the decreasing order statistics of `x`:
`(log 2)⁻¹ log((x_{(k)} - x_{(2k)}) / (x_{(2k)} - x_{(4k)}))` (guarded to `0` if `k = 0` or
`n < 4k`). -/
noncomputable def pickandsEstimatorSeq (n k : ℕ) (x : Fin n → ℝ) : ℝ :=
  if hk : 0 < k ∧ 4 * k ≤ n then
    (Real.log 2)⁻¹ * Real.log
      ((decreasingOrderStat n x ⟨k - 1, by omega⟩ -
          decreasingOrderStat n x ⟨2 * k - 1, by omega⟩) /
        (decreasingOrderStat n x ⟨2 * k - 1, by omega⟩ -
          decreasingOrderStat n x ⟨4 * k - 1, by omega⟩))
  else 0

/-- Probability-weighted moment statistic `I^{(q)}(n)` (`eq:pwm`) for `q ∈ {1, 2}` computed on the
decreasing order statistics of `x`. -/
noncomputable def pwmMomentSeq (n q k : ℕ) (x : Fin n → ℝ) : ℝ :=
  if hk : 1 < k ∧ k ≤ n then
    ((k - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k - 1),
      (((i.val + 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ (q - 1) *
        (decreasingOrderStat n x ⟨i.val, by omega⟩ -
          decreasingOrderStat n x ⟨k - 1, by omega⟩)
  else 0

/-- Probability-weighted moment (PWM) tail-index estimator
`(I^{(1)} - 4 I^{(2)}) / (I^{(1)} - 2 I^{(2)})` (guarded when denominator is zero). -/
noncomputable def pwmEstimatorSeq (n k : ℕ) (x : Fin n → ℝ) : ℝ :=
  let i1 := pwmMomentSeq n 1 k x
  let i2 := pwmMomentSeq n 2 k x
  if i1 - 2 * i2 = 0 then 0 else (i1 - 4 * i2) / (i1 - 2 * i2)

/-- Asymptotic variance `τ^{Hill} = γ^2` of the Hill estimator. -/
def hillAsympVar (γ : ℝ) : ℝ :=
  γ ^ 2

/-- Asymptotic variance `τ^{Pick} = γ^2 (2^{2γ + 1} + 1) / (4 (log 2)^2 (2^γ - 1)^2)` of the
Pickands estimator. -/
noncomputable def pickandsAsympVar (γ : ℝ) : ℝ :=
  γ ^ 2 * (2 ^ (2 * γ + 1) + 1) / (4 * (Real.log 2) ^ 2 * (2 ^ γ - 1) ^ 2)

/-- Entry `σ_{qr}` of the asymptotic covariance matrix (`eq:pwms:norm`) for normalized PWMs. -/
noncomputable def pwmCovEntry (γ : ℝ) (q r : ℕ) : ℝ :=
  1 / ((q : ℝ) * ((q : ℝ) - γ) * (r : ℝ) * ((r : ℝ) - γ)) *
    ((q : ℝ) * (r : ℝ) / ((q : ℝ) + (r : ℝ) - 1 - 2 * γ) + γ ^ 2)

/-- `2 × 2` asymptotic covariance matrix `Σ` (`eq:pwms:norm`) for normalized PWMs. -/
noncomputable def pwmCovMatrix (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ pwmCovEntry γ (i.val + 1) (j.val + 1)

/-- Asymptotic variance `τ^{PWM} = (1 - γ)(2 - γ)^2(1 - γ + 2γ^2) / ((1 - 2γ)(3 - 2γ))` of the
PWM estimator (`thm:pwm_norm`). -/
noncomputable def pwmAsympVar (γ : ℝ) : ℝ :=
  (1 - γ) * (2 - γ) ^ 2 * (1 - γ + 2 * γ ^ 2) / ((1 - 2 * γ) * (3 - 2 * γ))

end RanksAndEstimators

end Papers.arxiv_2410_22703
