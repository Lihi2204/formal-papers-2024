module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengchuan Chen, Yi Qu, Nikolaos Pappas,
   Chaowei Tang, Min Wang, Tony Q. S. Quek, "Analysis of Age of Information for A Discrete-Time
   hybrid Dual-Queue System", arXiv:2412.08277 (v1), https://arxiv.org/abs/2412.08277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08277.Combinatorics
public import Papers.arxiv_2412_08277.ContinuousConnection
public import Papers.arxiv_2412_08277.StateAnalysis
public import Papers.arxiv_2412_08277.StochasticBaselines

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section III Errata: Standing-Hypothesis Non-Vacuity, PAoI Disproofs, and Sharp Repairs

Formalizes the standing-hypothesis non-vacuity witness, exact stochastic disproofs of Theorem 1's
stated PAoI formula (`\eqref{expaoi}`) and its numerator/denominator expressions, universal
`T ≥ 2` discrepancy theorems, `T = 1` boundary agreement, and sharp repairs with explicit
counterexamples for all discrepant intermediate formulas in Section III-B of Chen, Qu, Pappas,
Tang, Wang, and Quek (`arXiv:2412.08277v1`), under standard Lean axioms.

## Main declarations

* `geoD_standing_hypotheses_nonvacuous`: joint witness of all standing stochastic hypotheses on
  `(canonicalGeoDOmega, canonicalGeoDMeasure ⟨1/2, _⟩)` with `T = 2` and `st₀ = (0, 0)`.
* `geoDStatedValidCountExpr`, `geoDExactValidCountExpr`, `geoDStatedPeakSumExpr`,
  `geoDExactPeakSumExpr`: stated and exact single-period `E[V]` and `E[A]` expressions.
* `blockValidCount_two_half_integral_eq`, `blockPeakSum_two_half_integral_eq`,
  `geoD_paoi_two_half_rateExpr_counterexample`, `geoD_period_paoi_two_half_counterexample`:
  concrete `T = 2, p = 1/2` stochastic disproofs (`5/4 ≠ 11/8`, `4 ≠ 139/32`, `16/5 ≠ 139/44`)
  for both two-block expectations and every period `m ≥ 1` on `canonicalGeoDOmega`.
* `geoD_validCount_discrepancy_pos`, `geoD_peakSum_discrepancy_pos`,
  `geoD_paoi_rateExpr_ne_stated_of_two_le`, `geoD_paoi_rateExpr_one`: universal `T ≥ 2` failures
  and `T = 1` boundary agreement (`2 = 2`).
* `compSimplex_avg_sub1_peak1_uncond`, `compSimplex_avg_sub1_peak1_cond`,
  `sub1_peak1_counterexample`, `compSimplex_avg_sub1_peak2_uncond`,
  `compSimplex_avg_sub1_peak2_cond`, `sub1_peak2_counterexample`,
  `compSimplex_avg_sub2_peak1_uncond`, `compSimplex_avg_sub2_peak1_cond`,
  `sub2_peak1_counterexample`, `stateCondExp_blockPeakSum_pos_one_lt_stated`,
  `peakSum_pos_one_stated_counterexample`, `compSimplex_avg_trapezoid_ne_stated`,
  `interior_trapezoid_counterexample`, `compSimplex_avg_remTrapezoid`,
  `compSimplex_avg_remTrapezoid_lt_stated`, `remTrapezoid_counterexample`,
  `stateCondExp_blockArea_zero_ge_two_lt_stated`, `blockArea_zero_ge_two_stated_counterexample`,
  `blockArea_pos_ge_two_stated_counterexample`, `stateCondExp_blockArea_pos_zero_lt_stated`,
  `blockArea_pos_zero_stated_counterexample`, `compSimplex_avg_pos_one_q1`,
  `compSimplex_avg_pos_one_q1_literal`, `pos_one_q1_stated_counterexample`,
  `compSimplex_avg_pos_one_q2`, `compSimplex_avg_pos_one_q2_stated_lt_exact`,
  `pos_one_q2_stated_counterexample`, `blockArea_pos_one_stated_counterexample`: sharp formulas
  and explicit counterexamples for Section III-B intermediate displays.

## Source correspondence

* `main.tex` (`arXiv:2412.08277v1`):
  - Theorem 1 (`\eqref{expaoi}`, lines 435–437) and Section III-C (lines 719–726):
    `blockValidCount_two_half_integral_eq`, `blockPeakSum_two_half_integral_eq`,
    `geoD_paoi_two_half_rateExpr_counterexample`, `geoD_period_paoi_two_half_counterexample`,
    `geoD_validCount_discrepancy_pos`, `geoD_peakSum_discrepancy_pos`,
    `geoD_paoi_rateExpr_ne_stated_of_two_le`, `geoD_paoi_rateExpr_one`.
  - Section III-B, State `(0, n)`, `(k, 0)`, and `(k, n)` area displays (lines 541–542, 547
    `\eqref{Q0N}`, 566 `\eqref{QK0}`, 661–662, 665–669): `compSimplex_avg_trapezoid_ne_stated`,
    `interior_trapezoid_counterexample`, `compSimplex_avg_remTrapezoid`,
    `compSimplex_avg_remTrapezoid_lt_stated`, `remTrapezoid_counterexample`,
    `stateCondExp_blockArea_zero_ge_two_lt_stated`, `blockArea_zero_ge_two_stated_counterexample`,
    `stateCondExp_blockArea_pos_zero_lt_stated`, `blockArea_pos_zero_stated_counterexample`,
    `blockArea_pos_ge_two_stated_counterexample`.
  - Section III-B, State `(k, 1)` peak & area displays (lines 589, 591, 599, 604, 608–611
    `\eqref{QK1}`, unlabelled `E[Q_2]` at 616, 620–622 `\eqref{AK1}`):
    `compSimplex_avg_sub1_peak1_uncond`,
    `compSimplex_avg_sub1_peak1_cond`, `sub1_peak1_counterexample`,
    `compSimplex_avg_sub1_peak2_uncond`, `compSimplex_avg_sub1_peak2_cond`,
    `sub1_peak2_counterexample`, `compSimplex_avg_sub2_peak1_uncond`,
    `compSimplex_avg_sub2_peak1_cond`, `sub2_peak1_counterexample`,
    `stateCondExp_blockPeakSum_pos_one_lt_stated`, `peakSum_pos_one_stated_counterexample`,
    `compSimplex_avg_pos_one_q1`, `compSimplex_avg_pos_one_q1_literal`,
    `pos_one_q1_stated_counterexample`, `compSimplex_avg_pos_one_q2`,
    `compSimplex_avg_pos_one_q2_stated_lt_exact`, `pos_one_q2_stated_counterexample`,
    `blockArea_pos_one_stated_counterexample`.

## Formalization Notes

* Every result in Sections 2 and 3 below documents a verified compiled-source discrepancy in
  `arXiv:2412.08277v1` together with its sharp exact repair on the canonical carriers.
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped BigOperators unitInterval Topology

namespace Papers.arxiv_2412_08277

/-! ### 1. Standing-Hypothesis Non-Vacuity Witness -/

/-- Joint satisfiability of all standing `Geo-D` stochastic hypotheses on `canonicalGeoDOmega`
with `canonicalGeoDMeasure ⟨1 / 2, _⟩`, `T = 2`, and `st₀ = (0, 0)`. -/
theorem geoD_standing_hypotheses_nonvacuous :
    ∃ (p : unitInterval) (T : ℕ) (st₀ : ℤ × ℤ),
      IsProbabilityMeasure (canonicalGeoDMeasure p) ∧
      iIndepFun (fun k (ω : canonicalGeoDOmega) ↦ ω k) (canonicalGeoDMeasure p) ∧
      (∀ k : ℕ, HasLaw (fun ω : canonicalGeoDOmega ↦ ω k) (boolBernoulli p)
        (canonicalGeoDMeasure p)) ∧
      0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 2 ≤ T ∧ st₀.1 ≤ 0 ∧ st₀.2 ≤ 0 := by
  refine ⟨⟨1 / 2, by norm_num⟩, 2, (0, 0),
    inferInstance, canonicalGeoD_iIndepFun _, canonicalGeoD_hasLaw _, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num

/-! ### 2. Theorem 1 PAoI Disproof, Universal `T ≥ 2` Failure, and `T = 1` Agreement -/

/-- Stated single-period expected valid update count `E[V]` expression for `Geo-D`. -/
def geoDStatedValidCountExpr (p : ℝ) (T : ℕ) : ℝ :=
  (1 - p) ^ (2 * T - 1) + (1 - p) ^ (T - 1) * ((T : ℝ) - 1) * p + (T : ℝ) * p

/-- Definitional unfolding of `geoDStatedValidCountExpr`. -/
theorem geoDStatedValidCountExpr_def (p : ℝ) (T : ℕ) :
    geoDStatedValidCountExpr p T =
      (1 - p) ^ (2 * T - 1) + (1 - p) ^ (T - 1) * ((T : ℝ) - 1) * p + (T : ℝ) * p := by
  rfl

/-- Exact single-period expected valid update count `E[V]` expression for `Geo-D`. -/
def geoDExactValidCountExpr (p : ℝ) (T : ℕ) : ℝ :=
  geoDStatedValidCountExpr p T - ((T : ℝ) - 1) * p ^ 2 * (1 - p) ^ (T - 1)

/-- Definitional unfolding of `geoDExactValidCountExpr`. -/
theorem geoDExactValidCountExpr_def (p : ℝ) (T : ℕ) :
    geoDExactValidCountExpr p T =
      geoDStatedValidCountExpr p T - ((T : ℝ) - 1) * p ^ 2 * (1 - p) ^ (T - 1) := by
  rfl

/-- Stated single-period expected peak AoI sum `E[A]` expression for `Geo-D`. -/
noncomputable def geoDStatedPeakSumExpr (p : ℝ) (T : ℕ) : ℝ :=
  2 * (T : ℝ) + (1 - p) ^ (2 * T - 1) * (2 / p - (p / 2 - 2) * ((T : ℝ) - 1)) +
    (1 - p) ^ (T - 1) * (2 - 2 / p - p / 2 - (T : ℝ) * p / 2 + (T : ℝ) ^ 2 * p)

/-- Definitional unfolding of `geoDStatedPeakSumExpr`. -/
theorem geoDStatedPeakSumExpr_def (p : ℝ) (T : ℕ) :
    geoDStatedPeakSumExpr p T =
      2 * (T : ℝ) + (1 - p) ^ (2 * T - 1) * (2 / p - (p / 2 - 2) * ((T : ℝ) - 1)) +
        (1 - p) ^ (T - 1) * (2 - 2 / p - p / 2 - (T : ℝ) * p / 2 + (T : ℝ) ^ 2 * p) := by
  rfl

/-- Exact single-period expected peak AoI sum `E[A]` expression for `Geo-D`. -/
noncomputable def geoDExactPeakSumExpr (p : ℝ) (T : ℕ) : ℝ :=
  geoDStatedPeakSumExpr p T -
    ((T : ℝ) - 1) * p * (1 - p) ^ (T - 1) * ((1 - (1 - p) ^ T) / 2 + (T : ℝ) * p)

/-- Definitional unfolding of `geoDExactPeakSumExpr`. -/
theorem geoDExactPeakSumExpr_def (p : ℝ) (T : ℕ) :
    geoDExactPeakSumExpr p T =
      geoDStatedPeakSumExpr p T -
        ((T : ℝ) - 1) * p * (1 - p) ^ (T - 1) * ((1 - (1 - p) ^ T) / 2 + (T : ℝ) * p) := by
  rfl

private lemma integral_periodBlock_pair_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {T : ℕ} (hT : 0 < T) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    {m : ℕ} (hm : 1 ≤ m) (F : (Fin T → Bool) → (Fin T → Bool) → ℝ) :
    ∫ ω, F (periodBlock T (fun k ↦ finishA k ω) (m - 1))
        (periodBlock T (fun k ↦ finishA k ω) m) ∂P =
      ∫ z, F z.1 z.2 ∂((blockMeasure T p).prod (blockMeasure T p)) := by
  have hpair := periodBlock_pair_hasLaw hT hindep hlaw hm
  have hpi : Measure.pi (fun _ : Fin T ↦ boolBernoulli p) = blockMeasure T p := by
    rw [blockMeasure_def]; congr 1
  rw [hpi] at hpair
  have him := integral_map hpair.aemeasurable
    (Measurable.of_discrete (f := fun z : (Fin T → Bool) × (Fin T → Bool) ↦
      F z.1 z.2)).aestronglyMeasurable
  rw [hpair.map_eq] at him
  exact him.symm

private lemma sum_Iic_two {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ k ∈ Finset.Iic 2, f k = f 0 + f 1 + f 2 := by
  have hset : Finset.Iic 2 = {0, 1, 2} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

/-- Concrete `T = 2, p = 1 / 2` stochastic disproof for `E[V]`: the exact two-block expectation
equals `5 / 4`, whereas the stated formula evaluates to `11 / 8`. -/
theorem blockValidCount_two_half_integral_eq :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    (∫ z, blockValidCount 2 z.1 z.2 ∂((blockMeasure 2 p).prod (blockMeasure 2 p)) = 5 / 4) ∧
      geoDStatedValidCountExpr (1 / 2) 2 = 11 / 8 ∧ (5 / 4 : ℝ) ≠ 11 / 8 := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have hp : (p : ℝ) = 1 / 2 := rfl
  have hval : ∫ z, blockValidCount 2 z.1 z.2 ∂((blockMeasure 2 p).prod (blockMeasure 2 p)) =
      5 / 4 := by
    rw [integral_prod_blockMeasure_eq_sum_stateEvent 2 p (blockValidCount 2)]
    simp_rw [sum_Iic_two]
    rw [setIntegral_blockValidCount_zero_zero (by decide) p,
      setIntegral_blockValidCount_zero_one (by decide) p,
      setIntegral_blockValidCount_zero_ge_two (by decide) le_rfl p,
      setIntegral_blockValidCount_pos_zero (by decide) (by decide) p,
      setIntegral_blockValidCount_pos_one (by decide) (by decide) p,
      setIntegral_blockValidCount_pos_ge_two (by decide) (by decide) le_rfl le_rfl p,
      setIntegral_blockValidCount_pos_zero (by decide) le_rfl p,
      setIntegral_blockValidCount_pos_one (by decide) le_rfl p,
      setIntegral_blockValidCount_pos_ge_two (by decide) le_rfl le_rfl le_rfl p]
    simp only [stateEvent_measureReal_eq, hp]
    norm_num [Nat.choose]
  refine ⟨hval, ?_, by norm_num⟩
  rw [geoDStatedValidCountExpr_def]; norm_num

/-- Concrete `T = 2, p = 1 / 2` stochastic disproof for `E[A]`: the exact two-block expectation
equals `4`, whereas the stated formula evaluates to `139 / 32`. -/
theorem blockPeakSum_two_half_integral_eq :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    (∫ z, blockPeakSum 2 z.1 z.2 ∂((blockMeasure 2 p).prod (blockMeasure 2 p)) = 4) ∧
      geoDStatedPeakSumExpr (1 / 2) 2 = 139 / 32 ∧ (4 : ℝ) ≠ 139 / 32 := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have hp : (p : ℝ) = 1 / 2 := rfl
  have hval : ∫ z, blockPeakSum 2 z.1 z.2 ∂((blockMeasure 2 p).prod (blockMeasure 2 p)) = 4 := by
    rw [integral_prod_blockMeasure_eq_sum_stateEvent 2 p (blockPeakSum 2)]
    simp_rw [sum_Iic_two]
    rw [setIntegral_blockPeakSum_zero_zero (by decide) p,
      setIntegral_blockPeakSum_zero_one (by decide) p,
      setIntegral_blockPeakSum_zero_ge_two (by decide) le_rfl p,
      setIntegral_blockPeakSum_pos_zero (by decide) (by decide) p,
      setIntegral_blockPeakSum_pos_one (by decide) (by decide) p,
      setIntegral_blockPeakSum_pos_ge_two (by decide) (by decide) le_rfl le_rfl p,
      setIntegral_blockPeakSum_pos_zero (by decide) le_rfl p,
      setIntegral_blockPeakSum_pos_one (by decide) le_rfl p,
      setIntegral_blockPeakSum_pos_ge_two (by decide) le_rfl le_rfl le_rfl p]
    simp only [stateEvent_measureReal_eq, hp]
    norm_num [Nat.choose]
  refine ⟨hval, ?_, by norm_num⟩
  rw [geoDStatedPeakSumExpr_def]; norm_num

/-- Concrete `T = 2, p = 1 / 2` disproof of the stated PAoI rate expression: the exact rate
expression evaluates to `16 / 5`, whereas the stated expression evaluates to `139 / 44`. -/
theorem geoD_paoi_two_half_rateExpr_counterexample :
    geoDExactPAoIRateExpr (1 / 2) 2 = 16 / 5 ∧
      geoDStatedPAoIRateExpr (1 / 2) 2 = 139 / 44 ∧
      geoDExactPAoIRateExpr (1 / 2) 2 ≠ geoDStatedPAoIRateExpr (1 / 2) 2 := by
  have hE : geoDExactPAoIRateExpr (1 / 2) 2 = 16 / 5 := by
    change geoDExactPAoIRateExpr (1 / 2) ((2 : ℕ) : ℝ) = 16 / 5
    rw [geoDExactPAoIRateExpr_natCast (1 / 2) (by decide)]
    norm_num
  have hS : geoDStatedPAoIRateExpr (1 / 2) 2 = 139 / 44 := by
    change geoDStatedPAoIRateExpr (1 / 2) ((2 : ℕ) : ℝ) = 139 / 44
    rw [geoDStatedPAoIRateExpr_natCast (1 / 2) (by decide)]
    norm_num
  exact ⟨hE, hS, by rw [hE, hS]; norm_num⟩

/-- Period-`m` (`m ≥ 1`) stochastic PAoI counterexample on `(canonicalGeoDOmega,
canonicalGeoDMeasure ⟨1 / 2, _⟩)` at `T = 2`: for every nonpositive initial state `st₀`, the
expected period-`m` peak sum equals `4`, the expected period-`m` valid update count equals `5 / 4`,
and their ratio equals `16 / 5`, differing from the stated PAoI formula `139 / 44`. -/
theorem geoD_period_paoi_two_half_counterexample {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let P := canonicalGeoDMeasure p
    (∫ ω, (∑ s : Fin 2, (geoDPeak 2 ω st₀ (m * 2 + s.1) : ℝ)) ∂P) = 4 ∧
    (∫ ω, (∑ s : Fin 2, if geoDIsValid 2 ω st₀ (m * 2 + s.1) then (1 : ℝ) else 0) ∂P) = 5 / 4 ∧
    (∫ ω, (∑ s : Fin 2, (geoDPeak 2 ω st₀ (m * 2 + s.1) : ℝ)) ∂P) /
        (∫ ω, (∑ s : Fin 2, if geoDIsValid 2 ω st₀ (m * 2 + s.1) then (1 : ℝ) else 0) ∂P) =
      16 / 5 ∧
    (∫ ω, (∑ s : Fin 2, (geoDPeak 2 ω st₀ (m * 2 + s.1) : ℝ)) ∂P) /
        (∫ ω, (∑ s : Fin 2, if geoDIsValid 2 ω st₀ (m * 2 + s.1) then (1 : ℝ) else 0) ∂P) ≠
      geoDStatedPAoIRateExpr (1 / 2) 2 := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let P := canonicalGeoDMeasure p
  have hPeak : ∫ ω, (∑ s : Fin 2, (geoDPeak 2 ω st₀ (m * 2 + s.1) : ℝ)) ∂P = 4 := by
    have hfun : (fun ω : canonicalGeoDOmega ↦ ∑ s : Fin 2, (geoDPeak 2 ω st₀ (m * 2 + s.1) : ℝ)) =
        fun ω ↦ blockPeakSum 2 (periodBlock 2 ω (m - 1)) (periodBlock 2 ω m) :=
      funext fun ω ↦ geoDPeak_period_sum_eq_blockPeakSum (by decide) ω h1 h2 hm
    rw [hfun, integral_periodBlock_pair_eq (by decide) (canonicalGeoD_iIndepFun p)
      (canonicalGeoD_hasLaw p) hm (blockPeakSum 2)]
    exact blockPeakSum_two_half_integral_eq.1
  have hValid : ∫ ω, (∑ s : Fin 2, if geoDIsValid 2 ω st₀ (m * 2 + s.1) then (1 : ℝ) else 0) ∂P =
      5 / 4 := by
    have hfun : (fun ω : canonicalGeoDOmega ↦
          ∑ s : Fin 2, if geoDIsValid 2 ω st₀ (m * 2 + s.1) then (1 : ℝ) else 0) =
        fun ω ↦ blockValidCount 2 (periodBlock 2 ω (m - 1)) (periodBlock 2 ω m) :=
      funext fun ω ↦ geoDIsValid_period_sum_eq_blockValidCount (by decide) ω h1 h2 hm
    rw [hfun, integral_periodBlock_pair_eq (by decide) (canonicalGeoD_iIndepFun p)
      (canonicalGeoD_hasLaw p) hm (blockValidCount 2)]
    exact blockValidCount_two_half_integral_eq.1
  refine ⟨hPeak, hValid, ?_, ?_⟩
  · rw [hPeak, hValid]; norm_num
  · rw [hPeak, hValid, geoD_paoi_two_half_rateExpr_counterexample.2.1]; norm_num

/-- For every `T ≥ 2` and `0 < p < 1`, the valid-count discrepancy `(T - 1) * p^2 * (1 - p)^(T - 1)`
is strictly positive, so the stated `E[V]` expression strictly exceeds the exact expression. -/
theorem geoD_validCount_discrepancy_pos {T : ℕ} {p : ℝ} (hT : 2 ≤ T) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < ((T : ℝ) - 1) * p ^ 2 * (1 - p) ^ (T - 1) ∧
      geoDExactValidCountExpr p T < geoDStatedValidCountExpr p T := by
  have hT1 : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hpos : 0 < ((T : ℝ) - 1) * p ^ 2 * (1 - p) ^ (T - 1) := by positivity
  refine ⟨hpos, ?_⟩
  rw [geoDExactValidCountExpr_def]; linarith

/-- For every `T ≥ 2` and `0 < p < 1`, the peak-sum discrepancy
`(T - 1) * p * (1 - p)^(T - 1) * ((1 - (1 - p)^T) / 2 + T * p)` is strictly positive, so the stated
`E[A]` expression strictly exceeds the exact expression. -/
theorem geoD_peakSum_discrepancy_pos {T : ℕ} {p : ℝ} (hT : 2 ≤ T) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < ((T : ℝ) - 1) * p * (1 - p) ^ (T - 1) * ((1 - (1 - p) ^ T) / 2 + (T : ℝ) * p) ∧
      geoDExactPeakSumExpr p T < geoDStatedPeakSumExpr p T := by
  have hT1 : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hq1 : 1 - p < 1 := by linarith
  have hqT : (1 - p) ^ T < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hbr : 0 < (1 - (1 - p) ^ T) / 2 + (T : ℝ) * p := by
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    linarith [mul_pos hTpos hp0]
  have hpos : 0 < ((T : ℝ) - 1) * p * (1 - p) ^ (T - 1) *
      ((1 - (1 - p) ^ T) / 2 + (T : ℝ) * p) := by positivity
  refine ⟨hpos, ?_⟩
  rw [geoDExactPeakSumExpr_def]; linarith

/-- Universal `T ≥ 2` failure of the stated PAoI rate expression as an identity in `p ∈ (0, 1)`:
for every integer `T ≥ 2`, there exists `p ∈ (0, 1)` where the exact and stated PAoI rate
expressions differ strictly. -/
theorem geoD_paoi_rateExpr_ne_stated_of_two_le {T : ℕ} (hT : 2 ≤ T) :
    ∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      geoDExactPAoIRateExpr p T ≠ geoDStatedPAoIRateExpr p T := by
  let B : ℝ → ℝ := fun p ↦
    geoDStatedValidCountExpr p T * ((1 - (1 - p) ^ T) / 2 + (T : ℝ) * p) -
      (2 * (T : ℝ) * p +
        (1 - p) ^ (2 * T - 1) * (2 - p * (p / 2 - 2) * ((T : ℝ) - 1)) +
        (1 - p) ^ (T - 1) * (2 * p - 2 - p ^ 2 / 2 - (T : ℝ) * p ^ 2 / 2 + (T : ℝ) ^ 2 * p ^ 2))
  have hcont : Continuous B := by
    dsimp only [B, geoDStatedValidCountExpr]
    fun_prop
  have hB1 : B 1 = (T : ℝ) * ((T : ℝ) - 3 / 2) := by
    dsimp only [B, geoDStatedValidCountExpr]
    rw [sub_self, zero_pow (by omega : 2 * T - 1 ≠ 0), zero_pow (by omega : T - 1 ≠ 0),
      zero_pow (by omega : T ≠ 0)]
    ring
  have hB1_pos : 0 < B 1 := by
    rw [hB1]
    have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    nlinarith
  have hseq : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (nhds (1 : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have hB_lim : Tendsto (fun n : ℕ ↦ B (1 - 1 / ((n : ℝ) + 2))) atTop (nhds (B 1)) :=
    (hcont.tendsto 1).comp hseq
  obtain ⟨N, hN⟩ := (hB_lim.eventually (lt_mem_nhds hB1_pos)).exists
  let r : ℝ := 1 - 1 / ((N : ℝ) + 2)
  have hr0 : 0 < r := by
    dsimp only [r]
    have hN2 : (2 : ℝ) ≤ (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hlt : 1 / ((N : ℝ) + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hr1 : r < 1 := by
    dsimp only [r]
    have hpos : 0 < 1 / ((N : ℝ) + 2) := by positivity
    linarith
  refine ⟨⟨r, hr0.le, hr1.le⟩, hr0, hr1, ?_⟩
  change geoDExactPAoIRateExpr r (T : ℝ) ≠ geoDStatedPAoIRateExpr r (T : ℝ)
  have hT1 : 1 ≤ T := by omega
  rw [geoDExactPAoIRateExpr_natCast r hT1, geoDStatedPAoIRateExpr_natCast r hT1]
  have hq : 0 < 1 - r := sub_pos.mpr hr1
  have hTreal : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hTm1 : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hDs : 0 < geoDStatedValidCountExpr r T := by
    rw [geoDStatedValidCountExpr_def]; positivity
  have hDe : 0 < geoDExactValidCountExpr r T := by
    rw [geoDExactValidCountExpr_def, geoDStatedValidCountExpr_def]
    have hfac : (1 - r) ^ (2 * T - 1) + (1 - r) ^ (T - 1) * ((T : ℝ) - 1) * r + (T : ℝ) * r -
        ((T : ℝ) - 1) * r ^ 2 * (1 - r) ^ (T - 1) =
        (1 - r) ^ (2 * T - 1) + (1 - r) ^ (T - 1) * ((T : ℝ) - 1) * r * (1 - r) +
          (T : ℝ) * r := by ring
    rw [hfac]; positivity
  intro heq
  have hcross : geoDExactPeakSumExpr r T * geoDStatedValidCountExpr r T =
      geoDStatedPeakSumExpr r T * geoDExactValidCountExpr r T := by
    have heq' : geoDExactPeakSumExpr r T / geoDExactValidCountExpr r T =
        geoDStatedPeakSumExpr r T / geoDStatedValidCountExpr r T := by
      simpa only [geoDExactPeakSumExpr_def, geoDStatedPeakSumExpr_def,
        geoDExactValidCountExpr_def, geoDStatedValidCountExpr_def] using heq
    exact (div_eq_div_iff hDe.ne' hDs.ne').mp heq'
  have hr_ne : r ≠ 0 := hr0.ne'
  have hident : geoDStatedPeakSumExpr r T * geoDExactValidCountExpr r T -
      geoDExactPeakSumExpr r T * geoDStatedValidCountExpr r T =
      ((T : ℝ) - 1) * r * (1 - r) ^ (T - 1) * B r := by
    dsimp only [B]
    rw [geoDExactPeakSumExpr_def, geoDStatedPeakSumExpr_def,
      geoDExactValidCountExpr_def, geoDStatedValidCountExpr_def]
    field_simp [hr_ne]; ring
  have hprod_pos : 0 < ((T : ℝ) - 1) * r * (1 - r) ^ (T - 1) * B r := by
    have hBr : 0 < B r := hN
    positivity
  linarith

/-- Boundary agreement at `T = 1`: for every nonzero real `p`, both the exact and stated PAoI rate
expressions evaluate to `2`. -/
theorem geoD_paoi_rateExpr_one {p : ℝ} (hp : p ≠ 0) :
    geoDExactPAoIRateExpr p 1 = 2 ∧ geoDStatedPAoIRateExpr p 1 = 2 := by
  rw [← Nat.cast_one, geoDExactPAoIRateExpr_natCast p le_rfl,
    geoDStatedPAoIRateExpr_natCast p le_rfl]
  constructor <;> (norm_num; field_simp [hp]; ring)

/-! ### 3. Section III-B Intermediate Formula Repairs and Counterexamples -/

private lemma sum_Icc_one_real (m : ℕ) :
    ∑ a ∈ Finset.Icc 1 m, (a : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Finset.insert_right_Ico (by omega : 1 ≤ m + 1), Finset.sum_insert (by simp),
      Finset.Ico_add_one_right_eq_Icc, ih]
    push_cast; ring

private lemma sum_compSimplex_one_filter_lt {T : ℕ} (hT : 1 ≤ T) (g : ℕ → ℝ) :
    ∑ x ∈ (compSimplex 1 T).filter (fun x ↦ x 0 < T), g (x 0) =
      ∑ a ∈ Finset.Icc 1 (T - 1), g a := by
  refine Finset.sum_nbij' (fun x ↦ x 0) (fun a _ ↦ a) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx
    rw [Finset.mem_filter, mem_compSimplex] at hx
    rw [Finset.mem_Icc]
    exact ⟨hx.1.1 0, by omega⟩
  · intro a ha
    rw [Finset.mem_Icc] at ha
    rw [Finset.mem_filter, mem_compSimplex]
    exact ⟨⟨fun _ ↦ ha.1, by simp only [Fin.sum_univ_one]; omega⟩, by dsimp only; omega⟩
  · intro x _; ext i; simp [Fin.fin_one_eq_zero i]
  · intro _ _; rfl

private lemma compSimplex_one_filter_lt_card {T : ℕ} (hT : 1 ≤ T) :
    ∑ _x ∈ (compSimplex 1 T).filter (fun x ↦ x 0 < T), (1 : ℝ) = (T : ℝ) - 1 := by
  rw [sum_compSimplex_one_filter_lt hT (fun _ ↦ (1 : ℝ)), Finset.sum_const, Nat.card_Icc,
    nsmul_eq_mul, mul_one, Nat.add_sub_cancel, Nat.cast_sub hT, Nat.cast_one]

private lemma compSimplex_one_filter_lt_sum {T : ℕ} (hT : 1 ≤ T) :
    ∑ x ∈ (compSimplex 1 T).filter (fun x ↦ x 0 < T), (x 0 : ℝ) =
      ((T : ℝ) - 1) * (T : ℝ) / 2 := by
  rw [sum_compSimplex_one_filter_lt hT (fun a ↦ (a : ℝ)), sum_Icc_one_real,
    Nat.cast_sub hT, Nat.cast_one]; ring

private lemma compSimplex_one_filter_eq {T : ℕ} (hT : 1 ≤ T) :
    (compSimplex 1 T).filter (fun x ↦ x 0 = T) = {fun _ ↦ T} := by
  ext x
  simp only [Finset.mem_filter, mem_compSimplex, Finset.mem_singleton]
  exact ⟨fun ⟨_, hx⟩ ↦ funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact hx,
    fun h ↦ h ▸ ⟨⟨fun _ ↦ hT, by simp⟩, rfl⟩⟩

private lemma compSimplex_avg_last_add_remTime {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) :
    (∑ y ∈ compSimplex k T, ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ))) /
        (Nat.choose T k : ℝ) = (2 * (T : ℝ) - (k : ℝ) + 1) / ((k : ℝ) + 1) := by
  rw [Finset.sum_add_distrib, add_div, compSimplex_avg_coord hkT, compSimplex_avg_remTime hkT]
  field_simp; ring

/-- Sharp unconditioned sum formula for the first subcase-1 peak `y_k + y_{k+1} + x_1` over
`x₁ < T` and `y ∈ compSimplex k T`, divided by `T * choose T k`. -/
theorem compSimplex_avg_sub1_peak1_uncond {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) :
    (∑ x ∈ (compSimplex 1 T).filter (fun x ↦ x 0 < T),
        ∑ y ∈ compSimplex k T,
          ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ) + (x 0 : ℝ))) /
        ((T : ℝ) * (Nat.choose T k : ℝ)) =
      ((T : ℝ) - 1) * ((k : ℝ) * (T : ℝ) + 5 * (T : ℝ) - 2 * (k : ℝ) + 2) /
        (2 * (T : ℝ) * ((k : ℝ) + 1)) := by
  have hT : 1 ≤ T := le_trans hk hkT
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hck : (0 : ℝ) < Nat.choose T k := Nat.cast_pos.mpr (Nat.choose_pos hkT)
  have hinner : ∀ x : Fin 1 → ℕ,
      ∑ y ∈ compSimplex k T,
          ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ) + (x 0 : ℝ)) =
        (∑ y ∈ compSimplex k T,
          ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ))) +
        (x 0 : ℝ) * (Nat.choose T k : ℝ) := fun x ↦ by
    rw [Finset.sum_add_distrib, Finset.sum_const, compSimplex_card, nsmul_eq_mul, mul_comm]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
    show (((compSimplex 1 T).filter (fun x ↦ x 0 < T)).card : ℝ) =
        ∑ _x ∈ (compSimplex 1 T).filter (fun x ↦ x 0 < T), (1 : ℝ) by simp,
    compSimplex_one_filter_lt_card hT, compSimplex_one_filter_lt_sum hT,
    add_div, mul_div_mul_comm, compSimplex_avg_last_add_remTime hk hkT,
    mul_div_mul_right _ _ hck.ne']
  field_simp [hTne]; ring

/-- Sharp conditioned expectation for the first subcase-1 peak `y_k + y_{k+1} + x_1` given `x₁ < T`,
divided by `(T - 1) * choose T k` (`2 ≤ T`, `1 ≤ k ≤ T`). -/
theorem compSimplex_avg_sub1_peak1_cond {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) (hT2 : 2 ≤ T) :
    (∑ x ∈ (compSimplex 1 T).filter (fun x ↦ x 0 < T),
        ∑ y ∈ compSimplex k T,
          ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ) + (x 0 : ℝ))) /
        (((T : ℝ) - 1) * (Nat.choose T k : ℝ)) =
      ((k : ℝ) * (T : ℝ) - 2 * (k : ℝ) + 5 * (T : ℝ) + 2) / (2 * ((k : ℝ) + 1)) := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hTm1 : (T : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
    linarith
  have hck : (Nat.choose T k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hkT)).ne'
  have hu := compSimplex_avg_sub1_peak1_uncond hk hkT
  have hscale : ∀ S : ℝ, S / (((T : ℝ) - 1) * (Nat.choose T k : ℝ)) =
      ((T : ℝ) / ((T : ℝ) - 1)) * (S / ((T : ℝ) * (Nat.choose T k : ℝ))) := fun S ↦ by
    field_simp [hTne, hTm1, hck]
  rw [hscale, hu]; field_simp [hTne, hTm1]; ring

/-- Concrete `T = 3, k = 1` counterexample refuting the stated subcase-1 first peak display under
both unconditioned (`3 ≠ 7 / 2`) and conditioned (`9 / 2 ≠ 7 / 2`) normalizations. -/
theorem sub1_peak1_counterexample :
    ((∑ x ∈ (compSimplex 1 3).filter (fun x ↦ x 0 < 3),
        ∑ y ∈ compSimplex 1 3, ((y 0 : ℝ) + (remTime 3 y : ℝ) + (x 0 : ℝ))) /
        ((3 : ℝ) * (Nat.choose 3 1 : ℝ)) = 3 ∧
      (3 : ℝ) ≠ ((1 : ℝ) * 3 - 1 + 5 * 3 - 3) / (2 * 1 + 2)) ∧
    ((∑ x ∈ (compSimplex 1 3).filter (fun x ↦ x 0 < 3),
        ∑ y ∈ compSimplex 1 3, ((y 0 : ℝ) + (remTime 3 y : ℝ) + (x 0 : ℝ))) /
        (((3 : ℝ) - 1) * (Nat.choose 3 1 : ℝ)) = 9 / 2 ∧
      (9 / 2 : ℝ) ≠ ((1 : ℝ) * 3 - 1 + 5 * 3 - 3) / (2 * 1 + 2)) := by
  have hu := compSimplex_avg_sub1_peak1_uncond (k := 1) (T := 3) le_rfl (by decide)
  have hc := compSimplex_avg_sub1_peak1_cond (k := 1) (T := 3) le_rfl (by decide) (by decide)
  exact ⟨⟨hu.trans (by norm_num), by norm_num⟩, ⟨hc.trans (by norm_num), by norm_num⟩⟩

/-- Sharp unconditioned sum formula for the second subcase-1 peak `y_{k+1} + T` over `x₁ < T` and
`y ∈ compSimplex k T`, divided by `T * choose T k`. -/
theorem compSimplex_avg_sub1_peak2_uncond {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) :
    (∑ _x ∈ (compSimplex 1 T).filter (fun x ↦ x 0 < T),
        ∑ y ∈ compSimplex k T, ((remTime T y : ℝ) + (T : ℝ))) /
        ((T : ℝ) * (Nat.choose T k : ℝ)) =
      ((T : ℝ) - 1) * ((k : ℝ) * (T : ℝ) + 2 * (T : ℝ) - (k : ℝ)) /
        ((T : ℝ) * ((k : ℝ) + 1)) := by
  have hT : 1 ≤ T := le_trans hk hkT
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hck : (0 : ℝ) < Nat.choose T k := Nat.cast_pos.mpr (Nat.choose_pos hkT)
  have hfac : ∑ _x ∈ (compSimplex 1 T).filter (fun x ↦ x 0 < T),
        ∑ y ∈ compSimplex k T, ((remTime T y : ℝ) + (T : ℝ)) =
      (∑ _x ∈ (compSimplex 1 T).filter (fun x ↦ x 0 < T), (1 : ℝ)) *
        ∑ y ∈ compSimplex k T, ((remTime T y : ℝ) + (T : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hfac, compSimplex_one_filter_lt_card hT, mul_div_mul_comm, Finset.sum_add_distrib,
    Finset.sum_const, compSimplex_card, nsmul_eq_mul, add_div, compSimplex_avg_remTime hkT,
    mul_div_cancel_left₀ (T : ℝ) hck.ne']
  field_simp [hTne]; ring

/-- Sharp conditioned expectation for the second subcase-1 peak `y_{k+1} + T` given `x₁ < T`,
divided by `(T - 1) * choose T k` (`2 ≤ T`, `1 ≤ k ≤ T`). -/
theorem compSimplex_avg_sub1_peak2_cond {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) (hT2 : 2 ≤ T) :
    (∑ _x ∈ (compSimplex 1 T).filter (fun x ↦ x 0 < T),
        ∑ y ∈ compSimplex k T, ((remTime T y : ℝ) + (T : ℝ))) /
        (((T : ℝ) - 1) * (Nat.choose T k : ℝ)) =
      ((k : ℝ) * (T : ℝ) + 2 * (T : ℝ) - (k : ℝ)) / ((k : ℝ) + 1) := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hTm1 : (T : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
    linarith
  have hck : (Nat.choose T k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hkT)).ne'
  have hu := compSimplex_avg_sub1_peak2_uncond hk hkT
  have hscale : ∀ S : ℝ, S / (((T : ℝ) - 1) * (Nat.choose T k : ℝ)) =
      ((T : ℝ) / ((T : ℝ) - 1)) * (S / ((T : ℝ) * (Nat.choose T k : ℝ))) := fun S ↦ by
    field_simp [hTne, hTm1, hck]
  rw [hscale, hu]; field_simp [hTne, hTm1]

/-- Concrete `T = 3, k = 1` counterexample refuting the stated subcase-1 second peak display under
both unconditioned (`8 / 3 ≠ 23 / 9`) and conditioned (`4 ≠ 23 / 9`) normalizations. -/
theorem sub1_peak2_counterexample :
    ((∑ _x ∈ (compSimplex 1 3).filter (fun x ↦ x 0 < 3),
        ∑ y ∈ compSimplex 1 3, ((remTime 3 y : ℝ) + (3 : ℝ))) /
        ((3 : ℝ) * (Nat.choose 3 1 : ℝ)) = 8 / 3 ∧
      (8 / 3 : ℝ) ≠ ((3 : ℝ) - 1) / 2 + (((3 : ℝ) - 1) / 3) * (3 - 1 * (3 + 1) / (3 * (1 + 1)))) ∧
    ((∑ _x ∈ (compSimplex 1 3).filter (fun x ↦ x 0 < 3),
        ∑ y ∈ compSimplex 1 3, ((remTime 3 y : ℝ) + (3 : ℝ))) /
        (((3 : ℝ) - 1) * (Nat.choose 3 1 : ℝ)) = 4 ∧
      (4 : ℝ) ≠ ((3 : ℝ) - 1) / 2 + (((3 : ℝ) - 1) / 3) * (3 - 1 * (3 + 1) / (3 * (1 + 1)))) := by
  have hu := compSimplex_avg_sub1_peak2_uncond (k := 1) (T := 3) le_rfl (by decide)
  have hc := compSimplex_avg_sub1_peak2_cond (k := 1) (T := 3) le_rfl (by decide) (by decide)
  exact ⟨⟨hu.trans (by norm_num), by norm_num⟩, ⟨hc.trans (by norm_num), by norm_num⟩⟩

/-- Sharp conditioned expectation for the subcase-2 peak `y_k + y_{k+1} + x_1` at `x₁ = T`,
divided by `choose T k` (`1 ≤ k ≤ T`). -/
theorem compSimplex_avg_sub2_peak1_cond {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) :
    (∑ x ∈ (compSimplex 1 T).filter (fun x ↦ x 0 = T),
        ∑ y ∈ compSimplex k T,
          ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ) + (x 0 : ℝ))) /
        (Nat.choose T k : ℝ) =
      ((k : ℝ) * (T : ℝ) + 3 * (T : ℝ) - (k : ℝ) + 1) / ((k : ℝ) + 1) := by
  have hT : 1 ≤ T := le_trans hk hkT
  have hck : (0 : ℝ) < Nat.choose T k := Nat.cast_pos.mpr (Nat.choose_pos hkT)
  rw [compSimplex_one_filter_eq hT, Finset.sum_singleton, Finset.sum_add_distrib,
    Finset.sum_const, compSimplex_card, nsmul_eq_mul, add_div,
    compSimplex_avg_last_add_remTime hk hkT, mul_div_cancel_left₀ (T : ℝ) hck.ne']
  field_simp; ring

/-- Sharp unconditioned sum formula for the subcase-2 peak `y_k + y_{k+1} + x_1` at `x₁ = T`,
divided by `T * choose T k` (`1 ≤ k ≤ T`). -/
theorem compSimplex_avg_sub2_peak1_uncond {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) :
    (∑ x ∈ (compSimplex 1 T).filter (fun x ↦ x 0 = T),
        ∑ y ∈ compSimplex k T,
          ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ) + (x 0 : ℝ))) /
        ((T : ℝ) * (Nat.choose T k : ℝ)) =
      ((k : ℝ) * (T : ℝ) + 3 * (T : ℝ) - (k : ℝ) + 1) / ((T : ℝ) * ((k : ℝ) + 1)) := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_comm (T : ℝ), ← div_div, compSimplex_avg_sub2_peak1_cond hk hkT]
  field_simp [hTne]

/-- Concrete `T = 3, k = 1` counterexample refuting the stated subcase-2 peak display under both
unconditioned (`2 ≠ 4 / 3`) and conditioned (`6 ≠ 4 / 3`) normalizations. -/
theorem sub2_peak1_counterexample :
    ((∑ x ∈ (compSimplex 1 3).filter (fun x ↦ x 0 = 3),
        ∑ y ∈ compSimplex 1 3, ((y 0 : ℝ) + (remTime 3 y : ℝ) + (x 0 : ℝ))) /
        ((3 : ℝ) * (Nat.choose 3 1 : ℝ)) = 2 ∧
      (2 : ℝ) ≠ 2 - 1 * ((3 : ℝ) + 1) / (3 * (1 + 1))) ∧
    ((∑ x ∈ (compSimplex 1 3).filter (fun x ↦ x 0 = 3),
        ∑ y ∈ compSimplex 1 3, ((y 0 : ℝ) + (remTime 3 y : ℝ) + (x 0 : ℝ))) /
        (Nat.choose 3 1 : ℝ) = 6 ∧
      (6 : ℝ) ≠ 2 - 1 * ((3 : ℝ) + 1) / (3 * (1 + 1))) := by
  have hu := compSimplex_avg_sub2_peak1_uncond (k := 1) (T := 3) le_rfl (by decide)
  have hc := compSimplex_avg_sub2_peak1_cond (k := 1) (T := 3) le_rfl (by decide)
  exact ⟨⟨hu.trans (by norm_num), by norm_num⟩, ⟨hc.trans (by norm_num), by norm_num⟩⟩

/-- For every `2 ≤ T`, `1 ≤ k ≤ T`, and `0 < p < 1`, the exact conditional valid update count
`E[V | k, 1]` is strictly smaller than the Table II entry `2 - 1 / T`. -/
theorem stateCondExp_blockValidCount_pos_one_lt_stated {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (hT2 : 2 ≤ T) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    stateCondExp T k 1 p (blockValidCount T) < 2 - 1 / (T : ℝ) := by
  rw [stateCondExp_blockValidCount_pos_one hk hkT hp0 hp1]
  have hT1 : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
    linarith
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hgap : 0 < (k : ℝ) * ((T : ℝ) - 1) / (T : ℝ) ^ 2 := by positivity
  linarith

/-- For every `2 ≤ T`, `1 ≤ k ≤ T`, and `0 < p < 1`, `E[V | k, 1]` differs from `2 - 1 / T`. -/
theorem stateCondExp_blockValidCount_pos_one_ne_stated {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (hT2 : 2 ≤ T) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    stateCondExp T k 1 p (blockValidCount T) ≠ 2 - 1 / (T : ℝ) :=
  (stateCondExp_blockValidCount_pos_one_lt_stated hk hkT hT2 hp0 hp1).ne

/-- For every `2 ≤ T`, `1 ≤ k ≤ T`, and `0 < p < 1`, the exact conditional peak sum `E[A | k, 1]`
is strictly smaller than the stated formula. -/
theorem stateCondExp_blockPeakSum_pos_one_lt_stated {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (hT2 : 2 ≤ T) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    stateCondExp T k 1 p (blockPeakSum T) <
      ((3 * (T : ℝ) - 1) * ((k : ℝ) * ((T : ℝ) - 1) + 3 * (T : ℝ) + 1)) /
        (2 * (T : ℝ) * ((k : ℝ) + 1)) := by
  rw [stateCondExp_blockPeakSum_pos_one hk hkT hp0 hp1]
  have hT1 : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
    linarith
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1 : 0 < ((T : ℝ) - 1) / (2 * (T : ℝ)) := by positivity
  have h2 : 0 < (k : ℝ) * ((T : ℝ) - 1) / (T : ℝ) := by positivity
  have heq : 3 * (T : ℝ) + 1 + (k : ℝ) * ((T : ℝ) - 1) =
      (k : ℝ) * ((T : ℝ) - 1) + 3 * (T : ℝ) + 1 := by ring
  rw [heq]; linarith

/-- For every `2 ≤ T`, `1 ≤ k ≤ T`, and `0 < p < 1`, `E[A | k, 1]` differs from the stated
Table II `(k, 1)` formula. -/
theorem stateCondExp_blockPeakSum_pos_one_ne_stated {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (hT2 : 2 ≤ T) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    stateCondExp T k 1 p (blockPeakSum T) ≠
      ((3 * (T : ℝ) - 1) * ((k : ℝ) * ((T : ℝ) - 1) + 3 * (T : ℝ) + 1)) /
        (2 * (T : ℝ) * ((k : ℝ) + 1)) :=
  (stateCondExp_blockPeakSum_pos_one_lt_stated hk hkT hT2 hp0 hp1).ne

/-- Concrete `T = 3, k = 1, p = 1 / 2` counterexample refuting the stated `E[A | k, 1]` display
(`7 ≠ 8`). -/
theorem peakSum_pos_one_stated_counterexample :
    stateCondExp 3 1 1 ⟨1 / 2, by norm_num⟩ (blockPeakSum 3) = 7 ∧
      stateCondExp 3 1 1 ⟨1 / 2, by norm_num⟩ (blockPeakSum 3) ≠
        ((3 * (3 : ℝ) - 1) * (1 * (3 - 1) + 3 * 3 + 1)) / (2 * 3 * (1 + 1)) := by
  have h := stateCondExp_blockPeakSum_pos_one_counterexample.1
  exact ⟨h, by rw [h]; norm_num⟩

/-- Every interior trapezoid expectation `E[Q_i]` (`3 ≤ i ≤ n`) on `compSimplex n T` strictly
exceeds (by a factor of `2`) the stated formula. -/
theorem compSimplex_avg_trapezoid_ne_stated {n T : ℕ} (hn : 2 ≤ n) (hnT : n ≤ T)
    (j : Fin (n - 2)) :
    (∑ x ∈ compSimplex n T, (x ⟨j.1 + 2, by omega⟩ : ℝ) *
        (2 * (x ⟨j.1 + 1, by omega⟩ : ℝ) + 1 + (x ⟨j.1 + 2, by omega⟩ : ℝ)) / 2) /
        (Nat.choose T n : ℝ) ≠
      ((T : ℝ) + 1) * ((T : ℝ) + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  rw [compSimplex_avg_trapezoid hn hnT j]
  have hpos : 0 < ((T : ℝ) + 1) * ((T : ℝ) + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    positivity
  have hdouble : 2 * ((T : ℝ) + 1) * ((T : ℝ) + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
      2 * (((T : ℝ) + 1) * ((T : ℝ) + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by ring
  rw [hdouble]; linarith

/-- Concrete `T = 3, n = 3` counterexample refuting the stated interior trapezoid formula
(`2 ≠ 1`). -/
theorem interior_trapezoid_counterexample :
    (∑ x ∈ compSimplex 3 3, (x 2 : ℝ) * (2 * (x 1 : ℝ) + 1 + (x 2 : ℝ)) / 2) /
        (Nat.choose 3 3 : ℝ) = 2 ∧
      (2 : ℝ) ≠ ((3 : ℝ) + 1) * ((3 : ℝ) + 2) / (((3 : ℝ) + 1) * ((3 : ℝ) + 2)) :=
  compSimplex_avg_trapezoid_counterexample.1

/-- Exact conditional expectation of the remainder trapezoid `Q_{n+1}` on `compSimplex n T` for all
`1 ≤ n ≤ T`. -/
theorem compSimplex_avg_remTrapezoid {n T : ℕ} (hn : 1 ≤ n) (hnT : n ≤ T) :
    (∑ x ∈ compSimplex n T,
        (remTime T x : ℝ) *
          (2 * (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℝ) + 1 + (remTime T x : ℝ)) / 2) /
        (Nat.choose T n : ℝ) =
      2 * ((T : ℝ) + 1) * ((T : ℝ) - (n : ℝ)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hexp : ∑ x ∈ compSimplex n T,
        (remTime T x : ℝ) *
          (2 * (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℝ) + 1 + (remTime T x : ℝ)) / 2 =
      (∑ x ∈ compSimplex n T,
          (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℝ) * (remTime T x : ℝ)) +
        (1 / 2 : ℝ) * (∑ x ∈ compSimplex n T, (remTime T x : ℝ)) +
        (1 / 2 : ℝ) * (∑ x ∈ compSimplex n T, (remTime T x : ℝ) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, add_div, add_div, mul_div_assoc, mul_div_assoc,
    compSimplex_avg_last_mul_remTime hn hnT, compSimplex_avg_remTime hnT,
    compSimplex_avg_remTime_sq hnT]
  field_simp; ring

/-- For every `1 ≤ n < T`, the exact remainder trapezoid expectation `E[Q_{n+1}]` is strictly
smaller than the stated formula. -/
theorem compSimplex_avg_remTrapezoid_lt_stated {n T : ℕ} (hn : 1 ≤ n) (hnT : n < T) :
    (∑ x ∈ compSimplex n T,
        (remTime T x : ℝ) *
          (2 * (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℝ) + 1 + (remTime T x : ℝ)) / 2) /
        (Nat.choose T n : ℝ) <
      (2 * (T : ℝ) * (2 * (T : ℝ) + 3) - (n : ℝ) ^ 2 - 3 * (n : ℝ) * ((T : ℝ) + 2)) /
        (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  rw [compSimplex_avg_remTrapezoid hn hnT.le]
  have hTn : (0 : ℝ) < (T : ℝ) - (n : ℝ) := sub_pos.mpr (by exact_mod_cast hnT)
  have hdiff : (2 * (T : ℝ) * (2 * (T : ℝ) + 3) - (n : ℝ) ^ 2 - 3 * (n : ℝ) * ((T : ℝ) + 2)) /
        (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) -
      2 * ((T : ℝ) + 1) * ((T : ℝ) - (n : ℝ)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
      ((T : ℝ) - (n : ℝ)) * ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    field_simp; ring
  have hpos : 0 < ((T : ℝ) - (n : ℝ)) * ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    positivity
  linarith

/-- Concrete `T = 3, n = 2` counterexample refuting the stated remainder trapezoid formula
(`2 / 3 ≠ 5 / 6`). -/
theorem remTrapezoid_counterexample :
    (∑ x ∈ compSimplex 2 3, (remTime 3 x : ℝ) * (2 * (x 1 : ℝ) + 1 + (remTime 3 x : ℝ)) / 2) /
        (Nat.choose 3 2 : ℝ) = 2 / 3 ∧
      (2 / 3 : ℝ) ≠
        (2 * (3 : ℝ) * (2 * 3 + 3) - (2 : ℝ) ^ 2 - 3 * 2 * (3 + 2)) /
          (2 * (2 + 1) * (2 + 2)) := by
  have h := compSimplex_avg_remTrapezoid (n := 2) (T := 3) (by decide) (by decide)
  exact ⟨h.trans (by norm_num), by norm_num⟩

/-- For every `2 ≤ n < T` and `0 < p < 1`, the exact conditional area `E[Q | 0, n]` is strictly
smaller than the stated `(0, n)` prose display. -/
theorem stateCondExp_blockArea_zero_ge_two_lt_stated {n T : ℕ} (hn : 2 ≤ n) (hnT : n < T)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    stateCondExp T 0 n p (blockArea T) <
      (-(n : ℝ) ^ 2 + (n : ℝ) * (8 * (T : ℝ) ^ 2 + 13 * (T : ℝ) + 2) +
          10 * (T : ℝ) ^ 2 + 8 * (T : ℝ) - 4) /
        (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  rw [stateCondExp_blockArea_zero_ge_two hn hnT.le hp0 hp1]
  have hTn : (0 : ℝ) < (T : ℝ) - (n : ℝ) := sub_pos.mpr (by exact_mod_cast hnT)
  have hdiff : (-(n : ℝ) ^ 2 + (n : ℝ) * (8 * (T : ℝ) ^ 2 + 13 * (T : ℝ) + 2) +
          10 * (T : ℝ) ^ 2 + 8 * (T : ℝ) - 4) /
        (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) -
      ((T : ℝ) + 1) * (-2 + 5 * (T : ℝ) + (n : ℝ) * (2 + 4 * (T : ℝ))) /
        (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
      ((T : ℝ) - (n : ℝ)) * ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    field_simp; ring
  have hpos : 0 < ((T : ℝ) - (n : ℝ)) * ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    positivity
  linarith

/-- Concrete `T = 3, n = 2, p = 1 / 2` counterexample refuting the stated `(0, n)` area display
(`41 / 3 ≠ 83 / 6`). -/
theorem blockArea_zero_ge_two_stated_counterexample :
    stateCondExp 3 0 2 ⟨1 / 2, by norm_num⟩ (blockArea 3) = 41 / 3 ∧
      (41 / 3 : ℝ) ≠
        (-(2 : ℝ) ^ 2 + 2 * (8 * (3 : ℝ) ^ 2 + 13 * 3 + 2) + 10 * (3 : ℝ) ^ 2 + 8 * 3 - 4) /
          (2 * (2 + 1) * (2 + 2)) :=
  compSimplex_avg_trapezoid_counterexample.2

/-- Concrete `T = 3, k = 1, n = 2, p = 1 / 2` counterexample refuting the stated `(k, n)` prose
area display (`11 ≠ -13 / 24`). -/
theorem blockArea_pos_ge_two_stated_counterexample :
    let stated : ℝ :=
      -((1 : ℝ) * ((2 : ℝ) ^ 2 + 2 * (-(4 : ℝ) ^ 2 - 5 * 3 + 2) - 2 * (3 : ℝ) ^ 2 + 8 * 3 + 12) +
          (2 : ℝ) ^ 2 - 2 * (10 * (3 : ℝ) ^ 2 + 17 * 3 + 4 - 2 * 3 * (7 * 3 + 8))) /
        (2 * (1 + 1) * (2 + 1) * (2 + 2))
    stateCondExp 3 1 2 ⟨1 / 2, by norm_num⟩ (blockArea 3) = 11 ∧
      stated = -13 / 24 ∧ (11 : ℝ) ≠ stated := by
  have hex := stateCondExp_blockArea_pos_ge_two (k := 1) (n := 2) (T := 3)
    le_rfl (by decide) le_rfl (by decide) (p := ⟨1 / 2, by norm_num⟩)
    (by norm_num) (by norm_num)
  dsimp only
  rw [hex]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- For every `1 ≤ k ≤ T` and `0 < p < 1`, the exact conditional area `E[Q | (k, 0)]` is strictly
smaller (by `T / 2`) than the stated formula. -/
theorem stateCondExp_blockArea_pos_zero_lt_stated {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    stateCondExp T k 0 p (blockArea T) <
      (T : ℝ) * (((k : ℝ) + 5) * (T : ℝ) + 4) / (2 * ((k : ℝ) + 1)) := by
  rw [stateCondExp_blockArea_pos_zero hk hkT hp0 hp1]
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hdiff : (T : ℝ) * (((k : ℝ) + 5) * (T : ℝ) + 4) / (2 * ((k : ℝ) + 1)) -
      (T : ℝ) * (3 + 5 * (T : ℝ) + (k : ℝ) * ((T : ℝ) - 1)) / (2 * ((k : ℝ) + 1)) =
      (T : ℝ) / 2 := by
    field_simp; ring
  linarith [show (0 : ℝ) < (T : ℝ) / 2 by positivity]

/-- Concrete `T = 2, k = 1, p = 1 / 2` counterexample refuting the stated `(k, 0)` area formula
(`7 ≠ 8`). -/
theorem blockArea_pos_zero_stated_counterexample :
    stateCondExp 2 1 0 ⟨1 / 2, by norm_num⟩ (blockArea 2) = 7 ∧
      (7 : ℝ) ≠ (2 : ℝ) * ((1 + 5) * 2 + 4) / (2 * (1 + 1)) := by
  have h := stateCondExp_blockArea_pos_zero (k := 1) (T := 2) le_rfl (by decide)
    (p := ⟨1 / 2, by norm_num⟩) (by norm_num) (by norm_num)
  exact ⟨h.trans (by norm_num), by norm_num⟩

private lemma compSimplex_one_avg_coord {T : ℕ} (hT : 1 ≤ T) :
    (∑ x ∈ compSimplex 1 T, (x 0 : ℝ)) / (T : ℝ) = ((T : ℝ) + 1) / 2 := by
  have h := compSimplex_avg_coord hT (0 : Fin 1)
  simp only [Nat.choose_one_right, Nat.cast_one] at h
  rw [h]; ring

private lemma compSimplex_one_avg_sq {T : ℕ} (hT : 1 ≤ T) :
    (∑ x ∈ compSimplex 1 T, (x 0 : ℝ) ^ 2) / (T : ℝ) =
      ((T : ℝ) + 1) * (2 * (T : ℝ) + 1) / 6 := by
  have h := compSimplex_avg_sq hT (0 : Fin 1)
  simp only [Nat.choose_one_right, Nat.cast_one] at h
  rw [h]; ring

/-- Exact conditional expectation of the first trapezoid area term in state `(k, 1)` over
`compSimplex 1 T × compSimplex k T` for `1 ≤ k ≤ T`. -/
theorem compSimplex_avg_pos_one_q1 {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) :
    (∑ x ∈ compSimplex 1 T, ∑ y ∈ compSimplex k T,
        ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ) + 1 / 2 +
          (x 0 : ℝ) / 2) * (x 0 : ℝ)) /
        ((T : ℝ) * (Nat.choose T k : ℝ)) =
      ((T : ℝ) + 1) * (2 * (k : ℝ) * (T : ℝ) - 2 * (k : ℝ) + 14 * (T : ℝ) + 10) /
        (12 * ((k : ℝ) + 1)) := by
  have hT : 1 ≤ T := le_trans hk hkT
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hck : (Nat.choose T k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hkT)).ne'
  let L : (Fin k → ℕ) → ℝ :=
    fun y ↦ (y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ)
  have hinner : ∀ x : Fin 1 → ℕ,
      ∑ y ∈ compSimplex k T, (L y + 1 / 2 + (x 0 : ℝ) / 2) * (x 0 : ℝ) =
        (∑ y ∈ compSimplex k T, L y) * (x 0 : ℝ) +
          (Nat.choose T k : ℝ) * ((1 / 2 : ℝ) * (x 0 : ℝ) + (1 / 2 : ℝ) * (x 0 : ℝ) ^ 2) :=
    fun x ↦ by
      have hpt : ∀ y : Fin k → ℕ,
          (L y + 1 / 2 + (x 0 : ℝ) / 2) * (x 0 : ℝ) =
            L y * (x 0 : ℝ) + ((1 / 2 : ℝ) * (x 0 : ℝ) + (1 / 2 : ℝ) * (x 0 : ℝ) ^ 2) :=
        fun y ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, compSimplex_card,
        nsmul_eq_mul]; ring
  simp_rw [L] at hinner
  have hsum1 :
      (∑ x ∈ compSimplex 1 T, ((1 / 2 : ℝ) * (x 0 : ℝ) + (1 / 2 : ℝ) * (x 0 : ℝ) ^ 2)) /
          (T : ℝ) =
        1 / 2 * (((T : ℝ) + 1) / 2) + 1 / 2 * (((T : ℝ) + 1) * (2 * (T : ℝ) + 1) / 6) := by
    rw [Finset.sum_add_distrib, add_div, ← Finset.mul_sum, ← Finset.mul_sum, mul_div_assoc,
      mul_div_assoc, compSimplex_one_avg_coord hT, compSimplex_one_avg_sq hT]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_div,
    mul_comm (T : ℝ) (Nat.choose T k : ℝ), mul_div_mul_left _ _ hck, mul_div_mul_comm,
    compSimplex_avg_last_add_remTime hk hkT, compSimplex_one_avg_coord hT, hsum1]
  field_simp [hTne]; ring

/-- Exact evaluation of the literal first trapezoid integrand without the `+ 1 / 2` parity term over
`compSimplex 1 T × compSimplex k T` for `1 ≤ k ≤ T`. -/
theorem compSimplex_avg_pos_one_q1_literal {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) :
    (∑ x ∈ compSimplex 1 T, ∑ y ∈ compSimplex k T,
        ((y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ) + (x 0 : ℝ) / 2) *
          (x 0 : ℝ)) /
        ((T : ℝ) * (Nat.choose T k : ℝ)) =
      ((T : ℝ) + 1) * (2 * (k : ℝ) * (T : ℝ) - 5 * (k : ℝ) + 14 * (T : ℝ) + 7) /
        (12 * ((k : ℝ) + 1)) := by
  have hT : 1 ≤ T := le_trans hk hkT
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hck : (Nat.choose T k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hkT)).ne'
  let L : (Fin k → ℕ) → ℝ :=
    fun y ↦ (y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) + (remTime T y : ℝ)
  have hinner : ∀ x : Fin 1 → ℕ,
      ∑ y ∈ compSimplex k T, (L y + (x 0 : ℝ) / 2) * (x 0 : ℝ) =
        (∑ y ∈ compSimplex k T, L y) * (x 0 : ℝ) +
          (Nat.choose T k : ℝ) * ((1 / 2 : ℝ) * (x 0 : ℝ) ^ 2) := fun x ↦ by
    have hpt : ∀ y : Fin k → ℕ,
        (L y + (x 0 : ℝ) / 2) * (x 0 : ℝ) = L y * (x 0 : ℝ) + (1 / 2 : ℝ) * (x 0 : ℝ) ^ 2 :=
      fun y ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, compSimplex_card,
      nsmul_eq_mul]; ring
  simp_rw [L] at hinner
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_div,
    mul_comm (T : ℝ) (Nat.choose T k : ℝ), mul_div_mul_left _ _ hck, mul_div_mul_comm,
    compSimplex_avg_last_add_remTime hk hkT, compSimplex_one_avg_coord hT,
    ← Finset.mul_sum, mul_div_assoc, compSimplex_one_avg_sq hT]
  field_simp [hTne]; ring

/-- Concrete `T = 2, k = 1` counterexample separating the exact first trapezoid expectation (`5`),
the literal integrand expectation (`17 / 4`), and the printed formula (`23 / 4`). -/
theorem pos_one_q1_stated_counterexample :
    let exactQ1 : ℝ :=
      (∑ x ∈ compSimplex 1 2, ∑ y ∈ compSimplex 1 2,
          ((y 0 : ℝ) + (remTime 2 y : ℝ) + 1 / 2 + (x 0 : ℝ) / 2) * (x 0 : ℝ)) /
        ((2 : ℝ) * (Nat.choose 2 1 : ℝ))
    let literalQ1 : ℝ :=
      (∑ x ∈ compSimplex 1 2, ∑ y ∈ compSimplex 1 2,
          ((y 0 : ℝ) + (remTime 2 y : ℝ) + (x 0 : ℝ) / 2) * (x 0 : ℝ)) /
        ((2 : ℝ) * (Nat.choose 2 1 : ℝ))
    let printedQ1 : ℝ :=
      ((2 : ℝ) + 1) * (2 * 1 * 2 + 1 + 14 * 2 + 13) / (12 * (1 + 1))
    exactQ1 = 5 ∧ literalQ1 = 17 / 4 ∧ printedQ1 = 23 / 4 ∧
      exactQ1 ≠ printedQ1 ∧ literalQ1 ≠ printedQ1 ∧ exactQ1 ≠ literalQ1 := by
  have he := compSimplex_avg_pos_one_q1 (k := 1) (T := 2) le_rfl (by decide)
  have hl := compSimplex_avg_pos_one_q1_literal (k := 1) (T := 2) le_rfl (by decide)
  have he5 :
      (∑ x ∈ compSimplex 1 2, ∑ y ∈ compSimplex 1 2,
          ((y 0 : ℝ) + (remTime 2 y : ℝ) + 1 / 2 + (x 0 : ℝ) / 2) * (x 0 : ℝ)) /
        ((2 : ℝ) * (Nat.choose 2 1 : ℝ)) = 5 := by
    simpa using he.trans (by norm_num)
  have hl17 :
      (∑ x ∈ compSimplex 1 2, ∑ y ∈ compSimplex 1 2,
          ((y 0 : ℝ) + (remTime 2 y : ℝ) + (x 0 : ℝ) / 2) * (x 0 : ℝ)) /
        ((2 : ℝ) * (Nat.choose 2 1 : ℝ)) = 17 / 4 := by
    simpa using hl.trans (by norm_num)
  have hp23 : ((2 : ℝ) + 1) * (2 * 1 * 2 + 1 + 14 * 2 + 13) / (12 * (1 + 1)) = 23 / 4 := by
    norm_num
  refine ⟨he5, hl17, hp23, ?_, ?_, ?_⟩
  · rw [he5, hp23]; norm_num
  · rw [hl17, hp23]; norm_num
  · rw [he5, hl17]; norm_num

/-- Exact conditional expectation of the second trapezoid area term in state `(k, 1)` over
`compSimplex 1 T × compSimplex k T` for `1 ≤ k ≤ T`. -/
theorem compSimplex_avg_pos_one_q2 {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) :
    (∑ x ∈ compSimplex 1 T, ∑ y ∈ compSimplex k T,
        (2 * (remTime T y : ℝ) + (x 0 : ℝ) + 1 + (T : ℝ)) * ((T : ℝ) - (x 0 : ℝ)) / 2) /
        ((T : ℝ) * (Nat.choose T k : ℝ)) =
      (5 * (T : ℝ) ^ 2 + 2 * (k : ℝ) * (T : ℝ) ^ 2 - 3 * (k : ℝ) * (T : ℝ) - 3 * (T : ℝ) +
          (k : ℝ) - 2) /
        (6 * ((k : ℝ) + 1)) := by
  have hT : 1 ≤ T := le_trans hk hkT
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hck : (Nat.choose T k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hkT)).ne'
  have hcard1 : (∑ _x ∈ compSimplex 1 T, (1 : ℝ)) = (T : ℝ) := by
    rw [Finset.sum_const, compSimplex_card, Nat.choose_one_right, nsmul_eq_mul, mul_one]
  have hinner : ∀ x : Fin 1 → ℕ,
      ∑ y ∈ compSimplex k T,
          (2 * (remTime T y : ℝ) + (x 0 : ℝ) + 1 + (T : ℝ)) * ((T : ℝ) - (x 0 : ℝ)) / 2 =
        (∑ y ∈ compSimplex k T, (remTime T y : ℝ)) * ((T : ℝ) - (x 0 : ℝ)) +
          (Nat.choose T k : ℝ) *
            (((T : ℝ) ^ 2 + (T : ℝ) - (x 0 : ℝ) - (x 0 : ℝ) ^ 2) / 2) := fun x ↦ by
    have hpt : ∀ y : Fin k → ℕ,
        (2 * (remTime T y : ℝ) + (x 0 : ℝ) + 1 + (T : ℝ)) * ((T : ℝ) - (x 0 : ℝ)) / 2 =
          (remTime T y : ℝ) * ((T : ℝ) - (x 0 : ℝ)) +
            ((T : ℝ) ^ 2 + (T : ℝ) - (x 0 : ℝ) - (x 0 : ℝ) ^ 2) / 2 := fun y ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, compSimplex_card,
      nsmul_eq_mul]
  have hsum_sub :
      (∑ x ∈ compSimplex 1 T, ((T : ℝ) - (x 0 : ℝ))) / (T : ℝ) = ((T : ℝ) - 1) / 2 := by
    rw [Finset.sum_sub_distrib, show (∑ _x ∈ compSimplex 1 T, (T : ℝ)) =
        (T : ℝ) * ∑ _x ∈ compSimplex 1 T, (1 : ℝ) by
      rw [Finset.mul_sum]; simp only [mul_one], hcard1, sub_div,
      mul_div_cancel_right₀ _ hTne, compSimplex_one_avg_coord hT]
    ring
  have hsum_quad :
      (∑ x ∈ compSimplex 1 T, (((T : ℝ) ^ 2 + (T : ℝ) - (x 0 : ℝ) - (x 0 : ℝ) ^ 2) / 2)) /
          (T : ℝ) = ((T : ℝ) ^ 2 - 1) / 3 := by
    rw [← Finset.sum_div, div_div, mul_comm 2 (T : ℝ), ← div_div]
    have hnum : (∑ x ∈ compSimplex 1 T, ((T : ℝ) ^ 2 + (T : ℝ) - (x 0 : ℝ) - (x 0 : ℝ) ^ 2)) /
        (T : ℝ) = (T : ℝ) ^ 2 + (T : ℝ) - ((T : ℝ) + 1) / 2 -
          ((T : ℝ) + 1) * (2 * (T : ℝ) + 1) / 6 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sub_div, sub_div,
        show (∑ _x ∈ compSimplex 1 T, ((T : ℝ) ^ 2 + (T : ℝ))) =
          ((T : ℝ) ^ 2 + (T : ℝ)) * ∑ _x ∈ compSimplex 1 T, (1 : ℝ) by
          rw [Finset.mul_sum]; simp only [mul_one], hcard1, mul_div_cancel_right₀ _ hTne,
        compSimplex_one_avg_coord hT, compSimplex_one_avg_sq hT]
    rw [hnum]; ring
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_div, mul_comm (∑ y ∈ compSimplex k T, _), mul_div_mul_comm, hsum_sub,
    compSimplex_avg_remTime hkT, mul_comm (T : ℝ) (Nat.choose T k : ℝ),
    mul_div_mul_left _ _ hck, hsum_quad]
  field_simp; ring

/-- For every `1 ≤ k < T`, the stated second trapezoid expectation in state `(k, 1)` is strictly
smaller (by `T * (T - k) / 2`) than the exact expectation `compSimplex_avg_pos_one_q2`. -/
theorem compSimplex_avg_pos_one_q2_stated_lt_exact {k T : ℕ} (hk : 1 ≤ k) (hkT : k < T) :
    (3 * (k : ℝ) ^ 2 * (T : ℝ) - (k : ℝ) * (T : ℝ) ^ 2 + (k : ℝ) + 2 * (T : ℝ) ^ 2 -
        3 * (T : ℝ) - 2) / (6 * ((k : ℝ) + 1)) <
      (∑ x ∈ compSimplex 1 T, ∑ y ∈ compSimplex k T,
          (2 * (remTime T y : ℝ) + (x 0 : ℝ) + 1 + (T : ℝ)) * ((T : ℝ) - (x 0 : ℝ)) / 2) /
        ((T : ℝ) * (Nat.choose T k : ℝ)) := by
  rw [compSimplex_avg_pos_one_q2 hk hkT.le]
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hTk : (0 : ℝ) < (T : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkT)
  have hdiff :
      (5 * (T : ℝ) ^ 2 + 2 * (k : ℝ) * (T : ℝ) ^ 2 - 3 * (k : ℝ) * (T : ℝ) - 3 * (T : ℝ) +
          (k : ℝ) - 2) / (6 * ((k : ℝ) + 1)) -
        (3 * (k : ℝ) ^ 2 * (T : ℝ) - (k : ℝ) * (T : ℝ) ^ 2 + (k : ℝ) + 2 * (T : ℝ) ^ 2 -
          3 * (T : ℝ) - 2) / (6 * ((k : ℝ) + 1)) =
        (T : ℝ) * ((T : ℝ) - (k : ℝ)) / 2 := by
    field_simp; ring
  linarith [show (0 : ℝ) < (T : ℝ) * ((T : ℝ) - (k : ℝ)) / 2 by positivity]

/-- Concrete `T = 2, k = 1` counterexample refuting the stated second trapezoid formula in state
`(k, 1)` (`5 / 4 ≠ 1 / 4`). -/
theorem pos_one_q2_stated_counterexample :
    (∑ x ∈ compSimplex 1 2, ∑ y ∈ compSimplex 1 2,
        (2 * (remTime 2 y : ℝ) + (x 0 : ℝ) + 1 + (2 : ℝ)) * ((2 : ℝ) - (x 0 : ℝ)) / 2) /
        ((2 : ℝ) * (Nat.choose 2 1 : ℝ)) = 5 / 4 ∧
      (5 / 4 : ℝ) ≠
        (3 * (1 : ℝ) ^ 2 * 2 - 1 * (2 : ℝ) ^ 2 + 1 + 2 * (2 : ℝ) ^ 2 - 3 * 2 - 2) /
          (6 * (1 + 1)) := by
  have h := compSimplex_avg_pos_one_q2 (k := 1) (T := 2) le_rfl (by decide)
  exact ⟨h.trans (by norm_num), by norm_num⟩

/-- Concrete `T = 2, k = 1, p = 1 / 2` counterexample refuting the stated `(k, 1)` area formula
`\eqref{AK1}` (`25 / 4 ≠ 6`). -/
theorem blockArea_pos_one_stated_counterexample :
    stateCondExp 2 1 1 ⟨1 / 2, by norm_num⟩ (blockArea 2) = 25 / 4 ∧
      (25 / 4 : ℝ) ≠
        (2 * (1 : ℝ) ^ 2 * 2 + (1 : ℝ) * 2 + (1 : ℝ) + 6 * (2 : ℝ) ^ 2 + 7 * 2 + 3) /
          (4 * 1 + 4) := by
  have h := stateCondExp_blockArea_pos_one (k := 1) (T := 2) le_rfl (by decide)
    (p := ⟨1 / 2, by norm_num⟩) (by norm_num) (by norm_num)
  exact ⟨h.trans (by norm_num), by norm_num⟩

end Papers.arxiv_2412_08277
