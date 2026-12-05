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

public import PaperLib.MeasureTheory.OptimalTransport.EuclideanDyadicRate.Defs
public import PaperLib.MeasureTheory.OptimalTransport.EuclideanDyadicRate.LowerBound
public import PaperLib.MeasureTheory.OptimalTransport.EuclideanDyadicRate.UpperBound
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2403_15108.Framework
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable

/-!
# Empirical Wasserstein Convergence Rates, Active-Learning Milestone, and `d ≥ 2` Refutation

Formalization of `WAR.tex` (§2.1, lines 118–164, and `\label{eq:bound_milestone}`) from
`arXiv:2403.15108v1`, under standard
Lean axioms.

## Main declarations (`Papers.arxiv_2403_15108`)
* Triangle split & milestone (`WAR.tex:126-129, 157-160`):
  `wassersteinEDist_toReal_le_empirical_add`, `empirical_risk_gap_le_wasserstein_empirical_add`,
  `expectedRisk_le_empiricalRisk_add_wasserstein`.
* Repaired Corollary 1 (`coro:wass_emp_dist`, `d ≥ 1`, and `q > 2` remark `WAR.tex:142-144`):
  `hasFiniteMoment_one_of_hasFiniteMoment_ofReal`, `hasFiniteMoment_one_of_half_add_two`,
  `coro_wass_emp_dist_adaptive_of_gt_two`, `coro_wass_emp_dist_adaptive`,
  `coro_wass_emp_dist_of_gt_two`, `coro_wass_emp_dist`, `expected_empirical_risk_gap_le`,
  `expected_full_empirical_risk_gap_le`, `coro_wass_emp_dist_adaptive_dim_one`,
  `coro_wass_emp_dist_dim_one`, `expected_empirical_risk_gap_dim_one_le`.
* Refutation of `O_ℙ(1 / n^{d/2})` for `d ≥ 2`:
  `refute_coro_wass_emp_dist_twoPoint`, `not_coro_wass_emp_dist_poly_d_half`,
  `unifUnitCubeMeasure_wassersteinEDist_ge_rpow`,
  `unifUnitCubeMeasure_wassersteinEDist_gt_mul_rpow_half`,
  `measureReal_unifUnitCubeMeasure_wassersteinEDist_gt_one`.

## Formalization Notes
In `WAR.tex:118-140` (`arXiv:2403.15108v1`), Corollary 1 states an `O_ℙ(1 / n^{d/2})` rate for
`W_1(P_X, ℙ_n)` under finite `(d/2 + 2)`-th moment. That rate holds for `d = 1` (matching
`n^{-1/2}`) and fails for every `d ≥ 2` (`refute_coro_wass_emp_dist_twoPoint`,
`not_coro_wass_emp_dist_poly_d_half`, `unifUnitCubeMeasure_wassersteinEDist_gt_mul_rpow_half`);
the sharp rate under `q > 2` (in particular `q = d/2 + 2`) is `euclideanWassersteinRate d n`.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2403_15108

/-! ### 1. Triangle-Inequality Split and Active-Learning Milestone -/

section TriangleSplit

/-- Triangle inequality splitting `W₁(P_X, ℙ_S)` at the full empirical measure `ℙ_n`. -/
theorem wassersteinEDist_toReal_le_empirical_add {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    {ι : Type*} [Fintype ι] [Nonempty ι] (P_X : Measure E) [IsProbabilityMeasure P_X]
    (hP : HasFiniteMoment 1 P_X) (X : ι → E) (S : Finset ι) (hS : S.Nonempty) :
    (wassersteinEDist 1 P_X (subsetEmpiricalMeasure X S)).toReal ≤
      (wassersteinEDist 1 P_X (empiricalMeasureOfFintype X : Measure E)).toReal +
        (wassersteinEDist 1 (empiricalMeasureOfFintype X : Measure E)
          (subsetEmpiricalMeasure X S)).toReal := by
  let emp : Measure E := (empiricalMeasureOfFintype X : Measure E)
  have hemp_prob : IsProbabilityMeasure emp := by
    dsimp only [emp]; rw [← subsetEmpiricalMeasure_univ X]
    exact isProbabilityMeasure_subsetEmpiricalMeasure X Finset.univ_nonempty
  have hemp_mom : HasFiniteMoment 1 emp := by
    dsimp only [emp]; rw [← subsetEmpiricalMeasure_univ X]
    exact hasFiniteMoment_subsetEmpiricalMeasure X Finset.univ_nonempty 1
  have hS_prob := isProbabilityMeasure_subsetEmpiricalMeasure X hS
  have hS_mom := hasFiniteMoment_subsetEmpiricalMeasure X hS 1
  have h1_ne : wassersteinEDist 1 P_X emp ≠ ⊤ :=
    (hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist hP).mp
      hemp_mom
  have h2_ne : wassersteinEDist 1 emp (subsetEmpiricalMeasure X S) ≠ ⊤ :=
    (hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hemp_mom).mp hS_mom
  have htri := wassersteinEDist_triangle measurable_edist (p := 1) le_rfl P_X emp
    (subsetEmpiricalMeasure X S)
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1_ne, h2_ne⟩) htri).trans_eq
    (ENNReal.toReal_add h1_ne h2_ne)

/-- Triangle-inequality risk-gap decomposition: for a probability measure `P_X` with finite first
moment and a `1`-Lipschitz composite loss `x ↦ l (hHat x) (h x)`,
`|expectedRisk P_X hHat h l - empiricalRisk X (K ∪ B) hHat h l|` is bounded by
`W₁(P_X, ℙ_n) + W₁(ℙ_n, ℙ_{K ∪ B})`. -/
theorem empirical_risk_gap_le_wasserstein_empirical_add {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (P_X : Measure E)
    [IsProbabilityMeasure P_X] (hP : HasFiniteMoment 1 P_X) (X : ι → E) (K B : Finset ι)
    (hKB : (K ∪ B).Nonempty) (hHat h : E → ℝ) (l : ℝ → ℝ → ℝ)
    (hG : LipschitzWith 1 (fun x ↦ l (hHat x) (h x))) :
    |expectedRisk P_X hHat h l - empiricalRisk X (K ∪ B) hHat h l| ≤
      (wassersteinEDist 1 P_X (empiricalMeasureOfFintype X : Measure E)).toReal +
        (wassersteinEDist 1 (empiricalMeasureOfFintype X : Measure E)
          (subsetEmpiricalMeasure X (K ∪ B))).toReal :=
  (empirical_risk_bound_wasserstein P_X hP X K B hKB hHat h l hG).2.trans
    (wassersteinEDist_toReal_le_empirical_add P_X hP X (K ∪ B) hKB)

/-- One-sided active-learning risk decomposition: `expectedRisk P_X hHat h l` is bounded by
`empiricalRisk X (K ∪ B) hHat h l + W₁(ℙ_n, ℙ_{K ∪ B}) + W₁(P_X, ℙ_n)`. -/
theorem expectedRisk_le_empiricalRisk_add_wasserstein {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (P_X : Measure E)
    [IsProbabilityMeasure P_X] (hP : HasFiniteMoment 1 P_X) (X : ι → E) (K B : Finset ι)
    (hKB : (K ∪ B).Nonempty) (hHat h : E → ℝ) (l : ℝ → ℝ → ℝ)
    (hG : LipschitzWith 1 (fun x ↦ l (hHat x) (h x))) :
    expectedRisk P_X hHat h l ≤
      empiricalRisk X (K ∪ B) hHat h l +
        (wassersteinEDist 1 (empiricalMeasureOfFintype X : Measure E)
          (subsetEmpiricalMeasure X (K ∪ B))).toReal +
        (wassersteinEDist 1 P_X (empiricalMeasureOfFintype X : Measure E)).toReal := by
  have hgap := (le_abs_self _).trans
    (empirical_risk_gap_le_wasserstein_empirical_add P_X hP X K B hKB hHat h l hG)
  linarith

end TriangleSplit

/-! ### 2. Euclidean Risk-Gap Concentration and Expectation Bounds (`d ≥ 1`) -/

section RepairedCorollary

/-- Monotonicity of finite moments from `ENNReal.ofReal q` (`1 ≤ q`) down to `1` via
`MemLp.mono_exponent`. -/
theorem hasFiniteMoment_one_of_hasFiniteMoment_ofReal {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] {P_X : Measure E} [IsFiniteMeasure P_X] {q : ℝ} (hq : 1 ≤ q)
    (hP : HasFiniteMoment (ENNReal.ofReal q) P_X) : HasFiniteMoment 1 P_X := by
  obtain ⟨x₀, hx₀⟩ := hasFiniteMoment_def.mp hP
  have h1q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  exact hasFiniteMoment_def.mpr ⟨x₀, hx₀.mono_exponent h1q⟩

/-- Specialization of moment monotonicity from `q = d / 2 + 2` down to `1`. -/
theorem hasFiniteMoment_one_of_half_add_two (d : ℕ)
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P_X]
    (hP : HasFiniteMoment (ENNReal.ofReal ((d : ℝ) / 2 + 2)) P_X) : HasFiniteMoment 1 P_X :=
  hasFiniteMoment_one_of_hasFiniteMoment_ofReal
    (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith) hP

private lemma risk_gap_tail_subset_wasserstein_tail {d n : ℕ} [NeZero n]
    (P_X : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_X]
    (hP1 : HasFiniteMoment 1 P_X) (K B : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n))
    (hKB : ∀ x, (K x ∪ B x).Nonempty) (hHat h : EuclideanSpace ℝ (Fin d) → ℝ)
    (l : ℝ → ℝ → ℝ) (hG : LipschitzWith 1 (fun x ↦ l (hHat x) (h x))) (ε : ℝ) :
    {x : Fin n → EuclideanSpace ℝ (Fin d) |
      (wassersteinEDist 1 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
        (subsetEmpiricalMeasure x (K x ∪ B x))).toReal + ε <
        |expectedRisk P_X hHat h l - empiricalRisk x (K x ∪ B x) hHat h l|} ⊆
    {x : Fin n → EuclideanSpace ℝ (Fin d) |
      ε < (wassersteinEDist 1 P_X
        (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))).toReal} := by
  intro x hx
  have hbd := empirical_risk_gap_le_wasserstein_empirical_add P_X hP1 x (K x) (B x) (hKB x)
    hHat h l hG
  change _ < _ at hx ⊢; linarith

/-- Probability tail bound for the empirical risk gap on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`)
under finite `q`-th moment (`q > 2`) and arbitrary sample-dependent `(K x, B x)`, decaying at
rate `euclideanWassersteinRate d n`. -/
theorem coro_wass_emp_dist_adaptive_of_gt_two (d : ℕ) (hd : 1 ≤ d) {q : ℝ} (hq : 2 < q) :
    ∃ C > 0, ∀ (n : ℕ) [NeZero n] (P_X : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P_X], HasFiniteMoment (ENNReal.ofReal q) P_X →
      ∀ (K B : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n)),
      (∀ x, (K x ∪ B x).Nonempty) →
      ∀ (hHat h : EuclideanSpace ℝ (Fin d) → ℝ) (l : ℝ → ℝ → ℝ),
      LipschitzWith 1 (fun x ↦ l (hHat x) (h x)) → ∀ {ε : ℝ}, 0 < ε →
      (Measure.pi fun _ : Fin n ↦ P_X).real
        {x : Fin n → EuclideanSpace ℝ (Fin d) |
          (wassersteinEDist 1 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
            (subsetEmpiricalMeasure x (K x ∪ B x))).toReal + ε <
            |expectedRisk P_X hHat h l - empiricalRisk x (K x ∪ B x) hHat h l|} ≤
          C * (1 + Real.sqrt (moment q P_X)) * euclideanWassersteinRate d n / ε := by
  obtain ⟨C, hC_pos, hC⟩ :=
    measureReal_wassersteinEDist_one_empiricalMeasureOfFintype_euclidean_gt_le d hd hq
  refine ⟨C, hC_pos, fun n _ P_X _ hPq K B hKB hHat h l hG ε hε ↦ ?_⟩
  have hP1 := hasFiniteMoment_one_of_hasFiniteMoment_ofReal (by linarith) hPq
  exact (measureReal_mono (risk_gap_tail_subset_wasserstein_tail P_X hP1 K B hKB hHat h l hG ε)
    (measure_ne_top _ _)).trans (hC n P_X hPq hε)

/-- Probability tail bound for the empirical risk gap on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`)
under finite `(d / 2 + 2)`-th moment and arbitrary sample-dependent `(K x, B x)`, decaying at
rate `euclideanWassersteinRate d n`. -/
theorem coro_wass_emp_dist_adaptive (d : ℕ) (hd : 1 ≤ d) :
    ∃ C > 0, ∀ (n : ℕ) [NeZero n] (P_X : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P_X], HasFiniteMoment (ENNReal.ofReal ((d : ℝ) / 2 + 2)) P_X →
      ∀ (K B : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n)),
      (∀ x, (K x ∪ B x).Nonempty) →
      ∀ (hHat h : EuclideanSpace ℝ (Fin d) → ℝ) (l : ℝ → ℝ → ℝ),
      LipschitzWith 1 (fun x ↦ l (hHat x) (h x)) → ∀ {ε : ℝ}, 0 < ε →
      (Measure.pi fun _ : Fin n ↦ P_X).real
        {x : Fin n → EuclideanSpace ℝ (Fin d) |
          (wassersteinEDist 1 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
            (subsetEmpiricalMeasure x (K x ∪ B x))).toReal + ε <
            |expectedRisk P_X hHat h l - empiricalRisk x (K x ∪ B x) hHat h l|} ≤
          C * (1 + Real.sqrt (moment ((d : ℝ) / 2 + 2) P_X)) *
            euclideanWassersteinRate d n / ε := by
  obtain ⟨C, hC_pos, hC⟩ :=
    measureReal_wassersteinEDist_one_empiricalMeasureOfFintype_euclidean_half_add_two_gt_le d hd
  refine ⟨C, hC_pos, fun n _ P_X _ hPq K B hKB hHat h l hG ε hε ↦ ?_⟩
  have hP1 := hasFiniteMoment_one_of_half_add_two d hPq
  exact (measureReal_mono (risk_gap_tail_subset_wasserstein_tail P_X hP1 K B hKB hHat h l hG ε)
    (measure_ne_top _ _)).trans (hC n P_X hPq hε)

/-- Probability tail bound for the empirical risk gap on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`)
under finite `q`-th moment (`q > 2`) for fixed index sets `K, B : Finset (Fin n)`. -/
theorem coro_wass_emp_dist_of_gt_two (d : ℕ) (hd : 1 ≤ d) {q : ℝ} (hq : 2 < q) :
    ∃ C > 0, ∀ (n : ℕ) [NeZero n] (P_X : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P_X], HasFiniteMoment (ENNReal.ofReal q) P_X →
      ∀ (K B : Finset (Fin n)), (K ∪ B).Nonempty →
      ∀ (hHat h : EuclideanSpace ℝ (Fin d) → ℝ) (l : ℝ → ℝ → ℝ),
      LipschitzWith 1 (fun x ↦ l (hHat x) (h x)) → ∀ {ε : ℝ}, 0 < ε →
      (Measure.pi fun _ : Fin n ↦ P_X).real
        {x : Fin n → EuclideanSpace ℝ (Fin d) |
          (wassersteinEDist 1 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
            (subsetEmpiricalMeasure x (K ∪ B))).toReal + ε <
            |expectedRisk P_X hHat h l - empiricalRisk x (K ∪ B) hHat h l|} ≤
          C * (1 + Real.sqrt (moment q P_X)) * euclideanWassersteinRate d n / ε := by
  obtain ⟨C, hC_pos, hC⟩ := coro_wass_emp_dist_adaptive_of_gt_two d hd hq
  exact ⟨C, hC_pos, fun n _ P_X _ hPq K B hKB hHat h l hG ε hε ↦
    hC n P_X hPq (fun _ ↦ K) (fun _ ↦ B) (fun _ ↦ hKB) hHat h l hG hε⟩

/-- Probability tail bound for the empirical risk gap on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`)
under finite `(d / 2 + 2)`-th moment for fixed index sets `K, B : Finset (Fin n)`. -/
theorem coro_wass_emp_dist (d : ℕ) (hd : 1 ≤ d) :
    ∃ C > 0, ∀ (n : ℕ) [NeZero n] (P_X : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P_X], HasFiniteMoment (ENNReal.ofReal ((d : ℝ) / 2 + 2)) P_X →
      ∀ (K B : Finset (Fin n)), (K ∪ B).Nonempty →
      ∀ (hHat h : EuclideanSpace ℝ (Fin d) → ℝ) (l : ℝ → ℝ → ℝ),
      LipschitzWith 1 (fun x ↦ l (hHat x) (h x)) → ∀ {ε : ℝ}, 0 < ε →
      (Measure.pi fun _ : Fin n ↦ P_X).real
        {x : Fin n → EuclideanSpace ℝ (Fin d) |
          (wassersteinEDist 1 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
            (subsetEmpiricalMeasure x (K ∪ B))).toReal + ε <
            |expectedRisk P_X hHat h l - empiricalRisk x (K ∪ B) hHat h l|} ≤
          C * (1 + Real.sqrt (moment ((d : ℝ) / 2 + 2) P_X)) *
            euclideanWassersteinRate d n / ε := by
  obtain ⟨C, hC_pos, hC⟩ := coro_wass_emp_dist_adaptive d hd
  exact ⟨C, hC_pos, fun n _ P_X _ hPq K B hKB hHat h l hG ε hε ↦
    hC n P_X hPq (fun _ ↦ K) (fun _ ↦ B) (fun _ ↦ hKB) hHat h l hG hε⟩

private lemma integrable_norm_of_hasFiniteMoment_one {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {P_X : Measure E}
    [IsFiniteMeasure P_X] (hP1 : HasFiniteMoment 1 P_X) : Integrable (fun y : E ↦ ‖y‖) P_X :=
  (HasFiniteMoment.memLp_id hP1).norm.integrable le_rfl

private lemma integrable_empiricalRisk_gap {d n : ℕ}
    (P_X : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_X]
    (hP1 : HasFiniteMoment 1 P_X) (S : Finset (Fin n)) (hS : S.Nonempty)
    (hHat h : EuclideanSpace ℝ (Fin d) → ℝ) (l : ℝ → ℝ → ℝ)
    (hG : LipschitzWith 1 (fun x ↦ l (hHat x) (h x))) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      |expectedRisk P_X hHat h l - empiricalRisk x S hHat h l|)
      (Measure.pi fun _ : Fin n ↦ P_X) := by
  let P := Measure.pi fun _ : Fin n ↦ P_X
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ l (hHat x) (h x)
  have hmeas : Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      |expectedRisk P_X hHat h l - empiricalRisk x S hHat h l| := by
    simp only [empiricalRisk_def]
    exact continuous_abs.measurable.comp (measurable_const.sub ((Finset.measurable_sum S fun i _ ↦
      hG.continuous.measurable.comp (measurable_pi_apply i)).const_mul _))
  have hnorm_int := integrable_norm_of_hasFiniteMoment_one hP1
  have hdom : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      |expectedRisk P_X hHat h l| + (|G 0| + (S.card : ℝ)⁻¹ * ∑ i ∈ S, ‖x i‖)) P :=
    (integrable_const _).add ((integrable_const _).add
      ((integrable_finsetSum S fun i _ ↦ integrable_comp_eval hnorm_int).const_mul _))
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  have hG_bd : ∀ y, |G y| ≤ |G 0| + ‖y‖ := fun y ↦ by
    have hd := hG.dist_le_mul y 0
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_zero_right] at hd
    linarith [abs_sub_abs_le_abs_sub (G y) (G 0)]
  have hemp_bd : |empiricalRisk x S hHat h l| ≤ |G 0| + (S.card : ℝ)⁻¹ * ∑ i ∈ S, ‖x i‖ := by
    rw [empiricalRisk_def, abs_mul, abs_of_nonneg (by positivity)]
    refine ((mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ S) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hG_bd (x i))
        (by positivity))).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hS.card_pos.ne'), one_mul]
  exact (abs_sub _ _).trans (add_le_add le_rfl hemp_bd)

private lemma wassersteinEDist_empirical_dirac_zero_eq {E : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [Zero E]
    {κ : Type*} [Fintype κ] [Nonempty κ] (y : κ → E) :
    wassersteinEDist 1 (empiricalMeasureOfFintype y : Measure E) (Measure.dirac 0) =
      ENNReal.ofReal ((Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, dist (y i) 0) := by
  have haes : AEStronglyMeasurable (fun x : E ↦ edist x 0)
      (empiricalMeasureOfFintype y : Measure E) :=
    (continuous_id.edist continuous_const).aestronglyMeasurable
  rw [wassersteinEDist_dirac_right measurable_edist, eLpNorm_one_eq_lintegral_eNorm haes]
  simp only [eNorm_eq_self]
  rw [lintegral_empiricalMeasureOfFintype (f := fun x : E ↦ edist x 0)
    (continuous_id.edist continuous_const).measurable]
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hcard_pos,
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg)]
  simp only [edist_dist]

private lemma integrable_wassersteinEDist_empirical_subset {d n : ℕ} [NeZero n]
    (P_X : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_X]
    (hP1 : HasFiniteMoment 1 P_X) (S : Finset (Fin n)) (hS : S.Nonempty) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (wassersteinEDist 1 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
        (subsetEmpiricalMeasure x S)).toReal) (Measure.pi fun _ : Fin n ↦ P_X) := by
  let E := EuclideanSpace ℝ (Fin d)
  have : Nonempty S := hS.to_subtype
  let empS : (Fin n → E) → ProbabilityMeasure E :=
    fun x ↦ empiricalMeasureOfFintype (fun s : S ↦ x s.1)
  have hS_eq : ∀ x, subsetEmpiricalMeasure x S = (empS x : Measure E) := fun x ↦ by
    rw [subsetEmpiricalMeasure_def,
      ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
      toFiniteMeasure_empiricalMeasureOfFintype]
  have hmeas : Measurable fun x : Fin n → E ↦
      (wassersteinEDist 1 (empiricalMeasureOfFintype x : Measure E)
        (subsetEmpiricalMeasure x S)).toReal := by
    simp_rw [hS_eq]
    exact ((measurable_wassersteinEDist 1).comp (measurable_empiricalMeasureOfFintype.prodMk
      (measurable_empiricalMeasureOfFintype.comp
        (Measurable.of_eval fun s ↦ measurable_pi_apply s.1)))).ennreal_toReal
  have hnorm_int := integrable_norm_of_hasFiniteMoment_one hP1
  have hdom : Integrable (fun x : Fin n → E ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ + (S.card : ℝ)⁻¹ * ∑ s : S, ‖x s.1‖)
      (Measure.pi fun _ : Fin n ↦ P_X) :=
    ((integrable_finsetSum Finset.univ fun i _ ↦
      integrable_comp_eval hnorm_int).const_mul _).add
      ((integrable_finsetSum Finset.univ fun s _ ↦
        integrable_comp_eval hnorm_int).const_mul _)
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have htri := wassersteinEDist_triangle measurable_edist (p := 1) le_rfl
    (empiricalMeasureOfFintype x : Measure E) (Measure.dirac 0) (empS x)
  rw [wassersteinEDist_comm measurable_edist 1 (Measure.dirac 0) (empS x : Measure E),
    wassersteinEDist_empirical_dirac_zero_eq x,
    wassersteinEDist_empirical_dirac_zero_eq (fun s : S ↦ x s.1),
    Fintype.card_fin, Fintype.card_coe] at htri
  simp_rw [dist_zero_right] at htri
  have h1_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have h2_nn : 0 ≤ (S.card : ℝ)⁻¹ * ∑ s : S, ‖x s.1‖ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rw [← ENNReal.ofReal_add h1_nn h2_nn, ← hS_eq x] at htri
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg h1_nn h2_nn) htri

private lemma integrable_wassersteinEDist_true_empirical {d n : ℕ} [NeZero n]
    (P_X : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_X]
    (hP1 : HasFiniteMoment 1 P_X) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (wassersteinEDist 1 P_X
        (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))).toReal)
      (Measure.pi fun _ : Fin n ↦ P_X) := by
  have hnorm_int := integrable_norm_of_hasFiniteMoment_one hP1
  have hmem : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ edist y 0) 1 P_X := by
    simpa only [edist_comm] using
      hP1.memLp (measurable_const.edist measurable_id).aestronglyMeasurable
  have hlt1 : wassersteinEDist 1 P_X (Measure.dirac 0) ≠ ⊤ := by
    rw [wassersteinEDist_dirac_right measurable_edist]; exact hmem.eLpNorm_ne_top
  let c0 : ℝ := (wassersteinEDist 1 P_X (Measure.dirac 0)).toReal
  have hdom : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      c0 + (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖) (Measure.pi fun _ : Fin n ↦ P_X) :=
    (integrable_const c0).add
      ((integrable_finsetSum Finset.univ fun i _ ↦ integrable_comp_eval hnorm_int).const_mul _)
  have hmeas : Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (wassersteinEDist 1 P_X
        (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))).toReal :=
    ((measurable_wassersteinEDist 1).comp
      ((measurable_const (a := (⟨P_X, inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin d))))).prodMk
        measurable_empiricalMeasureOfFintype)).ennreal_toReal
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have htri := wassersteinEDist_triangle measurable_edist (p := 1) le_rfl P_X
    (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))
    (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
  rw [wassersteinEDist_comm measurable_edist 1 (Measure.dirac 0),
    wassersteinEDist_empirical_dirac_zero_eq x, Fintype.card_fin] at htri
  simp_rw [dist_zero_right] at htri
  have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rw [← ENNReal.ofReal_toReal hlt1, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hnn] at htri
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg hnn) htri

/-- Expected empirical risk-gap bound on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) under finite
`(d / 2 + 2)`-th moment for fixed nonempty `K ∪ B`, bounded by
`C * (1 + √(moment (d/2+2) P_X)) * euclideanWassersteinRate d n`. -/
theorem expected_empirical_risk_gap_le (d : ℕ) (hd : 1 ≤ d) :
    ∃ C > 0, ∀ (n : ℕ) [NeZero n] (P_X : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P_X], HasFiniteMoment (ENNReal.ofReal ((d : ℝ) / 2 + 2)) P_X →
      ∀ (K B : Finset (Fin n)), (K ∪ B).Nonempty →
      ∀ (hHat h : EuclideanSpace ℝ (Fin d) → ℝ) (l : ℝ → ℝ → ℝ),
      LipschitzWith 1 (fun x ↦ l (hHat x) (h x)) →
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        (|expectedRisk P_X hHat h l - empiricalRisk x (K ∪ B) hHat h l| -
          (wassersteinEDist 1 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
            (subsetEmpiricalMeasure x (K ∪ B))).toReal)
        ∂(Measure.pi fun _ : Fin n ↦ P_X) ≤
        C * (1 + Real.sqrt (moment ((d : ℝ) / 2 + 2) P_X)) *
          euclideanWassersteinRate d n := by
  obtain ⟨C, hC_pos, hC⟩ :=
    integral_wassersteinEDist_one_empiricalMeasureOfFintype_euclidean_half_add_two_le d hd
  refine ⟨C, hC_pos, fun n _ P_X _ hPq K B hKB hHat h l hG ↦ ?_⟩
  have hP1 := hasFiniteMoment_one_of_half_add_two d hPq
  have hle := integral_mono
    ((integrable_empiricalRisk_gap P_X hP1 (K ∪ B) hKB hHat h l hG).sub
      (integrable_wassersteinEDist_empirical_subset P_X hP1 (K ∪ B) hKB))
    (integrable_wassersteinEDist_true_empirical P_X hP1) fun x ↦ by
      rw [Pi.sub_apply]
      linarith [empirical_risk_gap_le_wasserstein_empirical_add P_X hP1 x K B hKB hHat h l hG]
  exact hle.trans (hC n P_X hPq)

/-- Full-sample specialization (`K ∪ B = Finset.univ`) of `expected_empirical_risk_gap_le`. -/
theorem expected_full_empirical_risk_gap_le (d : ℕ) (hd : 1 ≤ d) :
    ∃ C > 0, ∀ (n : ℕ) [NeZero n] (P_X : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P_X], HasFiniteMoment (ENNReal.ofReal ((d : ℝ) / 2 + 2)) P_X →
      ∀ (K B : Finset (Fin n)), K ∪ B = Finset.univ →
      ∀ (hHat h : EuclideanSpace ℝ (Fin d) → ℝ) (l : ℝ → ℝ → ℝ),
      LipschitzWith 1 (fun x ↦ l (hHat x) (h x)) →
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        |expectedRisk P_X hHat h l - empiricalRisk x (K ∪ B) hHat h l|
        ∂(Measure.pi fun _ : Fin n ↦ P_X) ≤
        C * (1 + Real.sqrt (moment ((d : ℝ) / 2 + 2) P_X)) *
          euclideanWassersteinRate d n := by
  obtain ⟨C, hC_pos, hC⟩ := expected_empirical_risk_gap_le d hd
  refine ⟨C, hC_pos, fun n _ P_X _ hPq K B hKB hHat h l hG ↦ ?_⟩
  have hbd := hC n P_X hPq K B (hKB ▸ Finset.univ_nonempty) hHat h l hG
  have hzero : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      (wassersteinEDist 1 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
        (subsetEmpiricalMeasure x (K ∪ B))).toReal = 0 := fun x ↦ by
    rw [hKB, subsetEmpiricalMeasure_univ, wassersteinEDist_self, ENNReal.toReal_zero]
  simpa only [hzero, sub_zero] using hbd

/-- Dimension-`1` specialization of `coro_wass_emp_dist_adaptive` with `q = 5 / 2` and rate
`(n : ℝ) ^ (-(1 / 2 : ℝ))`. -/
theorem coro_wass_emp_dist_adaptive_dim_one :
    ∃ C > 0, ∀ (n : ℕ) [NeZero n] (P_X : Measure (EuclideanSpace ℝ (Fin 1)))
      [IsProbabilityMeasure P_X], HasFiniteMoment (ENNReal.ofReal (5 / 2 : ℝ)) P_X →
      ∀ (K B : (Fin n → EuclideanSpace ℝ (Fin 1)) → Finset (Fin n)),
      (∀ x, (K x ∪ B x).Nonempty) →
      ∀ (hHat h : EuclideanSpace ℝ (Fin 1) → ℝ) (l : ℝ → ℝ → ℝ),
      LipschitzWith 1 (fun x ↦ l (hHat x) (h x)) → ∀ {ε : ℝ}, 0 < ε →
      (Measure.pi fun _ : Fin n ↦ P_X).real
        {x : Fin n → EuclideanSpace ℝ (Fin 1) |
          (wassersteinEDist 1 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin 1)))
            (subsetEmpiricalMeasure x (K x ∪ B x))).toReal + ε <
            |expectedRisk P_X hHat h l - empiricalRisk x (K x ∪ B x) hHat h l|} ≤
          C * (1 + Real.sqrt (moment (5 / 2 : ℝ) P_X)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) / ε := by
  obtain ⟨C, hC_pos, hC⟩ := coro_wass_emp_dist_adaptive 1 le_rfl
  refine ⟨C, hC_pos, fun n _ P_X _ hP K B hKB hHat h l hG ε hε ↦ ?_⟩
  have h52 : ((1 : ℕ) : ℝ) / 2 + 2 = 5 / 2 := by norm_num
  simpa only [h52, euclideanWassersteinRate_one (NeZero.ne n)] using
    hC n P_X (h52.symm ▸ hP) K B hKB hHat h l hG hε

/-- Dimension-`1` specialization of `coro_wass_emp_dist` with `q = 5 / 2` and rate
`(n : ℝ) ^ (-(1 / 2 : ℝ))`. -/
theorem coro_wass_emp_dist_dim_one :
    ∃ C > 0, ∀ (n : ℕ) [NeZero n] (P_X : Measure (EuclideanSpace ℝ (Fin 1)))
      [IsProbabilityMeasure P_X], HasFiniteMoment (ENNReal.ofReal (5 / 2 : ℝ)) P_X →
      ∀ (K B : Finset (Fin n)), (K ∪ B).Nonempty →
      ∀ (hHat h : EuclideanSpace ℝ (Fin 1) → ℝ) (l : ℝ → ℝ → ℝ),
      LipschitzWith 1 (fun x ↦ l (hHat x) (h x)) → ∀ {ε : ℝ}, 0 < ε →
      (Measure.pi fun _ : Fin n ↦ P_X).real
        {x : Fin n → EuclideanSpace ℝ (Fin 1) |
          (wassersteinEDist 1 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin 1)))
            (subsetEmpiricalMeasure x (K ∪ B))).toReal + ε <
            |expectedRisk P_X hHat h l - empiricalRisk x (K ∪ B) hHat h l|} ≤
          C * (1 + Real.sqrt (moment (5 / 2 : ℝ) P_X)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) / ε := by
  obtain ⟨C, hC_pos, hC⟩ := coro_wass_emp_dist_adaptive_dim_one
  exact ⟨C, hC_pos, fun n _ P_X _ hP K B hKB hHat h l hG ε hε ↦
    hC n P_X hP (fun _ ↦ K) (fun _ ↦ B) (fun _ ↦ hKB) hHat h l hG hε⟩

/-- Dimension-`1` expected empirical risk-gap specialization with `q = 5 / 2` and rate
`(n : ℝ) ^ (-(1 / 2 : ℝ))`. -/
theorem expected_empirical_risk_gap_dim_one_le :
    ∃ C > 0, ∀ (n : ℕ) [NeZero n] (P_X : Measure (EuclideanSpace ℝ (Fin 1)))
      [IsProbabilityMeasure P_X], HasFiniteMoment (ENNReal.ofReal (5 / 2 : ℝ)) P_X →
      ∀ (K B : Finset (Fin n)), (K ∪ B).Nonempty →
      ∀ (hHat h : EuclideanSpace ℝ (Fin 1) → ℝ) (l : ℝ → ℝ → ℝ),
      LipschitzWith 1 (fun x ↦ l (hHat x) (h x)) →
      ∫ x : Fin n → EuclideanSpace ℝ (Fin 1),
        (|expectedRisk P_X hHat h l - empiricalRisk x (K ∪ B) hHat h l| -
          (wassersteinEDist 1 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin 1)))
            (subsetEmpiricalMeasure x (K ∪ B))).toReal)
        ∂(Measure.pi fun _ : Fin n ↦ P_X) ≤
        C * (1 + Real.sqrt (moment (5 / 2 : ℝ) P_X)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := expected_empirical_risk_gap_le 1 le_rfl
  refine ⟨C, hC_pos, fun n _ P_X _ hP K B hKB hHat h l hG ↦ ?_⟩
  have h52 : ((1 : ℕ) : ℝ) / 2 + 2 = 5 / 2 := by norm_num
  simpa only [h52, euclideanWassersteinRate_one (NeZero.ne n)] using
    hC n P_X (h52.symm ▸ hP) K B hKB hHat h l hG

end RepairedCorollary

/-! ### 3. Refutation of `O_ℙ(1 / n^{d/2})` for All `d ≥ 2` -/

section Counterexamples

private lemma lipschitzWith_coord_zero {d : ℕ} (hd1 : 1 ≤ d) :
    LipschitzWith 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ y ⟨0, hd1⟩) :=
  LipschitzWith.mk_one fun y z ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - z) ⟨0, hd1⟩

private lemma lipschitzWith_strictHuber_zero_coord {d : ℕ} (hd1 : 1 ≤ d) :
    LipschitzWith 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ strictHuberRegLoss 0 (y ⟨0, hd1⟩)) :=
  (lipschitzWith_loss_comp (lam1 := 1) (lam2 := 0) (lam := (1 / 2 : ℝ≥0))
    (lipschitzWith_coord_zero hd1) (LipschitzWith.const (0 : ℝ))
    (fun a₁ b₁ a₂ b₂ ↦ by simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      abs_strictHuberRegLoss_sub_le a₁ b₁ a₂ b₂)).weaken (by norm_num)

private lemma exists_nat_mul_rpow_lt {d : ℕ} (hd : 2 ≤ d) {β α C : ℝ} (hβ : β ≤ 1 / 2)
    (hα : 0 < α) (hC : 0 < C) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (n : ℕ) [NeZero n], N ≤ n →
      C * (n : ℝ) ^ (-(d : ℝ) / 2) < α * (n : ℝ) ^ (-β) := by
  refine ⟨Nat.ceil ((C / α) ^ 2) + 1, by omega, fun n _ hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hsqrt_gt : C / α < Real.sqrt n := by
    have hsq_lt : (C / α) ^ 2 < (n : ℝ) := by
      have hceil : (C / α) ^ 2 ≤ Nat.ceil ((C / α) ^ 2) := Nat.le_ceil _
      have hn_ge : (Nat.ceil ((C / α) ^ 2) : ℝ) + 1 ≤ n := by exact_mod_cast hn
      linarith
    exact (Real.lt_sqrt (by positivity)).2 hsq_lt
  have hexp : -(d : ℝ) / 2 ≤ -β - 1 / 2 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hrpow : (n : ℝ) ^ (-(d : ℝ) / 2) ≤ (n : ℝ) ^ (-β) * (Real.sqrt n)⁻¹ := by
    refine (Real.rpow_le_rpow_of_exponent_le hn1 hexp).trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add hn_pos]
    congr 1; rw [Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow]
  have hC_lt : C * (Real.sqrt n)⁻¹ < α := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hsqrt_pos]
    linarith [(div_lt_iff₀ hα).1 hsqrt_gt]
  calc C * (n : ℝ) ^ (-(d : ℝ) / 2)
      ≤ C * ((n : ℝ) ^ (-β) * (Real.sqrt n)⁻¹) := mul_le_mul_of_nonneg_left hrpow hC.le
    _ = (C * (Real.sqrt n)⁻¹) * (n : ℝ) ^ (-β) := by ring
    _ < α * (n : ℝ) ^ (-β) := mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hn_pos _)

private lemma halfDirac_compl_zero (d : ℕ) :
    halfDiracOriginUnitVec d
      ({0, unitVecZero d} : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0 := by
  let T₀ : Set (EuclideanSpace ℝ (Fin d)) := {0, unitVecZero d}
  have hT₀_meas : MeasurableSet T₀ := (measurableSet_singleton _).insert _
  rw [halfDiracOriginUnitVec_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ T₀ := Or.inl rfl
  have h1 : unitVecZero d ∈ T₀ := Or.inr rfl
  simp [T₀, h0, h1]

private lemma pi_halfDirac_compl_zero {d n : ℕ} :
    (Measure.pi fun _ : Fin n ↦ halfDiracOriginUnitVec d).real
      {x : Fin n → EuclideanSpace ℝ (Fin d) |
        ∀ i : Fin n, x i = 0 ∨ x i = unitVecZero d}ᶜ = 0 := by
  let ν := halfDiracOriginUnitVec d
  let T₀ : Set (EuclideanSpace ℝ (Fin d)) := {0, unitVecZero d}
  have hT₀_meas : MeasurableSet T₀ := (measurableSet_singleton _).insert _
  have hν_T₀ : ν T₀ = 1 := by
    have hadd := measure_add_measure_compl (μ := ν) hT₀_meas
    rwa [halfDirac_compl_zero d, add_zero, measure_univ] at hadd
  let S₀ : Set (Fin n → EuclideanSpace ℝ (Fin d)) := Set.univ.pi fun _ ↦ T₀
  have hS₀_eq : {x : Fin n → EuclideanSpace ℝ (Fin d) |
      ∀ i : Fin n, x i = 0 ∨ x i = unitVecZero d} = S₀ := by ext x; simp [S₀, T₀]
  have hS₀_meas : MeasurableSet S₀ := MeasurableSet.univ_pi fun _ ↦ hT₀_meas
  have hP_S₀ : (Measure.pi fun _ : Fin n ↦ ν) S₀ = 1 := by
    dsimp only [S₀]; rw [Measure.pi_pi]; simp [hν_T₀]
  rw [hS₀_eq, Measure.real_def, (prob_compl_eq_zero_iff hS₀_meas).2 hP_S₀, ENNReal.toReal_zero]

private lemma integral_halfDirac_sub_empirical {d n : ℕ} (hd1 : 1 ≤ d) [NeZero n]
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin n, x i = 0 ∨ x i = unitVecZero d)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Continuous ψ) :
    ∫ y, ψ y ∂(halfDiracOriginUnitVec d) -
        ∫ y, ψ y ∂(empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d))) =
      ((1 / 2 : ℝ) - (n : ℝ)⁻¹ * ∑ i : Fin n, x i ⟨0, hd1⟩) * (ψ (unitVecZero d) - ψ 0) := by
  have hν_int : ∫ y, ψ y ∂(halfDiracOriginUnitVec d) =
      (1 / 2 : ℝ) * ψ 0 + (1 / 2 : ℝ) * ψ (unitVecZero d) := by
    rw [halfDiracOriginUnitVec_def,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul]
    simp [ENNReal.toReal_inv, one_div]
  have hpt : ∀ i : Fin n, ψ (x i) = ψ 0 + x i ⟨0, hd1⟩ * (ψ (unitVecZero d) - ψ 0) :=
    fun i ↦ by
      rcases hx i with hi | hi
      · rw [hi]; simp
      · rw [hi, unitVecZero_apply_zero hd1]; ring
  have hemp_int : ∫ y, ψ y ∂(empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d))) =
      ψ 0 + ((n : ℝ)⁻¹ * ∑ i : Fin n, x i ⟨0, hd1⟩) * (ψ (unitVecZero d) - ψ 0) := by
    rw [integral_empiricalMeasureOfFintype hψ.stronglyMeasurable, Fintype.card_fin, smul_eq_mul]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    field_simp [hn_ne]
  rw [hν_int, hemp_int]; ring

private lemma wassersteinEDist_halfDirac_empirical_le_of_mem {d n : ℕ} (hd1 : 1 ≤ d) [NeZero n]
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin n, x i = 0 ∨ x i = unitVecZero d) :
    (wassersteinEDist 1 (halfDiracOriginUnitVec d)
      (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))).toReal ≤
      |(1 / 2 : ℝ) - (n : ℝ)⁻¹ * ∑ i : Fin n, x i ⟨0, hd1⟩| := by
  let ν := halfDiracOriginUnitVec d
  let emp : Measure (EuclideanSpace ℝ (Fin d)) := empiricalMeasureOfFintype x
  have hν_mom := hasFiniteMoment_halfDiracOriginUnitVec d 1
  have hemp_mom : HasFiniteMoment 1 emp := by
    obtain ⟨s, hs⟩ := exists_finset_ae_mem_empiricalMeasureOfFintype x
    exact hasFiniteMoment_of_ae_mem_finset (0 : EuclideanSpace ℝ (Fin d)) hs
  have hnorm_e0 : ‖unitVecZero d‖ = 1 := by
    rw [unitVecZero_def, dite_eq_left hd1]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one ⟨0, hd1⟩
  have hw_le : wassersteinEDist 1 ν emp ≤
      ENNReal.ofReal |(1 / 2 : ℝ) - (n : ℝ)⁻¹ * ∑ i : Fin n, x i ⟨0, hd1⟩| := by
    rw [wassersteinEDist_one_eq_iSup hν_mom hemp_mom]
    refine iSup₂_le fun φ hφ ↦ ENNReal.ofReal_le_ofReal ?_
    rw [integral_halfDirac_sub_empirical hd1 hx hφ.continuous]
    have hdiff : |φ (unitVecZero d) - φ 0| ≤ 1 := by
      have hd := hφ.dist_le_mul (unitVecZero d) 0
      rwa [Real.dist_eq, NNReal.coe_one, one_mul, dist_zero_right, hnorm_e0] at hd
    calc ((1 / 2 : ℝ) - (n : ℝ)⁻¹ * ∑ i : Fin n, x i ⟨0, hd1⟩) * (φ (unitVecZero d) - φ 0)
        ≤ |((1 / 2 : ℝ) - (n : ℝ)⁻¹ * ∑ i : Fin n, x i ⟨0, hd1⟩) *
            (φ (unitVecZero d) - φ 0)| := le_abs_self _
      _ = |(1 / 2 : ℝ) - (n : ℝ)⁻¹ * ∑ i : Fin n, x i ⟨0, hd1⟩| * |φ (unitVecZero d) - φ 0| :=
            abs_mul _ _
      _ ≤ |(1 / 2 : ℝ) - (n : ℝ)⁻¹ * ∑ i : Fin n, x i ⟨0, hd1⟩| * 1 :=
            mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
      _ = |(1 / 2 : ℝ) - (n : ℝ)⁻¹ * ∑ i : Fin n, x i ⟨0, hd1⟩| := mul_one _
  exact ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) hw_le

private lemma strictHuberRegLoss_zero_one_pos : (0 : ℝ) < strictHuberRegLoss 0 1 := by
  have h2 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rw [strictHuberRegLoss_def]; norm_num; linarith

private lemma abs_strictHuberRegLoss_sub_le_l1 (a₁ b₁ a₂ b₂ : ℝ) :
    |strictHuberRegLoss a₁ b₁ - strictHuberRegLoss a₂ b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  have h := abs_strictHuberRegLoss_sub_le a₁ b₁ a₂ b₂
  have hnn : 0 ≤ |a₁ - a₂| + |b₁ - b₂| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  linarith

private lemma halfDirac_risk_gap_ge_wasserstein {d n : ℕ} (hd1 : 1 ≤ d) [NeZero n]
    {K B : Finset (Fin n)} (hKB : K ∪ B = Finset.univ)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin n, x i = 0 ∨ x i = unitVecZero d) :
    strictHuberRegLoss 0 1 *
        (wassersteinEDist 1 (halfDiracOriginUnitVec d)
          (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))).toReal ≤
      |expectedRisk (halfDiracOriginUnitVec d)
          (fun _ ↦ 0) (fun y ↦ y ⟨0, hd1⟩) strictHuberRegLoss -
        empiricalRisk x (K ∪ B) (fun _ ↦ 0) (fun y ↦ y ⟨0, hd1⟩) strictHuberRegLoss| := by
  have hψ_lip := lipschitzWith_strictHuber_zero_coord hd1
  rw [hKB, ← expectedRisk_subsetEmpiricalMeasure_eq_empiricalRisk x Finset.univ
    (fun _ ↦ 0) (fun y ↦ y ⟨0, hd1⟩) strictHuberRegLoss hψ_lip.continuous.stronglyMeasurable,
    subsetEmpiricalMeasure_univ, expectedRisk_def, expectedRisk_def,
    integral_halfDirac_sub_empirical hd1 hx hψ_lip.continuous]
  simp only [unitVecZero_apply_zero hd1, PiLp.zero_apply, strictHuberRegLoss_zero_zero, sub_zero,
    abs_mul, abs_of_pos strictHuberRegLoss_zero_one_pos, mul_comm _ (strictHuberRegLoss 0 1)]
  exact mul_le_mul_of_nonneg_left (wassersteinEDist_halfDirac_empirical_le_of_mem hd1 hx)
    strictHuberRegLoss_zero_one_pos.le

/-- Probabilistic lower-tail counterexample to `O_ℙ(1 / n^{d/2})` empirical risk convergence for
all `d ≥ 2`: using compact support `{0, unitVecZero d}`, `strictHuberRegLoss`, `hHat = 0`,
`h(y) = y₀`, `P_X = halfDiracOriginUnitVec d`, `K = {0}`, and `B = Finset.univ.erase 0`, for
every `d ≥ 2` and `C > 0` and all sufficiently large `n ≥ 2`, all standing active-learning
hypotheses hold and the risk gap exceeds `W₁(ℙ_n, ℙ_{K∪B}) + C * n^{-d/2}` with probability at
least `3 / 16`. -/
theorem refute_coro_wass_emp_dist_twoPoint {d : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 < C) :
    let hd1 : 1 ≤ d := by omega
    let hHat : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 0
    let h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ y ⟨0, hd1⟩
    let P_X := halfDiracOriginUnitVec d
    (∃ X : Set (EuclideanSpace ℝ (Fin d)), IsCompact X ∧ P_X Xᶜ = 0) ∧
    IsStrictlyConvexLoss strictHuberRegLoss ∧
    (∀ a₁ b₁ a₂ b₂ : ℝ,
      |strictHuberRegLoss a₁ b₁ - strictHuberRegLoss a₂ b₂| ≤ |a₁ - a₂| + |b₁ - b₂|) ∧
    LipschitzWith 1 hHat ∧ LipschitzWith 1 h ∧
    LipschitzWith 1 (fun y ↦ strictHuberRegLoss (hHat y) (h y)) ∧
    HasFiniteMoment (ENNReal.ofReal ((d : ℝ) / 2 + 2)) P_X ∧
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ) [NeZero n], N ≤ n →
      let K : Finset (Fin n) := {0}
      let B : Finset (Fin n) := Finset.univ.erase 0
      K.Nonempty ∧ B.Nonempty ∧ Disjoint K B ∧ K.card ≤ (Finset.univ \ K).card ∧
      (K ∪ B).Nonempty ∧
      (3 / 16 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ P_X).real
        {x : Fin n → EuclideanSpace ℝ (Fin d) |
          (wassersteinEDist 1 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
            (subsetEmpiricalMeasure x (K ∪ B))).toReal + C * (n : ℝ) ^ (-(d : ℝ) / 2) <
            |expectedRisk P_X hHat h strictHuberRegLoss -
              empiricalRisk x (K ∪ B) hHat h strictHuberRegLoss|} := by
  intro hd1 hHat h P_X
  refine ⟨⟨{0, unitVecZero d}, isCompact_singleton.insert 0, halfDirac_compl_zero d⟩,
    isStrictlyConvexLoss_strictHuberRegLoss, abs_strictHuberRegLoss_sub_le_l1,
    (LipschitzWith.const (0 : ℝ)).weaken (by norm_num), lipschitzWith_coord_zero hd1,
    lipschitzWith_strictHuber_zero_coord hd1, hasFiniteMoment_halfDiracOriginUnitVec d _, ?_⟩
  let c0 : ℝ := strictHuberRegLoss 0 1 / 4
  have hc0_pos : 0 < c0 := by positivity [strictHuberRegLoss_zero_one_pos]
  obtain ⟨N₀, _, hN⟩ := exists_nat_mul_rpow_lt hd (le_refl (1 / 2 : ℝ)) hc0_pos hC
  refine ⟨max N₀ 2, le_max_right N₀ 2, fun n _ hn ↦ ?_⟩
  have hnN0 : N₀ ≤ n := (le_max_left N₀ 2).trans hn
  have hn2 : 2 ≤ n := (le_max_right N₀ 2).trans hn
  let K : Finset (Fin n) := {0}
  let B : Finset (Fin n) := Finset.univ.erase 0
  have hK_ne : K.Nonempty := Finset.singleton_nonempty 0
  have hB_ne : B.Nonempty :=
    ⟨⟨1, by omega⟩, Finset.mem_erase.2 ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩⟩
  have hdisj : Disjoint K B := Finset.disjoint_singleton_left.2 (Finset.notMem_erase 0 _)
  have hcard : K.card ≤ (Finset.univ \ K).card := by
    dsimp only [K]
    rw [Finset.card_singleton,
      show Finset.univ \ ({0} : Finset (Fin n)) = Finset.univ.erase 0 from
        Finset.sdiff_singleton_eq_erase 0 Finset.univ,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  have hKB_eq : K ∪ B = Finset.univ := by
    dsimp only [K, B]
    rw [Finset.singleton_union]
    exact Finset.insert_erase (Finset.mem_univ 0)
  have hKB_ne : (K ∪ B).Nonempty := ⟨0, by rw [hKB_eq]; exact Finset.mem_univ 0⟩
  refine ⟨hK_ne, hB_ne, hdisj, hcard, hKB_ne, ?_⟩
  let P := Measure.pi fun _ : Fin n ↦ P_X
  let A : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {x | 1 / (4 * Real.sqrt n) ≤ (wassersteinEDist 1 P_X
      (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))).toReal}
  let S₀ : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i : Fin n, x i = 0 ∨ x i = unitVecZero d}
  let E_tail : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {x | (wassersteinEDist 1 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
        (subsetEmpiricalMeasure x (K ∪ B))).toReal +
        C * (n : ℝ) ^ (-(d : ℝ) / 2) <
        |expectedRisk P_X hHat h strictHuberRegLoss -
          empiricalRisk x (K ∪ B) hHat h strictHuberRegLoss|}
  have hPA : (3 / 16 : ℝ) ≤ P.real A := measureReal_halfDiracOriginUnitVec_wassersteinEDist_ge hd1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hrate_lt : C * (n : ℝ) ^ (-(d : ℝ) / 2) < c0 / Real.sqrt n := by
    refine (hN n hnN0).trans_eq ?_
    rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hsub : A ∩ S₀ ⊆ E_tail := fun x ⟨hxA, hxS⟩ ↦ by
    have hW_zero : (wassersteinEDist 1
        (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
        (subsetEmpiricalMeasure x (K ∪ B))).toReal = 0 := by
      rw [hKB_eq, subsetEmpiricalMeasure_univ, wassersteinEDist_self, ENNReal.toReal_zero]
    have hgap := halfDirac_risk_gap_ge_wasserstein hd1 hKB_eq hxS
    have hA_val := mul_le_mul_of_nonneg_left hxA strictHuberRegLoss_zero_one_pos.le
    have hc0_eq : c0 / Real.sqrt n = strictHuberRegLoss 0 1 * (1 / (4 * Real.sqrt n)) := by
      dsimp only [c0]; ring
    change _ < _; rw [hW_zero, zero_add]
    exact hrate_lt.trans_le (hc0_eq.symm ▸ hA_val.trans hgap)
  have hA_le : P.real A ≤ P.real (A ∩ S₀) := by
    have hcover : A ⊆ (A ∩ S₀) ∪ S₀ᶜ := fun x hx ↦
      if hxS : x ∈ S₀ then Or.inl ⟨hx, hxS⟩ else Or.inr hxS
    refine (measureReal_mono hcover (measure_ne_top _ _)).trans ?_
    refine (measureReal_union_le (A ∩ S₀) S₀ᶜ).trans_eq ?_
    rw [pi_halfDirac_compl_zero, add_zero]
  exact hPA.trans (hA_le.trans (measureReal_mono hsub (measure_ne_top _ _)))

/-- **Negation of the claimed `O_ℙ(1 / n^{d/2})` rate for all `d ≥ 2`**: even assuming compact
support of `P_X`, `2 ≤ n`, nonempty disjoint `K, B` with `K.card ≤ (Finset.univ \ K).card`,
strictly convex `ℓ₁` `1`-Lipschitz loss `l`, and `1`-Lipschitz `hHat`, `h`, and `l ∘ (hHat, h)`,
no `C > 0, N` can force the risk-gap tail above `C * n^{-d/2}` below `3 / 16`. -/
theorem not_coro_wass_emp_dist_poly_d_half {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ (n : ℕ) [NeZero n], N ≤ n → 2 ≤ n →
      ∀ (P_X : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_X],
      (∃ X : Set (EuclideanSpace ℝ (Fin d)), IsCompact X ∧ P_X Xᶜ = 0) →
      HasFiniteMoment (ENNReal.ofReal ((d : ℝ) / 2 + 2)) P_X →
      ∀ (K B : Finset (Fin n)), K.Nonempty → B.Nonempty → Disjoint K B →
      K.card ≤ (Finset.univ \ K).card →
      ∀ (hHat h : EuclideanSpace ℝ (Fin d) → ℝ) (l : ℝ → ℝ → ℝ),
      IsStrictlyConvexLoss l →
      (∀ a₁ b₁ a₂ b₂ : ℝ, |l a₁ b₁ - l a₂ b₂| ≤ |a₁ - a₂| + |b₁ - b₂|) →
      LipschitzWith 1 hHat → LipschitzWith 1 h →
      LipschitzWith 1 (fun x ↦ l (hHat x) (h x)) →
      (Measure.pi fun _ : Fin n ↦ P_X).real
        {x : Fin n → EuclideanSpace ℝ (Fin d) |
          (wassersteinEDist 1 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
            (subsetEmpiricalMeasure x (K ∪ B))).toReal + C * (n : ℝ) ^ (-(d : ℝ) / 2) <
            |expectedRisk P_X hHat h l - empiricalRisk x (K ∪ B) hHat h l|} < 3 / 16 := by
  rintro ⟨C, N, hC, hclaim⟩
  obtain ⟨hsupp, hl, hl_lip, hhHat, hh, hhG, hmom, N₀, hN₀_2, hN₀⟩ :=
    refute_coro_wass_emp_dist_twoPoint hd hC
  let n : ℕ := max N N₀
  have hn2 : 2 ≤ n := hN₀_2.trans (le_max_right N N₀)
  have : NeZero n := ⟨(by omega : 0 < n).ne'⟩
  obtain ⟨hK, hB, hdisj, hcard, -, hge⟩ := hN₀ n (le_max_right N N₀)
  have hlt := hclaim n (le_max_left N N₀) hn2 (halfDiracOriginUnitVec d) hsupp hmom
    {0} (Finset.univ.erase 0) hK hB hdisj hcard (fun _ ↦ 0) (fun y ↦ y ⟨0, by omega⟩)
    strictHuberRegLoss hl hl_lip hhHat hh hhG
  linarith

/-- **Deterministic `(1 / 8) * n^{-1/d}` lower bound on `[0, 1]^d`**: `unifUnitCubeMeasure d` has
finite `(d/2 + 2)`-th moment and satisfies `W₁(μ_cube, ℙ_n) ≥ (1 / 8) * n^{-1/d}` everywhere. -/
theorem unifUnitCubeMeasure_wassersteinEDist_ge_rpow {d n : ℕ} (hd : 1 ≤ d) [NeZero n]
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    HasFiniteMoment (ENNReal.ofReal ((d : ℝ) / 2 + 2)) (unifUnitCubeMeasure d) ∧
      (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / (d : ℝ))) ≤
        (wassersteinEDist 1 (unifUnitCubeMeasure d)
          (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))).toReal :=
  ⟨hasFiniteMoment_unifUnitCubeMeasure d _,
    one_div_eight_rpow_le_wassersteinEDist_unifUnitCubeMeasure hd x⟩

/-- **Deterministic exceedance of `C * n^{-d/2}` on `[0, 1]^d` for `d ≥ 2`**: for any `C > 0` and
all large `n`, `C * n^{-d/2} < (1 / 8) * n^{-1/d} ≤ W₁(μ_cube, ℙ_n(x))` for every sample `x`. -/
theorem unifUnitCubeMeasure_wassersteinEDist_gt_mul_rpow_half {d : ℕ} (hd : 2 ≤ d)
    {C : ℝ} (hC : 0 < C) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (n : ℕ) [NeZero n], N ≤ n →
      ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      C * (n : ℝ) ^ (-(d : ℝ) / 2) < (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / (d : ℝ))) ∧
        (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / (d : ℝ))) ≤
          (wassersteinEDist 1 (unifUnitCubeMeasure d)
            (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))).toReal := by
  have hd1 : 1 ≤ d := by omega
  have hinv : 1 / (d : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd : (2 : ℝ) ≤ d)
  obtain ⟨N, hN_pos, hN⟩ := exists_nat_mul_rpow_lt hd hinv (by norm_num : (0 : ℝ) < 1 / 8) hC
  refine ⟨N, hN_pos, fun n _ hn x ↦ ⟨?_,
    one_div_eight_rpow_le_wassersteinEDist_unifUnitCubeMeasure hd1 x⟩⟩
  simpa only [neg_div] using hN n hn

/-- Probability-`1` corollary of `unifUnitCubeMeasure_wassersteinEDist_gt_mul_rpow_half` for
`d ≥ 2`. -/
theorem measureReal_unifUnitCubeMeasure_wassersteinEDist_gt_one {d : ℕ} (hd : 2 ≤ d)
    {C : ℝ} (hC : 0 < C) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (n : ℕ) [NeZero n], N ≤ n →
      (Measure.pi fun _ : Fin n ↦ unifUnitCubeMeasure d).real
        {x : Fin n → EuclideanSpace ℝ (Fin d) |
          C * (n : ℝ) ^ (-(d : ℝ) / 2) <
            (wassersteinEDist 1 (unifUnitCubeMeasure d)
              (empiricalMeasureOfFintype x :
                Measure (EuclideanSpace ℝ (Fin d)))).toReal} = 1 := by
  obtain ⟨N, hN_pos, hN⟩ := unifUnitCubeMeasure_wassersteinEDist_gt_mul_rpow_half hd hC
  refine ⟨N, hN_pos, fun n _ hn ↦ ?_⟩
  have huniv : {x : Fin n → EuclideanSpace ℝ (Fin d) |
      C * (n : ℝ) ^ (-(d : ℝ) / 2) <
        (wassersteinEDist 1 (unifUnitCubeMeasure d)
          (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))).toReal} =
        Set.univ := by
    ext x; simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact (hN n hn x).1.trans_le (hN n hn x).2
  rw [huniv, probReal_univ]

end Counterexamples

end Papers.arxiv_2403_15108

end
