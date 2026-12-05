module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tino Werner, "Robust Statistics meets
   elicitability: When fair model validation breaks down", arXiv:2405.09943,
   https://arxiv.org/abs/2405.09943v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.UStatisticMoment
public import Papers.arxiv_2405_09943.MeasureElicitability
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Papers.arxiv_2405_09943.BreakdownOfElicitability
public import Papers.arxiv_2405_09943.Errata
public import Papers.arxiv_2405_09943.Preliminaries
public import Papers.arxiv_2405_09943.TrimmingAndSimulation
public import TauCeti.Probability.Distributions.Cauchy.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Cauchy.Affine

/-!
# Pairwise Ranking Breakdown Point `1/2` and Empirical BDP Asymptotics

Formalization of the pairwise ranking breakdown point example (Section 3.4, Example `\ref{bdpex}`)
and empirical breakdown point / U-statistic subset-contamination analysis (Section 3.5) from Tino
Werner, *Robust Statistics meets elicitability: When fair model validation breaks down*
(`arXiv:2405.09943`).

## Main declarations

- **Pairwise ranking (Sec. 3.4)**: `pairwiseRankLoss`, `pairwiseRankLossPerm`, `pairRankTarget`,
  `pairScoreTarget`, `pairwiseRankLossPerm_isMeasureStrictlyConsistent`,
  `cauchy_pair_pairwiseRankLoss_integrable_and_probs`, `IsTupleContaminated`,
  `IsCoordTupleContaminated`, `coordTupleStrictConsBreakdownSet`,
  `coordTupleBdpStrictConsistency`, `coordTupleBdpStrictConsistency_pairwiseRankLossPerm_eq_half`.
- **Empirical BDP & U-statistics (Sec. 3.5)**: `familyEmpiricalBDP`,
  `tendsto_familyEmpiricalBDP_choose`, `tendsto_familyEmpiricalBDP_cv`, `badTupleSubsets`,
  `le_card_inter_div_of_ceil_le_iff`, `nonempty_badTupleSubsets_iff`,
  `card_powersetCard_filter_inter_eq`, `card_badTupleSubsets_eq_sum`,
  `card_badTupleSubsets_singleton`, `empiricalUStat_ge_of_one_bad_tuple`,
  `empiricalUStat_unbounded_of_one_bad_tuple`.

## Source correspondence

`RobElic.tex`: Sec. 3.4 and
Sec. 3.5.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Real Topology

namespace Papers.arxiv_2405_09943

/-! ### 1. Pairwise Ranking Loss and Exact Breakdown Point `1/2` -/

section PairwiseRanking

/-- Pairwise 0–1 misranking loss `1` iff `(y 0 - y 1) * (rHat 0 - rHat 1) < 0`. -/
noncomputable def pairwiseRankLoss (rHat y : Fin 2 → ℝ) : ℝ :=
  if (y 0 - y 1) * (rHat 0 - rHat 1) < 0 then 1 else 0

theorem pairwiseRankLoss_def (rHat y : Fin 2 → ℝ) :
    pairwiseRankLoss rHat y = if (y 0 - y 1) * (rHat 0 - rHat 1) < 0 then 1 else 0 := rfl

@[simp, grind =] theorem pairwiseRankLoss_apply (rHat y : Fin 2 → ℝ) :
    pairwiseRankLoss rHat y = if (y 0 - y 1) * (rHat 0 - rHat 1) < 0 then 1 else 0 := rfl

theorem pairwiseRankLoss_nonneg (rHat y : Fin 2 → ℝ) : 0 ≤ pairwiseRankLoss rHat y := by
  rw [pairwiseRankLoss_def]; split_ifs <;> norm_num

theorem pairwiseRankLoss_le_one (rHat y : Fin 2 → ℝ) : pairwiseRankLoss rHat y ≤ 1 := by
  rw [pairwiseRankLoss_def]; split_ifs <;> norm_num

theorem measurable_pairwiseRankLoss : Measurable (Function.uncurry pairwiseRankLoss) := by
  rw [show Function.uncurry pairwiseRankLoss = fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      if (p.2 0 - p.2 1) * (p.1 0 - p.1 1) < 0 then (1 : ℝ) else 0 from rfl]
  have hmeas : Measurable fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (p.2 0 - p.2 1) * (p.1 0 - p.1 1) :=
    (((measurable_pi_apply 0).comp measurable_snd).sub
      ((measurable_pi_apply 1).comp measurable_snd)).mul
      (((measurable_pi_apply 0).comp measurable_fst).sub
        ((measurable_pi_apply 1).comp measurable_fst))
  exact Measurable.ite (measurableSet_lt hmeas measurable_const) measurable_const measurable_const

theorem pairwiseRankLoss_swap (rHat y : Fin 2 → ℝ) :
    pairwiseRankLoss (rHat ∘ Equiv.swap 0 1) (y ∘ Equiv.swap 0 1) = pairwiseRankLoss rHat y := by
  simp only [pairwiseRankLoss_def, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  rw [show (y 1 - y 0) * (rHat 1 - rHat 0) = (y 0 - y 1) * (rHat 0 - rHat 1) by ring]

/-- Unconditional integrability of `pairwiseRankLoss` under every finite measure. -/
theorem integrable_pairwiseRankLoss (P : Measure (Fin 2 → ℝ)) [IsFiniteMeasure P]
    (rHat : Fin 2 → ℝ) : Integrable (fun y : Fin 2 → ℝ ↦ pairwiseRankLoss rHat y) P := by
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_pairwiseRankLoss.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pairwiseRankLoss_nonneg rHat y)]
  exact pairwiseRankLoss_le_one rHat y

theorem integral_pairwiseRankLoss_of_lt (P : Measure (Fin 2 → ℝ))
    {rHat : Fin 2 → ℝ} (hr : rHat 0 < rHat 1) :
    ∫ y : Fin 2 → ℝ, pairwiseRankLoss rHat y ∂P = P.real {y : Fin 2 → ℝ | y 1 < y 0} := by
  have hneg : rHat 0 - rHat 1 < 0 := sub_neg.mpr hr
  rw [show (fun y : Fin 2 → ℝ ↦ pairwiseRankLoss rHat y) =
      ({y : Fin 2 → ℝ | y 1 < y 0}).indicator (fun _ ↦ (1 : ℝ)) from funext fun y ↦ by
      rw [pairwiseRankLoss_def, Set.indicator_apply]; simp only [Set.mem_ofPred_eq]
      by_cases hy : y 1 < y 0
      · simp [hy, mul_neg_of_pos_of_neg (sub_pos.mpr hy) hneg]
      · simp [hy, not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (not_lt.mp hy)) hneg.le)],
    integral_indicator (measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)),
    setIntegral_const, smul_eq_mul, mul_one]

theorem integral_pairwiseRankLoss_of_gt (P : Measure (Fin 2 → ℝ))
    {rHat : Fin 2 → ℝ} (hr : rHat 1 < rHat 0) :
    ∫ y : Fin 2 → ℝ, pairwiseRankLoss rHat y ∂P = P.real {y : Fin 2 → ℝ | y 0 < y 1} := by
  have hpos_r : 0 < rHat 0 - rHat 1 := sub_pos.mpr hr
  rw [show (fun y : Fin 2 → ℝ ↦ pairwiseRankLoss rHat y) =
      ({y : Fin 2 → ℝ | y 0 < y 1}).indicator (fun _ ↦ (1 : ℝ)) from funext fun y ↦ by
      rw [pairwiseRankLoss_def, Set.indicator_apply]; simp only [Set.mem_ofPred_eq]
      by_cases hy : y 0 < y 1
      · simp [hy, mul_neg_of_neg_of_pos (sub_neg.mpr hy) hpos_r]
      · simp [hy, not_lt.mpr (mul_nonneg (sub_nonneg.mpr (not_lt.mp hy)) hpos_r.le)],
    integral_indicator (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)),
    setIntegral_const, smul_eq_mul, mul_one]

theorem integral_pairwiseRankLoss_of_eq (P : Measure (Fin 2 → ℝ)) {rHat : Fin 2 → ℝ}
    (hr : rHat 0 = rHat 1) : ∫ y : Fin 2 → ℝ, pairwiseRankLoss rHat y ∂P = 0 := by
  rw [show (fun y : Fin 2 → ℝ ↦ pairwiseRankLoss rHat y) = fun _ ↦ 0 by ext y; simp [hr],
    integral_zero]

/-- Permutation-indexed pairwise ranking loss on `Equiv.Perm (Fin 2) × (Fin 2 → ℝ)`. -/
noncomputable def pairwiseRankLossPerm (σHat : Equiv.Perm (Fin 2)) (y : Fin 2 → ℝ) : ℝ :=
  pairwiseRankLoss (fun i ↦ (σHat i : ℝ)) y

theorem pairwiseRankLossPerm_def (σHat : Equiv.Perm (Fin 2)) (y : Fin 2 → ℝ) :
    pairwiseRankLossPerm σHat y = pairwiseRankLoss (fun i ↦ (σHat i : ℝ)) y := rfl

@[simp, grind =] theorem pairwiseRankLossPerm_apply (σHat : Equiv.Perm (Fin 2)) (y : Fin 2 → ℝ) :
    pairwiseRankLossPerm σHat y = pairwiseRankLoss (fun i ↦ (σHat i : ℝ)) y := rfl

theorem pairwiseRankLossPerm_nonneg (σHat : Equiv.Perm (Fin 2)) (y : Fin 2 → ℝ) :
    0 ≤ pairwiseRankLossPerm σHat y := pairwiseRankLoss_nonneg _ y

theorem pairwiseRankLossPerm_le_one (σHat : Equiv.Perm (Fin 2)) (y : Fin 2 → ℝ) :
    pairwiseRankLossPerm σHat y ≤ 1 := pairwiseRankLoss_le_one _ y

theorem measurable_pairwiseRankLossPerm (mP : MeasurableSpace (Equiv.Perm (Fin 2)))
    (hmP : @DiscreteMeasurableSpace (Equiv.Perm (Fin 2)) mP) :
    @Measurable (Equiv.Perm (Fin 2) × (Fin 2 → ℝ)) ℝ (mP.prod inferInstance) inferInstance
      (Function.uncurry pairwiseRankLossPerm) := by
  intro s hs
  rw [show Function.uncurry pairwiseRankLossPerm ⁻¹' s = ⋃ σ : Equiv.Perm (Fin 2),
      ({σ} : Set (Equiv.Perm (Fin 2))) ×ˢ ((fun y ↦ pairwiseRankLossPerm σ y) ⁻¹' s) from by
      ext ⟨σ, y⟩; simp]
  exact MeasurableSet.iUnion fun σ ↦ (hmP.forall_measurableSet {σ}).prod
    ((measurable_pairwiseRankLoss.comp (measurable_const.prodMk measurable_id)) hs)

theorem integrable_pairwiseRankLossPerm (P : Measure (Fin 2 → ℝ)) [IsFiniteMeasure P]
    (σHat : Equiv.Perm (Fin 2)) : Integrable (fun y : Fin 2 → ℝ ↦ pairwiseRankLossPerm σHat y) P :=
  integrable_pairwiseRankLoss P _

theorem integral_pairwiseRankLossPerm_one (P : Measure (Fin 2 → ℝ)) :
    ∫ y : Fin 2 → ℝ, pairwiseRankLossPerm 1 y ∂P = P.real {y : Fin 2 → ℝ | y 1 < y 0} := by
  simp_rw [pairwiseRankLossPerm_def]; exact integral_pairwiseRankLoss_of_lt P (by norm_num)

theorem integral_pairwiseRankLossPerm_swap (P : Measure (Fin 2 → ℝ)) :
    ∫ y : Fin 2 → ℝ, pairwiseRankLossPerm (Equiv.swap 0 1) y ∂P =
      P.real {y : Fin 2 → ℝ | y 0 < y 1} := by
  simp_rw [pairwiseRankLossPerm_def]; exact integral_pairwiseRankLoss_of_gt P (by norm_num)

private lemma perm_fin2_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have hne : (σ 1).val ≠ (σ 0).val := Fin.val_ne_of_ne fun h ↦ absurd (σ.injective h) (by decide)
  have h0lt := (σ 0).isLt; have h1lt := (σ 1).isLt
  have hval0 : (0 : Fin 2).val = 0 := rfl; have hval1 : (1 : Fin 2).val = 1 := rfl
  by_cases h0 : σ 0 = 0
  · left; refine Equiv.Perm.ext fun i ↦ ?_; fin_cases i
    · exact h0
    · rw [h0] at hne; exact Fin.ext (by change (σ 1).val = 1; omega)
  · right; have h01 : σ 0 = 1 := Fin.ext (by have := Fin.val_ne_of_ne h0; omega)
    refine Equiv.Perm.ext fun i ↦ ?_; fin_cases i
    · exact h01
    · rw [h01] at hne; exact Fin.ext (by change (σ 1).val = 0; omega)

/-- Non-degenerate ranking target on `Equiv.Perm (Fin 2)`, choosing the strict Condorcet winner
when `P.real {y | y 0 < y 1} ≠ P.real {y | y 1 < y 0}` and breaking exact ties to `1`. -/
noncomputable def pairRankTarget (P : Measure (Fin 2 → ℝ)) : Set (Equiv.Perm (Fin 2)) :=
  {σ | (σ = 1 ∧ P.real {y | y 1 < y 0} ≤ P.real {y | y 0 < y 1}) ∨
    (σ = Equiv.swap 0 1 ∧ P.real {y | y 0 < y 1} < P.real {y | y 1 < y 0})}

theorem pairRankTarget_def (P : Measure (Fin 2 → ℝ)) :
    pairRankTarget P =
      {σ | (σ = 1 ∧ P.real {y | y 1 < y 0} ≤ P.real {y | y 0 < y 1}) ∨
        (σ = Equiv.swap 0 1 ∧ P.real {y | y 0 < y 1} < P.real {y | y 1 < y 0})} := rfl

/-- Strict-order ranking target on non-tied score vectors `{rHat : Fin 2 → ℝ // rHat 0 ≠ rHat 1}`.
-/
noncomputable def pairScoreTarget (P : Measure (Fin 2 → ℝ)) :
    Set {rHat : Fin 2 → ℝ // rHat 0 ≠ rHat 1} :=
  {r | (r.1 0 < r.1 1 ∧ P.real {y | y 1 < y 0} ≤ P.real {y | y 0 < y 1}) ∨
    (r.1 1 < r.1 0 ∧ P.real {y | y 0 < y 1} < P.real {y | y 1 < y 0})}

theorem pairScoreTarget_def (P : Measure (Fin 2 → ℝ)) :
    pairScoreTarget P =
      {r | (r.1 0 < r.1 1 ∧ P.real {y | y 1 < y 0} ≤ P.real {y | y 0 < y 1}) ∨
        (r.1 1 < r.1 0 ∧ P.real {y | y 0 < y 1} < P.real {y | y 1 < y 0})} := rfl

/-- Strict consistency of `pairwiseRankLossPerm` for `pairRankTarget` on all finite measures with
strictly ordered pairwise comparison probabilities (no moment condition required). -/
theorem pairwiseRankLossPerm_isMeasureStrictlyConsistent :
    let ℱ₂ : Set (Measure (Fin 2 → ℝ)) :=
      {P | IsFiniteMeasure P ∧ P.real {y | y 0 < y 1} ≠ P.real {y | y 1 < y 0}}
    @Statistics.IsMeasureStrictlyConsistent (Fin 2 → ℝ) (Equiv.Perm (Fin 2)) _ ⊤ ℱ₂
      pairRankTarget (fun p ↦ pairwiseRankLossPerm p.1 p.2) := by
  intro ℱ₂; rw [@Statistics.isMeasureStrictlyConsistent_iff (Fin 2 → ℝ) (Equiv.Perm (Fin 2)) _ ⊤]
  refine ⟨measurable_pairwiseRankLossPerm ⊤ inferInstance, fun P ⟨_, hne⟩ x ↦
    ⟨integrable_pairwiseRankLossPerm P x, fun t ht ↦ ?_⟩⟩
  rw [pairRankTarget_def] at ht
  rcases perm_fin2_cases x with rfl | rfl <;> rcases ht with ⟨rfl, hle⟩ | ⟨rfl, hlt⟩
  · exact ⟨le_rfl, fun _ ↦ by rw [pairRankTarget_def]; exact Or.inl ⟨rfl, hle⟩⟩
  · rw [integral_pairwiseRankLossPerm_one, integral_pairwiseRankLossPerm_swap]
    exact ⟨hlt.le, fun heq ↦ absurd heq.symm hlt.ne⟩
  · have hlt' : P.real {y | y 1 < y 0} < P.real {y | y 0 < y 1} := lt_of_le_of_ne hle hne.symm
    rw [integral_pairwiseRankLossPerm_swap, integral_pairwiseRankLossPerm_one]
    exact ⟨hlt'.le, fun heq ↦ absurd heq.symm hlt'.ne⟩
  · exact ⟨le_rfl, fun _ ↦ by rw [pairRankTarget_def]; exact Or.inr ⟨rfl, hlt⟩⟩

/-- Strict consistency of `pairwiseRankLoss` on non-tied score vectors
`{rHat : Fin 2 → ℝ // rHat 0 ≠ rHat 1}`. -/
theorem pairwiseRankLoss_isMeasureStrictlyConsistent_strict :
    let A₂ := {rHat : Fin 2 → ℝ // rHat 0 ≠ rHat 1}
    let ℱ₂ : Set (Measure (Fin 2 → ℝ)) :=
      {P | IsFiniteMeasure P ∧ P.real {y | y 0 < y 1} ≠ P.real {y | y 1 < y 0}}
    Statistics.IsMeasureStrictlyConsistent (β := A₂) ℱ₂ pairScoreTarget
      (fun p ↦ pairwiseRankLoss p.1.1 p.2) := by
  intro A₂ ℱ₂; rw [Statistics.isMeasureStrictlyConsistent_iff]
  refine ⟨measurable_pairwiseRankLoss.comp (measurable_subtype_coe.prodMap measurable_id),
    fun P ⟨_, hne⟩ x ↦ ⟨integrable_pairwiseRankLoss P x.1, fun t ht ↦ ?_⟩⟩
  rw [pairScoreTarget_def] at ht
  rcases lt_or_gt_of_ne x.2 with hx01 | hx10 <;> rcases ht with ⟨ht01, hle⟩ | ⟨ht10, hlt⟩
  · rw [integral_pairwiseRankLoss_of_lt P hx01, integral_pairwiseRankLoss_of_lt P ht01]
    exact ⟨le_rfl, fun _ ↦ by rw [pairScoreTarget_def]; exact Or.inl ⟨hx01, hle⟩⟩
  · rw [integral_pairwiseRankLoss_of_lt P hx01, integral_pairwiseRankLoss_of_gt P ht10]
    exact ⟨hlt.le, fun heq ↦ absurd heq.symm hlt.ne⟩
  · have hlt' : P.real {y | y 1 < y 0} < P.real {y | y 0 < y 1} := lt_of_le_of_ne hle hne.symm
    rw [integral_pairwiseRankLoss_of_gt P hx10, integral_pairwiseRankLoss_of_lt P ht01]
    exact ⟨hlt'.le, fun heq ↦ absurd heq.symm hlt'.ne⟩
  · rw [integral_pairwiseRankLoss_of_gt P hx10, integral_pairwiseRankLoss_of_gt P ht10]
    exact ⟨le_rfl, fun _ ↦ by rw [pairScoreTarget_def]; exact Or.inr ⟨hx10, hlt⟩⟩

private lemma cauchyMeasure_real_Iio_zero (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    (cauchyMeasure x₀ γ).real (Set.Iio 0) = 1 / 2 + Real.arctan (-x₀ / (γ : ℝ)) / Real.pi := by
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) {0} := Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
    simp only [Set.mem_Iio, Set.mem_singleton_iff] at hy1 hy2; linarith
  have h0 : (cauchyMeasure x₀ γ).real {0} = 0 := by
    rw [Measure.real, cauchyMeasure_of_scale_ne_zero x₀ hγ,
      withDensity_apply _ (measurableSet_singleton 0),
      setLIntegral_measure_zero _ _ (measure_singleton 0), ENNReal.toReal_zero]
  have hsum : (cauchyMeasure x₀ γ).real (Set.Iio 0) + (cauchyMeasure x₀ γ).real {0} =
      (cauchyMeasure x₀ γ).real (Set.Iic 0) := by
    rw [← measureReal_union hdisj (measurableSet_singleton 0),
      show Set.Iio (0 : ℝ) ∪ {0} = Set.Iic 0 by ext y; simp [le_iff_lt_or_eq]]
  rw [h0, add_zero, ← cdf_eq_real, TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero x₀ hγ 0,
    zero_sub] at hsum; exact hsum

/-- Exact ordering probability `P{Y₀ < Y₁}` for independent Cauchy variables
`Y₀ ∼ cauchyMeasure x₀ γ₀`, `Y₁ ∼ cauchyMeasure x₁ γ₁` (when `γ₀ + γ₁ ≠ 0`). -/
theorem pi_cauchy_real_lt (x₀ x₁ : ℝ) {γ₀ γ₁ : ℝ≥0} (hγ : γ₀ + γ₁ ≠ 0) :
    (Measure.pi ![cauchyMeasure x₀ γ₀, cauchyMeasure x₁ γ₁]).real {y : Fin 2 → ℝ | y 0 < y 1} =
      1 / 2 + Real.arctan ((x₁ - x₀) / ((γ₀ : ℝ) + (γ₁ : ℝ))) / Real.pi := by
  let μ : Fin 2 → Measure ℝ := ![cauchyMeasure x₀ γ₀, cauchyMeasure x₁ γ₁]
  let P : Measure (Fin 2 → ℝ) := Measure.pi μ
  have : ∀ i : Fin 2, IsProbabilityMeasure (μ i) := fun i ↦ by
    fin_cases i <;> dsimp [μ] <;> infer_instance
  have h0_law := (measurePreserving_eval μ 0).hasLaw
  have hneg1_law := TauCeti.Probability.hasLaw_affine_cauchyMeasure (a := (0 : ℝ)) (b := -1)
    (measurePreserving_eval μ 1).hasLaw
  have hindep : IndepFun (fun y : Fin 2 → ℝ ↦ y 0) (fun y : Fin 2 → ℝ ↦ 0 + (-1 : ℝ) * y 1) P := by
    have hi : iIndepFun (fun i (y : Fin 2 → ℝ) ↦ y i) P :=
      iIndepFun_pi (X := fun (_ : Fin 2) (x : ℝ) ↦ x) (μ := μ) fun _ ↦ aemeasurable_id
    exact (hi.indepFun (by decide : (0 : Fin 2) ≠ 1)).comp measurable_id
      (measurable_const.add (measurable_const.mul measurable_id))
  have hdiff_law := hindep.hasLaw_add_cauchyMeasure h0_law hneg1_law
  have hpre : {y : Fin 2 → ℝ | y 0 < y 1} =
      ((fun y : Fin 2 → ℝ ↦ y 0) + fun y : Fin 2 → ℝ ↦ 0 + (-1 : ℝ) * y 1) ⁻¹' Set.Iio 0 := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Pi.add_apply, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  have hmeas_diff : Measurable ((fun y : Fin 2 → ℝ ↦ y 0) + fun y ↦ 0 + (-1 : ℝ) * y 1) :=
    (measurable_pi_apply (0 : Fin 2)).add
      (measurable_const.add (measurable_const.mul (measurable_pi_apply (1 : Fin 2))))
  rw [hpre, Measure.real, ← Measure.map_apply hmeas_diff measurableSet_Iio,
    hdiff_law.map_eq, ← Measure.real_def, cauchyMeasure_real_Iio_zero _ (by simp [hγ])]
  simp only [nnNorm_neg, nnNorm_one, one_mul, NNReal.coe_add]; congr 2; ring_nf

private lemma pi_two_map_swap (μ₀ μ₁ : Measure ℝ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] :
    (Measure.pi ![μ₀, μ₁]).map (fun y : Fin 2 → ℝ ↦ fun i ↦ y (Equiv.swap 0 1 i)) =
      Measure.pi ![μ₁, μ₀] := by
  have : ∀ i : Fin 2, IsProbabilityMeasure (![μ₀, μ₁] i) := fun i ↦ by
    fin_cases i <;> dsimp <;> infer_instance
  have : ∀ i : Fin 2, IsProbabilityMeasure (![μ₁, μ₀] i) := fun i ↦ by
    fin_cases i <;> dsimp <;> infer_instance
  have hmeas : Measurable (fun (y : Fin 2 → ℝ) i ↦ y (Equiv.swap (0 : Fin 2) 1 i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (Equiv.swap (0 : Fin 2) 1 i)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs),
    show (fun (y : Fin 2 → ℝ) i ↦ y (Equiv.swap 0 1 i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi ![s 1, s 0] by
      ext y; simp only [Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_two,
        Equiv.swap_apply_left, Equiv.swap_apply_right, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, and_comm], Measure.pi_pi]
  simp [Fin.prod_univ_two, mul_comm]

private lemma pi_two_real_gt_eq (μ₀ μ₁ : Measure ℝ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] :
    (Measure.pi ![μ₀, μ₁]).real {y : Fin 2 → ℝ | y 1 < y 0} =
      (Measure.pi ![μ₁, μ₀]).real {y : Fin 2 → ℝ | y 0 < y 1} := by
  have hpre : {y : Fin 2 → ℝ | y 1 < y 0} =
      (fun (y : Fin 2 → ℝ) i ↦ y (Equiv.swap (0 : Fin 2) 1 i)) ⁻¹' {y : Fin 2 → ℝ | y 0 < y 1} := by
    ext y; simp
  have hmeas : Measurable (fun (y : Fin 2 → ℝ) i ↦ y (Equiv.swap (0 : Fin 2) 1 i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (Equiv.swap (0 : Fin 2) 1 i)
  rw [hpre, Measure.real,
    ← Measure.map_apply hmeas (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)),
    pi_two_map_swap μ₀ μ₁]; rfl

/-- Unconditional integrability of `pairwiseRankLoss` on independent Cauchy observations
`cauchyMeasure 0 1` and `cauchyMeasure 2 1` (despite neither having a first moment) and exact
ordering probabilities `3 / 4` and `1 / 4`. -/
theorem cauchy_pair_pairwiseRankLoss_integrable_and_probs (rHat : Fin 2 → ℝ) :
    let P := Measure.pi ![cauchyMeasure 0 1, cauchyMeasure 2 1]
    Integrable (fun y : Fin 2 → ℝ ↦ pairwiseRankLoss rHat y) P ∧
      ¬ Integrable id (cauchyMeasure 0 1) ∧
      P.real {y : Fin 2 → ℝ | y 0 < y 1} = 3 / 4 ∧
      P.real {y : Fin 2 → ℝ | y 1 < y 0} = 1 / 4 := by
  intro P
  have : ∀ i : Fin 2, IsProbabilityMeasure (![cauchyMeasure 0 1, cauchyMeasure 2 1] i) :=
    fun i ↦ by fin_cases i <;> dsimp <;> infer_instance
  have hlt01 : P.real {y : Fin 2 → ℝ | y 0 < y 1} = 3 / 4 := by
    rw [pi_cauchy_real_lt 0 2 (by norm_num)]
    norm_num [Real.arctan_one]; field_simp [Real.pi_ne_zero]; ring
  have hlt10 : P.real {y : Fin 2 → ℝ | y 1 < y 0} = 1 / 4 := by
    rw [pi_two_real_gt_eq, pi_cauchy_real_lt 2 0 (by norm_num),
      show ((0 : ℝ) - 2) / ((1 : ℝ≥0) + (1 : ℝ≥0) : ℝ) = -1 by norm_num]
    norm_num [Real.arctan_neg, Real.arctan_one]; field_simp [Real.pi_ne_zero]; ring
  exact ⟨integrable_pairwiseRankLoss P rHat,
    TauCeti.Probability.not_integrable_id_cauchyMeasure 0 one_ne_zero, hlt01, hlt10⟩

theorem iid_pi_two_real_lt_eq (F : Measure ℝ) [IsProbabilityMeasure F] :
    (Measure.pi (fun _ : Fin 2 ↦ F)).real {y : Fin 2 → ℝ | y 0 < y 1} =
      (Measure.pi (fun _ : Fin 2 ↦ F)).real {y : Fin 2 → ℝ | y 1 < y 0} := by
  have hconst : (fun _ : Fin 2 ↦ F) = ![F, F] := by ext i; fin_cases i <;> rfl
  rw [hconst, pi_two_real_gt_eq]

theorem pairwiseRankLossPerm_breaksDown_iid (F : Measure ℝ) [IsProbabilityMeasure F] :
    let P := Measure.pi (fun _ : Fin 2 ↦ F)
    ∫ y : Fin 2 → ℝ, pairwiseRankLossPerm 1 y ∂P =
      ∫ y : Fin 2 → ℝ, pairwiseRankLossPerm (Equiv.swap 0 1) y ∂P := by
  intro P; rw [integral_pairwiseRankLossPerm_one, integral_pairwiseRankLossPerm_swap,
    iid_pi_two_real_lt_eq F]

section TupleContamDefs

variable {𝒴 A : Type*} [MeasurableSpace 𝒴]

/-- Marginal family `marg` obtained by replacing `m` coordinates of a reference profile `marg₀`
with measures from `contBall d ℱ r`. -/
def IsTupleContaminated (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞) (ℱ : Set (Measure 𝒴))
    (r : ℝ≥0∞) (k m : ℕ) (marg₀ marg : Fin k → Measure 𝒴) : Prop :=
  ∃ S : Finset (Fin k), S.card = m ∧ (∀ i ∈ S, marg i ∈ contBall d ℱ r) ∧
    (∀ i ∉ S, marg i = marg₀ i)

theorem isTupleContaminated_def (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞) (ℱ : Set (Measure 𝒴))
    (r : ℝ≥0∞) (k m : ℕ) (marg₀ marg : Fin k → Measure 𝒴) :
    IsTupleContaminated d ℱ r k m marg₀ marg ↔ ∃ S : Finset (Fin k), S.card = m ∧
      (∀ i ∈ S, marg i ∈ contBall d ℱ r) ∧ (∀ i ∉ S, marg i = marg₀ i) := Iff.rfl

/-- Marginal family `marg` obtained by contaminating `m` coordinates of `marg₀` within each
coordinate's own ball `contBall d {marg₀ i} r`. -/
def IsCoordTupleContaminated (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞) (r : ℝ≥0∞) (k m : ℕ)
    (marg₀ marg : Fin k → Measure 𝒴) : Prop :=
  ∃ S : Finset (Fin k), S.card = m ∧ (∀ i ∈ S, marg i ∈ contBall d {marg₀ i} r) ∧
    (∀ i ∉ S, marg i = marg₀ i)

theorem isCoordTupleContaminated_def (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞) (r : ℝ≥0∞)
    (k m : ℕ) (marg₀ marg : Fin k → Measure 𝒴) :
    IsCoordTupleContaminated d r k m marg₀ marg ↔ ∃ S : Finset (Fin k), S.card = m ∧
      (∀ i ∈ S, marg i ∈ contBall d {marg₀ i} r) ∧ (∀ i ∉ S, marg i = marg₀ i) := Iff.rfl

/-- Coordinate-anchored strict-consistency breakdown set relative to `marg₀`. -/
def coordTupleStrictConsBreakdownSet (k : ℕ) (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞)
    (marg₀ : Fin k → Measure 𝒴) (T : Measure (Fin k → 𝒴) → Set A)
    (L : A × (Fin k → 𝒴) → ℝ) (r : ℝ≥0∞) : Set ℝ :=
  {q : ℝ | ∃ m ≤ k, q = (m : ℝ) / k ∧ ∃ marg : Fin k → Measure 𝒴,
    IsCoordTupleContaminated d r k m marg₀ marg ∧
      (¬ (∀ x : A, Integrable (fun y ↦ L (x, y)) (Measure.pi marg)) ∨
        ∃ t ∈ T (Measure.pi marg), ∃ x ∉ T (Measure.pi marg),
          ∫ y, L (x, y) ∂(Measure.pi marg) ≤ ∫ y, L (t, y) ∂(Measure.pi marg))}

theorem coordTupleStrictConsBreakdownSet_def (k : ℕ) (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞)
    (marg₀ : Fin k → Measure 𝒴) (T : Measure (Fin k → 𝒴) → Set A)
    (L : A × (Fin k → 𝒴) → ℝ) (r : ℝ≥0∞) :
    coordTupleStrictConsBreakdownSet k d marg₀ T L r =
      {q : ℝ | ∃ m ≤ k, q = (m : ℝ) / k ∧ ∃ marg : Fin k → Measure 𝒴,
        IsCoordTupleContaminated d r k m marg₀ marg ∧
          (¬ (∀ x : A, Integrable (fun y ↦ L (x, y)) (Measure.pi marg)) ∨
            ∃ t ∈ T (Measure.pi marg), ∃ x ∉ T (Measure.pi marg),
              ∫ y, L (x, y) ∂(Measure.pi marg) ≤ ∫ y, L (t, y) ∂(Measure.pi marg))} := rfl

/-- Coordinate-anchored strict-consistency breakdown point relative to `marg₀`, guarded at `1`.
-/
noncomputable def coordTupleBdpStrictConsistency (k : ℕ) (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞)
    (marg₀ : Fin k → Measure 𝒴) (T : Measure (Fin k → 𝒴) → Set A)
    (L : A × (Fin k → 𝒴) → ℝ) (r : ℝ≥0∞) : ℝ :=
  sInf (insert (1 : ℝ) (coordTupleStrictConsBreakdownSet k d marg₀ T L r))

theorem coordTupleBdpStrictConsistency_def (k : ℕ) (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞)
    (marg₀ : Fin k → Measure 𝒴) (T : Measure (Fin k → 𝒴) → Set A)
    (L : A × (Fin k → 𝒴) → ℝ) (r : ℝ≥0∞) :
    coordTupleBdpStrictConsistency k d marg₀ T L r =
      sInf (insert (1 : ℝ) (coordTupleStrictConsBreakdownSet k d marg₀ T L r)) := rfl

end TupleContamDefs

theorem coordTupleStrictConsBreakdownSet_subset_fullStrictConsBreakdownSet {𝒴 A : Type*}
    [MeasurableSpace 𝒴] (k : ℕ) (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞) (ℱ : Set (Measure 𝒴))
    (marg₀ : Fin k → Measure 𝒴) (hmarg₀ : ∀ i, marg₀ i ∈ ℱ ∧ IsProbabilityMeasure (marg₀ i))
    (T : Measure (Fin k → 𝒴) → Set A) (L : A × (Fin k → 𝒴) → ℝ) (r : ℝ≥0∞) :
    coordTupleStrictConsBreakdownSet k d marg₀ T L r ⊆ fullStrictConsBreakdownSet k d ℱ T L r :=
  fun _ hq ↦ by
    rw [coordTupleStrictConsBreakdownSet_def] at hq; rw [fullStrictConsBreakdownSet_def]
    rcases hq with ⟨m, hm, hqm, marg, ⟨S, hS, hbad, hclean⟩, rest⟩
    refine ⟨m, hm, hqm, marg, ?_, rest⟩; rw [isContaminatedTuple_def]
    refine ⟨S, hS, fun i hi ↦ ?_, fun i hi ↦ by rw [hclean i hi]; exact hmarg₀ i⟩
    have hbi := hbad i hi; rw [contBall_def] at hbi ⊢
    rcases hbi with ⟨hm_prob, F₀, hF₀_mem, hd⟩; rw [Set.mem_singleton_iff] at hF₀_mem
    exact ⟨hm_prob, marg₀ i, (hmarg₀ i).1, hF₀_mem ▸ hd⟩

private lemma arctan_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.arctan u ≤ u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos; · simp
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun x ↦ 1 / (1 + x ^ 2)) hu_pos
    (fun x _ ↦ Real.continuous_arctan.continuousAt.continuousWithinAt)
    (fun x _ ↦ Real.hasDerivAt_arctan x)
  rw [Real.arctan_zero, sub_zero, sub_zero, eq_div_iff hu_pos.ne'] at hc
  have h1 : 1 / (1 + c ^ 2) ≤ (1 : ℝ) :=
    div_le_one_of_le₀ (by linarith [sq_nonneg c]) (by positivity)
  calc Real.arctan u = (1 / (1 + c ^ 2)) * u := hc.symm
    _ ≤ 1 * u := mul_le_mul_of_nonneg_right h1 hu
    _ = u := one_mul u

private lemma cauchyMeasure_restrict_le {x₁ x₂ : ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hle : ∀ x ∈ s, (x - x₂) ^ 2 + 1 ≤ (x - x₁) ^ 2 + 1) :
    (cauchyMeasure x₁ 1).restrict s ≤ (cauchyMeasure x₂ 1).restrict s := by
  rw [Measure.le_iff]; intro A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
    cauchyMeasure_of_scale_ne_zero x₁ one_ne_zero, cauchyMeasure_of_scale_ne_zero x₂ one_ne_zero,
    withDensity_apply _ (hA.inter hs), withDensity_apply _ (hA.inter hs)]
  refine setLIntegral_mono' (hA.inter hs) fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
  rw [cauchyPDFReal_def, cauchyPDFReal_def]; simp only [NNReal.coe_one, one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) (by positivity)).2 (hle x hx.2))
    (inv_nonneg.mpr Real.pi_pos.le)

private lemma etvDist_cauchyMeasure_le {δ : ℝ} (hδ : 0 ≤ δ) :
    etvDist (cauchyMeasure δ 1) (cauchyMeasure 0 1) ≤ ENNReal.ofReal δ := by
  let s : Set ℝ := Set.Iic (δ / 2)
  have hhahn : IsHahnDecomposition (cauchyMeasure δ 1) (cauchyMeasure 0 1) s :=
    ⟨measurableSet_Iic,
      cauchyMeasure_restrict_le measurableSet_Iic fun x hx ↦ by nlinarith [show x ≤ δ / 2 from hx],
      cauchyMeasure_restrict_le measurableSet_Iic.compl fun x hx ↦ by
        nlinarith [show δ / 2 < x from not_le.mp hx]⟩
  have htv : tvDist (cauchyMeasure δ 1) (cauchyMeasure 0 1) =
      4 * Real.arctan (δ / 2) / Real.pi := by
    rw [hhahn.tvDist_eq, measureReal_compl measurableSet_Iic, measureReal_compl measurableSet_Iic,
      probReal_univ, probReal_univ, ← cdf_eq_real, ← cdf_eq_real,
      TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero (δ / 2),
      TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero δ one_ne_zero (δ / 2)]
    simp only [sub_zero, NNReal.coe_one, div_one]
    rw [show δ / 2 - δ = -(δ / 2) by ring, Real.arctan_neg]; ring
  rw [← ofReal_tvDist, htv]
  exact ENNReal.ofReal_le_ofReal <| by
    calc 4 * Real.arctan (δ / 2) / Real.pi
        ≤ 4 * (δ / 2) / Real.pi := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (arctan_le_self_of_nonneg (by linarith)) (by norm_num))
          Real.pi_pos.le
      _ = (2 / Real.pi) * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right ((div_le_one Real.pi_pos).2 Real.two_le_pi) hδ
      _ = δ := one_mul δ

/-- **Exact breakdown point `1 / 2` for pairwise ranking loss**: contaminating a single coordinate
(`m = 1` out of `k = 2`) suffices to make `(Y₀, Y₁)` identically distributed and break strict
consistency, whereas `m = 0` maintains strict consistency at every positive radius `r > 0`. -/
theorem coordTupleBdpStrictConsistency_pairwiseRankLossPerm_eq_half {r : ℝ≥0∞} (hr : 0 < r) :
    let δ : ℝ := if r = ⊤ then 1 else min r.toReal 1
    let marg₀ : Fin 2 → Measure ℝ := ![cauchyMeasure 0 1, cauchyMeasure δ 1]
    0 < δ ∧ δ ≤ 1 ∧
      coordTupleBdpStrictConsistency 2 etvDist marg₀ pairRankTarget
        (fun p ↦ pairwiseRankLossPerm p.1 p.2) r = 1 / 2 ∧
      (1 / 2 : ℝ) ∈ strictConsBreakdownSet 2 etvDist {cauchyMeasure 0 1, cauchyMeasure δ 1}
        pairRankTarget (fun p ↦ pairwiseRankLossPerm p.1 p.2) r ∧
      fullBdpStrictConsistency 2 etvDist {cauchyMeasure 0 1, cauchyMeasure δ 1}
        pairRankTarget (fun p ↦ pairwiseRankLossPerm p.1 p.2) r ≤ 1 / 2 := by
  intro δ marg₀
  have hδ0 : 0 < δ := by
    dsimp [δ]; split_ifs with htop <;> [norm_num;
      exact lt_min (ENNReal.toReal_pos hr.ne' htop) one_pos]
  have hδ1 : δ ≤ 1 := by dsimp [δ]; split_ifs <;> [exact le_rfl; exact min_le_right _ _]
  have hδ_le_r : ENNReal.ofReal δ ≤ r := by
    dsimp [δ]; split_ifs with htop
    · subst htop; exact le_top
    · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq (ENNReal.ofReal_toReal htop)
  have : ∀ i : Fin 2, IsProbabilityMeasure (marg₀ i) := fun i ↦ by
    fin_cases i <;> dsimp [marg₀] <;> infer_instance
  have hmarg₀_clean : (Measure.pi marg₀).real {y : Fin 2 → ℝ | y 1 < y 0} <
      (Measure.pi marg₀).real {y : Fin 2 → ℝ | y 0 < y 1} := by
    have h01 : (Measure.pi marg₀).real {y : Fin 2 → ℝ | y 0 < y 1} =
        1 / 2 + Real.arctan (δ / 2) / Real.pi := by
      dsimp [marg₀]; rw [pi_cauchy_real_lt 0 δ (by norm_num)]; norm_num
    have h10 : (Measure.pi marg₀).real {y : Fin 2 → ℝ | y 1 < y 0} =
        1 / 2 - Real.arctan (δ / 2) / Real.pi := by
      dsimp [marg₀]; rw [pi_two_real_gt_eq, pi_cauchy_real_lt δ 0 (by norm_num)]
      push_cast; rw [show (0 - δ) / ((1 : ℝ) + 1) = -(δ / 2) by ring, Real.arctan_neg]; ring
    have harctan : 0 < Real.arctan (δ / 2) := by
      rw [← Real.arctan_zero]; exact Real.arctan_strictMono (by linarith)
    rw [h01, h10]; linarith [div_pos harctan Real.pi_pos]
  have hdist : etvDist (marg₀ 1) (cauchyMeasure 0 1) ≤ r :=
    (etvDist_cauchyMeasure_le hδ0.le).trans hδ_le_r
  let marg_bad : Fin 2 → Measure ℝ := fun _ ↦ cauchyMeasure 0 1
  have hbad_eq := (pairwiseRankLossPerm_breaksDown_iid (cauchyMeasure 0 1)).symm
  have h1_mem : (1 : Equiv.Perm (Fin 2)) ∈ pairRankTarget (Measure.pi marg_bad) := by
    rw [pairRankTarget_def, Set.mem_ofPred_eq]
    exact Or.inl ⟨rfl, (iid_pi_two_real_lt_eq (cauchyMeasure 0 1)).ge⟩
  have hswap_not : Equiv.swap (0 : Fin 2) 1 ∉ pairRankTarget (Measure.pi marg_bad) := by
    rw [pairRankTarget_def, Set.mem_ofPred_eq]; rintro (⟨h, _⟩ | ⟨_, hlt⟩)
    · exact absurd (Equiv.Perm.ext_iff.mp h 0) (by decide)
    · exact hlt.ne (iid_pi_two_real_lt_eq (cauchyMeasure 0 1))
  have hhalf_coord : (1 / 2 : ℝ) ∈ coordTupleStrictConsBreakdownSet 2 etvDist marg₀ pairRankTarget
      (fun p ↦ pairwiseRankLossPerm p.1 p.2) r := by
    rw [coordTupleStrictConsBreakdownSet_def, Set.mem_ofPred_eq]
    refine ⟨1, by norm_num, by norm_num, marg_bad, ⟨{1}, Finset.card_singleton 1,
      fun i hi ↦ by
        rw [Finset.mem_singleton.mp hi, contBall_def]; exact ⟨inferInstance, marg₀ 1, rfl, hdist⟩,
      fun i hi ↦ by fin_cases i <;> [rfl; exact absurd (Finset.mem_singleton_self 1) hi]⟩,
      Or.inr ⟨1, h1_mem, Equiv.swap 0 1, hswap_not, hbad_eq.le⟩⟩
  have hbdd_coord : BddBelow (insert (1 : ℝ)
      (coordTupleStrictConsBreakdownSet 2 etvDist marg₀ pairRankTarget
        (fun p ↦ pairwiseRankLossPerm p.1 p.2) r)) :=
    ⟨0, fun q hq ↦ hq.elim (fun h1 ↦ h1 ▸ by norm_num) fun hq ↦ by
      rw [coordTupleStrictConsBreakdownSet_def] at hq
      rcases hq with ⟨m, _, rfl, _⟩; positivity⟩
  have hbdp_eq : coordTupleBdpStrictConsistency 2 etvDist marg₀ pairRankTarget
      (fun p ↦ pairwiseRankLossPerm p.1 p.2) r = 1 / 2 := by
    rw [coordTupleBdpStrictConsistency_def]
    refine le_antisymm (csInf_le hbdd_coord (Or.inr hhalf_coord))
      (le_csInf ⟨1, mem_insert 1 _⟩ fun q hq ↦ ?_)
    rcases hq with rfl | hq; · norm_num
    rw [coordTupleStrictConsBreakdownSet_def] at hq
    rcases hq with ⟨m, _, rfl, marg, ⟨S, hS, _, hclean⟩, hfail⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exfalso
      rw [show marg = marg₀ from funext fun i ↦ hclean i (by simp [Finset.card_eq_zero.mp hS])]
        at hfail
      rcases hfail with hnot | ⟨t, ht, x, hx, hle⟩
      · exact hnot fun a ↦ integrable_pairwiseRankLossPerm (Measure.pi marg₀) a
      · rw [pairRankTarget_def] at ht hx
        rcases ht with ⟨rfl, _⟩ | ⟨rfl, hlt⟩
        · rcases perm_fin2_cases x with rfl | rfl
          · exact hx (Or.inl ⟨rfl, hmarg₀_clean.le⟩)
          · rw [integral_pairwiseRankLossPerm_swap, integral_pairwiseRankLossPerm_one] at hle
            exact hmarg₀_clean.not_ge hle
        · exact hmarg₀_clean.not_gt hlt
    · norm_num; exact div_le_div_of_nonneg_right (by exact_mod_cast hm_pos) (by norm_num)
  let ℱ : Set (Measure ℝ) := {cauchyMeasure 0 1, cauchyMeasure δ 1}
  have hhalf_strict : (1 / 2 : ℝ) ∈ strictConsBreakdownSet 2 etvDist ℱ pairRankTarget
      (fun p ↦ pairwiseRankLossPerm p.1 p.2) r := by
    rw [strictConsBreakdownSet_def]
    refine ⟨1, by norm_num, by norm_num, marg_bad, ⟨{1}, Finset.card_singleton 1,
      fun i hi ↦ by
        rw [Finset.mem_singleton.mp hi, contBall_def]
        exact ⟨inferInstance, marg₀ 1, by simp [ℱ, marg₀], hdist⟩,
      fun i hi ↦ by
        fin_cases i <;> [exact ⟨by simp [ℱ, marg_bad], inferInstance⟩;
          exact absurd (Finset.mem_singleton_self 1) hi]⟩,
      1, h1_mem, Equiv.swap 0 1, hswap_not,
      integrable_pairwiseRankLossPerm _ _, integrable_pairwiseRankLossPerm _ _, hbad_eq.le⟩
  exact ⟨hδ0, hδ1, hbdp_eq, hhalf_strict,
    (fullBdpStrictConsistency_le_bdpStrictConsistency 2 etvDist ℱ pairRankTarget _ r).trans
      (bdpStrictConsistency_le_of_mem hhalf_strict)⟩

end PairwiseRanking

/-! ### 2. Empirical Breakdown Point, Family Supremum, and Subset Contamination -/

section EmpiricalBDPAndSubsetThreshold

/-- Empirical breakdown point of elicitability over a loss family `ℒ` with per-loss BDP `c L`
and `evalCount` evaluations per test sample: `sup_{L ∈ ℒ} (c L / evalCount)`. -/
noncomputable def familyEmpiricalBDP {LType : Type*} (ℒ : Set LType) (c : LType → ℝ)
    (evalCount : ℕ) : ℝ := sSup ((fun L ↦ empiricalBDP (c L) evalCount) '' ℒ)

theorem familyEmpiricalBDP_def {LType : Type*} (ℒ : Set LType) (c : LType → ℝ) (evalCount : ℕ) :
    familyEmpiricalBDP ℒ c evalCount = sSup ((fun L ↦ empiricalBDP (c L) evalCount) '' ℒ) := rfl

theorem familyEmpiricalBDP_eq_sSup_div_evalCount {LType : Type*} (ℒ : Set LType)
    (c : LType → ℝ) (evalCount : ℕ) :
    familyEmpiricalBDP ℒ c evalCount = sSup (c '' ℒ) / (evalCount : ℝ) := by
  rw [familyEmpiricalBDP_def]; simp_rw [empiricalBDP_def]
  rcases Nat.eq_zero_or_pos evalCount with rfl | hev
  · simp only [Nat.cast_zero, div_zero]
    rcases ℒ.eq_empty_or_nonempty with rfl | ⟨L₀, hL₀⟩; · simp
    rw [show ((fun _ : LType ↦ (0 : ℝ)) '' ℒ) = {0} from by
      ext x; exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨L₀, hL₀, h.symm⟩⟩, csSup_singleton]
  · have hinv : (0 : ℝ) < (evalCount : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hev)
    rw [show ((fun L ↦ c L / (evalCount : ℝ)) '' ℒ) =
        (fun x : ℝ ↦ (evalCount : ℝ)⁻¹ * x) '' (c '' ℒ) from by
        ext y; simp only [Set.mem_image, exists_exists_and_eq_and]
        exact exists_congr fun _ ↦ by simp [div_eq_inv_mul], div_eq_inv_mul]
    rcases ℒ.eq_empty_or_nonempty with rfl | hne; · simp
    by_cases hbdd : BddAbove (c '' ℒ)
    · have hbdd' : BddAbove ((fun x : ℝ ↦ (evalCount : ℝ)⁻¹ * x) '' (c '' ℒ)) :=
        let ⟨B, hB⟩ := hbdd; ⟨(evalCount : ℝ)⁻¹ * B, fun _ ⟨x, hx, heq⟩ ↦
          heq ▸ mul_le_mul_of_nonneg_left (hB hx) hinv.le⟩
      exact le_antisymm
        (csSup_le ((hne.image _).image _) fun _ ⟨x, hx, heq⟩ ↦
          heq ▸ mul_le_mul_of_nonneg_left (le_csSup hbdd hx) hinv.le)
        ((le_div_iff₀' hinv).1 <| csSup_le (hne.image _) fun x hx ↦
          (le_div_iff₀' hinv).2 <| le_csSup hbdd' ⟨x, hx, rfl⟩)
    · have hnbdd' : ¬ BddAbove ((fun x : ℝ ↦ (evalCount : ℝ)⁻¹ * x) '' (c '' ℒ)) := by
        rintro ⟨B, hB⟩; refine hbdd ⟨(evalCount : ℝ) * B, fun x hx ↦ ?_⟩
        calc x = (evalCount : ℝ) * ((evalCount : ℝ)⁻¹ * x) := by
              field_simp [(Nat.cast_pos.mpr hev).ne']
          _ ≤ (evalCount : ℝ) * B := mul_le_mul_of_nonneg_left (hB ⟨x, hx, rfl⟩) (Nat.cast_nonneg _)
      rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hnbdd', mul_zero]

theorem familyEmpiricalBDP_nonneg {LType : Type*} (ℒ : Set LType) (c : LType → ℝ)
    (hc : ∀ L ∈ ℒ, 0 ≤ c L) (evalCount : ℕ) : 0 ≤ familyEmpiricalBDP ℒ c evalCount := by
  rw [familyEmpiricalBDP_def]
  refine Real.sSup_nonneg fun _ ⟨L, hL, heq⟩ ↦ heq ▸ ?_
  dsimp only; rw [empiricalBDP_def]; exact div_nonneg (hc L hL) (Nat.cast_nonneg _)

theorem familyEmpiricalBDP_le_one_div {LType : Type*} {ℒ : Set LType} (hne : ℒ.Nonempty)
    {c : LType → ℝ} (hc1 : ∀ L ∈ ℒ, c L ≤ 1) (evalCount : ℕ) :
    familyEmpiricalBDP ℒ c evalCount ≤ 1 / (evalCount : ℝ) := by
  rw [familyEmpiricalBDP_eq_sSup_div_evalCount]
  exact div_le_div_of_nonneg_right
    (csSup_le (hne.image _) fun _ ⟨L, hL, heq⟩ ↦ heq ▸ hc1 L hL) (Nat.cast_nonneg _)

/-- Standard one-pair empirical BDP recovery (`c = 1, k = 1`): `empiricalBDP 1 (C(n, 1)) = 1 / n`.
-/
theorem empiricalBDP_standard_eq (n : ℕ) : empiricalBDP 1 (Nat.choose n 1) = 1 / (n : ℝ) := by
  rw [empiricalBDP_def, Nat.choose_one_right]

theorem tendsto_familyEmpiricalBDP_zero {LType : Type*} {ℒ : Set LType} (hne : ℒ.Nonempty)
    {c : LType → ℝ} (hc0 : ∀ L ∈ ℒ, 0 ≤ c L) (hc1 : ∀ L ∈ ℒ, c L ≤ 1)
    {evalCount : ℕ → ℕ} (heval : Tendsto evalCount atTop atTop) :
    Tendsto (fun n ↦ familyEmpiricalBDP ℒ c (evalCount n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_empiricalBDP_zero 1 heval)
    (fun n ↦ familyEmpiricalBDP_nonneg ℒ c hc0 (evalCount n))
    (fun n ↦ (familyEmpiricalBDP_le_one_div hne hc1 (evalCount n)).trans_eq
      (empiricalBDP_def 1 (evalCount n)).symm)

theorem tendsto_familyEmpiricalBDP_choose {LType : Type*} {ℒ : Set LType} (hne : ℒ.Nonempty)
    {c : LType → ℝ} (hc0 : ∀ L ∈ ℒ, 0 ≤ c L) (hc1 : ∀ L ∈ ℒ, c L ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n ↦ familyEmpiricalBDP ℒ c (Nat.choose n k)) atTop (𝓝 0) :=
  tendsto_familyEmpiricalBDP_zero hne hc0 hc1 (tendsto_choose_atTop hk)

theorem tendsto_familyEmpiricalBDP_cv {LType : Type*} {ℒ : Set LType} (hne : ℒ.Nonempty)
    {c : LType → ℝ} (hc0 : ∀ L ∈ ℒ, 0 ≤ c L) (hc1 : ∀ L ∈ ℒ, c L ≤ 1)
    {B k : ℕ} (hB : 0 < B) (hk : 1 ≤ k) :
    Tendsto (fun n ↦ familyEmpiricalBDP ℒ c (B * Nat.choose n k)) atTop (𝓝 0) := by
  refine tendsto_familyEmpiricalBDP_zero hne hc0 hc1 (tendsto_atTop_atTop.mpr fun b ↦ ?_)
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (tendsto_choose_atTop hk) b
  exact ⟨N, fun n hn ↦ (hN n hn).trans (Nat.le_mul_of_pos_left _ hB)⟩

/-- All `k`-subsets of `Fin n` containing at least `⌈c * k⌉₊` indices from `bad`. -/
noncomputable def badTupleSubsets {n k : ℕ} (bad : Finset (Fin n)) (c : ℝ) :
    Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun s ↦ ⌈c * (k : ℝ)⌉₊ ≤ (bad ∩ s).card

theorem badTupleSubsets_def {n k : ℕ} (bad : Finset (Fin n)) (c : ℝ) :
    badTupleSubsets (k := k) bad c =
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter
        fun s ↦ ⌈c * (k : ℝ)⌉₊ ≤ (bad ∩ s).card := rfl

@[simp, grind =] theorem mem_badTupleSubsets_iff {n k : ℕ} {bad s : Finset (Fin n)} {c : ℝ} :
    s ∈ badTupleSubsets (k := k) bad c ↔ s.card = k ∧ ⌈c * (k : ℝ)⌉₊ ≤ (bad ∩ s).card := by
  simp [badTupleSubsets_def, Finset.mem_powersetCard]

/-- Exact equivalence for the `⌈c * k⌉₊` contamination threshold on `k`-subsets (`k > 0`). -/
theorem le_card_inter_div_of_ceil_le_iff {n k : ℕ} (hk : 0 < k) (bad : Finset (Fin n))
    (c : ℝ) (s : ((Finset.univ : Finset (Fin n)).powersetCard k)) :
    ⌈c * (k : ℝ)⌉₊ ≤ (bad ∩ s.1).card ↔ c ≤ ((bad ∩ s.1).card : ℝ) / (k : ℝ) :=
  Nat.ceil_le.trans (le_div_iff₀ (Nat.cast_pos.mpr hk)).symm

theorem le_card_inter_div_of_ceil_le {n k : ℕ} (hk : 0 < k) (bad : Finset (Fin n))
    (c : ℝ) (s : ((Finset.univ : Finset (Fin n)).powersetCard k))
    (hs : ⌈c * (k : ℝ)⌉₊ ≤ (bad ∩ s.1).card) : c ≤ ((bad ∩ s.1).card : ℝ) / (k : ℝ) :=
  (le_card_inter_div_of_ceil_le_iff hk bad c s).1 hs

/-- Nonemptiness of `badTupleSubsets`: when `k ≤ n` and `⌈c * k⌉₊ ≤ k`, at least one `k`-subset
breaks down iff `bad.card ≥ ⌈c * k⌉₊`. -/
theorem nonempty_badTupleSubsets_iff {n k : ℕ} (hkn : k ≤ n) (bad : Finset (Fin n))
    {c : ℝ} (hc : ⌈c * (k : ℝ)⌉₊ ≤ k) :
    (badTupleSubsets (k := k) bad c).Nonempty ↔ ⌈c * (k : ℝ)⌉₊ ≤ bad.card := by
  refine ⟨fun ⟨s, hs⟩ ↦ (mem_badTupleSubsets_iff.1 hs).2.trans
      (Finset.card_le_card Finset.inter_subset_left), fun hbad ↦ ?_⟩
  let a := min k bad.card; have ha_k : a ≤ k := min_le_left _ _
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq (min_le_right k bad.card)
  have hcompl : k - a ≤ (Finset.univ \ bad).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have : bad.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ bad
    omega
  obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hcompl
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB ↦
    (Finset.mem_sdiff.mp (hB_sub hiB)).2 (hA_sub hiA)
  have hinter : bad ∩ (A ∪ B) = A := by
    ext i; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hib, hi⟩ ↦ hi.elim id fun hiB ↦
      absurd hib (Finset.mem_sdiff.mp (hB_sub hiB)).2, fun hiA ↦ ⟨hA_sub hiA, Or.inl hiA⟩⟩
  exact ⟨A ∪ B, mem_badTupleSubsets_iff.2 ⟨by
    rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card]; omega,
    by rw [hinter, hA_card]; exact le_min hc hbad⟩⟩

/-- Exact hypergeometric fiber count: for `j ≤ k`, the number of `k`-subsets of `Fin n` meeting
`bad` in exactly `j` elements is `bad.card.choose j * (n - bad.card).choose (k - j)`. -/
theorem card_powersetCard_filter_inter_eq {n k j : ℕ} (hjk : j ≤ k) (bad : Finset (Fin n)) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter fun s ↦ (bad ∩ s).card = j).card =
      bad.card.choose j * (n - bad.card).choose (k - j) := by
  have hbij : (((Finset.univ : Finset (Fin n)).powersetCard k).filter
      fun s ↦ (bad ∩ s).card = j).card =
      (bad.powersetCard j ×ˢ (Finset.univ \ bad).powersetCard (k - j)).card := by
    refine Finset.card_bij (fun s _ ↦ (bad ∩ s, s \ bad)) ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      have hs_split : (bad ∩ s).card + (s \ bad).card = s.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i hi1 hi2 ↦
          (Finset.mem_sdiff.mp hi2).2 (Finset.mem_inter.mp hi1).1)]
        congr 1; ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      refine ⟨⟨Finset.inter_subset_left, hs.2⟩,
        ⟨fun i hi ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩,
          by change (s \ bad).card = k - j; have := hs.1.2; have := hs.2; omega⟩⟩
    · intro s₁ _ s₂ _ heq; ext i; by_cases hib : i ∈ bad
      · simpa [Finset.mem_inter, hib] using Finset.ext_iff.mp (congrArg Prod.fst heq) i
      · simpa [Finset.mem_sdiff, hib] using Finset.ext_iff.mp (congrArg Prod.snd heq) i
    · rintro ⟨A, B⟩ hAB
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
      rcases hAB with ⟨⟨hA_sub, hA_card⟩, ⟨hB_sub, hB_card⟩⟩
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB ↦
        (Finset.mem_sdiff.mp (hB_sub hiB)).2 (hA_sub hiA)
      have hinter : bad ∩ (A ∪ B) = A := by
        ext i; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hib, hi⟩ ↦ hi.elim id fun hiB ↦
          absurd hib (Finset.mem_sdiff.mp (hB_sub hiB)).2, fun hiA ↦ ⟨hA_sub hiA, Or.inl hiA⟩⟩
      have hsdiff : (A ∪ B) \ bad = B := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨hi, hib⟩ ↦ hi.elim (fun hiA ↦ absurd (hA_sub hiA) hib) id,
          fun hiB ↦ ⟨Or.inr hiB, (Finset.mem_sdiff.mp (hB_sub hiB)).2⟩⟩
      refine ⟨A ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card]; omega⟩,
        by rw [hinter, hA_card]⟩, Prod.ext hinter hsdiff⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

/-- Exact count of contaminated `k`-subsets in `badTupleSubsets`. -/
theorem card_badTupleSubsets_eq_sum {n k : ℕ} (bad : Finset (Fin n)) (c : ℝ) :
    (badTupleSubsets (k := k) bad c).card =
      ∑ j ∈ Finset.Icc ⌈c * (k : ℝ)⌉₊ k,
        bad.card.choose j * (n - bad.card).choose (k - j) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun s ↦ (bad ∩ s).card) fun s hs ↦
      Finset.mem_Icc.mpr ⟨(mem_badTupleSubsets_iff.1 hs).2,
        (Finset.card_le_card Finset.inter_subset_right).trans_eq (mem_badTupleSubsets_iff.1 hs).1⟩]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [show (badTupleSubsets (k := k) bad c).filter (fun s ↦ (bad ∩ s).card = j) =
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun s ↦ (bad ∩ s).card = j) from by
      ext s; simp only [Finset.mem_filter, badTupleSubsets_def]
      exact ⟨fun ⟨⟨hsP, _⟩, hsj⟩ ↦ ⟨hsP, hsj⟩,
        fun ⟨hsP, hsj⟩ ↦ ⟨⟨hsP, hsj ▸ (Finset.mem_Icc.mp hj).1⟩, hsj⟩⟩,
    card_powersetCard_filter_inter_eq (Finset.mem_Icc.mp hj).2 bad]

/-- A single corrupted observation (`bad.card = 1`) when `⌈c * k⌉₊ = 1` contaminates
`C(n - 1, k - 1)` out of `C(n, k)` subsets of size `k`. -/
theorem card_badTupleSubsets_singleton {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {bad : Finset (Fin n)} (hbad : bad.card = 1) {c : ℝ} (hc : ⌈c * (k : ℝ)⌉₊ = 1) :
    (badTupleSubsets (k := k) bad c).card = (n - 1).choose (k - 1) ∧
      ((badTupleSubsets (k := k) bad c).card : ℝ) / ((n.choose k : ℕ) : ℝ) =
        (k : ℝ) / (n : ℝ) := by
  have hn_pos : 0 < n := Nat.le_trans hk hkn
  have hcard : (badTupleSubsets (k := k) bad c).card = (n - 1).choose (k - 1) := by
    rw [card_badTupleSubsets_eq_sum, hc, hbad,
      show Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp),
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_Icc.mp hj).1, zero_mul],
      add_zero, Nat.choose_self, one_mul]
  refine ⟨hcard, ?_⟩; rw [hcard]
  have hid : (n - 1).choose (k - 1) * n = k * n.choose k := by
    rcases n with _ | n'; · omega
    rcases k with _ | k'; · omega
    simpa only [Nat.succ_sub_one, mul_comm] using Nat.add_one_mul_choose_eq n' k'
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne')
    (Nat.cast_ne_zero.mpr hn_pos.ne')]; exact_mod_cast hid

/-- U-statistic sensitivity to a single contaminated `k`-tuple: for any nonnegative kernel `h` and
any ordered `k`-tuple embedding `e₀ : Fin k ↪o Fin n`,
`ProbabilityTheory.empiricalUStat k h x` is at least `h (x ∘ e₀) / C(n, k)`. -/
theorem empiricalUStat_ge_of_one_bad_tuple {n k : ℕ} {α : Type*}
    {h : (Fin k → α) → ℝ} (hnn : ∀ y, 0 ≤ h y) (x : Fin n → α)
    (e₀ : Fin k ↪o Fin n) :
    h (x ∘ e₀) / ((n.choose k : ℕ) : ℝ) ≤ ProbabilityTheory.empiricalUStat k h x := by
  rw [ProbabilityTheory.empiricalUStat_def, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun e : Fin k ↪o Fin n ↦ h (x ∘ e))
      (fun _ _ ↦ hnn _) (Finset.mem_univ e₀))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- If a nonnegative kernel `h` can exceed arbitrary thresholds on a single `k`-tuple, then
`ProbabilityTheory.empiricalUStat k h` is unbounded above (`≥ M` for every `M : ℝ`) for `k ≤ n`. -/
theorem empiricalUStat_unbounded_of_one_bad_tuple {n k : ℕ} (hkn : k ≤ n) {α : Type*}
    {h : (Fin k → α) → ℝ} (hnn : ∀ y, 0 ≤ h y)
    (hunb : ∀ B : ℝ, ∃ x : Fin n → α, ∃ e₀ : Fin k ↪o Fin n, B ≤ h (x ∘ e₀)) :
    ∀ M : ℝ, ∃ x : Fin n → α, M ≤ ProbabilityTheory.empiricalUStat k h x := fun M ↦ by
  obtain ⟨x, e₀, he₀⟩ := hunb (M * ((n.choose k : ℕ) : ℝ))
  have hge := (div_le_div_of_nonneg_right he₀ (Nat.cast_nonneg _)).trans
    (empiricalUStat_ge_of_one_bad_tuple hnn x e₀)
  rw [mul_div_cancel_right₀ M (Nat.cast_pos.mpr (Nat.choose_pos hkn)).ne'] at hge
  exact ⟨x, hge⟩

end EmpiricalBDPAndSubsetThreshold

end Papers.arxiv_2405_09943
