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

public import Papers.arxiv_2405_09943.MeasureElicitability
public import PaperLib.Statistics.Nonparametric.SampleMedian
public import PaperLib.Statistics.Robust.Contamination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Preliminaries: Elicitability, Regression SNR, Contamination, and Breakdown Points

Formalization of Section 1 (Subsections 1.1–1.2, 1.4) and Section 2 (Subsections 2.1–2.2) of
Tino Werner, "Robust Statistics meets elicitability: When fair model validation breaks down"
(`arXiv:2405.09943`):

1. **Elicitability, consistency, and squared loss** (Sec. 1.1–1.2, Sec. 2.1): curried-loss
   bridges `isConsistentFor`, `isStrictlyConsistentFor`, and `isElicitableOn`, strict consistency
   of `squaredLoss` for `Statistics.meanMeasureSet` on `secondMomentMeasures`, and order
   preservation away from the mean.
2. **Gaussian linear regression and population SNR** (Sec. 1.2): `E[‖X‖^2] = p * (μ^2 + 1)` under
   mean `(μ, …, μ)` and covariance `I_p`, population `regressionSNR`, squared test-loss
   decomposition, unique minimization at `β̂ = β` for positive-definite covariance, and
   specialization to `N_p((2, …, 2), I_p)` (`p = 20`).
3. **Variance non-elicitability and `(mean, variance)` elicitability** (Sec. 2.1): Osband's
   non-elicitability of `Statistics.varianceMeasureSet` and Fissler–Ziegel strict consistency of
   `Statistics.meanVarianceMeasureSet` on `secondMomentMeasures`.
4. **Contamination models** (Sec. 2.2): `contaminationBall`, `contaminationModel`,
   `convexContaminationBall`, and `convexContaminationModel`, bridged to
   `ProbabilityTheory.contaminationNeighborhood` and `MeasureTheory.tvDist`.
5. **Finite-sample breakdown point** (Sec. 2.2): `exactSampleReplacements`,
   `corruptedSampleReplacements`, `finiteSampleBDP`, exact-vs-bounded equivalence, and exact values
   `1 / n` for `ProbabilityTheory.sampleMean`, `(k + 1) / (2 * k + 1)` and `1 / 2` for
   `ProbabilityTheory.centralSampleMedian`, and `1` for
   `Real.arctan ∘ ProbabilityTheory.sampleMean`.

## Main declarations

- `Papers.arxiv_2405_09943.isConsistentFor`, `isStrictlyConsistentFor`, `isElicitableOn`,
  `secondMomentMeasures`, `squaredLoss`, `squaredLoss_isStrictlyConsistent_mean`,
  `squaredLoss_orderPreserving`.
- `Papers.arxiv_2405_09943.regressionSNR`, `constMeanVec`, `gaussianPredictorLaw`,
  `integral_norm_sq_eq_of_mean_covMatrix_one`, `integral_linearRegression_squaredLoss`,
  `linearRegression_risk_unique_minimizer`, `integral_norm_sq_gaussianPredictorLaw_twenty`.
- `Papers.arxiv_2405_09943.variance_not_measureElicitable`,
  `meanVariance_joint_measureElicitable`.
- `Papers.arxiv_2405_09943.contaminationBall`, `contaminationModel`,
  `convexContaminationBall`, `convexContaminationModel`.
- `Papers.arxiv_2405_09943.exactSampleReplacements`, `corruptedSampleReplacements`,
  `finiteSampleBDP`, `finiteSampleBDP_sampleMean`, `finiteSampleBDP_centralSampleMedian_odd`,
  `finiteSampleBDP_centralSampleMedian_even`.

## Source correspondence

From `RobElic.tex`:
- Sec. 1.1: `isConsistentFor`, `isStrictlyConsistentFor`, `isElicitableOn`,
  `secondMomentMeasures`, `squaredLoss`, `squaredLoss_isStrictlyConsistent_mean`,
  `meanMeasureSet_isMeasureElicitable`.
- Sec. 1.2 (line 118): `regressionSNR`, `constMeanVec`, `gaussianPredictorLaw`,
  `integral_norm_sq_eq_of_mean_covMatrix_one`, `integral_linearRegression_squaredLoss`,
  `linearRegression_risk_unique_minimizer`, `integral_norm_sq_gaussianPredictorLaw_twenty`,
  `regressionSNR_gaussianPredictorLaw_calibrate`.
- Sec. 1.2 (line 127): `integral_squaredLoss_eq_sub_sq_add_variance`,
  `squaredLoss_orderPreserving`.
- Sec. 2.1 (`\label{consloss}`, Osband & Fissler–Ziegel): `isConsistentFor`,
  `isStrictlyConsistentFor`, `isStrictlyConsistentFor_iff_eq_iff_mem`,
  `variance_not_measureElicitable`, `meanVariance_joint_measureElicitable`.
- Sec. 2.2: `contaminationBall`, `contaminationModel`,
  `convexContaminationBall`, `convexContaminationModel`.
- Sec. 2.2: `exactSampleReplacements`,
  `corruptedSampleReplacements`, `finiteSampleBDP`, `finiteSampleBDP_sampleMean`,
  `finiteSampleBDP_centralSampleMedian_odd`, `finiteSampleBDP_centralSampleMedian_even`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2405_09943

/-! ### 1. Elicitability, consistency, and squared loss for the mean -/

section ConsistencyAndMean

variable {A O : Type*} [MeasurableSpace A] [MeasurableSpace O]

/-- Curried loss consistency for a set-valued functional `T : Measure O → Set A` on `ℱ`,
matching `Statistics.IsMeasureConsistent` via `Function.uncurry L`. -/
def isConsistentFor (ℱ : Set (Measure O)) (T : Measure O → Set A) (L : A → O → ℝ) : Prop :=
  Statistics.IsMeasureConsistent ℱ T (Function.uncurry L)

theorem isConsistentFor_def (ℱ : Set (Measure O)) (T : Measure O → Set A) (L : A → O → ℝ) :
    isConsistentFor ℱ T L ↔ Statistics.IsMeasureConsistent ℱ T (Function.uncurry L) := Iff.rfl

@[simp, grind =]
theorem isConsistentFor_iff {ℱ : Set (Measure O)} {T : Measure O → Set A} {L : A → O → ℝ} :
    isConsistentFor ℱ T L ↔
      Measurable (Function.uncurry L) ∧
        ∀ F ∈ ℱ, ∀ x : A, Integrable (fun y ↦ L x y) F ∧
          ∀ t ∈ T F, ∫ y, L t y ∂F ≤ ∫ y, L x y ∂F := by simp [isConsistentFor_def]

/-- Curried loss strict consistency for `T : Measure O → Set A` relative to `ℱ`, matching
`Statistics.IsMeasureStrictlyConsistent` via `Function.uncurry L`. -/
def isStrictlyConsistentFor (ℱ : Set (Measure O)) (T : Measure O → Set A)
    (L : A → O → ℝ) : Prop :=
  Statistics.IsMeasureStrictlyConsistent ℱ T (Function.uncurry L)

theorem isStrictlyConsistentFor_def (ℱ : Set (Measure O)) (T : Measure O → Set A)
    (L : A → O → ℝ) :
    isStrictlyConsistentFor ℱ T L ↔
      Statistics.IsMeasureStrictlyConsistent ℱ T (Function.uncurry L) := Iff.rfl

@[simp, grind =]
theorem isStrictlyConsistentFor_iff {ℱ : Set (Measure O)} {T : Measure O → Set A}
    {L : A → O → ℝ} :
    isStrictlyConsistentFor ℱ T L ↔
      Measurable (Function.uncurry L) ∧
        ∀ F ∈ ℱ, ∀ x : A, Integrable (fun y ↦ L x y) F ∧
          ∀ t ∈ T F,
            ∫ y, L t y ∂F ≤ ∫ y, L x y ∂F ∧
              (∫ y, L x y ∂F = ∫ y, L t y ∂F → x ∈ T F) := by simp [isStrictlyConsistentFor_def]

/-- Every strictly consistent loss is consistent. -/
theorem isConsistentFor_of_isStrictlyConsistentFor {ℱ : Set (Measure O)}
    {T : Measure O → Set A} {L : A → O → ℝ} (hL : isStrictlyConsistentFor ℱ T L) :
    isConsistentFor ℱ T L := hL.isMeasureConsistent

/-- Characterization of strict consistency using exact equality iff membership `x ∈ T F`. -/
theorem isStrictlyConsistentFor_iff_eq_iff_mem {ℱ : Set (Measure O)}
    {T : Measure O → Set A} {L : A → O → ℝ} :
    isStrictlyConsistentFor ℱ T L ↔
      Measurable (Function.uncurry L) ∧
        ∀ F ∈ ℱ, ∀ x : A, Integrable (fun y ↦ L x y) F ∧
          ∀ t ∈ T F,
            ∫ y, L t y ∂F ≤ ∫ y, L x y ∂F ∧
              (∫ y, L t y ∂F = ∫ y, L x y ∂F ↔ x ∈ T F) := by
  rw [isStrictlyConsistentFor_iff]
  refine ⟨fun ⟨hm, h⟩ ↦ ⟨hm, fun F hF x ↦ ⟨(h F hF x).1, fun t ht ↦ ?_⟩⟩,
    fun ⟨hm, h⟩ ↦ ⟨hm, fun F hF x ↦ ⟨(h F hF x).1, fun t ht ↦ ?_⟩⟩⟩
  · have htx := (h F hF x).2 t ht
    exact ⟨htx.1, ⟨fun heq ↦ htx.2 heq.symm, fun hx ↦ le_antisymm htx.1 ((h F hF t).2 x hx).1⟩⟩
  · have htx := (h F hF x).2 t ht
    exact ⟨htx.1, fun heq ↦ htx.2.mp heq.symm⟩

/-- Strict risk inequality for a strictly consistent loss whenever `x ∉ T F`. -/
theorem isStrictlyConsistentFor.expectedScore_lt {ℱ : Set (Measure O)}
    {T : Measure O → Set A} {L : A → O → ℝ} (hL : isStrictlyConsistentFor ℱ T L)
    {F : Measure O} (hF : F ∈ ℱ) {t x : A} (ht : t ∈ T F) (hx : x ∉ T F) :
    ∫ y, L t y ∂F < ∫ y, L x y ∂F :=
  Statistics.IsMeasureStrictlyConsistent.expectedScore_lt hL hF ht hx

/-- Elicitability of `T : Measure O → Set A` relative to `ℱ`, matching
`Statistics.IsMeasureElicitable`. -/
def isElicitableOn (ℱ : Set (Measure O)) (T : Measure O → Set A) : Prop :=
  Statistics.IsMeasureElicitable ℱ T

theorem isElicitableOn_def (ℱ : Set (Measure O)) (T : Measure O → Set A) :
    isElicitableOn ℱ T ↔ Statistics.IsMeasureElicitable ℱ T := Iff.rfl

@[simp, grind =]
theorem isElicitableOn_iff {ℱ : Set (Measure O)} {T : Measure O → Set A} :
    isElicitableOn ℱ T ↔ ∃ L : A → O → ℝ, isStrictlyConsistentFor ℱ T L := by
  rw [isElicitableOn_def, Statistics.isMeasureElicitable_iff]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨Function.curry s, hs⟩, fun ⟨L, hL⟩ ↦ ⟨Function.uncurry L, hL⟩⟩

/-- Family of probability measures on `ℝ` admitting a finite second moment. -/
def secondMomentMeasures : Set (Measure ℝ) :=
  {P | IsProbabilityMeasure P ∧ Integrable (fun y : ℝ ↦ y ^ 2) P}

theorem secondMomentMeasures_def :
    secondMomentMeasures = {P | IsProbabilityMeasure P ∧ Integrable (fun y : ℝ ↦ y ^ 2) P} := rfl

@[simp, grind =]
theorem mem_secondMomentMeasures_iff {P : Measure ℝ} :
    P ∈ secondMomentMeasures ↔ IsProbabilityMeasure P ∧ Integrable (fun y : ℝ ↦ y ^ 2) P :=
  Iff.rfl

/-- Every measure in `secondMomentMeasures` has a finite first moment. -/
theorem integrable_id_of_mem_secondMomentMeasures {P : Measure ℝ}
    (hP : P ∈ secondMomentMeasures) : Integrable (fun y : ℝ ↦ y) P := by
  have : IsProbabilityMeasure P := hP.1
  refine ((integrable_const 1).add hP.2).mono' measurable_id'.aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  rcases le_total |y| 1 with h | h
  · linarith [sq_nonneg y]
  · have hsq : |y| ≤ |y| ^ 2 := le_self_pow₀ h (by norm_num); rw [sq_abs] at hsq; linarith

/-- Every measure in `secondMomentMeasures` belongs to `L²(P)`. -/
theorem memLp_two_of_mem_secondMomentMeasures {P : Measure ℝ}
    (hP : P ∈ secondMomentMeasures) : MemLp (id : ℝ → ℝ) 2 P := by
  rw [memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable]
  simpa [Real.norm_eq_abs, sq_abs] using hP.2

/-- Every real Gaussian measure belongs to `secondMomentMeasures`. -/
theorem gaussianReal_mem_secondMomentMeasures (μ : ℝ) (v : ℝ≥0) :
    gaussianReal μ v ∈ secondMomentMeasures :=
  ⟨inferInstance, (memLp_id_gaussianReal 2).integrable_sq⟩

/-- `secondMomentMeasures` is closed under convex combinations of measures. -/
theorem convexMix_mem_secondMomentMeasures {P₁ P₂ : Measure ℝ} {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h₁ : P₁ ∈ secondMomentMeasures)
    (h₂ : P₂ ∈ secondMomentMeasures) :
    ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂ ∈ secondMomentMeasures := by
  have : IsProbabilityMeasure P₁ := h₁.1
  have : IsProbabilityMeasure P₂ := h₂.1
  refine ⟨⟨?_⟩, (h₁.2.smul_measure ENNReal.ofReal_ne_top).add_measure
    (h₂.2.smul_measure ENNReal.ofReal_ne_top)⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hc0 (sub_nonneg.mpr hc1), add_sub_cancel, ENNReal.ofReal_one]

/-- Squared error loss `(y, ŷ) ↦ (y - ŷ)^2` on `ℝ`. -/
def squaredLoss (y yHat : ℝ) : ℝ := (y - yHat) ^ 2

theorem squaredLoss_def (y yHat : ℝ) : squaredLoss y yHat = (y - yHat) ^ 2 := rfl

@[simp, grind =]
theorem squaredLoss_apply (y yHat : ℝ) : squaredLoss y yHat = (y - yHat) ^ 2 := rfl

theorem squaredLoss_nonneg (y yHat : ℝ) : 0 ≤ squaredLoss y yHat := sq_nonneg _

theorem measurable_squaredLoss : Measurable (Function.uncurry squaredLoss) :=
  (measurable_fst.sub measurable_snd).pow_const 2

/-- Squared loss is measure-level strictly consistent for `Statistics.meanMeasureSet` on
`secondMomentMeasures`. -/
theorem squaredLoss_isMeasureStrictlyConsistent_mean :
    Statistics.IsMeasureStrictlyConsistent secondMomentMeasures Statistics.meanMeasureSet
      (fun p : ℝ × ℝ ↦ squaredLoss p.2 p.1) := by
  have hfun : (fun p : ℝ × ℝ ↦ squaredLoss p.2 p.1) = fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 := by
    ext p; simp [squaredLoss_apply]; ring
  simpa only [hfun, secondMomentMeasures_def] using
    Statistics.squaredLoss_isMeasureStrictlyConsistent_mean

/-- Squared loss `(ŷ, y) ↦ (y - ŷ)^2` is strictly consistent for `Statistics.meanMeasureSet` on
`secondMomentMeasures`. -/
theorem squaredLoss_isStrictlyConsistent_mean :
    isStrictlyConsistentFor secondMomentMeasures Statistics.meanMeasureSet
      (fun yHat y ↦ squaredLoss y yHat) :=
  squaredLoss_isMeasureStrictlyConsistent_mean

/-- For any `P ∈ secondMomentMeasures`, the mean uniquely minimizes expected squared loss. -/
theorem integral_squaredLoss_lt_of_ne_mean {P : Measure ℝ} (hP : P ∈ secondMomentMeasures)
    {x : ℝ} (hx : x ≠ ∫ y, y ∂P) :
    ∫ y, squaredLoss y (∫ u, u ∂P) ∂P < ∫ y, squaredLoss y x ∂P :=
  squaredLoss_isStrictlyConsistent_mean.expectedScore_lt hP rfl
    (by simpa [Statistics.mem_meanMeasureSet_iff] using hx)

/-- `Statistics.meanMeasureSet` is measure-elicitable on `secondMomentMeasures`. -/
theorem meanMeasureSet_isMeasureElicitable :
    Statistics.IsMeasureElicitable secondMomentMeasures Statistics.meanMeasureSet :=
  Statistics.isMeasureElicitable_iff.2 ⟨_, squaredLoss_isMeasureStrictlyConsistent_mean⟩

/-- `Statistics.meanMeasureSet` is elicitable on `secondMomentMeasures`. -/
theorem meanMeasureSet_isElicitableOn :
    isElicitableOn secondMomentMeasures Statistics.meanMeasureSet :=
  meanMeasureSet_isMeasureElicitable

/-- Exact bias-variance decomposition `E[(Y - t)^2] = (t - E[Y])^2 + Var(Y)`. -/
theorem integral_squaredLoss_eq_sub_sq_add_variance {P : Measure ℝ}
    (hP : P ∈ secondMomentMeasures) (t : ℝ) :
    ∫ y, squaredLoss y t ∂P = (t - ∫ y, y ∂P) ^ 2 + variance id P := by
  have : IsProbabilityMeasure P := hP.1
  have hm1 := integrable_id_of_mem_secondMomentMeasures hP
  have h1 : Integrable (fun _ : ℝ ↦ (t - ∫ u, u ∂P) ^ 2) P := integrable_const _
  have h2 : Integrable (fun y : ℝ ↦ 2 * (t - ∫ u, u ∂P) * ((∫ u, u ∂P) - y)) P :=
    ((integrable_const _).sub hm1).const_mul _
  have h3 : Integrable (fun y : ℝ ↦ (y - ∫ u, u ∂P) ^ 2) P := by
    have hfun : (fun y : ℝ ↦ (y - ∫ u, u ∂P) ^ 2) =
        fun y ↦ ((∫ u, u ∂P) ^ 2 - 2 * (∫ u, u ∂P) * y) + y ^ 2 := by ext y; ring
    rw [hfun]; exact ((integrable_const _).sub (hm1.const_mul _)).add hP.2
  have hsub : (fun y : ℝ ↦ squaredLoss y t) = fun y ↦ (t - ∫ u, u ∂P) ^ 2 +
      2 * (t - ∫ u, u ∂P) * ((∫ u, u ∂P) - y) + (y - ∫ u, u ∂P) ^ 2 := by
    ext y; simp only [squaredLoss_apply]; ring
  have hvar : ∫ y, (y - ∫ u, u ∂P) ^ 2 ∂P = variance id P := by
    simpa only [id_eq] using (variance_eq_integral measurable_id.aemeasurable).symm
  rw [hsub,
    integral_add (f := fun y ↦ (t - ∫ u, u ∂P) ^ 2 + 2 * (t - ∫ u, u ∂P) * ((∫ u, u ∂P) - y))
      (g := fun y ↦ (y - ∫ u, u ∂P) ^ 2) (h1.add h2) h3,
    integral_add (f := fun _ : ℝ ↦ (t - ∫ u, u ∂P) ^ 2)
      (g := fun y ↦ 2 * (t - ∫ u, u ∂P) * ((∫ u, u ∂P) - y)) h1 h2,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_sub (integrable_const _) hm1, integral_const, probReal_univ, one_smul,
    sub_self, mul_zero, add_zero, hvar]

/-- Exact difference of expected squared losses at two predictions `t₂` and `t₁`. -/
theorem integral_squaredLoss_sub {P : Measure ℝ} (hP : P ∈ secondMomentMeasures) (t₁ t₂ : ℝ) :
    ∫ y, squaredLoss y t₂ ∂P - ∫ y, squaredLoss y t₁ ∂P =
      (t₂ - ∫ y, y ∂P) ^ 2 - (t₁ - ∫ y, y ∂P) ^ 2 := by
  rw [integral_squaredLoss_eq_sub_sq_add_variance hP t₂,
    integral_squaredLoss_eq_sub_sq_add_variance hP t₁]; ring

/-- Order-preservation on the left of the mean: `t₂ < t₁ ≤ E[Y]`. -/
theorem integral_squaredLoss_lt_of_lt_le_mean {P : Measure ℝ} (hP : P ∈ secondMomentMeasures)
    {t₁ t₂ : ℝ} (hlt : t₂ < t₁) (hle : t₁ ≤ ∫ y, y ∂P) :
    ∫ y, squaredLoss y t₁ ∂P < ∫ y, squaredLoss y t₂ ∂P := by
  have hdiff := integral_squaredLoss_sub hP t₁ t₂
  have hfac : (t₂ - ∫ y, y ∂P) ^ 2 - (t₁ - ∫ y, y ∂P) ^ 2 =
      (t₁ - t₂) * (2 * (∫ y, y ∂P) - t₁ - t₂) := by ring
  have hpos : 0 < (t₂ - ∫ y, y ∂P) ^ 2 - (t₁ - ∫ y, y ∂P) ^ 2 := by
    rw [hfac]; exact mul_pos (sub_pos.mpr hlt) (by linarith)
  linarith

/-- Order-preservation on the right of the mean: `E[Y] ≤ t₁ < t₂`. -/
theorem integral_squaredLoss_lt_of_mean_le_lt {P : Measure ℝ} (hP : P ∈ secondMomentMeasures)
    {t₁ t₂ : ℝ} (hle : ∫ y, y ∂P ≤ t₁) (hlt : t₁ < t₂) :
    ∫ y, squaredLoss y t₁ ∂P < ∫ y, squaredLoss y t₂ ∂P := by
  have hdiff := integral_squaredLoss_sub hP t₁ t₂
  have hfac : (t₂ - ∫ y, y ∂P) ^ 2 - (t₁ - ∫ y, y ∂P) ^ 2 =
      (t₂ - t₁) * (t₁ + t₂ - 2 * ∫ y, y ∂P) := by ring
  have hpos : 0 < (t₂ - ∫ y, y ∂P) ^ 2 - (t₁ - ∫ y, y ∂P) ^ 2 := by
    rw [hfac]; exact mul_pos (sub_pos.mpr hlt) (by linarith)
  linarith

/-- Order-preservation of squared loss on either side of `E[Y]`. -/
theorem squaredLoss_orderPreserving {P : Measure ℝ} (hP : P ∈ secondMomentMeasures) {t₁ t₂ : ℝ}
    (hord : (t₂ < t₁ ∧ t₁ ≤ ∫ y, y ∂P) ∨ (∫ y, y ∂P ≤ t₁ ∧ t₁ < t₂)) :
    ∫ y, squaredLoss y t₁ ∂P < ∫ y, squaredLoss y t₂ ∂P := by
  rcases hord with ⟨hlt, hle⟩ | ⟨hle, hlt⟩
  · exact integral_squaredLoss_lt_of_lt_le_mean hP hlt hle
  · exact integral_squaredLoss_lt_of_mean_le_lt hP hle hlt

end ConsistencyAndMean

/-! ### 2. Gaussian linear regression and population SNR setup -/

section RegressionSNR

/-- Population signal-to-noise ratio `Var(⟪X, β⟫) / σ^2` on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def regressionSNR {p : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin p)))
    (β : EuclideanSpace ℝ (Fin p)) (σSq : ℝ) : ℝ :=
  variance (fun x ↦ ⟪x, β⟫) P_X / σSq

theorem regressionSNR_def {p : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin p)))
    (β : EuclideanSpace ℝ (Fin p)) (σSq : ℝ) :
    regressionSNR P_X β σSq = variance (fun x ↦ ⟪x, β⟫) P_X / σSq := rfl

@[simp, grind =]
theorem regressionSNR_apply {p : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin p)))
    (β : EuclideanSpace ℝ (Fin p)) (σSq : ℝ) :
    regressionSNR P_X β σSq = variance (fun x ↦ ⟪x, β⟫) P_X / σSq := rfl

/-- Constant Euclidean mean vector `(μ, …, μ)` in `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def constMeanVec (p : ℕ) (μ : ℝ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun _ : Fin p ↦ μ)

theorem constMeanVec_def (p : ℕ) (μ : ℝ) :
    constMeanVec p μ = WithLp.toLp 2 (fun _ : Fin p ↦ μ) := rfl

@[simp, grind =]
theorem constMeanVec_apply (p : ℕ) (μ : ℝ) (i : Fin p) : constMeanVec p μ i = μ := rfl

/-- Isotropic Gaussian predictor distribution `N_p((μ, …, μ), I_p)`. -/
noncomputable def gaussianPredictorLaw (p : ℕ) (μ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin p)) :=
  multivariateGaussian (constMeanVec p μ) 1

theorem gaussianPredictorLaw_def (p : ℕ) (μ : ℝ) :
    gaussianPredictorLaw p μ = multivariateGaussian (constMeanVec p μ) 1 := rfl

/-- `gaussianPredictorLaw p μ` is a Gaussian probability measure. -/
instance isGaussian_gaussianPredictorLaw (p : ℕ) (μ : ℝ) :
    IsGaussian (gaussianPredictorLaw p μ) :=
  inferInstanceAs (IsGaussian (multivariateGaussian (constMeanVec p μ) 1))

/-- If `P_X` has mean `(μ, …, μ)` and covariance matrix `I_p`, then `E[‖X‖^2] = p * (μ^2 + 1)`. -/
theorem integral_norm_sq_eq_of_mean_covMatrix_one {p : ℕ}
    (P_X : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure P_X]
    (hP_X : MemLp id 2 P_X) (μ : ℝ) (hmean : ∫ x, x ∂P_X = constMeanVec p μ)
    (hcov : TauCeti.covMatrix P_X = 1) :
    ∫ x, ‖x‖ ^ 2 ∂P_X = (p : ℝ) * (μ ^ 2 + 1) := by
  have hdec := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix P_X hP_X 0
  simp only [sub_zero, hmean, hcov] at hdec
  have hnorm : ‖constMeanVec p μ‖ ^ 2 = (p : ℝ) * μ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [constMeanVec_apply]
  have htrace : Matrix.trace (1 : Matrix (Fin p) (Fin p) ℝ) = (p : ℝ) := by simp [Matrix.trace]
  rw [hdec, hnorm, htrace]; ring

/-- For any `P_X` with finite second moment, `Var(⟪X, β⟫) = βᵀ (covMatrix P_X) β`. -/
theorem variance_inner_eq_covMatrix {p : ℕ}
    (P_X : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure P_X]
    (hP_X : MemLp id 2 P_X) (β : EuclideanSpace ℝ (Fin p)) :
    variance (fun x ↦ ⟪x, β⟫) P_X =
      β.ofLp ⬝ᵥ (TauCeti.covMatrix P_X).mulVec β.ofLp := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪x, β⟫) = fun x ↦ ⟪β, x⟫ :=
    funext fun x ↦ (real_inner_comm x β).symm
  rw [hfun, ← covarianceBilin_self hP_X β, TauCeti.covarianceBilin_eq_covMatrix P_X hP_X β β]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- When `covMatrix P_X = I_p`, `Var(⟪X, β⟫) = ‖β‖^2`. -/
theorem variance_inner_eq_norm_sq_of_covMatrix_one {p : ℕ}
    (P_X : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure P_X]
    (hP_X : MemLp id 2 P_X) (hcov : TauCeti.covMatrix P_X = 1)
    (β : EuclideanSpace ℝ (Fin p)) :
    variance (fun x ↦ ⟪x, β⟫) P_X = ‖β‖ ^ 2 := by
  rw [variance_inner_eq_covMatrix P_X hP_X β, hcov, Matrix.one_mulVec, PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, Real.norm_eq_abs, pow_two]

/-- When `covMatrix P_X = I_p`, `regressionSNR P_X β σSq = ‖β‖^2 / σSq`. -/
theorem regressionSNR_eq_norm_sq_div_of_covMatrix_one {p : ℕ}
    (P_X : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure P_X]
    (hP_X : MemLp id 2 P_X) (hcov : TauCeti.covMatrix P_X = 1)
    (β : EuclideanSpace ℝ (Fin p)) (σSq : ℝ) :
    regressionSNR P_X β σSq = ‖β‖ ^ 2 / σSq := by
  rw [regressionSNR_apply, variance_inner_eq_norm_sq_of_covMatrix_one P_X hP_X hcov β]

/-- Exact population test-loss decomposition in linear regression `Y = ⟪X, β⟫ + ε` with
independent zero-mean Gaussian noise `ε ∼ N(0, v)`. -/
theorem integral_linearRegression_squaredLoss {p : ℕ}
    (P_X : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure P_X]
    (hP_X : MemLp id 2 P_X) (v : ℝ≥0) (β βHat : EuclideanSpace ℝ (Fin p)) :
    ∫ q : EuclideanSpace ℝ (Fin p) × ℝ,
        ((⟪q.1, β⟫ + q.2) - ⟪q.1, βHat⟫) ^ 2 ∂(P_X.prod (gaussianReal 0 v)) =
      ∫ x, ⟪x, β - βHat⟫ ^ 2 ∂P_X + (v : ℝ) := by
  let w : EuclideanSpace ℝ (Fin p) := β - βHat
  have hw_mem : MemLp (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪x, w⟫) 2 P_X := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪x, w⟫) = fun x ↦ (innerSL ℝ w) x :=
      funext fun x ↦ (real_inner_comm x w).symm
    rw [hfun]; exact (innerSL ℝ w).comp_memLp' hP_X
  have hw_sq := hw_mem.integrable_sq
  have heps_m1 : Integrable (fun ε : ℝ ↦ ε) (gaussianReal 0 v) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have heps_m2 : Integrable (fun ε : ℝ ↦ ε ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hexp : ∀ (x : EuclideanSpace ℝ (Fin p)) (ε : ℝ),
      ((⟪x, β⟫ + ε) - ⟪x, βHat⟫) ^ 2 = (⟪x, w⟫ ^ 2 + 2 * ⟪x, w⟫ * ε) + ε ^ 2 := fun x ε ↦ by
    have hs : ⟪x, β⟫ - ⟪x, βHat⟫ = ⟪x, w⟫ := (inner_sub_right x β βHat).symm
    calc ((⟪x, β⟫ + ε) - ⟪x, βHat⟫) ^ 2 = (⟪x, β⟫ - ⟪x, βHat⟫ + ε) ^ 2 := by ring
      _ = (⟪x, w⟫ + ε) ^ 2 := by rw [hs]
      _ = (⟪x, w⟫ ^ 2 + 2 * ⟪x, w⟫ * ε) + ε ^ 2 := by ring
  have hprod_int : Integrable
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ ((⟪q.1, β⟫ + q.2) - ⟪q.1, βHat⟫) ^ 2)
      (P_X.prod (gaussianReal 0 v)) := by
    simp_rw [hexp, mul_assoc]
    exact ((hw_sq.comp_fst (gaussianReal 0 v)).add
      (((hw_mem.integrable one_le_two).mul_prod heps_m1).const_mul 2)).add
      (heps_m2.comp_snd P_X)
  have heval_inner : ∀ x : EuclideanSpace ℝ (Fin p),
      ∫ ε : ℝ, ((⟪x, β⟫ + ε) - ⟪x, βHat⟫) ^ 2 ∂(gaussianReal 0 v) = ⟪x, w⟫ ^ 2 + (v : ℝ) := by
    intro x
    have ha : Integrable (fun _ : ℝ ↦ ⟪x, w⟫ ^ 2) (gaussianReal 0 v) := integrable_const _
    have hb : Integrable (fun ε : ℝ ↦ 2 * ⟪x, w⟫ * ε) (gaussianReal 0 v) := heps_m1.const_mul _
    simp_rw [hexp x]
    rw [integral_add (f := fun ε ↦ ⟪x, w⟫ ^ 2 + 2 * ⟪x, w⟫ * ε) (g := fun ε ↦ ε ^ 2)
        (ha.add hb) heps_m2,
      integral_add (f := fun _ ↦ ⟪x, w⟫ ^ 2) (g := fun ε ↦ 2 * ⟪x, w⟫ * ε) ha hb,
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_id_gaussianReal,
      mul_zero, add_zero, TauCeti.Probability.integral_sq_gaussianReal]; norm_num
  rw [integral_prod _ hprod_int]; simp_rw [heval_inner]
  rw [integral_add hw_sq (integrable_const _), integral_const, probReal_univ, one_smul]

private lemma variance_inner_le_integral_sq {p : ℕ}
    (P_X : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure P_X]
    (hP_X : MemLp id 2 P_X) (w : EuclideanSpace ℝ (Fin p)) :
    variance (fun x ↦ ⟪x, w⟫) P_X ≤ ∫ x, ⟪x, w⟫ ^ 2 ∂P_X := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪x, w⟫) = fun x ↦ (innerSL ℝ w) x :=
    funext fun x ↦ (real_inner_comm x w).symm
  have hw_mem : MemLp (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪x, w⟫) 2 P_X := by
    rw [hfun]; exact (innerSL ℝ w).comp_memLp' hP_X
  rw [variance_eq_sub hw_mem]; simp only [Pi.pow_apply]; linarith [sq_nonneg (∫ x, ⟪x, w⟫ ∂P_X)]

/-- When `covMatrix P_X` is positive definite, `β` uniquely minimizes population squared
regression risk under `P_X.prod (gaussianReal 0 v)`. -/
theorem linearRegression_risk_unique_minimizer {p : ℕ}
    (P_X : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure P_X]
    (hP_X : MemLp id 2 P_X) (hpos : (TauCeti.covMatrix P_X).PosDef)
    (v : ℝ≥0) (β βHat : EuclideanSpace ℝ (Fin p)) :
    ∫ q : EuclideanSpace ℝ (Fin p) × ℝ,
        ((⟪q.1, β⟫ + q.2) - ⟪q.1, β⟫) ^ 2 ∂(P_X.prod (gaussianReal 0 v)) ≤
      ∫ q : EuclideanSpace ℝ (Fin p) × ℝ,
        ((⟪q.1, β⟫ + q.2) - ⟪q.1, βHat⟫) ^ 2 ∂(P_X.prod (gaussianReal 0 v)) ∧
    (∫ q : EuclideanSpace ℝ (Fin p) × ℝ,
        ((⟪q.1, β⟫ + q.2) - ⟪q.1, βHat⟫) ^ 2 ∂(P_X.prod (gaussianReal 0 v)) =
      ∫ q : EuclideanSpace ℝ (Fin p) × ℝ,
        ((⟪q.1, β⟫ + q.2) - ⟪q.1, β⟫) ^ 2 ∂(P_X.prod (gaussianReal 0 v)) ↔
      βHat = β) := by
  rw [integral_linearRegression_squaredLoss P_X hP_X v β β,
    integral_linearRegression_squaredLoss P_X hP_X v β βHat, sub_self]
  have hzero : ∫ x : EuclideanSpace ℝ (Fin p), ⟪x, (0 : EuclideanSpace ℝ (Fin p))⟫ ^ 2 ∂P_X =
      0 := by simp
  rw [hzero, zero_add]
  have hnn : 0 ≤ ∫ x, ⟪x, β - βHat⟫ ^ 2 ∂P_X := integral_nonneg fun x ↦ sq_nonneg _
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun heq ↦ by subst heq; simp⟩⟩
  by_contra hne
  have hofLp_ne : (β - βHat).ofLp ≠ 0 :=
    fun h ↦ sub_ne_zero.mpr (Ne.symm hne) (WithLp.ofLp_injective 2 h)
  have hvar_pos : 0 < variance (fun x ↦ ⟪x, β - βHat⟫) P_X := by
    rw [variance_inner_eq_covMatrix P_X hP_X (β - βHat)]
    exact hpos.dotProduct_mulVec_pos hofLp_ne
  linarith [variance_inner_le_integral_sq P_X hP_X (β - βHat)]

/-- Covariance matrix of `gaussianPredictorLaw p μ` is `I_p`. -/
theorem covMatrix_gaussianPredictorLaw (p : ℕ) (μ : ℝ) :
    TauCeti.covMatrix (gaussianPredictorLaw p μ) = 1 :=
  TauCeti.Probability.covMatrix_multivariateGaussian (constMeanVec p μ) Matrix.PosSemidef.one

/-- Second moment `E[‖X‖^2] = p * (μ^2 + 1)` for `X ∼ N_p((μ, …, μ), I_p)`. -/
theorem integral_norm_sq_gaussianPredictorLaw (p : ℕ) (μ : ℝ) :
    ∫ x, ‖x‖ ^ 2 ∂(gaussianPredictorLaw p μ) = (p : ℝ) * (μ ^ 2 + 1) :=
  integral_norm_sq_eq_of_mean_covMatrix_one (gaussianPredictorLaw p μ)
    IsGaussian.memLp_two_id μ integral_id_multivariateGaussian
    (covMatrix_gaussianPredictorLaw p μ)

/-- Specialization to `p = 20, μ = 2`: `E[‖X‖^2] = 100` for `X ∼ N_20((2, …, 2), I_20)`. -/
theorem integral_norm_sq_gaussianPredictorLaw_twenty :
    ∫ x, ‖x‖ ^ 2 ∂(gaussianPredictorLaw 20 2) = 100 := by
  rw [integral_norm_sq_gaussianPredictorLaw]; norm_num

/-- Noise variance `σ^2 = ‖β‖^2 / r` yields SNR `r` under `X ∼ N_p((2, …, 2), I_p)`. -/
theorem regressionSNR_gaussianPredictorLaw_calibrate {p : ℕ}
    {β : EuclideanSpace ℝ (Fin p)} (hβ : β ≠ 0) {r : ℝ} (hr : 0 < r) :
    regressionSNR (gaussianPredictorLaw p 2) β (‖β‖ ^ 2 / r) = r := by
  rw [regressionSNR_eq_norm_sq_div_of_covMatrix_one (gaussianPredictorLaw p 2)
    IsGaussian.memLp_two_id (covMatrix_gaussianPredictorLaw p 2) β (‖β‖ ^ 2 / r)]
  have hnorm_ne : ‖β‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hβ)
  field_simp [hnorm_ne, hr.ne']

/-- Unique risk minimization at `β̂ = β` for `X ∼ N_p((2, …, 2), I_p)` and `ε ∼ N(0, v)`. -/
theorem gaussianLinearRegression_unique_minimizer {p : ℕ} (v : ℝ≥0)
    (β βHat : EuclideanSpace ℝ (Fin p)) :
    ∫ q : EuclideanSpace ℝ (Fin p) × ℝ,
        ((⟪q.1, β⟫ + q.2) - ⟪q.1, β⟫) ^ 2 ∂((gaussianPredictorLaw p 2).prod (gaussianReal 0 v)) ≤
      ∫ q : EuclideanSpace ℝ (Fin p) × ℝ,
        ((⟪q.1, β⟫ + q.2) - ⟪q.1, βHat⟫) ^ 2
          ∂((gaussianPredictorLaw p 2).prod (gaussianReal 0 v)) ∧
    (∫ q : EuclideanSpace ℝ (Fin p) × ℝ,
        ((⟪q.1, β⟫ + q.2) - ⟪q.1, βHat⟫) ^ 2
          ∂((gaussianPredictorLaw p 2).prod (gaussianReal 0 v)) =
      ∫ q : EuclideanSpace ℝ (Fin p) × ℝ,
        ((⟪q.1, β⟫ + q.2) - ⟪q.1, β⟫) ^ 2
          ∂((gaussianPredictorLaw p 2).prod (gaussianReal 0 v)) ↔
      βHat = β) :=
  linearRegression_risk_unique_minimizer (gaussianPredictorLaw p 2) IsGaussian.memLp_two_id
    (by rw [covMatrix_gaussianPredictorLaw]; exact Matrix.PosDef.one) v β βHat

end RegressionSNR

/-! ### 3. Osband variance non-elicitability and Fissler–Ziegel joint elicitability -/

section VarianceAndMeanVariance

/-- Osband's theorem: `Statistics.varianceMeasureSet` is not measure-elicitable relative to
`secondMomentMeasures`. -/
theorem variance_not_measureElicitable :
    ¬ Statistics.IsMeasureElicitable secondMomentMeasures Statistics.varianceMeasureSet :=
  Statistics.not_isMeasureElicitable_variance (gaussianReal_mem_secondMomentMeasures 0 1)
    (gaussianReal_mem_secondMomentMeasures 2 1)
    (convexMix_mem_secondMomentMeasures (by norm_num) (by norm_num)
      (gaussianReal_mem_secondMomentMeasures 0 1)
      (gaussianReal_mem_secondMomentMeasures 2 1))

/-- `Statistics.varianceMeasureSet` is not elicitable relative to `secondMomentMeasures`. -/
theorem variance_not_elicitableOn :
    ¬ isElicitableOn secondMomentMeasures Statistics.varianceMeasureSet :=
  variance_not_measureElicitable

/-- Fissler–Ziegel scoring is strictly consistent for `Statistics.meanVarianceMeasureSet` on
`secondMomentMeasures`. -/
theorem meanVariance_fisslerZiegel_strictlyConsistent :
    isStrictlyConsistentFor secondMomentMeasures Statistics.meanVarianceMeasureSet
      (fun p y ↦ Statistics.fisslerZiegelMeanVarScore (p, y)) := by
  simpa only [isStrictlyConsistentFor_def, Function.uncurry_def, secondMomentMeasures_def] using
    Statistics.isMeasureStrictlyConsistent_meanVariance

/-- Fissler–Ziegel joint elicitability: `Statistics.meanVarianceMeasureSet` is
measure-elicitable on `secondMomentMeasures`. -/
theorem meanVariance_joint_measureElicitable :
    Statistics.IsMeasureElicitable secondMomentMeasures Statistics.meanVarianceMeasureSet :=
  Statistics.isMeasureElicitable_iff.2
    ⟨Statistics.fisslerZiegelMeanVarScore, meanVariance_fisslerZiegel_strictlyConsistent⟩

/-- `Statistics.meanVarianceMeasureSet` is elicitable on `secondMomentMeasures`. -/
theorem meanVariance_joint_elicitableOn :
    isElicitableOn secondMomentMeasures Statistics.meanVarianceMeasureSet :=
  meanVariance_joint_measureElicitable

end VarianceAndMeanVariance

/-! ### 4. Contamination balls and convex contamination model -/

section ContaminationModels

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Contamination ball `U_*(P₀, r)` of radius `r` around `P₀` with respect to `d`. -/
def contaminationBall (d : Measure Ω → Measure Ω → ℝ) (P₀ : Measure Ω) (r : ℝ) :
    Set (Measure Ω) := {Q | IsProbabilityMeasure Q ∧ d P₀ Q ≤ r}

theorem contaminationBall_def (d : Measure Ω → Measure Ω → ℝ) (P₀ : Measure Ω) (r : ℝ) :
    contaminationBall d P₀ r = {Q | IsProbabilityMeasure Q ∧ d P₀ Q ≤ r} := rfl

@[simp, grind =]
theorem mem_contaminationBall_iff {d : Measure Ω → Measure Ω → ℝ} {P₀ Q : Measure Ω} {r : ℝ} :
    Q ∈ contaminationBall d P₀ r ↔ IsProbabilityMeasure Q ∧ d P₀ Q ≤ r := Iff.rfl

/-- Contamination balls are monotone in the radius `r`. -/
theorem contaminationBall_mono (d : Measure Ω → Measure Ω → ℝ) (P₀ : Measure Ω)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    contaminationBall d P₀ r₁ ⊆ contaminationBall d P₀ r₂ := fun _ ⟨hQ, hd⟩ ↦
  ⟨hQ, hd.trans hr⟩

/-- Any probability measure `P₀` belongs to its own contamination ball whenever `d P₀ P₀ ≤ r`. -/
theorem self_mem_contaminationBall {d : Measure Ω → Measure Ω → ℝ} (P₀ : Measure Ω)
    [IsProbabilityMeasure P₀] {r : ℝ} (hr : d P₀ P₀ ≤ r) : P₀ ∈ contaminationBall d P₀ r :=
  ⟨inferInstance, hr⟩

/-- The zero measure never belongs to `contaminationBall d P₀ r`. -/
theorem not_mem_contaminationBall_zero_measure (d : Measure Ω → Measure Ω → ℝ)
    (P₀ : Measure Ω) (r : ℝ) : (0 : Measure Ω) ∉ contaminationBall d P₀ r := fun h ↦ by
  have h1 := h.1.measure_univ; simp at h1

/-- Contamination model `U_*(P₀) = {U_*(P₀, r) | r ∈ [0, ∞)}`. -/
def contaminationModel (d : Measure Ω → Measure Ω → ℝ) (P₀ : Measure Ω) :
    Set (Set (Measure Ω)) := contaminationBall d P₀ '' Set.Ici (0 : ℝ)

theorem contaminationModel_def (d : Measure Ω → Measure Ω → ℝ) (P₀ : Measure Ω) :
    contaminationModel d P₀ = contaminationBall d P₀ '' Set.Ici (0 : ℝ) := rfl

@[simp, grind =]
theorem mem_contaminationModel_iff {d : Measure Ω → Measure Ω → ℝ} {P₀ : Measure Ω}
    {U : Set (Measure Ω)} :
    U ∈ contaminationModel d P₀ ↔ ∃ r : ℝ, 0 ≤ r ∧ contaminationBall d P₀ r = U := Iff.rfl

theorem contaminationBall_mem_contaminationModel (d : Measure Ω → Measure Ω → ℝ)
    (P₀ : Measure Ω) {r : ℝ} (hr : 0 ≤ r) :
    contaminationBall d P₀ r ∈ contaminationModel d P₀ := ⟨r, hr, rfl⟩

/-- Convex contamination ball `U_c(P₀, r)` of measures `(1 - r)_+ • P₀ + min(1, max 0 r) • G`. -/
def convexContaminationBall (P₀ : Measure Ω) (r : ℝ) : Set (Measure Ω) :=
  {Q | IsProbabilityMeasure Q ∧ ∃ G : Measure Ω, IsProbabilityMeasure G ∧
    Q = ENNReal.ofReal (max 0 (1 - r)) • P₀ + ENNReal.ofReal (min 1 (max 0 r)) • G}

theorem convexContaminationBall_def (P₀ : Measure Ω) (r : ℝ) :
    convexContaminationBall P₀ r =
      {Q | IsProbabilityMeasure Q ∧ ∃ G : Measure Ω, IsProbabilityMeasure G ∧
        Q = ENNReal.ofReal (max 0 (1 - r)) • P₀ +
          ENNReal.ofReal (min 1 (max 0 r)) • G} := rfl

@[simp, grind =]
theorem mem_convexContaminationBall_iff {P₀ Q : Measure Ω} {r : ℝ} :
    Q ∈ convexContaminationBall P₀ r ↔
      IsProbabilityMeasure Q ∧ ∃ G : Measure Ω, IsProbabilityMeasure G ∧
        Q = ENNReal.ofReal (max 0 (1 - r)) • P₀ +
          ENNReal.ofReal (min 1 (max 0 r)) • G := Iff.rfl

/-- On `[0, 1]`, `convexContaminationBall P₀ r` coincides with Huber's neighborhood. -/
theorem convexContaminationBall_eq_contaminationNeighborhood (P₀ : Measure Ω)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    convexContaminationBall P₀ r = ProbabilityTheory.contaminationNeighborhood r P₀ := by
  have h1 : max 0 (1 - r) = 1 - r := max_eq_right (sub_nonneg.mpr hr.2)
  have h2 : min 1 (max 0 r) = r := by rw [max_eq_right hr.1, min_eq_right hr.2]
  ext Q; simp only [mem_convexContaminationBall_iff,
    ProbabilityTheory.mem_contaminationNeighborhood_iff, h1, h2]

/-- For `1 ≤ r`, `convexContaminationBall P₀ r` contains every probability measure on `Ω`. -/
theorem convexContaminationBall_eq_setOf_isProbabilityMeasure (P₀ : Measure Ω)
    {r : ℝ} (hr : 1 ≤ r) :
    convexContaminationBall P₀ r = {Q | IsProbabilityMeasure Q} := by
  have h1 : max 0 (1 - r) = 0 := max_eq_left (by linarith)
  have h2 : min 1 (max 0 r) = 1 := by rw [max_eq_right (zero_le_one.trans hr), min_eq_left hr]
  ext Q
  simp only [mem_convexContaminationBall_iff, Set.mem_ofPred_eq, h1, h2, ENNReal.ofReal_zero,
    zero_smul, ENNReal.ofReal_one, one_smul, zero_add]
  exact ⟨fun h ↦ h.1, fun hQ ↦ ⟨hQ, Q, hQ, rfl⟩⟩

/-- At `r = 0`, `convexContaminationBall P₀ 0 = {P₀}` for any probability measure `P₀`. -/
@[simp]
theorem convexContaminationBall_zero (P₀ : Measure Ω) [IsProbabilityMeasure P₀] :
    convexContaminationBall P₀ 0 = {P₀} := by
  rw [convexContaminationBall_eq_contaminationNeighborhood P₀ ⟨le_rfl, zero_le_one⟩,
    ProbabilityTheory.contaminationNeighborhood_zero]

/-- Any probability measure `P₀` belongs to `convexContaminationBall P₀ r` for `0 ≤ r`. -/
theorem self_mem_convexContaminationBall (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {r : ℝ} (hr : 0 ≤ r) : P₀ ∈ convexContaminationBall P₀ r := by
  rcases le_total r 1 with hr1 | hr1
  · rw [convexContaminationBall_eq_contaminationNeighborhood P₀ ⟨hr, hr1⟩]
    exact ProbabilityTheory.self_mem_contaminationNeighborhood ⟨hr, hr1⟩ P₀
  · rw [convexContaminationBall_eq_setOf_isProbabilityMeasure P₀ hr1]; exact inferInstance

/-- Monotonicity of `convexContaminationBall P₀ r` in `0 ≤ r`. -/
theorem convexContaminationBall_mono (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    convexContaminationBall P₀ r₁ ⊆ convexContaminationBall P₀ r₂ := by
  rcases le_total r₂ 1 with hr₂1 | hr₂1
  · rw [convexContaminationBall_eq_contaminationNeighborhood P₀ ⟨hr₁, hr.trans hr₂1⟩,
      convexContaminationBall_eq_contaminationNeighborhood P₀ ⟨hr₁.trans hr, hr₂1⟩]
    exact ProbabilityTheory.contaminationNeighborhood_mono hr₁ hr hr₂1 P₀
  · intro Q hQ; rw [convexContaminationBall_eq_setOf_isProbabilityMeasure P₀ hr₂1]; exact hQ.1

/-- Total-variation embedding for `0 ≤ r` under statistical normalization `tvDist / 2`. -/
theorem convexContaminationBall_subset_tvDist_ball (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {r : ℝ} (hr : 0 ≤ r) :
    convexContaminationBall P₀ r ⊆
      contaminationBall (fun P Q ↦ MeasureTheory.tvDist P Q / 2) P₀ r := by
  intro Q hQ; refine ⟨hQ.1, ?_⟩; dsimp only; rw [MeasureTheory.tvDist_comm]
  rcases le_total r 1 with hr1 | hr1
  · rw [convexContaminationBall_eq_contaminationNeighborhood P₀ ⟨hr, hr1⟩] at hQ
    linarith [ProbabilityTheory.tvDist_le_of_mem_contaminationNeighborhood ⟨hr, hr1⟩ hQ]
  · have : IsProbabilityMeasure Q := hQ.1
    have hQ_mem : Q ∈ ProbabilityTheory.contaminationNeighborhood 1 P₀ :=
      (ProbabilityTheory.mem_contaminationNeighborhood_iff).2 ⟨hQ.1, Q, hQ.1, by simp⟩
    linarith [ProbabilityTheory.tvDist_le_of_mem_contaminationNeighborhood
      ⟨zero_le_one, le_rfl⟩ hQ_mem]

/-- Convex contamination model `U_c(P₀) = {U_c(P₀, r) | r ∈ [0, ∞)}`. -/
def convexContaminationModel (P₀ : Measure Ω) : Set (Set (Measure Ω)) :=
  convexContaminationBall P₀ '' Set.Ici (0 : ℝ)

theorem convexContaminationModel_def (P₀ : Measure Ω) :
    convexContaminationModel P₀ = convexContaminationBall P₀ '' Set.Ici (0 : ℝ) := rfl

@[simp, grind =]
theorem mem_convexContaminationModel_iff {P₀ : Measure Ω} {U : Set (Measure Ω)} :
    U ∈ convexContaminationModel P₀ ↔ ∃ r : ℝ, 0 ≤ r ∧ convexContaminationBall P₀ r = U := Iff.rfl

/-- Concrete witness: `0.95 N(0, 1) + 0.05 Cauchy(0, 1) ∈ U_c(N(0, 1), 1 / 20)`. -/
theorem cauchyContaminatedGaussian_mem_convexContaminationBall :
    ENNReal.ofReal (1 - 1 / 20) • gaussianReal 0 1 +
        ENNReal.ofReal (1 / 20) • cauchyMeasure 0 1 ∈
      convexContaminationBall (gaussianReal 0 1) (1 / 20) := by
  rw [convexContaminationBall_eq_contaminationNeighborhood _ ⟨by norm_num, by norm_num⟩,
    ProbabilityTheory.mem_contaminationNeighborhood_iff]
  have hprob : IsProbabilityMeasure
      (ENNReal.ofReal (1 - 1 / 20) • gaussianReal 0 1 +
        ENNReal.ofReal (1 / 20) • cauchyMeasure 0 1) := by
    refine ⟨?_⟩
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  exact ⟨hprob, cauchyMeasure 0 1, inferInstance, rfl⟩

/-- Negative witness: `dirac 1 ∉ convexContaminationBall (dirac 0) (1 / 2)`. -/
theorem dirac_one_not_mem_convexContaminationBall_half :
    Measure.dirac (1 : ℝ) ∉ convexContaminationBall (Measure.dirac (0 : ℝ)) (1 / 2) := by
  rw [convexContaminationBall_eq_contaminationNeighborhood _ ⟨by norm_num, by norm_num⟩,
    ProbabilityTheory.mem_contaminationNeighborhood_iff]
  rintro ⟨_, Q, _, hEq⟩
  have h0 := congrArg (fun μ : Measure ℝ ↦ μ ({0} : Set ℝ)) hEq
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)),
    Set.indicator_of_mem (mem_singleton (0 : ℝ)),
    Set.indicator_of_notMem (show (1 : ℝ) ∉ ({0} : Set ℝ) by simp), Pi.one_apply, mul_one] at h0
  exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 - 1 / 2)).not_ge
    (le_self_add.trans_eq h0.symm)

/-- Positive boundary witness: `dirac 1 ∈ convexContaminationBall (dirac 0) 1`. -/
theorem dirac_one_mem_convexContaminationBall_one :
    Measure.dirac (1 : ℝ) ∈ convexContaminationBall (Measure.dirac (0 : ℝ)) 1 := by
  rw [convexContaminationBall_eq_setOf_isProbabilityMeasure _ le_rfl]; exact inferInstance

end ContaminationModels

/-! ### 5. Finite-sample breakdown point -/

section FiniteSampleBDP

/-- Corrupted samples `z : Fin n → Z` sharing exactly `n - m` coordinates with `z₀`. -/
def exactSampleReplacements {Z : Type*} {n : ℕ} (z₀ : Fin n → Z) (m : ℕ) : Set (Fin n → Z) :=
  {z | ({i : Fin n | z i = z₀ i} : Set (Fin n)).ncard = n - m}

theorem exactSampleReplacements_def {Z : Type*} {n : ℕ} (z₀ : Fin n → Z) (m : ℕ) :
    exactSampleReplacements z₀ m =
      {z | ({i : Fin n | z i = z₀ i} : Set (Fin n)).ncard = n - m} := rfl

@[simp, grind =]
theorem mem_exactSampleReplacements_iff {Z : Type*} {n : ℕ} {z₀ z : Fin n → Z} {m : ℕ} :
    z ∈ exactSampleReplacements z₀ m ↔
      ({i : Fin n | z i = z₀ i} : Set (Fin n)).ncard = n - m := Iff.rfl

/-- At `m = 0`, `exactSampleReplacements z₀ 0 = {z₀}`. -/
@[simp]
theorem exactSampleReplacements_zero {Z : Type*} {n : ℕ} (z₀ : Fin n → Z) :
    exactSampleReplacements z₀ 0 = {z₀} := by
  ext z
  simp only [mem_exactSampleReplacements_iff, Nat.sub_zero, mem_singleton_iff]
  have heq : ({i : Fin n | z i = z₀ i} : Set (Fin n)) = Set.univ ↔
      ({i : Fin n | z i = z₀ i} : Set (Fin n)).ncard = n := by
    simpa only [Nat.card_fin] using Set.eq_univ_iff_ncard ({i : Fin n | z i = z₀ i} : Set (Fin n))
  rw [← heq]
  exact ⟨fun h ↦ funext fun i ↦ show i ∈ {j | z j = z₀ j} by rw [h]; exact Set.mem_univ i,
    fun h ↦ by subst h; ext i; simp⟩

/-- Corrupted samples `z : Fin n → Z` differing from `z₀` in at most `m` coordinates. -/
def corruptedSampleReplacements {Z : Type*} {n : ℕ} (z₀ : Fin n → Z) (m : ℕ) :
    Set (Fin n → Z) := {z | ({i : Fin n | z i ≠ z₀ i} : Set (Fin n)).ncard ≤ m}

theorem corruptedSampleReplacements_def {Z : Type*} {n : ℕ} (z₀ : Fin n → Z) (m : ℕ) :
    corruptedSampleReplacements z₀ m =
      {z | ({i : Fin n | z i ≠ z₀ i} : Set (Fin n)).ncard ≤ m} := rfl

@[simp, grind =]
theorem mem_corruptedSampleReplacements_iff {Z : Type*} {n : ℕ} {z₀ z : Fin n → Z} {m : ℕ} :
    z ∈ corruptedSampleReplacements z₀ m ↔
      ({i : Fin n | z i ≠ z₀ i} : Set (Fin n)).ncard ≤ m := Iff.rfl

private lemma ncard_eq_add_ncard_ne {Z : Type*} {n : ℕ} (z₀ z : Fin n → Z) :
    ({i : Fin n | z i = z₀ i} : Set (Fin n)).ncard +
      ({i : Fin n | z i ≠ z₀ i} : Set (Fin n)).ncard = n := by
  have hcompl : ({i : Fin n | z i = z₀ i} : Set (Fin n))ᶜ = {i : Fin n | z i ≠ z₀ i} := by
    ext i; simp
  rw [← hcompl, Set.ncard_add_ncard_compl, Nat.card_fin]

/-- `z ∈ corruptedSampleReplacements z₀ m` iff at least `n - m` coordinates match `z₀`. -/
theorem mem_corruptedSampleReplacements_iff_le_ncard_eq {Z : Type*} {n : ℕ}
    {z₀ z : Fin n → Z} {m : ℕ} :
    z ∈ corruptedSampleReplacements z₀ m ↔
      n - m ≤ ({i : Fin n | z i = z₀ i} : Set (Fin n)).ncard := by
  have hsum := ncard_eq_add_ncard_ne z₀ z; rw [mem_corruptedSampleReplacements_iff]; omega

/-- Samples sharing `n - m` coordinates with `z₀` differ in at most `m` coordinates. -/
theorem exactSampleReplacements_subset_corruptedSampleReplacements {Z : Type*} {n : ℕ}
    (z₀ : Fin n → Z) (m : ℕ) :
    exactSampleReplacements z₀ m ⊆ corruptedSampleReplacements z₀ m := fun _ hz ↦
  mem_corruptedSampleReplacements_iff_le_ncard_eq.mpr hz.ge

/-- Monotonicity of `corruptedSampleReplacements` in `m`. -/
theorem corruptedSampleReplacements_mono {Z : Type*} {n : ℕ} (z₀ : Fin n → Z)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    corruptedSampleReplacements z₀ m₁ ⊆ corruptedSampleReplacements z₀ m₂ := fun _ hz ↦
  le_trans hz hm

/-- `corruptedSampleReplacements z₀ m` is the union of `exactSampleReplacements z₀ m'` over
`m' ≤ m`. -/
theorem corruptedSampleReplacements_eq_biUnion_exact {Z : Type*} {n : ℕ}
    (z₀ : Fin n → Z) (m : ℕ) :
    corruptedSampleReplacements z₀ m =
      ⋃ m' ∈ {k : ℕ | k ≤ m ∧ k ≤ n}, exactSampleReplacements z₀ m' := by
  ext z
  simp only [mem_corruptedSampleReplacements_iff, mem_iUnion, Set.mem_ofPred_eq,
    mem_exactSampleReplacements_iff, exists_prop]
  have hsum := ncard_eq_add_ncard_ne z₀ z
  exact ⟨fun hz ↦ ⟨({i : Fin n | z i ≠ z₀ i} : Set (Fin n)).ncard, ⟨hz, by omega⟩, by omega⟩,
    fun ⟨_, _, _⟩ ↦ by omega⟩

/-- Finite-sample breakdown point `ε*(thetaHat, z₀)` of an estimator `thetaHat : (Fin n → Z) → Θ`:
the minimal fraction `m / n` (`0 ≤ m ≤ n`) for which `‖thetaHat z‖` is unbounded over samples `z`
sharing `n - m` coordinates with `z₀`, guarded at `1` when bounded for all `m ≤ n`. -/
noncomputable def finiteSampleBDP {Z Θ : Type*} [NormedAddCommGroup Θ] {n : ℕ}
    (thetaHat : (Fin n → Z) → Θ) (z₀ : Fin n → Z) : ℝ :=
  sInf (insert (1 : ℝ) {r : ℝ | ∃ m : ℕ, m ≤ n ∧ r = (m : ℝ) / n ∧
    ¬ BddAbove ((fun z ↦ ‖thetaHat z‖) '' exactSampleReplacements z₀ m)})

theorem finiteSampleBDP_def {Z Θ : Type*} [NormedAddCommGroup Θ] {n : ℕ}
    (thetaHat : (Fin n → Z) → Θ) (z₀ : Fin n → Z) :
    finiteSampleBDP thetaHat z₀ =
      sInf (insert (1 : ℝ) {r : ℝ | ∃ m : ℕ, m ≤ n ∧ r = (m : ℝ) / n ∧
        ¬ BddAbove ((fun z ↦ ‖thetaHat z‖) '' exactSampleReplacements z₀ m)}) := rfl

private lemma bddBelow_insert_div (S : ℕ → Prop) (n : ℕ) :
    BddBelow (insert (1 : ℝ) {r : ℝ | ∃ m : ℕ, m ≤ n ∧ r = (m : ℝ) / n ∧ S m}) := by
  refine ⟨0, ?_⟩; rintro _ (rfl | ⟨m, _, rfl, _⟩)
  · norm_num
  · positivity

/-- The finite-sample breakdown point always lies in `[0, 1]`. -/
theorem finiteSampleBDP_nonneg {Z Θ : Type*} [NormedAddCommGroup Θ] {n : ℕ}
    (thetaHat : (Fin n → Z) → Θ) (z₀ : Fin n → Z) : 0 ≤ finiteSampleBDP thetaHat z₀ := by
  rw [finiteSampleBDP_def]
  refine Real.sInf_nonneg ?_; rintro _ (rfl | ⟨m, _, rfl, _⟩)
  · norm_num
  · positivity

/-- The finite-sample breakdown point is always at most `1`. -/
theorem finiteSampleBDP_le_one {Z Θ : Type*} [NormedAddCommGroup Θ] {n : ℕ}
    (thetaHat : (Fin n → Z) → Θ) (z₀ : Fin n → Z) : finiteSampleBDP thetaHat z₀ ≤ 1 :=
  csInf_le (bddBelow_insert_div _ n) (mem_insert 1 _)

/-- Whenever breakdown occurs for some `m ≤ n`, `finiteSampleBDP` equals the raw `sInf`
over `{m / n | m ≤ n ∧ sup_{Z_n^m} ‖thetaHat z‖ = ∞}`. -/
theorem finiteSampleBDP_eq_sInf {Z Θ : Type*} [NormedAddCommGroup Θ] {n : ℕ}
    (thetaHat : (Fin n → Z) → Θ) (z₀ : Fin n → Z)
    (h : ∃ m : ℕ, m ≤ n ∧
      ¬ BddAbove ((fun z ↦ ‖thetaHat z‖) '' exactSampleReplacements z₀ m)) :
    finiteSampleBDP thetaHat z₀ =
      sInf {r : ℝ | ∃ m : ℕ, m ≤ n ∧ r = (m : ℝ) / n ∧
        ¬ BddAbove ((fun z ↦ ‖thetaHat z‖) '' exactSampleReplacements z₀ m)} := by
  rcases h with ⟨m₀, hm₀n, hm₀⟩
  let S : Set ℝ := {r : ℝ | ∃ m : ℕ, m ≤ n ∧ r = (m : ℝ) / n ∧
    ¬ BddAbove ((fun z ↦ ‖thetaHat z‖) '' exactSampleReplacements z₀ m)}
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨m, _, rfl, _⟩; positivity⟩
  have hm₀_le : (m₀ : ℝ) / n ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hm₀n)
  rw [finiteSampleBDP_def]
  refine le_antisymm
    (le_csInf ⟨(m₀ : ℝ) / n, m₀, hm₀n, rfl, hm₀⟩ fun r hr ↦
      csInf_le (bddBelow_insert_div _ n) (Or.inr hr))
    (le_csInf ⟨1, mem_insert 1 S⟩ ?_)
  rintro r (rfl | hr)
  · exact (csInf_le hS_bdd ⟨m₀, hm₀n, rfl, hm₀⟩).trans hm₀_le
  · exact csInf_le hS_bdd hr

private lemma bddAbove_corrupted_iff {Z Θ : Type*} [NormedAddCommGroup Θ] {n : ℕ}
    (thetaHat : (Fin n → Z) → Θ) (z₀ : Fin n → Z) (m : ℕ) :
    BddAbove ((fun z ↦ ‖thetaHat z‖) '' corruptedSampleReplacements z₀ m) ↔
      ∀ m' ≤ m, m' ≤ n → BddAbove ((fun z ↦ ‖thetaHat z‖) '' exactSampleReplacements z₀ m') := by
  refine ⟨fun hbdd m' hm' _ ↦ hbdd.mono (image_mono ?_), fun hforall ↦ ?_⟩
  · exact (exactSampleReplacements_subset_corruptedSampleReplacements z₀ m').trans
      (corruptedSampleReplacements_mono z₀ hm')
  have hin : ∀ k ∈ Finset.range (min m n + 1),
      ∃ B, ∀ r ∈ (fun z ↦ ‖thetaHat z‖) '' exactSampleReplacements z₀ k, r ≤ B := fun k hk ↦ by
    simp only [Finset.mem_range, Nat.lt_succ_iff, le_min_iff] at hk; exact hforall k hk.1 hk.2
  choose B hB using hin
  let rSet := Finset.range (min m n + 1)
  let fB : ℕ → ℝ := fun k ↦ if h : k ∈ rSet then B k h else 0
  refine ⟨Finset.sup' rSet ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fB, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [corruptedSampleReplacements_eq_biUnion_exact] at hz
  simp only [mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hz
  rcases hz with ⟨m', ⟨hm'm, hm'n⟩, hz'⟩
  have hm'_mem : m' ∈ rSet := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min hm'm hm'n))
  have hsup := Finset.le_sup' fB hm'_mem
  simp only [fB, hm'_mem, ↓reduceDIte] at hsup
  exact (hB m' hm'_mem _ ⟨z, hz', rfl⟩).trans hsup

/-- `finiteSampleBDP` yields the exact same value whether defined using
`exactSampleReplacements` or `corruptedSampleReplacements`. -/
theorem finiteSampleBDP_eq_corrupted {Z Θ : Type*} [NormedAddCommGroup Θ] {n : ℕ}
    (thetaHat : (Fin n → Z) → Θ) (z₀ : Fin n → Z) :
    finiteSampleBDP thetaHat z₀ =
      sInf (insert (1 : ℝ) {r : ℝ | ∃ m : ℕ, m ≤ n ∧ r = (m : ℝ) / n ∧
        ¬ BddAbove ((fun z ↦ ‖thetaHat z‖) '' corruptedSampleReplacements z₀ m)}) := by
  rw [finiteSampleBDP_def]
  refine le_antisymm (le_csInf ⟨1, mem_insert 1 _⟩ ?_) (le_csInf ⟨1, mem_insert 1 _⟩ ?_)
  · rintro r (rfl | ⟨m, _, rfl, hm⟩)
    · exact csInf_le (bddBelow_insert_div _ n) (mem_insert 1 _)
    · have hex : ∃ m' ≤ m, m' ≤ n ∧
          ¬ BddAbove ((fun z ↦ ‖thetaHat z‖) '' exactSampleReplacements z₀ m') := by
        by_contra hnone; push Not at hnone
        exact hm ((bddAbove_corrupted_iff thetaHat z₀ m).mpr hnone)
      rcases hex with ⟨m', hm'm, hm'n, hm'⟩
      exact (csInf_le (bddBelow_insert_div _ n) (Or.inr ⟨m', hm'n, rfl, hm'⟩)).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast hm'm) (Nat.cast_nonneg n))
  · rintro r (rfl | ⟨m, hmn, rfl, hm⟩)
    · exact csInf_le (bddBelow_insert_div _ n) (mem_insert 1 _)
    · refine csInf_le (bddBelow_insert_div _ n) (Or.inr ⟨m, hmn, rfl, fun hbdd ↦ hm ?_⟩)
      exact hbdd.mono
        (image_mono (exactSampleReplacements_subset_corruptedSampleReplacements z₀ m))

/-- Upper bound on `finiteSampleBDP` from an unbounded corrupted slice at `m ≤ n`. -/
theorem finiteSampleBDP_le_of_not_bddAbove {Z Θ : Type*} [NormedAddCommGroup Θ] {n : ℕ}
    (thetaHat : (Fin n → Z) → Θ) {z₀ : Fin n → Z} {m : ℕ} (hm : m ≤ n)
    (hnot : ¬ BddAbove ((fun z ↦ ‖thetaHat z‖) '' exactSampleReplacements z₀ m)) :
    finiteSampleBDP thetaHat z₀ ≤ (m : ℝ) / n :=
  csInf_le (bddBelow_insert_div _ n) (Or.inr ⟨m, hm, rfl, hnot⟩)

/-- Lower bound on `finiteSampleBDP` from boundedness of all slices `m < k`. -/
theorem le_finiteSampleBDP_of_forall_lt_bddAbove {Z Θ : Type*} [NormedAddCommGroup Θ]
    {n : ℕ} [NeZero n] (thetaHat : (Fin n → Z) → Θ) {z₀ : Fin n → Z} {k : ℕ} (hk : k ≤ n)
    (hbdd : ∀ m < k, BddAbove ((fun z ↦ ‖thetaHat z‖) '' exactSampleReplacements z₀ m)) :
    (k : ℝ) / n ≤ finiteSampleBDP thetaHat z₀ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [finiteSampleBDP_def]
  refine le_csInf ⟨1, mem_insert 1 _⟩ ?_
  rintro r (rfl | ⟨m, _, rfl, hm⟩)
  · exact (div_le_one hn).mpr (by exact_mod_cast hk)
  · have hkm : k ≤ m := by by_contra hlt; push Not at hlt; exact hm (hbdd m hlt)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hkm) hn.le

/-- Exact evaluation lemma for `finiteSampleBDP thetaHat z₀ = k / n`. -/
theorem finiteSampleBDP_eq_div_of_min {Z Θ : Type*} [NormedAddCommGroup Θ]
    {n : ℕ} [NeZero n] (thetaHat : (Fin n → Z) → Θ) {z₀ : Fin n → Z} {k : ℕ} (hk : k ≤ n)
    (hbdd : ∀ m < k, BddAbove ((fun z ↦ ‖thetaHat z‖) '' exactSampleReplacements z₀ m))
    (hnot : ¬ BddAbove ((fun z ↦ ‖thetaHat z‖) '' exactSampleReplacements z₀ k)) :
    finiteSampleBDP thetaHat z₀ = (k : ℝ) / n :=
  le_antisymm (finiteSampleBDP_le_of_not_bddAbove thetaHat hk hnot)
    (le_finiteSampleBDP_of_forall_lt_bddAbove thetaHat hk hbdd)

/-- Every estimator on a nonempty sample has `1 / n ≤ finiteSampleBDP thetaHat z₀`. -/
theorem one_div_le_finiteSampleBDP {Z Θ : Type*} [NormedAddCommGroup Θ]
    {n : ℕ} [NeZero n] (thetaHat : (Fin n → Z) → Θ) (z₀ : Fin n → Z) :
    (1 : ℝ) / n ≤ finiteSampleBDP thetaHat z₀ := by
  rw [← Nat.cast_one]
  refine le_finiteSampleBDP_of_forall_lt_bddAbove thetaHat (NeZero.pos n) fun m hm ↦ ?_
  obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
  rw [exactSampleReplacements_zero, image_singleton]; exact bddAbove_singleton

/-- **Breakdown point of the sample mean**: `finiteSampleBDP sampleMean z₀ = 1 / n`. -/
theorem finiteSampleBDP_sampleMean {n : ℕ} [NeZero n] (z₀ : Fin n → ℝ) :
    finiteSampleBDP (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ) z₀ = 1 / (n : ℝ) := by
  refine le_antisymm ?_ (one_div_le_finiteSampleBDP _ z₀)
  rw [← Nat.cast_one]
  refine finiteSampleBDP_le_of_not_bddAbove (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ)
    (NeZero.pos n) ?_
  rintro ⟨B, hB⟩
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  let restSum : ℝ := ∑ i ∈ Finset.univ.erase i₀, z₀ i
  let M : ℝ := max (|z₀ i₀| + 1) ((n : ℝ) * (max B 0 + 1) - restSum)
  have hM_ne : M ≠ z₀ i₀ := by
    linarith [le_max_left (|z₀ i₀| + 1) ((n : ℝ) * (max B 0 + 1) - restSum), le_abs_self (z₀ i₀)]
  let z : Fin n → ℝ := fun i ↦ if i = i₀ then M else z₀ i
  have hset : ({i : Fin n | z i = z₀ i} : Set (Fin n)) =
      (Finset.univ.erase i₀ : Finset (Fin n)) := by
    ext i; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ,
      and_true, z]; split_ifs with h
    · subst h; simp [hM_ne]
    · simp [h]
  have hz_mem : z ∈ exactSampleReplacements z₀ 1 := by
    rw [mem_exactSampleReplacements_iff, hset, Set.ncard_coe_finset,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hsum_z : ∑ i : Fin n, z i = M + restSum := by
    have hrest : ∑ i ∈ Finset.univ.erase i₀, z i = restSum :=
      Finset.sum_congr rfl fun i hi ↦ by simp [z, (Finset.mem_erase.mp hi).1]
    rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ i₀), hrest]; simp [z]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hmean_gt : max B 0 < ProbabilityTheory.sampleMean z := by
    rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, hsum_z, lt_div_iff₀ hn_pos]
    linarith [le_max_right (|z₀ i₀| + 1) ((n : ℝ) * (max B 0 + 1) - restSum)]
  have hle_B : ‖ProbabilityTheory.sampleMean z‖ ≤ B := hB ⟨z, hz_mem, rfl⟩
  rw [Real.norm_eq_abs] at hle_B
  linarith [le_max_left B 0, le_abs_self (ProbabilityTheory.sampleMean z)]

private lemma card_filter_lt_val {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = k := by
  have himg : (Finset.univ.filter fun i : Fin n ↦ i.val < k) =
      (Finset.univ : Finset (Fin k)).image (Fin.castLE hk) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_univ,
    Fintype.card_fin]

private lemma orderStatistic_mem_Icc_of_ncard {n k : ℕ} (hk : k < n) (z₀ z : Fin n → ℝ)
    (hle_up : k + 1 ≤ ({i : Fin n | z i = z₀ i} : Set (Fin n)).ncard)
    (hle_lo : n - k ≤ ({i : Fin n | z i = z₀ i} : Set (Fin n)).ncard) :
    Finset.univ.inf' ⟨⟨k, hk⟩, Finset.mem_univ _⟩ z₀ ≤ TauCeti.orderStatistic ⟨k, hk⟩ z ∧
      TauCeti.orderStatistic ⟨k, hk⟩ z ≤ Finset.univ.sup' ⟨⟨k, hk⟩, Finset.mem_univ _⟩ z₀ := by
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ z i = z₀ i
  have hS_eq : ({i : Fin n | z i = z₀ i} : Set (Fin n)) = S := by ext i; simp [S]
  rw [hS_eq, Set.ncard_coe_finset] at hle_up hle_lo
  constructor
  · rw [← not_lt, TauCeti.orderStatistic_lt_iff]
    let L := Finset.univ.filter fun i : Fin n ↦
      z i < Finset.univ.inf' ⟨⟨k, hk⟩, Finset.mem_univ _⟩ z₀
    have hdisj : Disjoint L S := Finset.disjoint_left.mpr fun i hiL hiS ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, L, S] at hiL hiS
      linarith [Finset.inf'_le z₀ (Finset.mem_univ i)]
    have hsum_le : L.card + S.card ≤ n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      simpa [Fintype.card_fin] using Finset.card_le_univ (L ∪ S)
    change ¬ k < L.card; omega
  · rw [TauCeti.orderStatistic_le_iff]
    refine lt_of_lt_of_le (Nat.lt_succ_self k) (hle_up.trans (Finset.card_le_card fun i hi ↦ ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi ⊢
    rw [hi]; exact Finset.le_sup' z₀ (Finset.mem_univ i)

private lemma exactReplacement_step_ge {n k : ℕ} (hk : k < n) (z₀ : Fin n → ℝ) (M : ℝ)
    (hM : ∀ i : Fin n, z₀ i < M) :
    (fun i : Fin n ↦ if i.val < k then z₀ i else M) ∈ exactSampleReplacements z₀ (n - k) ∧
      M ≤ TauCeti.orderStatistic ⟨k, hk⟩ (fun i : Fin n ↦ if i.val < k then z₀ i else M) := by
  let z : Fin n → ℝ := fun i ↦ if i.val < k then z₀ i else M
  have hset_eq : ({i : Fin n | z i = z₀ i} : Set (Fin n)) =
      (Finset.univ.filter fun i : Fin n ↦ i.val < k : Finset (Fin n)) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, z]
    split_ifs with hi
    · simp [hi]
    · exact ⟨fun h ↦ absurd h (hM i).ne', fun h ↦ absurd h hi⟩
  refine ⟨by rw [mem_exactSampleReplacements_iff, hset_eq, Set.ncard_coe_finset,
    card_filter_lt_val hk.le]; omega, ?_⟩
  rw [← not_lt, TauCeti.orderStatistic_lt_iff]
  have hsub : (Finset.univ.filter fun i : Fin n ↦ z i < M) ⊆
      Finset.univ.filter fun i : Fin n ↦ i.val < k := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, z] at hi ⊢
    by_contra hnot; simp only [hnot, ↓reduceIte, lt_self_iff_false] at hi
  have hcard_le := (Finset.card_le_card hsub).trans_eq (card_filter_lt_val hk.le)
  change ¬ k < (Finset.univ.filter fun i : Fin n ↦ z i < M).card; omega

/-- **Breakdown point of the sample median (odd sample size)**:
`finiteSampleBDP centralSampleMedian z₀ = (k + 1) / (2 * k + 1)`. -/
theorem finiteSampleBDP_centralSampleMedian_odd (k : ℕ) (z₀ : Fin (2 * k + 1) → ℝ) :
    finiteSampleBDP (ProbabilityTheory.centralSampleMedian : (Fin (2 * k + 1) → ℝ) → ℝ) z₀ =
      ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) := by
  let a := Finset.univ.inf' Finset.univ_nonempty z₀
  let b := Finset.univ.sup' Finset.univ_nonempty z₀
  have hcast : ((k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) = ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) := by
    push_cast; ring
  rw [← hcast]
  refine finiteSampleBDP_eq_div_of_min ProbabilityTheory.centralSampleMedian (by omega) ?_ ?_
  · intro m hm
    refine ⟨max |a| |b|, ?_⟩
    rintro _ ⟨z, hz, rfl⟩; dsimp only
    have hz_corr := exactSampleReplacements_subset_corruptedSampleReplacements z₀ m hz
    rw [mem_corruptedSampleReplacements_iff_le_ncard_eq] at hz_corr
    have hcard : k + 1 ≤ ({i : Fin (2 * k + 1) | z i = z₀ i} : Set _).ncard := by
      have : m ≤ k := Nat.lt_succ_iff.mp hm; omega
    have hord := orderStatistic_mem_Icc_of_ncard (k := k) (by omega) z₀ z hcard (by omega)
    rw [ProbabilityTheory.centralSampleMedian_two_mul_add_one k z, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      hord.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
  · rintro ⟨B, hB⟩
    let M : ℝ := max (max B 0 + 1) (b + 1)
    have hM_gt : ∀ i : Fin (2 * k + 1), z₀ i < M := fun i ↦ lt_of_le_of_lt
      (Finset.le_sup' z₀ (Finset.mem_univ i)) (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    obtain ⟨hz_mem, hord⟩ := exactReplacement_step_ge (k := k) (by omega) z₀ M hM_gt
    rw [show (2 * k + 1 - k) = k + 1 by omega] at hz_mem
    have hmed_ge : M ≤ ProbabilityTheory.centralSampleMedian
        (fun i : Fin (2 * k + 1) ↦ if i.val < k then z₀ i else M) := by
      rw [ProbabilityTheory.centralSampleMedian_two_mul_add_one]; exact hord
    have hB_lt : B < M := lt_of_le_of_lt (le_max_left B 0)
      (lt_of_lt_of_le (by linarith) (le_max_left _ _))
    have hle_B := hB ⟨_, hz_mem, rfl⟩; dsimp only at hle_B; rw [Real.norm_eq_abs] at hle_B
    linarith [le_abs_self (ProbabilityTheory.centralSampleMedian
      (fun i : Fin (2 * k + 1) ↦ if i.val < k then z₀ i else M))]

/-- **Breakdown point of the sample median (even sample size `2 * k`, `k ≥ 1`)**:
`finiteSampleBDP centralSampleMedian z₀ = 1 / 2`. -/
theorem finiteSampleBDP_centralSampleMedian_even {k : ℕ} [NeZero k] (z₀ : Fin (2 * k) → ℝ) :
    finiteSampleBDP (ProbabilityTheory.centralSampleMedian : (Fin (2 * k) → ℝ) → ℝ) z₀ =
      1 / 2 := by
  have hk_pos : 0 < k := NeZero.pos k
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hhalf : (k : ℝ) / ((2 * k : ℕ) : ℝ) = 1 / 2 := by push_cast; field_simp [hk_ne]
  rw [← hhalf]
  let a := Finset.univ.inf' Finset.univ_nonempty z₀
  let b := Finset.univ.sup' Finset.univ_nonempty z₀
  refine finiteSampleBDP_eq_div_of_min ProbabilityTheory.centralSampleMedian (by omega) ?_ ?_
  · intro m hm
    refine ⟨max |a| |b|, ?_⟩
    rintro _ ⟨z, hz, rfl⟩; dsimp only
    have hz_corr := exactSampleReplacements_subset_corruptedSampleReplacements z₀ m hz
    rw [mem_corruptedSampleReplacements_iff_le_ncard_eq] at hz_corr
    have hcard : k + 1 ≤ ({i : Fin (2 * k) | z i = z₀ i} : Set _).ncard := by
      have : m ≤ k - 1 := Nat.le_sub_one_of_lt hm; omega
    have hord₁ := orderStatistic_mem_Icc_of_ncard (k := k - 1) (by omega) z₀ z
      (by omega) (by omega)
    have hord₂ := orderStatistic_mem_Icc_of_ncard (k := k) (by omega) z₀ z hcard (by omega)
    rw [ProbabilityTheory.centralSampleMedian_two_mul k z, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩
  · rintro ⟨B, hB⟩
    let M : ℝ := max (2 * max B 0 + |a| + 1) (b + 1)
    have hM_gt : ∀ i : Fin (2 * k), z₀ i < M := fun i ↦ lt_of_le_of_lt
      (Finset.le_sup' z₀ (Finset.mem_univ i)) (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    obtain ⟨hz_mem, hord₂⟩ := exactReplacement_step_ge (k := k) (by omega) z₀ M hM_gt
    rw [show (2 * k - k) = k by omega] at hz_mem
    let z : Fin (2 * k) → ℝ := fun i ↦ if i.val < k then z₀ i else M
    have ha_le_z : ∀ i : Fin (2 * k), a ≤ z i := fun i ↦ by
      simp only [z]; split_ifs
      · exact Finset.inf'_le z₀ (Finset.mem_univ i)
      · exact (Finset.inf'_le z₀ (Finset.mem_univ i)).trans (hM_gt i).le
    have hord₁ : a ≤ TauCeti.orderStatistic ⟨k - 1, by omega⟩ z := by
      rw [← not_lt, TauCeti.orderStatistic_lt_iff]
      have hempty : (Finset.univ.filter fun i : Fin (2 * k) ↦ z i < a) = ∅ := by
        ext i; simp [ha_le_z i]
      change ¬ k - 1 < (Finset.univ.filter fun i : Fin (2 * k) ↦ z i < a).card
      rw [hempty, Finset.card_empty]; omega
    have hmed_ge : (a + M) / 2 ≤ ProbabilityTheory.centralSampleMedian z := by
      rw [ProbabilityTheory.centralSampleMedian_two_mul k z]; linarith
    have hB_lt : B < ProbabilityTheory.centralSampleMedian z := by
      linarith [le_max_left (2 * max B 0 + |a| + 1) (b + 1), neg_abs_le a, le_max_left B 0,
        le_max_right B 0]
    have hle_B := hB ⟨z, hz_mem, rfl⟩; dsimp only at hle_B; rw [Real.norm_eq_abs] at hle_B
    linarith [le_abs_self (ProbabilityTheory.centralSampleMedian z)]

/-- Bounded estimator sanity check: `Real.arctan ∘ ProbabilityTheory.sampleMean` never breaks
down in norm, so its finite-sample breakdown point equals `1`. -/
theorem finiteSampleBDP_arctan_sampleMean {n : ℕ} (z₀ : Fin n → ℝ) :
    finiteSampleBDP (fun z : Fin n → ℝ ↦ Real.arctan (ProbabilityTheory.sampleMean z)) z₀ =
      1 := by
  rw [finiteSampleBDP_def]
  refine le_antisymm (csInf_le (bddBelow_insert_div _ n) (mem_insert 1 _))
    (le_csInf ⟨1, mem_insert 1 _⟩ ?_)
  rintro r (rfl | ⟨m, _, rfl, hm⟩)
  · exact le_rfl
  · exfalso; apply hm; refine ⟨π / 2, ?_⟩
    rintro _ ⟨z, _, rfl⟩; dsimp only; rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩

end FiniteSampleBDP

end Papers.arxiv_2405_09943
