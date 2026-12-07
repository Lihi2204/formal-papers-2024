module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Adrian Pacheco-Pozo,
   Agnieszka Wyłomanska, Krzysztof Burnecki, Diego Krapf, "Two-dimensional Brownian motion with
   dependent components: turning angle analysis", arXiv:2407.06374 (v4),
   https://arxiv.org/abs/2407.06374, DOI: https://doi.org/10.1063/5.0227369. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.Planar.Correlated
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_06374.Model

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LevyCharacterization.Basic
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Moments.Covariance

/-!
# Time-Varying Correlation, Change-Point Brownian Motion, and Non-Vacuity Witnesses

Formalizes Section 5 (equation (19) and the stepwise-constant change-point correlation model) of
Balcerek, Pacheco-Pozo, Wyłomanska, Burnecki, and Krapf (`arXiv:2407.06374v4`) under standard
Lean axioms:
1. General predictable time-varying correlation `ρ : ℝ≥0 → Ω → ℝ` taking values in `[-1, 1]`:
   constructs `timeVaryingCorrelatedBM D₁ D₂ ρ ℱ W P` via Itô stochastic integration, proves
   that its second coordinate is a scaled standard Brownian motion, derives the martingale
   cross-covariation characterization `B₁(t) B₂(t) - 2 √(D₁ D₂) ∫₀ᵗ ρ(s) ds` (eq. (19)),
   the exact continuous-time covariance formula, and the correlation-invariant MSD
   `2 (D₁ + D₂) t`.
2. Stepwise-constant change-point correlation `stepCorrelation ρ₁ ρ₂ t₀` and the explicit process
   `changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W`: proves indistinguishability from the Itô-integral
   construction, agreement with `correlatedBM` before `t₀` and on increments after `t₀`,
   multivariate Gaussian increment laws and Pearson correlations in both regimes, exact
   continuous-time cross-covariance matching the integral of `stepCorrelation`, and MSD
   invariance.
3. Concrete intended-domain non-vacuity witnesses on `piGluedWienerMeasure (Fin 2)` and
   `piGluedWienerProcess (Fin 2)` at general non-degenerate parameters and at the paper's
   numerical parameters (`D₁ = 2`, `D₂ = 1`, `ρ = 0.7`, `ρ₁ = 0.8`, `ρ₂ = 0.5`, `t₀ = 1024`).

## Main declarations
- `stepCorrelation`, `timeVaryingCorrelatedBM`, `changePointBM`
- `martingale_timeVaryingCorrelatedBM_mul_sub`, `cov_timeVaryingCorrelatedBM`,
  `mean_sq_displacement_timeVaryingCorrelatedBM`
- `changePointBM_indist_timeVaryingCorrelatedBM`, `changePointBM_eq_correlatedBM_of_le`,
  `bmIncrement_changePointBM_of_add_le`, `bmIncrement_changePointBM_of_le`,
  `hasLaw_bmIncrement_changePointBM_of_add_le`, `hasLaw_bmIncrement_changePointBM_of_le`,
  `cov_changePointBM`, `cov_changePointBM_eq_integral`,
  `crosscovariance_increment_changePointBM_of_add_le`,
  `crosscovariance_increment_changePointBM_of_le`,
  `mean_sq_displacement_changePointBM`,
  `pearsonCorrelation_bmIncrement_changePointBM_of_add_le`,
  `pearsonCorrelation_bmIncrement_changePointBM_of_le`
- `intendedDomain_piGluedWiener_witness`, `paper_example_piGluedWiener_witness`

## Source correspondence
Corresponds to `_2025-01-29_article_revised_nored.tex`, Section 5
(eq. (19), lines 444–499).

## Formalization Notes
None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2407_06374

/-! ### 1. Core Definitions and Evaluation API -/

section Defs

/-- Stepwise-constant time-varying correlation coefficient switching from `ρ₁` (`t ≤ t₀`) to `ρ₂`
(`t > t₀`) at the change point `t₀` (Section 5, lines 451–458). -/
def stepCorrelation (ρ₁ ρ₂ : ℝ) (t₀ t : ℝ≥0) : ℝ :=
  if t ≤ t₀ then ρ₁ else ρ₂

/-- Definitional unfolding of `stepCorrelation`. -/
theorem stepCorrelation_def (ρ₁ ρ₂ : ℝ) (t₀ : ℝ≥0) :
    stepCorrelation ρ₁ ρ₂ t₀ = fun t ↦ if t ≤ t₀ then ρ₁ else ρ₂ := by
  rfl

/-- Pointwise evaluation of `stepCorrelation`. -/
@[simp]
theorem stepCorrelation_apply (ρ₁ ρ₂ : ℝ) (t₀ t : ℝ≥0) :
    stepCorrelation ρ₁ ρ₂ t₀ t = if t ≤ t₀ then ρ₁ else ρ₂ := by
  rfl

/-- Value of `stepCorrelation` on `[0, t₀]`. -/
theorem stepCorrelation_of_le (ρ₁ ρ₂ : ℝ) {t₀ t : ℝ≥0} (ht : t ≤ t₀) :
    stepCorrelation ρ₁ ρ₂ t₀ t = ρ₁ := by
  simp [ht]

/-- Value of `stepCorrelation` on `(t₀, ∞)`. -/
theorem stepCorrelation_of_gt (ρ₁ ρ₂ : ℝ) {t₀ t : ℝ≥0} (ht : t₀ < t) :
    stepCorrelation ρ₁ ρ₂ t₀ t = ρ₂ := by
  simp [not_le.mpr ht]

/-- `stepCorrelation` takes values in `[-1, 1]` whenever `ρ₁, ρ₂ ∈ [-1, 1]`. -/
theorem stepCorrelation_mem_Icc {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1)
    (hρ₂ : ρ₂ ∈ Set.Icc (-1 : ℝ) 1) (t₀ t : ℝ≥0) :
    stepCorrelation ρ₁ ρ₂ t₀ t ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases ht : t ≤ t₀ <;> simp [ht, hρ₁, hρ₂]

/-- `stepCorrelation` takes values in `(-1, 1)` whenever `ρ₁, ρ₂ ∈ (-1, 1)`. -/
theorem stepCorrelation_mem_Ioo {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1)
    (hρ₂ : ρ₂ ∈ Set.Ioo (-1 : ℝ) 1) (t₀ t : ℝ≥0) :
    stepCorrelation ρ₁ ρ₂ t₀ t ∈ Set.Ioo (-1 : ℝ) 1 := by
  by_cases ht : t ≤ t₀ <;> simp [ht, hρ₁, hρ₂]

/-- Measurability of `stepCorrelation ρ₁ ρ₂ t₀`. -/
theorem measurable_stepCorrelation (ρ₁ ρ₂ : ℝ) (t₀ : ℝ≥0) :
    Measurable (stepCorrelation ρ₁ ρ₂ t₀) := by
  rw [stepCorrelation_def]
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

/-- Strong predictability of the deterministic process `(t, ω) ↦ stepCorrelation ρ₁ ρ₂ t₀ t`. -/
theorem isStronglyPredictable_stepCorrelation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (ρ₁ ρ₂ : ℝ) (t₀ : ℝ≥0) :
    IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ stepCorrelation ρ₁ ρ₂ t₀ t) :=
  ((measurable_stepCorrelation ρ₁ ρ₂ t₀).comp ℱ.measurable_fst_predictable).stronglyMeasurable

/-- General two-dimensional Brownian motion with time-varying predictable correlation
`ρ : ℝ≥0 → Ω → ℝ` taking values in `[-1, 1]`:
`B₁(t) = √(2 D₁) W₀(t)` and
`B₂(t) = √(2 D₂) (∫₀ᵗ ρ(s) dW₀(s) + ∫₀ᵗ √(1 - ρ(s)²) dW₁(s))` (Section 5, eq. (19)). -/
def timeVaryingCorrelatedBM {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (D₁ D₂ : ℝ) (ρ : ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (W : Fin 2 → ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin 2) := by
  classical
  exact WithLp.toLp 2 fun i : Fin 2 ↦
    match i with
    | 0 => Real.sqrt (2 * D₁) * W 0 t ω
    | 1 =>
      if hW : IsFilteredIndepPreBrownian ℱ W P then
        Real.sqrt (2 * D₂) *
          ((hW.coord_isFilteredPreBrownianReal 0).itoIntegral ρ t ω +
           (hW.coord_isFilteredPreBrownianReal 1).itoIntegral
             (fun s ω' ↦ Real.sqrt (1 - ρ s ω' ^ 2)) t ω)
      else 0

/-- Definitional unfolding of `timeVaryingCorrelatedBM`. -/
theorem timeVaryingCorrelatedBM_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (D₁ D₂ : ℝ) (ρ : ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (W : Fin 2 → ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    timeVaryingCorrelatedBM D₁ D₂ ρ ℱ W P = by
      classical
      exact fun t ω ↦ WithLp.toLp 2 fun i : Fin 2 ↦
        match i with
        | 0 => Real.sqrt (2 * D₁) * W 0 t ω
        | 1 =>
          if hW : IsFilteredIndepPreBrownian ℱ W P then
            Real.sqrt (2 * D₂) *
              ((hW.coord_isFilteredPreBrownianReal 0).itoIntegral ρ t ω +
               (hW.coord_isFilteredPreBrownianReal 1).itoIntegral
                 (fun s ω' ↦ Real.sqrt (1 - ρ s ω' ^ 2)) t ω)
          else 0 := by
  rfl

/-- First coordinate evaluation of `timeVaryingCorrelatedBM`. -/
@[simp]
theorem timeVaryingCorrelatedBM_apply_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (D₁ D₂ : ℝ) (ρ : ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (W : Fin 2 → ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t : ℝ≥0) (ω : Ω) :
    timeVaryingCorrelatedBM D₁ D₂ ρ ℱ W P t ω 0 = Real.sqrt (2 * D₁) * W 0 t ω := by
  rfl

/-- Second coordinate evaluation of `timeVaryingCorrelatedBM` under
`IsFilteredIndepPreBrownian`. -/
@[simp]
theorem timeVaryingCorrelatedBM_apply_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {D₁ D₂ : ℝ} {ρ : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (t : ℝ≥0) (ω : Ω) :
    timeVaryingCorrelatedBM D₁ D₂ ρ ℱ W P t ω 1 =
      Real.sqrt (2 * D₂) *
        ((hW.coord_isFilteredPreBrownianReal 0).itoIntegral ρ t ω +
         (hW.coord_isFilteredPreBrownianReal 1).itoIntegral
           (fun s ω' ↦ Real.sqrt (1 - ρ s ω' ^ 2)) t ω) := by
  classical simp [timeVaryingCorrelatedBM_def, hW]

/-- Explicit two-dimensional change-point Brownian motion with piecewise-constant correlation
`ρ₁` on `[0, t₀]` and `ρ₂` on `(t₀, ∞)` (Section 5, lines 451–459). -/
def changePointBM {Ω : Type*} (D₁ D₂ ρ₁ ρ₂ : ℝ) (t₀ : ℝ≥0)
    (W : Fin 2 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    match i with
    | 0 => Real.sqrt (2 * D₁) * W 0 t ω
    | 1 =>
      Real.sqrt (2 * D₂) *
        (ρ₁ * W 0 (min t t₀) ω + Real.sqrt (1 - ρ₁ ^ 2) * W 1 (min t t₀) ω +
         ρ₂ * (W 0 t ω - W 0 (min t t₀) ω) +
         Real.sqrt (1 - ρ₂ ^ 2) * (W 1 t ω - W 1 (min t t₀) ω))

/-- Definitional unfolding of `changePointBM`. -/
theorem changePointBM_def {Ω : Type*} (D₁ D₂ ρ₁ ρ₂ : ℝ) (t₀ : ℝ≥0)
    (W : Fin 2 → ℝ≥0 → Ω → ℝ) :
    changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W = fun t ω ↦ WithLp.toLp 2 fun i : Fin 2 ↦
      match i with
      | 0 => Real.sqrt (2 * D₁) * W 0 t ω
      | 1 =>
        Real.sqrt (2 * D₂) *
          (ρ₁ * W 0 (min t t₀) ω + Real.sqrt (1 - ρ₁ ^ 2) * W 1 (min t t₀) ω +
           ρ₂ * (W 0 t ω - W 0 (min t t₀) ω) +
           Real.sqrt (1 - ρ₂ ^ 2) * (W 1 t ω - W 1 (min t t₀) ω)) := by
  rfl

/-- First coordinate evaluation of `changePointBM`. -/
@[simp]
theorem changePointBM_apply_zero {Ω : Type*} (D₁ D₂ ρ₁ ρ₂ : ℝ) (t₀ : ℝ≥0)
    (W : Fin 2 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W t ω 0 = Real.sqrt (2 * D₁) * W 0 t ω := by
  rfl

/-- Second coordinate evaluation of `changePointBM`. -/
@[simp]
theorem changePointBM_apply_one {Ω : Type*} (D₁ D₂ ρ₁ ρ₂ : ℝ) (t₀ : ℝ≥0)
    (W : Fin 2 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W t ω 1 =
      Real.sqrt (2 * D₂) *
        (ρ₁ * W 0 (min t t₀) ω + Real.sqrt (1 - ρ₁ ^ 2) * W 1 (min t t₀) ω +
         ρ₂ * (W 0 t ω - W 0 (min t t₀) ω) +
         Real.sqrt (1 - ρ₂ ^ 2) * (W 1 t ω - W 1 (min t t₀) ω)) := by
  rfl

end Defs

/-! ### 2. General Time-Varying Correlation and Itô Cross-Covariation (Eq. (19)) -/

section TimeVaryingIto

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ}

private lemma one_sub_sq_nonneg_of_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ 1 - x ^ 2 := by
  nlinarith [hx.1, hx.2]

private lemma sqrt_two_mul_mul_sqrt_two_mul {D₁ : ℝ} (hD₁ : 0 ≤ D₁) (D₂ : ℝ) :
    Real.sqrt (2 * D₁) * Real.sqrt (2 * D₂) = 2 * Real.sqrt (D₁ * D₂) := by
  rw [← Real.sqrt_mul (by linarith),
    show (2 * D₁) * (2 * D₂) = 2 ^ 2 * (D₁ * D₂) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

private lemma brownianIntegrable_of_mem_Icc [IsFiniteMeasure P]
    {ρ : ℝ≥0 → Ω → ℝ} (hρ_pred : IsStronglyPredictable ℱ ρ)
    (hρ_mem : ∀ s ω, ρ s ω ∈ Set.Icc (-1 : ℝ) 1) :
    BrownianIntegrable ℱ P ρ ∧
      BrownianIntegrable ℱ P (fun s ω ↦ Real.sqrt (1 - ρ s ω ^ 2)) := by
  have hcont : Continuous (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) := by fun_prop
  refine ⟨brownianIntegrable_of_isStronglyPredictable_bdd hρ_pred 1 fun s ω ↦ ?_,
    brownianIntegrable_of_isStronglyPredictable_bdd
      (hcont.comp_stronglyMeasurable hρ_pred) 1 fun s ω ↦ ?_⟩
  · rw [Real.norm_eq_abs, abs_le]; exact hρ_mem s ω
  · have h1 : 1 - ρ s ω ^ 2 ≤ 1 := by linarith [sq_nonneg (ρ s ω)]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (1 - ρ s ω ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
      _ = 1 := Real.sqrt_one

private lemma isFilteredPreBrownianReal_timeVaryingUnitSnd
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i : Fin 2, ∀ᵐ ω ∂P, Continuous (W i · ω))
    {ρ : ℝ≥0 → Ω → ℝ} (hρ_pred : IsStronglyPredictable ℱ ρ)
    (hρ_mem : ∀ s ω, ρ s ω ∈ Set.Icc (-1 : ℝ) 1) :
    IsFilteredPreBrownianReal ℱ
      ((hW.coord_isFilteredPreBrownianReal 0).itoIntegral ρ +
       (hW.coord_isFilteredPreBrownianReal 1).itoIntegral
         (fun s ω ↦ Real.sqrt (1 - ρ s ω ^ 2))) P := by
  have := hW.isProbabilityMeasure
  have hB := open PaperLib.ProbabilityTheory.IsFilteredIndepPreBrownian in
    isFilteredCorrelatedBrownian_zero hW hc
  have hB₀ := hB.isFilteredPreBrownianReal_fst
  have hB₁ := hB.isFilteredPreBrownianReal_snd
  obtain ⟨hρ_bi, hK_bi⟩ := brownianIntegrable_of_mem_Icc (P := P) hρ_pred hρ_mem
  let K : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.sqrt (1 - ρ s ω ^ 2)
  let Z : ℝ≥0 → Ω → ℝ := hB₀.itoIntegral ρ + hB₁.itoIntegral K
  have hadp : Adapted ℱ Z := fun t ↦
    ((hB₀.martingale_itoIntegral (hc 0) hρ_bi).stronglyAdapted t).measurable.add
      ((hB₁.martingale_itoIntegral (hc 1) hK_bi).stronglyAdapted t).measurable
  have hcZ : ∀ᵐ ω ∂P, Continuous (Z · ω) := by
    filter_upwards [hB₀.ae_continuous_itoIntegral (hc 0) hρ_bi,
      hB₁.ae_continuous_itoIntegral (hc 1) hK_bi] with ω ha hb
    exact ha.add hb
  have h0Z : Z 0 =ᵐ[P] 0 := by
    filter_upwards [hB₀.itoIntegral_zero_ae_eq (hc 0) hρ_bi,
      hB₁.itoIntegral_zero_ae_eq (hc 1) hK_bi] with ω ha hb
    simp [Z, K, ha, hb]
  have hMsq : Martingale (fun t ω ↦ Z t ω ^ 2 - (t : ℝ)) ℱ P := by
    refine (((hB₀.martingale_sq_itoIntegral_sub_itoQuadVar (hc 0) hρ_bi).add
      (hB₁.martingale_sq_itoIntegral_sub_itoQuadVar (hc 1) hK_bi)).add
      ((hB.martingale_itoIntegral_mul_of_zero hρ_bi hK_bi).smul (2 : ℝ))).congr
      (fun t ↦ (((hadp t).pow_const 2).sub measurable_const).stronglyMeasurable)
      fun t ↦ Eventually.of_forall fun ω ↦ ?_
    have heq : nnvolume.restrict (Ioc 0 t) = timeMeasure t := by
      rw [nnvolume_def, timeMeasure_def]
    have hi {G : ℝ≥0 → Ω → ℝ} (hG : BrownianIntegrable ℱ P G) (hle : ∀ s, G s ω ^ 2 ≤ 1) :
        IntegrableOn (fun s ↦ G s ω ^ 2) (Ioc 0 t) nnvolume := by
      change Integrable _ (nnvolume.restrict (Ioc 0 t)); rw [heq]
      exact (MemLp.of_bound
        (((hG.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable 1
        (.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle s)).integrable one_le_two
    have hunit : ∀ s, ρ s ω ^ 2 + K s ω ^ 2 = 1 := fun s ↦ by
      simp only [K]; rw [Real.sq_sqrt (one_sub_sq_nonneg_of_Icc (hρ_mem s ω))]; ring
    have hqv : itoQuadVar ρ t ω + itoQuadVar K t ω = (t : ℝ) := by
      simp only [itoQuadVar_apply]
      rw [← integral_add
            (hi hρ_bi fun s ↦ by linarith [hunit s, sq_nonneg (K s ω)])
            (hi hK_bi fun s ↦ by linarith [hunit s, sq_nonneg (ρ s ω)]),
        show (fun s ↦ ρ s ω ^ 2 + K s ω ^ 2) = fun _ ↦ (1 : ℝ) from funext hunit,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
        ← Measure.restrict_apply_univ (μ := nnvolume) (s := Ioc 0 t), heq, timeMeasure_univ,
        ENNReal.coe_toReal]
    simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  exact (isFilteredPreBrownianReal_iff_martingale_and_sq_sub hadp hcZ h0Z).mpr
    ⟨(hB₀.martingale_itoIntegral (hc 0) hρ_bi).add (hB₁.martingale_itoIntegral (hc 1) hK_bi),
     fun t ↦ (hB₀.memLp_itoIntegral (hc 0) hρ_bi t).add (hB₁.memLp_itoIntegral (hc 1) hK_bi t),
     hMsq⟩

/-- **Martingale cross-covariation characterization (eq. (19))**: for any filtered independent
planar Brownian motion `W` and bounded predictable correlation `ρ : ℝ≥0 → Ω → ℝ` taking values in
`[-1, 1]`, the compensated product `B₁(t) B₂(t) - 2 √(D₁ D₂) ∫₀ᵗ ρ(s) ds` is an
`(ℱ, P)`-martingale, formalizing `⟨dB₁(t) dB₂(t)⟩ = 2 √(D₁ D₂) ρ(t) dt`. -/
theorem martingale_timeVaryingCorrelatedBM_mul_sub
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i : Fin 2, ∀ᵐ ω ∂P, Continuous (W i · ω))
    {D₁ : ℝ} (hD₁ : 0 ≤ D₁) (D₂ : ℝ)
    {ρ : ℝ≥0 → Ω → ℝ} (hρ_pred : IsStronglyPredictable ℱ ρ)
    (hρ_mem : ∀ s ω, ρ s ω ∈ Set.Icc (-1 : ℝ) 1) :
    Martingale
      (fun t ω ↦
        timeVaryingCorrelatedBM D₁ D₂ ρ ℱ W P t ω 0 *
          timeVaryingCorrelatedBM D₁ D₂ ρ ℱ W P t ω 1 -
        2 * Real.sqrt (D₁ * D₂) * ∫ s in Set.Ioc 0 t, ρ s ω ∂TauCeti.nnvolume)
      ℱ P := by
  have := hW.isProbabilityMeasure
  have hB := open PaperLib.ProbabilityTheory.IsFilteredIndepPreBrownian in
    isFilteredCorrelatedBrownian_zero hW hc
  have hW₀ := hB.isFilteredPreBrownianReal_fst
  have hW₁ := hB.isFilteredPreBrownianReal_snd
  obtain ⟨hρ_bi, hK_bi⟩ := brownianIntegrable_of_mem_Icc (P := P) hρ_pred hρ_mem
  have h1_bi : BrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hsum := ((hW₀.martingale_itoIntegral_mul_sub_itoCovariation (hc 0) h1_bi hρ_bi).add
    (hB.martingale_itoIntegral_mul_of_zero h1_bi hK_bi)).smul
      (Real.sqrt (2 * D₁) * Real.sqrt (2 * D₂))
  have hadp0 : StronglyAdapted ℱ
      (fun t ω ↦ timeVaryingCorrelatedBM D₁ D₂ ρ ℱ W P t ω 0) := fun t ↦ by
    simp only [timeVaryingCorrelatedBM_apply_zero]
    exact ((hW₀.adapted t).stronglyMeasurable).const_mul _
  have hadp1 : StronglyAdapted ℱ
      (fun t ω ↦ timeVaryingCorrelatedBM D₁ D₂ ρ ℱ W P t ω 1) := fun t ↦ by
    simp only [timeVaryingCorrelatedBM_apply_one hW]
    exact (((hW₀.martingale_itoIntegral (hc 0) hρ_bi).stronglyAdapted t).add
      ((hW₁.martingale_itoIntegral (hc 1) hK_bi).stronglyAdapted t)).const_mul _
  have hadp_int : StronglyAdapted ℱ
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, ρ s ω ∂TauCeti.nnvolume) := fun t ↦ by
    change StronglyMeasurable[ℱ t] (fun ω ↦ ∫ s in Set.Ioc 0 t, ρ s ω ∂TauCeti.nnvolume)
    have heq : (fun ω ↦ ∫ s in Set.Ioc 0 t, ρ s ω ∂TauCeti.nnvolume) =
        itoCovariation (1 : ℝ≥0 → Ω → ℝ) ρ t := by ext ω; simp [itoCovariation_apply]
    rw [heq]
    exact (isStronglyPredictable_itoCovariation h1_bi.isStronglyPredictable
      hρ_bi.isStronglyPredictable).stronglyAdapted t
  refine hsum.congr (fun t ↦ ((hadp0 t).mul (hadp1 t)).sub ((hadp_int t).const_mul _)) fun t ↦ ?_
  filter_upwards [(hW₀.itoIntegral_one_indist (hc 0)).ae_eq_eval t] with ω hω
  have hω' : hW₀.itoIntegral 1 t ω = W 0 t ω := hω
  have hsqrt := sqrt_two_mul_mul_sqrt_two_mul hD₁ D₂
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, timeVaryingCorrelatedBM_apply_zero,
    timeVaryingCorrelatedBM_apply_one hW, itoCovariation_apply, Pi.one_apply, one_mul]
  change (Real.sqrt (2 * D₁) * Real.sqrt (2 * D₂)) *
      (hW₀.itoIntegral 1 t ω * hW₀.itoIntegral ρ t ω -
        (∫ s in Set.Ioc 0 t, ρ s ω ∂TauCeti.nnvolume) +
       hW₀.itoIntegral 1 t ω *
        hW₁.itoIntegral (fun s ω' ↦ Real.sqrt (1 - ρ s ω' ^ 2)) t ω) =
    Real.sqrt (2 * D₁) * W 0 t ω *
      (Real.sqrt (2 * D₂) *
        (hW₀.itoIntegral ρ t ω +
         hW₁.itoIntegral (fun s ω' ↦ Real.sqrt (1 - ρ s ω' ^ 2)) t ω)) -
    2 * Real.sqrt (D₁ * D₂) * ∫ s in Set.Ioc 0 t, ρ s ω ∂TauCeti.nnvolume
  rw [hω', ← hsqrt]; ring

private lemma integral_sq_of_isPreBrownianReal [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    ∫ ω, B t ω ^ 2 ∂P = (t : ℝ) := by
  have hv := variance_eq_sub (hB.memLp_eval t (by simp))
  rw [(hB.hasLaw_eval t).variance_eq, variance_id_gaussianReal, hB.integral_eval] at hv
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hv
  exact hv.symm

/-- Mean square displacement invariance for `timeVaryingCorrelatedBM`:
`𝔼[‖R(t)‖²] = 2 (D₁ + D₂) t`, independent of the time-varying correlation `ρ`. -/
theorem mean_sq_displacement_timeVaryingCorrelatedBM
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i : Fin 2, ∀ᵐ ω ∂P, Continuous (W i · ω))
    {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    {ρ : ℝ≥0 → Ω → ℝ} (hρ_pred : IsStronglyPredictable ℱ ρ)
    (hρ_mem : ∀ s ω, ρ s ω ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ≥0) :
    ∫ ω, ‖timeVaryingCorrelatedBM D₁ D₂ ρ ℱ W P t ω‖ ^ 2 ∂P = 2 * (D₁ + D₂) * (t : ℝ) := by
  have := hW.isProbabilityMeasure
  have hB₀ := hW.coord_isFilteredPreBrownianReal 0
  have hB₂ := isFilteredPreBrownianReal_timeVaryingUnitSnd hW hc hρ_pred hρ_mem
  let Z := (hW.coord_isFilteredPreBrownianReal 0).itoIntegral ρ +
    (hW.coord_isFilteredPreBrownianReal 1).itoIntegral (fun s ω ↦ Real.sqrt (1 - ρ s ω ^ 2))
  have hnorm : ∀ ω, ‖timeVaryingCorrelatedBM D₁ D₂ ρ ℱ W P t ω‖ ^ 2 =
      2 * D₁ * W 0 t ω ^ 2 + 2 * D₂ * Z t ω ^ 2 := fun ω ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, timeVaryingCorrelatedBM_apply_zero,
      timeVaryingCorrelatedBM_apply_one hW, Z, Pi.add_apply, mul_pow,
      Real.sq_sqrt (by linarith : 0 ≤ 2 * D₁), Real.sq_sqrt (by linarith : 0 ≤ 2 * D₂)]
  simp_rw [hnorm]
  rw [integral_add ((hB₀.memLp_eval t (by simp)).integrable_sq.const_mul _)
      ((hB₂.memLp_eval t (by simp)).integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_sq_of_isPreBrownianReal hB₀.toIsPreBrownianReal t,
    integral_sq_of_isPreBrownianReal hB₂.toIsPreBrownianReal t]
  ring

/-- Exact continuous-time cross-covariance of `timeVaryingCorrelatedBM` at arbitrary times
`s, t : ℝ≥0`:
`cov[B₁(s), B₂(t); P] = 2 √(D₁ D₂) 𝔼[∫₀^{min s t} ρ(u) du]`. -/
theorem cov_timeVaryingCorrelatedBM
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i : Fin 2, ∀ᵐ ω ∂P, Continuous (W i · ω))
    {D₁ : ℝ} (hD₁ : 0 ≤ D₁) (D₂ : ℝ)
    {ρ : ℝ≥0 → Ω → ℝ} (hρ_pred : IsStronglyPredictable ℱ ρ)
    (hρ_mem : ∀ s ω, ρ s ω ∈ Set.Icc (-1 : ℝ) 1) (s t : ℝ≥0) :
    cov[fun ω ↦ timeVaryingCorrelatedBM D₁ D₂ ρ ℱ W P s ω 0,
        fun ω ↦ timeVaryingCorrelatedBM D₁ D₂ ρ ℱ W P t ω 1; P] =
      2 * Real.sqrt (D₁ * D₂) *
        ∫ ω, (∫ u in Set.Ioc 0 (min s t), ρ u ω ∂TauCeti.nnvolume) ∂P := by
  have := hW.isProbabilityMeasure
  have hB₀ := hW.coord_isFilteredPreBrownianReal 0
  have hB₂ := isFilteredPreBrownianReal_timeVaryingUnitSnd hW hc hρ_pred hρ_mem
  have hmart := martingale_timeVaryingCorrelatedBM_mul_sub hW hc hD₁ D₂ hρ_pred hρ_mem
  let X₁ : ℝ≥0 → Ω → ℝ := fun u ω ↦ timeVaryingCorrelatedBM D₁ D₂ ρ ℱ W P u ω 0
  let X₂ : ℝ≥0 → Ω → ℝ := fun u ω ↦ timeVaryingCorrelatedBM D₁ D₂ ρ ℱ W P u ω 1
  have hL2₁ (u : ℝ≥0) : MemLp (X₁ u) 2 P := (hB₀.memLp_eval u (by simp)).const_mul _
  have hX₂_eq (u : ℝ≥0) :
      X₂ u = Real.sqrt (2 * D₂) •
        ((hW.coord_isFilteredPreBrownianReal 0).itoIntegral ρ +
         (hW.coord_isFilteredPreBrownianReal 1).itoIntegral
           (fun s ω' ↦ Real.sqrt (1 - ρ s ω' ^ 2))) u := by
    ext ω; simp [X₂, timeVaryingCorrelatedBM_apply_one hW]
  have hL2₂ (u : ℝ≥0) : MemLp (X₂ u) 2 P := by
    rw [hX₂_eq u]; exact (hB₂.memLp_eval u (by simp)).const_smul _
  have hm₁ : ∫ ω, X₁ s ω ∂P = 0 := by
    simp [X₁, integral_const_mul, hB₀.integral_eval]
  have hm₂ : ∫ ω, X₂ t ω ∂P = 0 := by
    rw [hX₂_eq t]
    simp only [Pi.smul_apply]
    rw [integral_smul, hB₂.integral_eval, smul_zero]
  have hdiag (u : ℝ≥0) : ∫ ω, X₁ u ω * X₂ u ω ∂P =
      2 * Real.sqrt (D₁ * D₂) * ∫ ω, (∫ r in Set.Ioc 0 u, ρ r ω ∂TauCeti.nnvolume) ∂P := by
    have hset := hmart.setIntegral_eq (zero_le (a := u)) MeasurableSet.univ
    rw [Measure.restrict_univ] at hset
    have hzero : (fun ω ↦ X₁ 0 ω * X₂ 0 ω -
        2 * Real.sqrt (D₁ * D₂) * ∫ r in Set.Ioc 0 (0 : ℝ≥0), ρ r ω ∂TauCeti.nnvolume) =ᵐ[P] 0 :=
      hB₀.eval_zero_ae_eq_zero.mono fun ω hω ↦ by simp [X₁, hω]
    have h0 : ∫ ω, (X₁ u ω * X₂ u ω -
        2 * Real.sqrt (D₁ * D₂) * ∫ r in Set.Ioc 0 u, ρ r ω ∂TauCeti.nnvolume) ∂P = 0 := by
      rw [← hset, integral_congr_ae hzero]; simp
    obtain ⟨hρ_bi, _⟩ := brownianIntegrable_of_mem_Icc (P := P) hρ_pred hρ_mem
    have hmρ := hρ_bi.memLp u
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] at hmρ
    have htime : nnvolume.restrict (Set.Ioc 0 u) = timeMeasure u := by
      rw [nnvolume_def, timeMeasure_def]
    have hi2 : Integrable (fun ω ↦ ∫ r in Set.Ioc 0 u, ρ r ω ∂TauCeti.nnvolume) P := by
      rw [htime]
      exact (hmρ.integrable one_le_two).integral_prod_right
    have hsub := integral_sub ((hL2₁ u).integrable_mul (hL2₂ u))
      (hi2.const_mul (2 * Real.sqrt (D₁ * D₂)))
    simp only [Pi.mul_apply, h0, integral_const_mul] at hsub; linarith
  have hM₁ : Martingale X₁ ℱ P :=
    (hB₀.martingale.smul (Real.sqrt (2 * D₁))).congr
      (fun u ↦ ((hB₀.adapted u).stronglyMeasurable).const_mul _) fun _ ↦ Eventually.of_forall
      fun _ ↦ rfl
  have hM₂ : Martingale X₂ ℱ P :=
    (hB₂.martingale.smul (Real.sqrt (2 * D₂))).congr
      (fun u ↦ by rw [hX₂_eq u]; exact ((hB₂.adapted u).stronglyMeasurable).const_smul _)
      fun u ↦ Eventually.of_forall fun ω ↦ by rw [hX₂_eq u]; rfl
  rw [covariance_eq_sub (hL2₁ s) (hL2₂ t), hm₁, hm₂, mul_zero, sub_zero]
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst, ← hdiag s]
    have hce : P[fun ω ↦ X₁ s ω * X₂ t ω | ℱ s] =ᵐ[P] fun ω ↦ X₁ s ω * X₂ s ω := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ s) (hM₁.stronglyAdapted s)
          ((hL2₁ s).integrable_mul (hL2₂ t)) (hM₂.integrable t),
        hM₂.condExp_ae_eq hst] with ω h1 h2
      change P[X₁ s * X₂ t | ℱ s] ω = X₁ s ω * X₂ s ω
      rw [h1, Pi.mul_apply, h2]
    exact (integral_condExp (ℱ.le s)).symm.trans (integral_congr_ae hce)
  · rw [min_eq_right hts, ← hdiag t]
    have hce : P[fun ω ↦ X₁ s ω * X₂ t ω | ℱ t] =ᵐ[P] fun ω ↦ X₁ t ω * X₂ t ω := by
      have hcomm : (fun ω ↦ X₁ s ω * X₂ t ω) = fun ω ↦ X₂ t ω * X₁ s ω := by ext ω; ring
      rw [hcomm]
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ t) (hM₂.stronglyAdapted t)
          ((hL2₂ t).integrable_mul (hL2₁ s)) (hM₁.integrable s),
        hM₁.condExp_ae_eq hts] with ω h1 h2
      change P[X₂ t * X₁ s | ℱ t] ω = X₁ t ω * X₂ t ω
      rw [h1, Pi.mul_apply, h2, mul_comm]
    exact (integral_condExp (ℱ.le t)).symm.trans (integral_congr_ae hce)

end TimeVaryingIto

/-! ### 3. Stepwise-Constant Change-Point Model and Exact Formulas (Section 5) -/

section ChangePointModel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ}

private lemma cov_lincomb2 [IsProbabilityMeasure P]
    {X₁ Y₁ X₂ Y₂ : Ω → ℝ} (hX₁ : MemLp X₁ 2 P) (hY₁ : MemLp Y₁ 2 P)
    (hX₂ : MemLp X₂ 2 P) (hY₂ : MemLp Y₂ 2 P) (a₁ b₁ a₂ b₂ : ℝ) :
    cov[fun ω ↦ a₁ * X₁ ω + b₁ * Y₁ ω, fun ω ↦ a₂ * X₂ ω + b₂ * Y₂ ω; P] =
      a₁ * a₂ * cov[X₁, X₂; P] + a₁ * b₂ * cov[X₁, Y₂; P] +
        b₁ * a₂ * cov[Y₁, X₂; P] + b₁ * b₂ * cov[Y₁, Y₂; P] := by
  have heq1 : (fun ω ↦ a₁ * X₁ ω + b₁ * Y₁ ω) = a₁ • X₁ + b₁ • Y₁ := by ext ω; simp
  have heq2 : (fun ω ↦ a₂ * X₂ ω + b₂ * Y₂ ω) = a₂ • X₂ + b₂ • Y₂ := by ext ω; simp
  rw [heq1, heq2,
    covariance_add_left (hX₁.const_smul a₁) (hY₁.const_smul b₁)
      ((hX₂.const_smul a₂).add (hY₂.const_smul b₂)),
    covariance_add_right (hX₁.const_smul a₁) (hX₂.const_smul a₂) (hY₂.const_smul b₂),
    covariance_add_right (hY₁.const_smul b₁) (hX₂.const_smul a₂) (hY₂.const_smul b₂),
    covariance_smul_left, covariance_smul_right,
    covariance_smul_left, covariance_smul_right,
    covariance_smul_left, covariance_smul_right,
    covariance_smul_left, covariance_smul_right]
  ring

private lemma memLp_changePoint_snd (hW : IsIndepPreBrownian W P) (ρ₁ ρ₂ : ℝ) (t₀ t : ℝ≥0) :
    MemLp (fun ω ↦ ρ₁ * W 0 (min t t₀) ω + Real.sqrt (1 - ρ₁ ^ 2) * W 1 (min t t₀) ω +
      ρ₂ * (W 0 t ω - W 0 (min t t₀) ω) +
      Real.sqrt (1 - ρ₂ ^ 2) * (W 1 t ω - W 1 (min t t₀) ω)) 2 P :=
  ((((((hW.coord 0).memLp_eval (min t t₀) (by simp)).const_mul _).add
      (((hW.coord 1).memLp_eval (min t t₀) (by simp)).const_mul _)).add
    ((((hW.coord 0).memLp_eval t (by simp)).sub
      ((hW.coord 0).memLp_eval (min t t₀) (by simp))).const_mul _)).add
    ((((hW.coord 1).memLp_eval t (by simp)).sub
      ((hW.coord 1).memLp_eval (min t t₀) (by simp))).const_mul _))

/-- Indistinguishability bridge: `changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W` coincides `P`-almost surely
(simultaneously for all `t ≥ 0`) with `timeVaryingCorrelatedBM` driven by `stepCorrelation`. -/
theorem changePointBM_indist_timeVaryingCorrelatedBM
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i : Fin 2, ∀ᵐ ω ∂P, Continuous (W i · ω))
    (D₁ D₂ ρ₁ ρ₂ : ℝ) (t₀ : ℝ≥0) :
    changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W ≡ᵐ[P]
      timeVaryingCorrelatedBM D₁ D₂ (fun t _ ↦ stepCorrelation ρ₁ ρ₂ t₀ t) ℱ W P := by
  have := hW.isProbabilityMeasure
  have hW₀ := hW.coord_isFilteredPreBrownianReal 0
  have hW₁ := hW.coord_isFilteredPreBrownianReal 1
  have h1_bi : BrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  let σ₁ : ℝ := Real.sqrt (1 - ρ₁ ^ 2)
  let σ₂ : ℝ := Real.sqrt (1 - ρ₂ ^ 2)
  have hstep1 : (fun t (_ : Ω) ↦ stepCorrelation ρ₁ ρ₂ t₀ t) =
      (fun t ω ↦ if t ≤ t₀ then (ρ₁ - ρ₂) * (1 : ℝ≥0 → Ω → ℝ) t ω else 0) +
        (fun _ _ ↦ ρ₂) := by
    ext t ω; by_cases ht : t ≤ t₀ <;> simp [stepCorrelation_apply, ht]
  have hstep2 : (fun t (_ : Ω) ↦ Real.sqrt (1 - stepCorrelation ρ₁ ρ₂ t₀ t ^ 2)) =
      (fun t ω ↦ if t ≤ t₀ then (σ₁ - σ₂) * (1 : ℝ≥0 → Ω → ℝ) t ω else 0) +
        (fun _ _ ↦ σ₂) := by
    ext t ω; by_cases ht : t ≤ t₀ <;> simp [stepCorrelation_apply, σ₁, σ₂, ht]
  have hito0 : hW₀.itoIntegral (fun t _ ↦ stepCorrelation ρ₁ ρ₂ t₀ t) ≡ᵐ[P]
      fun t ω ↦ ρ₁ * W 0 (min t t₀) ω + ρ₂ * (W 0 t ω - W 0 (min t t₀) ω) := by
    rw [hstep1]
    filter_upwards
      [hW₀.itoIntegral_add_indist (hc 0) ((h1_bi.const_mul (ρ₁ - ρ₂)).ite_le_const t₀)
        ((brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const ρ₂⟩),
       hW₀.itoIntegral_indicator_Iic_indist (hc 0) (h1_bi.const_mul (ρ₁ - ρ₂)) t₀,
       hW₀.itoIntegral_const_mul_indist (hc 0) h1_bi (ρ₁ - ρ₂),
       hW₀.itoIntegral_const_indist (hc 0) stronglyMeasurable_const (memLp_const ρ₂),
       hW₀.itoIntegral_one_indist (hc 0), hW₀.eval_zero_ae_eq_zero] with ω ha hs hm hc2 h1 h0 t
    have ha' := ha t; have hs' := hs t; have hm' := hm (min t t₀)
    have hc2' := hc2 t; have h1' := h1 (min t t₀); have h1t' := h1 t
    simp only [Pi.add_apply, Pi.one_apply] at ha' hs' hm' hc2' h1' h1t' ⊢
    rw [ha', hs', hm', h1', hc2', h0]; ring
  have hito1 : hW₁.itoIntegral (fun t _ ↦ Real.sqrt (1 - stepCorrelation ρ₁ ρ₂ t₀ t ^ 2)) ≡ᵐ[P]
      fun t ω ↦ σ₁ * W 1 (min t t₀) ω + σ₂ * (W 1 t ω - W 1 (min t t₀) ω) := by
    rw [hstep2]
    filter_upwards
      [hW₁.itoIntegral_add_indist (hc 1) ((h1_bi.const_mul (σ₁ - σ₂)).ite_le_const t₀)
        ((brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const σ₂⟩),
       hW₁.itoIntegral_indicator_Iic_indist (hc 1) (h1_bi.const_mul (σ₁ - σ₂)) t₀,
       hW₁.itoIntegral_const_mul_indist (hc 1) h1_bi (σ₁ - σ₂),
       hW₁.itoIntegral_const_indist (hc 1) stronglyMeasurable_const (memLp_const σ₂),
       hW₁.itoIntegral_one_indist (hc 1), hW₁.eval_zero_ae_eq_zero] with ω ha hs hm hc2 h1 h0 t
    have ha' := ha t; have hs' := hs t; have hm' := hm (min t t₀)
    have hc2' := hc2 t; have h1' := h1 (min t t₀)
    simp only [Pi.add_apply, Pi.one_apply] at ha' hs' hm' hc2' h1' ⊢
    rw [ha', hs', hm', h1', hc2', h0]; ring
  filter_upwards [hito0, hito1] with ω h0ω h1ω t
  ext i
  fin_cases i
  · simp
  · simp only [Fin.mk_one, changePointBM_apply_one, timeVaryingCorrelatedBM_apply_one hW]
    rw [h0ω t, h1ω t]; simp only [σ₁, σ₂]; ring

/-- Before or at the change point (`t ≤ t₀`), `changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W` equals
`correlatedBM D₁ D₂ ρ₁ W`. -/
theorem changePointBM_eq_correlatedBM_of_le (D₁ D₂ ρ₁ ρ₂ : ℝ) {t t₀ : ℝ≥0} (ht : t ≤ t₀)
    (W : Fin 2 → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W t ω = correlatedBM D₁ D₂ ρ₁ W t ω := by
  ext i; fin_cases i <;> simp [min_eq_left ht]

/-- On intervals `[t, t + δ]` with `t + δ ≤ t₀`, increments of `changePointBM` equal those of
`correlatedBM D₁ D₂ ρ₁ W`. -/
theorem bmIncrement_changePointBM_of_add_le (D₁ D₂ ρ₁ ρ₂ : ℝ) {t δ t₀ : ℝ≥0}
    (htδ : t + δ ≤ t₀) (W : Fin 2 → ℝ≥0 → Ω → ℝ) :
    bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t =
      bmIncrement (correlatedBM D₁ D₂ ρ₁ W) δ t := by
  ext ω i
  have ht : t ≤ t₀ := le_trans le_self_add htδ
  simp only [bmIncrement_apply, PiLp.sub_apply,
    changePointBM_eq_correlatedBM_of_le D₁ D₂ ρ₁ ρ₂ htδ W ω,
    changePointBM_eq_correlatedBM_of_le D₁ D₂ ρ₁ ρ₂ ht W ω]

/-- After the change point (`t₀ ≤ t`), increments `Δ^δ` of `changePointBM` equal those of
`correlatedBM D₁ D₂ ρ₂ W`. -/
theorem bmIncrement_changePointBM_of_le (D₁ D₂ ρ₁ ρ₂ : ℝ) {t₀ t : ℝ≥0} (ht : t₀ ≤ t)
    (δ : ℝ≥0) (W : Fin 2 → ℝ≥0 → Ω → ℝ) :
    bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t =
      bmIncrement (correlatedBM D₁ D₂ ρ₂ W) δ t := by
  have htδ : t₀ ≤ t + δ := ht.trans le_self_add
  ext ω i; fin_cases i
  · simp [bmIncrement_apply]
  · simp only [Fin.mk_one, bmIncrement_apply, PiLp.sub_apply, changePointBM_apply_one,
      correlatedBM_apply_one, min_eq_right ht, min_eq_right htδ]; ring

/-- Centered 2D multivariate Gaussian increment law of `changePointBM` before the change point
(`t + δ ≤ t₀`) with covariance `timeCovMatrix D₁ D₂ ρ₁ δ`. -/
theorem hasLaw_bmIncrement_changePointBM_of_add_le (hW : IsIndepPreBrownian W P)
    {D₁ D₂ ρ₁ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1)
    (ρ₂ : ℝ) {t δ t₀ : ℝ≥0} (htδ : t + δ ≤ t₀) :
    HasLaw (bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t)
      (multivariateGaussian 0 (timeCovMatrix D₁ D₂ ρ₁ δ)) P := by
  rw [bmIncrement_changePointBM_of_add_le D₁ D₂ ρ₁ ρ₂ htδ W]
  exact hasLaw_bmIncrement hW hD₁ hD₂ hρ₁ t δ

/-- Centered 2D multivariate Gaussian increment law of `changePointBM` after the change point
(`t₀ ≤ t`) with covariance `timeCovMatrix D₁ D₂ ρ₂ δ`. -/
theorem hasLaw_bmIncrement_changePointBM_of_le (hW : IsIndepPreBrownian W P)
    {D₁ D₂ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (ρ₁ : ℝ) {ρ₂ : ℝ}
    (hρ₂ : ρ₂ ∈ Set.Ioo (-1 : ℝ) 1) {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (δ : ℝ≥0) :
    HasLaw (bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t)
      (multivariateGaussian 0 (timeCovMatrix D₁ D₂ ρ₂ δ)) P := by
  rw [bmIncrement_changePointBM_of_le D₁ D₂ ρ₁ ρ₂ ht δ W]
  exact hasLaw_bmIncrement hW hD₁ hD₂ hρ₂ t δ

private lemma cov_changePoint_fst_snd [IsProbabilityMeasure P]
    (hW : IsIndepPreBrownian W P) (ρ₁ ρ₂ : ℝ) (t₀ s t : ℝ≥0) :
    cov[W 0 s,
        fun ω ↦ ρ₁ * W 0 (min t t₀) ω + Real.sqrt (1 - ρ₁ ^ 2) * W 1 (min t t₀) ω +
          ρ₂ * (W 0 t ω - W 0 (min t t₀) ω) +
          Real.sqrt (1 - ρ₂ ^ 2) * (W 1 t ω - W 1 (min t t₀) ω); P] =
      if min s t ≤ t₀ then ρ₁ * (min s t : ℝ)
      else ρ₁ * (t₀ : ℝ) + ρ₂ * ((min s t : ℝ) - (t₀ : ℝ)) := by
  have hm0s : MemLp (W 0 s) 2 P := (hW.coord 0).memLp_eval s (by simp)
  have hm0m : MemLp (W 0 (min t t₀)) 2 P := (hW.coord 0).memLp_eval (min t t₀) (by simp)
  have hm1m : MemLp (W 1 (min t t₀)) 2 P := (hW.coord 1).memLp_eval (min t t₀) (by simp)
  have hm0d := ((hW.coord 0).memLp_eval t (by simp)).sub hm0m
  have hm1d := ((hW.coord 1).memLp_eval t (by simp)).sub hm1m
  have h1 : (fun ω ↦ ρ₁ * W 0 (min t t₀) ω + Real.sqrt (1 - ρ₁ ^ 2) * W 1 (min t t₀) ω +
        ρ₂ * (W 0 t ω - W 0 (min t t₀) ω) +
        Real.sqrt (1 - ρ₂ ^ 2) * (W 1 t ω - W 1 (min t t₀) ω)) =
      (1 : ℝ) • ((ρ₁ • W 0 (min t t₀) + Real.sqrt (1 - ρ₁ ^ 2) • W 1 (min t t₀)) +
        ρ₂ • (W 0 t - W 0 (min t t₀))) +
        Real.sqrt (1 - ρ₂ ^ 2) • (W 1 t - W 1 (min t t₀)) := by
    ext ω; simp
  rw [h1, covariance_add_right hm0s
      ((((hm0m.const_smul _).add (hm1m.const_smul _)).add (hm0d.const_smul _)).const_smul _)
      (hm1d.const_smul _),
    covariance_smul_right, one_mul,
    covariance_add_right hm0s ((hm0m.const_smul _).add (hm1m.const_smul _)) (hm0d.const_smul _),
    covariance_add_right hm0s (hm0m.const_smul _) (hm1m.const_smul _),
    covariance_smul_right, covariance_smul_right, covariance_smul_right, covariance_smul_right]
  change ρ₁ * cov[W 0 s, W 0 (min t t₀); P] +
      Real.sqrt (1 - ρ₁ ^ 2) * cov[W 0 s, W 1 (min t t₀); P] +
      ρ₂ * cov[W 0 s, fun ω ↦ W 0 t ω - W 0 (min t t₀) ω; P] +
      Real.sqrt (1 - ρ₂ ^ 2) * cov[W 0 s, fun ω ↦ W 1 t ω - W 1 (min t t₀) ω; P] = _
  rw [covariance_fun_sub_right hm0s ((hW.coord 0).memLp_eval t (by simp)) hm0m,
    covariance_fun_sub_right hm0s ((hW.coord 1).memLp_eval t (by simp)) hm1m,
    (hW.coord 0).covariance_eval, (hW.coord 0).covariance_eval,
    hW.covariance_eval_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    hW.covariance_eval_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  simp only [NNReal.coe_min, sub_self, mul_zero, add_zero, ← min_assoc]
  split_ifs with hle
  · rw [min_eq_left (by exact_mod_cast hle : min (s : ℝ) (t : ℝ) ≤ (t₀ : ℝ))]; ring
  · rw [min_eq_right (le_of_not_ge (by exact_mod_cast hle : ¬ min (s : ℝ) (t : ℝ) ≤ (t₀ : ℝ)))]

/-- Exact continuous-time cross-covariance of `changePointBM` for all `s, t : ℝ≥0`. -/
theorem cov_changePointBM (hW : IsIndepPreBrownian W P)
    {D₁ : ℝ} (hD₁ : 0 ≤ D₁) (D₂ ρ₁ ρ₂ : ℝ) (t₀ s t : ℝ≥0) :
    cov[fun ω ↦ changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W s ω 0,
        fun ω ↦ changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W t ω 1; P] =
      2 * Real.sqrt (D₁ * D₂) *
        (if min s t ≤ t₀ then ρ₁ * (min s t : ℝ)
         else ρ₁ * (t₀ : ℝ) + ρ₂ * ((min s t : ℝ) - (t₀ : ℝ))) := by
  have := hW.isProbabilityMeasure
  have h0 : (fun ω ↦ changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W s ω 0) =
      Real.sqrt (2 * D₁) • W 0 s := by ext ω; simp
  have h1 : (fun ω ↦ changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W t ω 1) =
      Real.sqrt (2 * D₂) •
        (fun ω ↦ ρ₁ * W 0 (min t t₀) ω + Real.sqrt (1 - ρ₁ ^ 2) * W 1 (min t t₀) ω +
          ρ₂ * (W 0 t ω - W 0 (min t t₀) ω) +
          Real.sqrt (1 - ρ₂ ^ 2) * (W 1 t ω - W 1 (min t t₀) ω)) := by
    ext ω; simp
  rw [h0, h1, covariance_smul_left, covariance_smul_right, cov_changePoint_fst_snd hW,
    ← mul_assoc, sqrt_two_mul_mul_sqrt_two_mul hD₁ D₂]

/-- Interval-integral evaluation of `stepCorrelation` matching eq. (19). -/
theorem intervalIntegral_stepCorrelation (ρ₁ ρ₂ : ℝ) (t₀ m : ℝ≥0) :
    (∫ u in (0 : ℝ)..(m : ℝ), if u ≤ (t₀ : ℝ) then ρ₁ else ρ₂) =
      if m ≤ t₀ then ρ₁ * (m : ℝ)
      else ρ₁ * (t₀ : ℝ) + ρ₂ * ((m : ℝ) - (t₀ : ℝ)) := by
  by_cases hm : m ≤ t₀
  · have hm' : (m : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast hm
    have hcon : EqOn (fun u : ℝ ↦ if u ≤ (t₀ : ℝ) then ρ₁ else ρ₂) (fun _ ↦ ρ₁)
        (Set.uIcc (0 : ℝ) (m : ℝ)) := fun u hu ↦ by
      rw [Set.uIcc_of_le m.coe_nonneg] at hu; simp [hu.2.trans hm']
    rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_comm, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  · have hm_gt : (t₀ : ℝ) < (m : ℝ) := lt_of_not_ge (by exact_mod_cast hm)
    have hcon0 : EqOn (fun u : ℝ ↦ if u ≤ (t₀ : ℝ) then ρ₁ else ρ₂) (fun _ ↦ ρ₁)
        (Set.uIcc (0 : ℝ) (t₀ : ℝ)) := fun u hu ↦ by
      rw [Set.uIcc_of_le t₀.coe_nonneg] at hu; simp [hu.2]
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ if u ≤ (t₀ : ℝ) then ρ₁ else ρ₂)
        volume (0 : ℝ) (t₀ : ℝ) :=
      intervalIntegrable_const.congr (fun u hu ↦ (hcon0 (Set.uIoc_subset_uIcc hu)).symm)
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ if u ≤ (t₀ : ℝ) then ρ₁ else ρ₂)
        volume (t₀ : ℝ) (m : ℝ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hm_gt.le]
      exact (integrableOn_const (C := ρ₂) (hs := by simp)).congr_fun
        (fun u hu ↦ by simp [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu.1)])
        measurableSet_Ioc
    have h1 : (∫ u in (0 : ℝ)..(t₀ : ℝ), if u ≤ (t₀ : ℝ) then ρ₁ else ρ₂) = ρ₁ * (t₀ : ℝ) := by
      rw [intervalIntegral.integral_congr hcon0, intervalIntegral.integral_const, smul_eq_mul,
        sub_zero, mul_comm]
    have h2 : (∫ u in (t₀ : ℝ)..(m : ℝ), if u ≤ (t₀ : ℝ) then ρ₁ else ρ₂) =
        ρ₂ * ((m : ℝ) - (t₀ : ℝ)) := by
      rw [intervalIntegral.integral_of_le hm_gt.le,
        setIntegral_congr_fun measurableSet_Ioc (fun u hu ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu.1)),
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hm_gt.le, mul_comm]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, h2,
      ite_eq_right_iff.mpr fun h ↦ absurd h hm]

/-- Exact continuous-time cross-covariance of `changePointBM` expressed directly as the integral
of the piecewise-constant correlation `stepCorrelation` (Section 5, eq. (19)). -/
theorem cov_changePointBM_eq_integral (hW : IsIndepPreBrownian W P)
    {D₁ : ℝ} (hD₁ : 0 ≤ D₁) (D₂ ρ₁ ρ₂ : ℝ) (t₀ s t : ℝ≥0) :
    cov[fun ω ↦ changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W s ω 0,
        fun ω ↦ changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W t ω 1; P] =
      2 * Real.sqrt (D₁ * D₂) *
        ∫ u in (0 : ℝ)..(min s t : ℝ), if u ≤ (t₀ : ℝ) then ρ₁ else ρ₂ := by
  rw [cov_changePointBM hW hD₁ D₂ ρ₁ ρ₂ t₀ s t, ← NNReal.coe_min,
    intervalIntegral_stepCorrelation ρ₁ ρ₂ t₀ (min s t)]

/-- Increment cross-covariance of `changePointBM` before the change point (`t + δ ≤ t₀`). -/
theorem crosscovariance_increment_changePointBM_of_add_le (hW : IsIndepPreBrownian W P)
    {D₁ : ℝ} (hD₁ : 0 ≤ D₁) (D₂ ρ₁ ρ₂ : ℝ) {t δ t₀ : ℝ≥0}
    (htδ : t + δ ≤ t₀) (h : ℝ≥0) :
    cov[fun ω ↦ bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t ω 0,
        fun ω ↦ bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ (t + h) ω 1; P] =
      if h < δ then 2 * ρ₁ * Real.sqrt (D₁ * D₂) * ((δ : ℝ) - (h : ℝ)) else 0 := by
  have := hW.isProbabilityMeasure
  let X₁ : ℝ≥0 → Ω → ℝ := fun u ω ↦ changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W u ω 0
  let X₂ : ℝ≥0 → Ω → ℝ := fun u ω ↦ changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W u ω 1
  have hm1 (u : ℝ≥0) : MemLp (X₁ u) 2 P := ((hW.coord 0).memLp_eval u (by simp)).const_mul _
  have hm2 (u : ℝ≥0) : MemLp (X₂ u) 2 P := (memLp_changePoint_snd hW ρ₁ ρ₂ t₀ u).const_mul _
  have hm_a : min (t + δ) (t + h + δ) ≤ t₀ := (min_le_left _ _).trans htδ
  have hm_b : min (t + δ) (t + h) ≤ t₀ := (min_le_left _ _).trans htδ
  have hm_c : min t (t + h + δ) ≤ t₀ := (min_le_left _ _).trans (le_trans le_self_add htδ)
  have hm_d : min t (t + h) ≤ t₀ := (min_le_left _ _).trans (le_trans le_self_add htδ)
  change cov[X₁ (t + δ) - X₁ t, X₂ (t + h + δ) - X₂ (t + h); P] = _
  rw [covariance_sub_sub (hm1 (t + δ)) (hm1 t) (hm2 (t + h + δ)) (hm2 (t + h)),
    cov_changePointBM hW hD₁ D₂, cov_changePointBM hW hD₁ D₂,
    cov_changePointBM hW hD₁ D₂, cov_changePointBM hW hD₁ D₂]
  simp only [hm_a, hm_b, hm_c, hm_d, ↓reduceIte, NNReal.coe_add]
  split_ifs with hlt
  · have hlt' : (h : ℝ) < (δ : ℝ) := hlt
    rw [min_eq_left (by linarith [h.coe_nonneg]),
      min_eq_right (by linarith),
      min_eq_left (by linarith [h.coe_nonneg, δ.coe_nonneg]),
      min_eq_left (by linarith [h.coe_nonneg])]
    ring
  · have hle : (δ : ℝ) ≤ (h : ℝ) := not_lt.mp hlt
    rw [min_eq_left (by linarith [h.coe_nonneg]),
      min_eq_left (by linarith),
      min_eq_left (by linarith [h.coe_nonneg, δ.coe_nonneg]),
      min_eq_left (by linarith [h.coe_nonneg])]
    ring

/-- Increment cross-covariance of `changePointBM` after the change point (`t₀ ≤ t`). -/
theorem crosscovariance_increment_changePointBM_of_le (hW : IsIndepPreBrownian W P)
    {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (ρ₁ ρ₂ : ℝ) {t₀ t : ℝ≥0} (ht : t₀ ≤ t)
    (δ h : ℝ≥0) :
    cov[fun ω ↦ bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t ω 0,
        fun ω ↦ bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ (t + h) ω 1; P] =
      if h < δ then 2 * ρ₂ * Real.sqrt (D₁ * D₂) * ((δ : ℝ) - (h : ℝ)) else 0 := by
  have h1 : (fun ω ↦ bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t ω 0) =
      fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ₂ W) δ t ω 0 := by
    rw [bmIncrement_changePointBM_of_le D₁ D₂ ρ₁ ρ₂ ht δ W]
  have h2 : (fun ω ↦ bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ (t + h) ω 1) =
      fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ₂ W) δ (t + h) ω 1 := by
    rw [bmIncrement_changePointBM_of_le D₁ D₂ ρ₁ ρ₂ (ht.trans le_self_add) δ W]
  rw [h1, h2]
  exact crosscovariance_increment hW hD₁ hD₂ ρ₂ t δ h

private lemma cov_changePoint_snd_snd [IsProbabilityMeasure P]
    (hW : IsIndepPreBrownian W P) {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1)
    (hρ₂ : ρ₂ ∈ Set.Icc (-1 : ℝ) 1) (t₀ u v : ℝ≥0) :
    cov[fun ω ↦ ρ₁ * W 0 (min u t₀) ω + Real.sqrt (1 - ρ₁ ^ 2) * W 1 (min u t₀) ω +
          ρ₂ * (W 0 u ω - W 0 (min u t₀) ω) +
          Real.sqrt (1 - ρ₂ ^ 2) * (W 1 u ω - W 1 (min u t₀) ω),
        fun ω ↦ ρ₁ * W 0 (min v t₀) ω + Real.sqrt (1 - ρ₁ ^ 2) * W 1 (min v t₀) ω +
          ρ₂ * (W 0 v ω - W 0 (min v t₀) ω) +
          Real.sqrt (1 - ρ₂ ^ 2) * (W 1 v ω - W 1 (min v t₀) ω); P] =
      min (u : ℝ) (v : ℝ) := by
  let σ₁ := Real.sqrt (1 - ρ₁ ^ 2); let σ₂ := Real.sqrt (1 - ρ₂ ^ 2)
  let u₀ := min u t₀; let v₀ := min v t₀
  let A (r : ℝ≥0) : Ω → ℝ := fun ω ↦ ρ₁ * W 0 (min r t₀) ω + σ₁ * W 1 (min r t₀) ω
  let B (r : ℝ≥0) : Ω → ℝ :=
    fun ω ↦ ρ₂ * (W 0 r ω - W 0 (min r t₀) ω) + σ₂ * (W 1 r ω - W 1 (min r t₀) ω)
  have hmW (i : Fin 2) (r : ℝ≥0) : MemLp (W i r) 2 P := (hW.coord i).memLp_eval r (by simp)
  have hmA (r : ℝ≥0) : MemLp (A r) 2 P :=
    ((hmW 0 (min r t₀)).const_mul _).add ((hmW 1 (min r t₀)).const_mul _)
  have hmB (r : ℝ≥0) : MemLp (B r) 2 P :=
    (((hmW 0 r).sub (hmW 0 (min r t₀))).const_mul _).add
      (((hmW 1 r).sub (hmW 1 (min r t₀))).const_mul _)
  have hcov_W {i : Fin 2} (a b : ℝ≥0) : cov[W i a, W i b; P] = min (a : ℝ) (b : ℝ) := by
    rw [(hW.coord i).covariance_eval, NNReal.coe_min]
  have hAA : cov[A u, A v; P] = min (u₀ : ℝ) (v₀ : ℝ) := by
    rw [cov_lincomb2 (hmW 0 u₀) (hmW 1 u₀) (hmW 0 v₀) (hmW 1 v₀) ρ₁ σ₁ ρ₁ σ₁,
      hcov_W u₀ v₀, hcov_W u₀ v₀,
      hW.covariance_eval_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      hW.covariance_eval_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    calc ρ₁ * ρ₁ * min (u₀ : ℝ) (v₀ : ℝ) + ρ₁ * σ₁ * 0 + σ₁ * ρ₁ * 0 +
          σ₁ * σ₁ * min (u₀ : ℝ) (v₀ : ℝ)
      _ = (ρ₁ ^ 2 + σ₁ ^ 2) * min (u₀ : ℝ) (v₀ : ℝ) := by ring
      _ = min (u₀ : ℝ) (v₀ : ℝ) := by
        simp only [σ₁, Real.sq_sqrt (one_sub_sq_nonneg_of_Icc hρ₁)]; ring
  have hAB (a b : ℝ≥0) : cov[A a, B b; P] = 0 := by
    let a₀ := min a t₀; let b₀ := min b t₀
    have hm : min (a₀ : ℝ) (b : ℝ) = min (a₀ : ℝ) (b₀ : ℝ) := by
      simp only [a₀, b₀, NNReal.coe_min]
      rcases le_total (b : ℝ) (t₀ : ℝ) with hbt | htb
      · rw [min_eq_left hbt]
      · rcases le_total (a : ℝ) (t₀ : ℝ) with hat | hta
        · rw [min_eq_left hat, min_eq_right htb, min_eq_left hat, min_eq_left (hat.trans htb)]
        · rw [min_eq_right hta, min_eq_right htb, min_eq_left htb, min_self]
    change cov[fun ω ↦ ρ₁ * W 0 a₀ ω + σ₁ * W 1 a₀ ω,
        fun ω ↦ ρ₂ * (W 0 b - W 0 b₀) ω + σ₂ * (W 1 b - W 1 b₀) ω; P] = 0
    rw [cov_lincomb2 (hmW 0 a₀) (hmW 1 a₀) ((hmW 0 b).sub (hmW 0 b₀))
        ((hmW 1 b).sub (hmW 1 b₀)) ρ₁ σ₁ ρ₂ σ₂,
      covariance_sub_right (hmW 0 a₀) (hmW 0 b) (hmW 0 b₀),
      covariance_sub_right (hmW 0 a₀) (hmW 1 b) (hmW 1 b₀),
      covariance_sub_right (hmW 1 a₀) (hmW 0 b) (hmW 0 b₀),
      covariance_sub_right (hmW 1 a₀) (hmW 1 b) (hmW 1 b₀),
      hcov_W a₀ b, hcov_W a₀ b₀, hcov_W a₀ b, hcov_W a₀ b₀,
      hW.covariance_eval_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      hW.covariance_eval_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      hW.covariance_eval_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      hW.covariance_eval_of_ne (show (1 : Fin 2) ≠ 0 by decide), hm]
    ring
  have hBB : cov[B u, B v; P] = min (u : ℝ) (v : ℝ) - min (u₀ : ℝ) (v₀ : ℝ) := by
    have hsub_cov (i : Fin 2) :
        cov[W i u - W i u₀, W i v - W i v₀; P] =
          min (u : ℝ) (v : ℝ) - min (u₀ : ℝ) (v₀ : ℝ) := by
      rw [covariance_sub_sub (hmW i u) (hmW i u₀) (hmW i v) (hmW i v₀),
        hcov_W u v, hcov_W u v₀, hcov_W u₀ v, hcov_W u₀ v₀]
      have h1 : min (u : ℝ) (v₀ : ℝ) = min (u₀ : ℝ) (v₀ : ℝ) := by
        simp only [u₀, v₀, NNReal.coe_min]
        rcases le_total (u : ℝ) (t₀ : ℝ) with hut | htu
        · rw [min_eq_left hut]
        · rcases le_total (v : ℝ) (t₀ : ℝ) with hvt | htv
          · rw [min_eq_left hvt, min_eq_right htu, min_eq_right hvt, min_eq_right (hvt.trans htu)]
          · rw [min_eq_right htv, min_eq_right htu, min_self]
      have h2 : min (u₀ : ℝ) (v : ℝ) = min (u₀ : ℝ) (v₀ : ℝ) := by
        simp only [u₀, v₀, NNReal.coe_min]
        rcases le_total (v : ℝ) (t₀ : ℝ) with hvt | htv
        · rw [min_eq_left hvt]
        · rcases le_total (u : ℝ) (t₀ : ℝ) with hut | htu
          · rw [min_eq_left hut, min_eq_right htv, min_eq_left hut, min_eq_left (hut.trans htv)]
          · rw [min_eq_right htu, min_eq_right htv, min_eq_left htv, min_self]
      rw [h1, h2]; ring
    have hsub_ne {i j : Fin 2} (hij : i ≠ j) :
        cov[W i u - W i u₀, W j v - W j v₀; P] = 0 := by
      rw [covariance_sub_sub (hmW i u) (hmW i u₀) (hmW j v) (hmW j v₀),
        hW.covariance_eval_of_ne hij, hW.covariance_eval_of_ne hij,
        hW.covariance_eval_of_ne hij, hW.covariance_eval_of_ne hij]
      ring
    change cov[fun ω ↦ ρ₂ * (W 0 u - W 0 u₀) ω + σ₂ * (W 1 u - W 1 u₀) ω,
        fun ω ↦ ρ₂ * (W 0 v - W 0 v₀) ω + σ₂ * (W 1 v - W 1 v₀) ω; P] = _
    rw [cov_lincomb2 ((hmW 0 u).sub (hmW 0 u₀)) ((hmW 1 u).sub (hmW 1 u₀))
        ((hmW 0 v).sub (hmW 0 v₀)) ((hmW 1 v).sub (hmW 1 v₀)) ρ₂ σ₂ ρ₂ σ₂,
      hsub_cov 0, hsub_cov 1, hsub_ne (show (0 : Fin 2) ≠ 1 by decide),
      hsub_ne (show (1 : Fin 2) ≠ 0 by decide)]
    calc ρ₂ * ρ₂ * (min (u : ℝ) (v : ℝ) - min (u₀ : ℝ) (v₀ : ℝ)) + ρ₂ * σ₂ * 0 + σ₂ * ρ₂ * 0 +
          σ₂ * σ₂ * (min (u : ℝ) (v : ℝ) - min (u₀ : ℝ) (v₀ : ℝ))
      _ = (ρ₂ ^ 2 + σ₂ ^ 2) * (min (u : ℝ) (v : ℝ) - min (u₀ : ℝ) (v₀ : ℝ)) := by ring
      _ = min (u : ℝ) (v : ℝ) - min (u₀ : ℝ) (v₀ : ℝ) := by
        simp only [σ₂, Real.sq_sqrt (one_sub_sq_nonneg_of_Icc hρ₂)]; ring
  have hequ : (fun ω ↦ ρ₁ * W 0 (min u t₀) ω + Real.sqrt (1 - ρ₁ ^ 2) * W 1 (min u t₀) ω +
        ρ₂ * (W 0 u ω - W 0 (min u t₀) ω) +
        Real.sqrt (1 - ρ₂ ^ 2) * (W 1 u ω - W 1 (min u t₀) ω)) =
      fun ω ↦ 1 * A u ω + 1 * B u ω := by ext ω; simp [A, B, σ₁, σ₂]; ring
  have heqv : (fun ω ↦ ρ₁ * W 0 (min v t₀) ω + Real.sqrt (1 - ρ₁ ^ 2) * W 1 (min v t₀) ω +
        ρ₂ * (W 0 v ω - W 0 (min v t₀) ω) +
        Real.sqrt (1 - ρ₂ ^ 2) * (W 1 v ω - W 1 (min v t₀) ω)) =
      fun ω ↦ 1 * A v ω + 1 * B v ω := by ext ω; simp [A, B, σ₁, σ₂]; ring
  rw [hequ, heqv, cov_lincomb2 (hmA u) (hmB u) (hmA v) (hmB v) 1 1 1 1,
    hAA, hAB u v, covariance_comm (B u) (A v), hAB v u, hBB]
  ring

/-- Mean square displacement invariance for `changePointBM`:
`𝔼[‖R(t)‖²] = 2 (D₁ + D₂) t` across all times `t ≥ 0` regardless of the change point `t₀`. -/
theorem mean_sq_displacement_changePointBM (hW : IsIndepPreBrownian W P)
    {D₁ D₂ ρ₁ ρ₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) (hρ₂ : ρ₂ ∈ Set.Icc (-1 : ℝ) 1) (t₀ t : ℝ≥0) :
    ∫ ω, ‖changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W t ω‖ ^ 2 ∂P = 2 * (D₁ + D₂) * (t : ℝ) := by
  have := hW.isProbabilityMeasure
  let Y : Ω → ℝ := fun ω ↦
    ρ₁ * W 0 (min t t₀) ω + Real.sqrt (1 - ρ₁ ^ 2) * W 1 (min t t₀) ω +
      ρ₂ * (W 0 t ω - W 0 (min t t₀) ω) +
      Real.sqrt (1 - ρ₂ ^ 2) * (W 1 t ω - W 1 (min t t₀) ω)
  have hm0 : MemLp (W 0 t) 2 P := (hW.coord 0).memLp_eval t (by simp)
  have hmY := memLp_changePoint_snd hW ρ₁ ρ₂ t₀ t
  have hmeanY : ∫ ω, Y ω ∂P = 0 := by
    have h0m := (hW.coord 0).integrable_eval (min t t₀)
    have h1m := (hW.coord 1).integrable_eval (min t t₀)
    have h0d : Integrable (fun ω ↦ W 0 t ω - W 0 (min t t₀) ω) P :=
      ((hW.coord 0).integrable_eval t).sub h0m
    have h1d : Integrable (fun ω ↦ W 1 t ω - W 1 (min t t₀) ω) P :=
      ((hW.coord 1).integrable_eval t).sub h1m
    have hsum : ∫ ω, ((ρ₁ * W 0 (min t t₀) ω + Real.sqrt (1 - ρ₁ ^ 2) * W 1 (min t t₀) ω) +
        (ρ₂ * (W 0 t ω - W 0 (min t t₀) ω))) +
          Real.sqrt (1 - ρ₂ ^ 2) * (W 1 t ω - W 1 (min t t₀) ω) ∂P = 0 := by
      have ha1 := integral_add
        (((h0m.const_mul ρ₁).add (h1m.const_mul (Real.sqrt (1 - ρ₁ ^ 2)))).add
          (h0d.const_mul ρ₂))
        (h1d.const_mul (Real.sqrt (1 - ρ₂ ^ 2)))
      have ha2 := integral_add
        ((h0m.const_mul ρ₁).add (h1m.const_mul (Real.sqrt (1 - ρ₁ ^ 2))))
        (h0d.const_mul ρ₂)
      have ha3 := integral_add
        (h0m.const_mul ρ₁) (h1m.const_mul (Real.sqrt (1 - ρ₁ ^ 2)))
      simp only [Pi.add_apply] at ha1 ha2 ha3
      rw [ha1, ha2, ha3,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        (hW.coord 0).integral_eval, (hW.coord 1).integral_eval,
        integral_sub ((hW.coord 0).integrable_eval t) h0m,
        integral_sub ((hW.coord 1).integrable_eval t) h1m,
        (hW.coord 0).integral_eval, (hW.coord 0).integral_eval,
        (hW.coord 1).integral_eval, (hW.coord 1).integral_eval]
      simp
    simpa [Y, add_assoc] using hsum
  have hsqY : ∫ ω, Y ω ^ 2 ∂P = (t : ℝ) := by
    have hv := variance_eq_sub hmY
    have hvar : Var[Y; P] = (t : ℝ) := by
      rw [← covariance_self hmY.aemeasurable, cov_changePoint_snd_snd hW hρ₁ hρ₂ t₀ t t, min_self]
    rw [hvar, hmeanY] at hv
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hv
    exact hv.symm
  have hnorm : ∀ ω, ‖changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W t ω‖ ^ 2 =
      2 * D₁ * W 0 t ω ^ 2 + 2 * D₂ * Y ω ^ 2 := fun ω ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, changePointBM_apply_zero, changePointBM_apply_one, Y,
      mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * D₁), Real.sq_sqrt (by linarith : 0 ≤ 2 * D₂)]
  simp_rw [hnorm]
  rw [integral_add (hm0.integrable_sq.const_mul _) (hmY.integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul, integral_sq_of_isPreBrownianReal (hW.coord 0) t, hsqY]
  ring

private lemma pearsonCorrelation_correlatedBM (hW : IsIndepPreBrownian W P)
    {D₁ D₂ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) :
    cov[fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω 0,
        fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω 1; P] /
      Real.sqrt
        (Var[fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω 0; P] *
         Var[fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω 1; P]) = ρ := by
  have := hW.isProbabilityMeasure
  have heq0 : (fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω 0) =
      fun ω ↦ Real.sqrt (2 * D₁) * (W 0 (t + δ) ω - W 0 t ω) := by ext ω; simp [mul_sub]
  have heq1 : (fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω 1) =
      fun ω ↦ Real.sqrt (2 * D₂) * (ρ * (W 0 (t + δ) ω - W 0 t ω) +
        Real.sqrt (1 - ρ ^ 2) * (W 1 (t + δ) ω - W 1 t ω)) := by ext ω; simp; ring
  have hm0 : MemLp (fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω 0) 2 P := by
    rw [heq0]; exact (((hW.coord 0).memLp_eval (t + δ) (by simp)).sub
      ((hW.coord 0).memLp_eval t (by simp))).const_mul _
  have hm1 : MemLp (fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω 1) 2 P := by
    rw [heq1]
    exact (((((hW.coord 0).memLp_eval (t + δ) (by simp)).sub
        ((hW.coord 0).memLp_eval t (by simp))).const_mul _).add
      ((((hW.coord 1).memLp_eval (t + δ) (by simp)).sub
        ((hW.coord 1).memLp_eval t (by simp))).const_mul _)).const_mul _
  have hv0 : Var[fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω 0; P] = 2 * D₁ * (δ : ℝ) := by
    rw [← covariance_self hm0.aemeasurable]
    have hac := autocovariance_increment hW hD₁.le hD₂.le hρ 0 t δ 0
    simpa [hδ] using hac
  have hv1 : Var[fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω 1; P] = 2 * D₂ * (δ : ℝ) := by
    rw [← covariance_self hm1.aemeasurable]
    have hac := autocovariance_increment hW hD₁.le hD₂.le hρ 1 t δ 0
    simpa [hδ] using hac
  have hcov := crosscovariance_increment hW hD₁.le hD₂.le ρ t δ 0
  simp only [add_zero, hδ, ↓reduceIte, NNReal.coe_zero, sub_zero] at hcov
  rw [hcov, hv0, hv1,
    show 2 * D₁ * (δ : ℝ) * (2 * D₂ * (δ : ℝ)) = (2 * (δ : ℝ)) ^ 2 * (D₁ * D₂) by ring,
    Real.sqrt_mul (sq_nonneg (2 * (δ : ℝ))) (D₁ * D₂), Real.sqrt_sq (by positivity)]
  have hδpos : (0 : ℝ) < (δ : ℝ) := hδ
  have hpos : Real.sqrt (D₁ * D₂) * (2 * (δ : ℝ)) ≠ 0 := by positivity
  calc 2 * ρ * Real.sqrt (D₁ * D₂) * (δ : ℝ) / (2 * (δ : ℝ) * Real.sqrt (D₁ * D₂))
    _ = ρ * (Real.sqrt (D₁ * D₂) * (2 * (δ : ℝ))) / (Real.sqrt (D₁ * D₂) * (2 * (δ : ℝ))) := by
      ring
    _ = ρ := mul_div_cancel_right₀ _ hpos

/-- Theoretical Pearson correlation of `changePointBM` increments equals `ρ₁` before `t₀`
(`t + δ ≤ t₀`). -/
theorem pearsonCorrelation_bmIncrement_changePointBM_of_add_le (hW : IsIndepPreBrownian W P)
    {D₁ D₂ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    {ρ₁ : ℝ} (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) (ρ₂ : ℝ)
    {t δ t₀ : ℝ≥0} (hδ : 0 < δ) (htδ : t + δ ≤ t₀) :
    cov[fun ω ↦ bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t ω 0,
        fun ω ↦ bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t ω 1; P] /
      Real.sqrt
        (Var[fun ω ↦ bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t ω 0; P] *
         Var[fun ω ↦ bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t ω 1; P]) = ρ₁ := by
  have hinc := bmIncrement_changePointBM_of_add_le D₁ D₂ ρ₁ ρ₂ htδ W
  simp only [show ∀ j, (fun ω ↦ bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t ω j) =
      fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ₁ W) δ t ω j from fun j ↦ by rw [hinc]]
  exact pearsonCorrelation_correlatedBM hW hD₁ hD₂ hρ₁ t hδ

/-- Theoretical Pearson correlation of `changePointBM` increments equals `ρ₂` after `t₀`
(`t₀ ≤ t`). -/
theorem pearsonCorrelation_bmIncrement_changePointBM_of_le (hW : IsIndepPreBrownian W P)
    {D₁ D₂ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (ρ₁ : ℝ)
    {ρ₂ : ℝ} (hρ₂ : ρ₂ ∈ Set.Icc (-1 : ℝ) 1)
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t) {δ : ℝ≥0} (hδ : 0 < δ) :
    cov[fun ω ↦ bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t ω 0,
        fun ω ↦ bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t ω 1; P] /
      Real.sqrt
        (Var[fun ω ↦ bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t ω 0; P] *
         Var[fun ω ↦ bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t ω 1; P]) = ρ₂ := by
  have hinc := bmIncrement_changePointBM_of_le D₁ D₂ ρ₁ ρ₂ ht δ W
  simp only [show ∀ j, (fun ω ↦ bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t ω j) =
      fun ω ↦ bmIncrement (correlatedBM D₁ D₂ ρ₂ W) δ t ω j from fun j ↦ by rw [hinc]]
  exact pearsonCorrelation_correlatedBM hW hD₁ hD₂ hρ₂ t hδ

end ChangePointModel

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **General intended-domain inhabitation witness**: on the canonical glued Wiener path space
`Fin 2 → ℕ → C(unitInterval, ℝ)` equipped with `piGluedWienerMeasure (Fin 2)` and
`piGluedWienerProcess (Fin 2)`, all hypotheses of the constant-correlation and change-point
theorems hold simultaneously for arbitrary non-degenerate parameters
`(0 < D₁, 0 < D₂, ρ, ρ₁, ρ₂ ∈ (-1, 1), t₀ ≥ 0)`. -/
theorem intendedDomain_piGluedWiener_witness
    {D₁ D₂ ρ ρ₁ ρ₂ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1)
    (hρ₂ : ρ₂ ∈ Set.Ioo (-1 : ℝ) 1) (t₀ : ℝ≥0) :
    let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
    let P : Measure Ω := piGluedWienerMeasure (Fin 2)
    let W : Fin 2 → ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 2)
    let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) :=
      Filtration.natural (fun u ω (i : Fin 2) ↦ W i u ω) fun u ↦
        (Measurable.of_eval fun i ↦
          (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
    Nontrivial Ω ∧
      IsIndepPreBrownian W P ∧
      IsIndepBrownian W P ∧
      IsFilteredIndepPreBrownian ℱ W P ∧
      IsFilteredCorrelatedBrownian ℱ ρ (W 0) (correlatedBMCoord ρ W) P ∧
      (∀ t δ : ℝ≥0,
        HasLaw (bmIncrement (correlatedBM D₁ D₂ ρ W) δ t)
          (multivariateGaussian 0 (timeCovMatrix D₁ D₂ ρ δ)) P) ∧
      (∀ t : ℝ≥0,
        ∫ ω, ‖correlatedBM D₁ D₂ ρ W t ω‖ ^ 2 ∂P = 2 * (D₁ + D₂) * (t : ℝ)) ∧
      (∀ ϑ : ℝ, ∀ t : ℝ≥0,
        cov[fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (planarRotateMatrix ϑ)
              (correlatedBM D₁ D₂ ρ W t ω)) 0,
            fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (planarRotateMatrix ϑ)
              (correlatedBM D₁ D₂ ρ W t ω)) 1; P] =
          (2 * ρ * Real.sqrt (D₁ * D₂) * Real.cos (2 * ϑ) +
            (D₁ - D₂) * Real.sin (2 * ϑ)) * (t : ℝ)) ∧
      (∀ t δ : ℝ≥0, t + δ ≤ t₀ →
        HasLaw (bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t)
          (multivariateGaussian 0 (timeCovMatrix D₁ D₂ ρ₁ δ)) P) ∧
      (∀ t δ : ℝ≥0, t₀ ≤ t →
        HasLaw (bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t)
          (multivariateGaussian 0 (timeCovMatrix D₁ D₂ ρ₂ δ)) P) ∧
      Martingale
        (fun t ω ↦
          timeVaryingCorrelatedBM D₁ D₂ (fun s _ ↦ stepCorrelation ρ₁ ρ₂ t₀ s) ℱ W P t ω 0 *
            timeVaryingCorrelatedBM D₁ D₂ (fun s _ ↦ stepCorrelation ρ₁ ρ₂ t₀ s) ℱ W P t ω 1 -
          2 * Real.sqrt (D₁ * D₂) *
            ∫ s in Set.Ioc 0 t, stepCorrelation ρ₁ ρ₂ t₀ s ∂TauCeti.nnvolume)
        ℱ P := by
  intro Ω P W ℱ
  have hPre : IsIndepPreBrownian W P := isIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hBr : IsIndepBrownian W P := isIndepBrownian_piGluedWienerProcess (Fin 2)
  have hFilt : IsFilteredIndepPreBrownian ℱ W P :=
    isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hρcc : ρ ∈ Set.Icc (-1 : ℝ) 1 := ⟨hρ.1.le, hρ.2.le⟩
  have hCorr := open PaperLib.ProbabilityTheory.IsFilteredIndepPreBrownian in
    isFilteredCorrelatedBrownian_correlatedBMCoord hFilt hBr.ae_continuous hρcc
  refine ⟨inferInstance, hPre, hBr, hFilt, hCorr,
    fun t δ ↦ hasLaw_bmIncrement hPre hD₁ hD₂ hρ t δ,
    fun t ↦ mean_sq_displacement hPre hD₁.le hD₂.le hρcc t,
    fun ϑ t ↦ rotate_frame_crosscovariance hPre hD₁.le hD₂.le hρcc ϑ t,
    fun t δ htδ ↦ hasLaw_bmIncrement_changePointBM_of_add_le hPre hD₁ hD₂ hρ₁ ρ₂ htδ,
    fun t δ ht ↦ hasLaw_bmIncrement_changePointBM_of_le hPre hD₁ hD₂ ρ₁ hρ₂ ht δ,
    martingale_timeVaryingCorrelatedBM_mul_sub hFilt hBr.ae_continuous hD₁.le D₂
      (isStronglyPredictable_stepCorrelation ℱ ρ₁ ρ₂ t₀)
      (fun s _ ↦ stepCorrelation_mem_Icc ⟨hρ₁.1.le, hρ₁.2.le⟩ ⟨hρ₂.1.le, hρ₂.2.le⟩ t₀ s)⟩

/-- **Concrete paper-parameter witness**: instantiates `intendedDomain_piGluedWiener_witness`
at the paper's explicit parameters (`D₁ = 2`, `D₂ = 1`, `ρ = 0.7`, `ρ₁ = 0.8`, `ρ₂ = 0.5`,
`t₀ = 1024`), together with explicit non-stationarity of the unit-step cross-covariance across
the change point `t₀ = 1024`. -/
theorem paper_example_piGluedWiener_witness :
    let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
    let P : Measure Ω := piGluedWienerMeasure (Fin 2)
    let W : Fin 2 → ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 2)
    let D₁ : ℝ := 2
    let D₂ : ℝ := 1
    let ρ : ℝ := 7 / 10
    let ρ₁ : ℝ := 4 / 5
    let ρ₂ : ℝ := 1 / 2
    let t₀ : ℝ≥0 := 1024
    Nontrivial Ω ∧
      IsIndepPreBrownian W P ∧
      (∀ t δ : ℝ≥0,
        HasLaw (bmIncrement (correlatedBM D₁ D₂ ρ W) δ t)
          (multivariateGaussian 0 (timeCovMatrix D₁ D₂ ρ δ)) P) ∧
      (∀ t : ℝ≥0,
        ∫ ω, ‖correlatedBM D₁ D₂ ρ W t ω‖ ^ 2 ∂P = 2 * (D₁ + D₂) * (t : ℝ)) ∧
      (∀ t δ : ℝ≥0, t + δ ≤ t₀ →
        HasLaw (bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t)
          (multivariateGaussian 0 (timeCovMatrix D₁ D₂ ρ₁ δ)) P) ∧
      (∀ t δ : ℝ≥0, t₀ ≤ t →
        HasLaw (bmIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) δ t)
          (multivariateGaussian 0 (timeCovMatrix D₁ D₂ ρ₂ δ)) P) ∧
      cov[fun ω ↦ unitIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) 500 ω 0,
          fun ω ↦ unitIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) 500 ω 1; P] ≠
        cov[fun ω ↦ unitIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) 1500 ω 0,
            fun ω ↦ unitIncrement (changePointBM D₁ D₂ ρ₁ ρ₂ t₀ W) 1500 ω 1; P] := by
  intro Ω P W D₁ D₂ ρ ρ₁ ρ₂ t₀
  have hD₁ : (0 : ℝ) < D₁ := by norm_num
  have hD₂ : (0 : ℝ) < D₂ := by norm_num
  have hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hρ₂ : ρ₂ ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨hN, hPre, _, _, _, hLaw, hMSD, _, hCP1, hCP2, _⟩ :=
    intendedDomain_piGluedWiener_witness hD₁ hD₂ hρ hρ₁ hρ₂ t₀
  refine ⟨hN, hPre, hLaw, hMSD, hCP1, hCP2, ?_⟩
  have hcov1 := crosscovariance_increment_changePointBM_of_add_le hPre hD₁.le D₂ ρ₁ ρ₂
    (t := (500 : ℝ≥0)) (δ := (1 : ℝ≥0)) (t₀ := t₀) (by norm_num) 0
  have hcov2 := crosscovariance_increment_changePointBM_of_le hPre hD₁.le hD₂.le ρ₁ ρ₂
    (t₀ := t₀) (t := (1500 : ℝ≥0)) (by norm_num) 1 0
  simp only [unitIncrement_def, add_zero, zero_lt_one, ↓reduceIte, NNReal.coe_one,
    NNReal.coe_zero, sub_zero, mul_one] at hcov1 hcov2 ⊢
  rw [hcov1, hcov2]
  have hsq2 : Real.sqrt (D₁ * D₂) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hD₁ hD₂)).ne'
  intro heq
  have hsub : (2 * ρ₁ - 2 * ρ₂) * Real.sqrt (D₁ * D₂) = 0 := by linarith
  rcases mul_eq_zero.mp hsub with h | h
  · norm_num [ρ₁, ρ₂] at h
  · exact hsq2 h

end NonVacuityWitnesses

end Papers.arxiv_2407_06374

end

end
