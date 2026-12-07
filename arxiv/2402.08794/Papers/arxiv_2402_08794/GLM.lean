module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John C. Duchi, Saminul Haque, "An
   information-theoretic lower bound in time-uniform estimation", arXiv:2402.08794 (v2),
   https://arxiv.org/abs/2402.08794. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Moments.Tilted
public import Papers.arxiv_2402_08794.RecipeAndLocation

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Generalized Linear Models and Logistic Regression Lower Bounds

This module formalizes Section 3.2 (`sections/glm-example.tex`) of `arXiv:2402.08794v2`, deriving
time-uniform estimation lower bounds for one-parameter generalized linear models (conditional
exponential families) and specializing to binary logistic regression.

## Main declarations

- `Papers.arxiv_2402_08794.glmKernel`, `Papers.arxiv_2402_08794.glmMeasure`: conditional
  exponential-family Markov kernel `x ↦ μ.tilted (fun y ↦ θ * T y x)` and joint law `Q ⊗ₘ κ`.
- `Papers.arxiv_2402_08794.glm_klDiv_eq_bregman`,
  `Papers.arxiv_2402_08794.glm_klDiv_le_of_iteratedDeriv_two_le`: conditional KL chain-rule
  Bregman divergence identity and local quadratic KL upper bound via cumulant second derivatives.
- `Papers.arxiv_2402_08794.glm_lower_bound`,
  `Papers.arxiv_2402_08794.glm_continuous_variance_lower_bound`: time-uniform estimation lower
  bounds under a local conditional variance envelope and under local integrability and continuity of
  expected conditional variance (`sections/glm-example.tex:47-58`).
- `Papers.arxiv_2402_08794.logisticStat`, `Papers.arxiv_2402_08794.cgf_logisticStat`,
  `Papers.arxiv_2402_08794.deriv_cgf_logisticStat`,
  `Papers.arxiv_2402_08794.iteratedDeriv_two_cgf_logisticStat`,
  `Papers.arxiv_2402_08794.logistic_regression_lower_bound`: explicit cumulant derivatives and
  time-uniform estimation lower bound for logistic regression.

## Source correspondence

- `arXiv:2402.08794v2`, `sections/glm-example.tex`:
  - Eq. (2.1) (`sections/glm-example.tex:9-19`): `glmKernel`, `glmMeasure`.
  - Lines 22–44: `glm_klDiv_eq_lintegral_bregman`, `glm_klDiv_eq_ofReal_bregman`,
    `glm_klDiv_eq_bregman`, `glm_klDiv_le_of_iteratedDeriv_two_le`.
  - Corollary 3.1 (lines 47–67): `glm_lower_bound`, `glm_continuous_variance_lower_bound`.
  - Example 4 (lines 124–143): `logisticStat`, `cgf_logisticStat`,
    `deriv_cgf_logisticStat`, `iteratedDeriv_two_cgf_logisticStat`,
    `iteratedDeriv_two_cgf_logisticStat_le`, `logistic_regression_lower_bound`.

## Formalization Notes

- In `sections/glm-example.tex:55` and `sections/glm-example.tex:141`, the paper writes leading
  constant `1 / 4` by substituting `M_KL = M / 2` into its Proposition 2 (`√((1 - α) / (8 M_KL))`).
  Under the sharp Proposition 2 (`cantor_recipe_lower_bound` in `RecipeAndLocation.lean`, which
  accounts for the 1-index prefix offset in `sections/testing-lb.tex:5-6` and has constant
  `√((1 - α) / (72 M_KL))`), substituting `M_KL = M / 2` gives `√((1 - α) / (36 M))`, i.e.
  leading constant `1 / 6`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_08794

section GeneralizedLinearModel

private lemma measurable_tilted_mul_param_apply {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (μ : Measure 𝒴) [SigmaFinite μ] {T : 𝒴 → 𝒳 → ℝ}
    (hT : Measurable (Function.uncurry T)) {S : Set (ℝ × 𝒳 × 𝒴)} (hS : MeasurableSet S) :
    Measurable fun p : ℝ × 𝒳 ↦
      μ.tilted (fun y ↦ p.1 * T y p.2) {y | (p.1, p.2, y) ∈ S} := by
  have hT_arg : Measurable (fun q : (ℝ × 𝒳) × 𝒴 ↦ q.1.1 * T q.2 q.1.2) :=
    measurable_fst.fst.mul (hT.comp (measurable_snd.prodMk measurable_fst.snd))
  have hexp_meas : Measurable (fun q : (ℝ × 𝒳) × 𝒴 ↦ Real.exp (q.1.1 * T q.2 q.1.2)) :=
    Real.measurable_exp.comp hT_arg
  have hZ_meas : Measurable (fun p : ℝ × 𝒳 ↦ ∫ y, Real.exp (p.1 * T y p.2) ∂μ) :=
    hexp_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hdens_meas : Measurable (fun q : (ℝ × 𝒳) × 𝒴 ↦
      ENNReal.ofReal (Real.exp (q.1.1 * T q.2 q.1.2) /
        ∫ y, Real.exp (q.1.1 * T y q.1.2) ∂μ)) :=
    (hexp_meas.div (hZ_meas.comp measurable_fst)).ennreal_ofReal
  have hmap : Measurable (fun q : (ℝ × 𝒳) × 𝒴 ↦ (q.1.1, q.1.2, q.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hind_meas : Measurable (fun q : (ℝ × 𝒳) × 𝒴 ↦
      S.indicator (fun z : ℝ × 𝒳 × 𝒴 ↦
        ENNReal.ofReal (Real.exp (z.1 * T z.2.2 z.2.1) /
          ∫ y, Real.exp (z.1 * T y z.2.1) ∂μ)) (q.1.1, q.1.2, q.2)) := by
    convert hdens_meas.indicator (hmap hS) using 1
    ext q
    by_cases hq : (q.1.1, q.1.2, q.2) ∈ S <;> simp [hq]
  have hrew : (fun p : ℝ × 𝒳 ↦ μ.tilted (fun y ↦ p.1 * T y p.2) {y | (p.1, p.2, y) ∈ S}) =
      fun p : ℝ × 𝒳 ↦ ∫⁻ y, S.indicator (fun z : ℝ × 𝒳 × 𝒴 ↦
        ENNReal.ofReal (Real.exp (z.1 * T z.2.2 z.2.1) /
          ∫ y', Real.exp (z.1 * T y' z.2.1) ∂μ)) (p.1, p.2, y) ∂μ := by
    ext p
    have hsec_meas : Measurable (fun y : 𝒴 ↦ (p.1, p.2, y)) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have hsec : MeasurableSet {y | (p.1, p.2, y) ∈ S} := hsec_meas hS
    rw [tilted_apply' _ _ hsec, ← lintegral_indicator hsec]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : (p.1, p.2, y) ∈ S <;> simp [hy]
  rw [hrew]
  exact hind_meas.lintegral_prod_right'

private lemma measurable_tilted_mul_kernel {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) [SigmaFinite μ] {T : 𝒴 → 𝒳 → ℝ}
    (hT : Measurable (Function.uncurry T)) (θ : ℝ) :
    Measurable (fun x : 𝒳 ↦ μ.tilted (fun y ↦ θ * T y x)) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  let S : Set (ℝ × 𝒳 × 𝒴) := {z | z.2.2 ∈ B}
  have hS : MeasurableSet S :=
    ((measurable_snd (α := 𝒳) (β := 𝒴)).comp (measurable_snd (α := ℝ) (β := 𝒳 × 𝒴))) hB
  have heq : (fun x : 𝒳 ↦ μ.tilted (fun y ↦ θ * T y x) B) =
      (fun p : ℝ × 𝒳 ↦ μ.tilted (fun y ↦ p.1 * T y p.2) {y | (p.1, p.2, y) ∈ S}) ∘
        (fun x : 𝒳 ↦ (θ, x)) := by
    ext x
    congr 1
  rw [heq]
  exact Measurable.comp (measurable_tilted_mul_param_apply μ hT hS)
    (measurable_const.prodMk measurable_id)

/-- Conditional exponential-family Markov kernel `x ↦ μ.tilted (fun y ↦ θ * T y x)` for a
one-parameter generalized linear model (Eq. (2.1), `sections/glm-example.tex:9-15`). -/
noncomputable def glmKernel {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) [SigmaFinite μ] (T : 𝒴 → 𝒳 → ℝ) (hT : Measurable (Function.uncurry T))
    (θ : ℝ) : Kernel 𝒳 𝒴 :=
  ⟨fun x ↦ μ.tilted (fun y ↦ θ * T y x), measurable_tilted_mul_kernel μ hT θ⟩

lemma glmKernel_def {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) [SigmaFinite μ] (T : 𝒴 → 𝒳 → ℝ) (hT : Measurable (Function.uncurry T))
    (θ : ℝ) :
    (glmKernel μ T hT θ : 𝒳 → Measure 𝒴) = fun x ↦ μ.tilted (fun y ↦ θ * T y x) := by
  rfl

@[simp]
theorem glmKernel_apply {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) [SigmaFinite μ] (T : 𝒴 → 𝒳 → ℝ) (hT : Measurable (Function.uncurry T))
    (θ : ℝ) (x : 𝒳) :
    glmKernel μ T hT θ x = μ.tilted (fun y ↦ θ * T y x) := by
  rfl

private lemma tilted_univ_le_one {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴) (f : 𝒴 → ℝ) :
    μ.tilted f Set.univ ≤ 1 := by
  by_cases hf : Integrable (fun y ↦ Real.exp (f y)) μ
  · set Z : ℝ := ∫ y, Real.exp (f y) ∂μ
    have hZ_nn : 0 ≤ Z := integral_nonneg fun y ↦ (Real.exp_pos (f y)).le
    rw [tilted_apply' _ _ MeasurableSet.univ, setLIntegral_univ]
    rcases hZ_nn.eq_or_lt with hZ0 | hZ_pos
    · have hZ_eq : ∫ y, Real.exp (f y) ∂μ = 0 := hZ0.symm
      simp [hZ_eq]
    · have hint_div : Integrable (fun y ↦ Real.exp (f y) / Z) μ := hf.div_const Z
      rw [← ofReal_integral_eq_lintegral_ofReal hint_div
        (ae_of_all _ fun y ↦ div_nonneg (Real.exp_pos (f y)).le hZ_pos.le)]
      have hmass : ∫ y, Real.exp (f y) / Z ∂μ = 1 := by
        rw [integral_div, div_self hZ_pos.ne']
      simp [hmass]
  · rw [tilted_of_not_integrable hf]
    simp

instance instIsFiniteKernel_glmKernel {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) [SigmaFinite μ] (T : 𝒴 → 𝒳 → ℝ) (hT : Measurable (Function.uncurry T))
    (θ : ℝ) :
    IsFiniteKernel (glmKernel μ T hT θ) :=
  ⟨⟨1, ENNReal.one_lt_top, fun x ↦ tilted_univ_le_one μ (fun y ↦ θ * T y x)⟩⟩

/-- When `θ` lies in the interior of the exponential-integrability domain for every covariate `x`,
`glmKernel μ T hT θ` is a Markov kernel. -/
theorem isMarkovKernel_glmKernel {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) [SigmaFinite μ] [NeZero μ] (T : 𝒴 → 𝒳 → ℝ)
    (hT : Measurable (Function.uncurry T)) {θ : ℝ}
    (hθ : ∀ x, θ ∈ interior (ProbabilityTheory.integrableExpSet (T · x) μ)) :
    IsMarkovKernel (glmKernel μ T hT θ) :=
  ⟨fun x ↦ InformationTheory.isProbabilityMeasure_tilted_mul (hθ x)⟩

/-- Joint distribution `P_θ = Q ⊗ₘ glmKernel μ T hT θ` on `𝒳 × 𝒴` of a one-parameter generalized
linear model (`sections/glm-example.tex:17-19`). -/
noncomputable def glmMeasure {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (Q : Measure 𝒳) (μ : Measure 𝒴) [SigmaFinite μ] (T : 𝒴 → 𝒳 → ℝ)
    (hT : Measurable (Function.uncurry T)) (θ : ℝ) : Measure (𝒳 × 𝒴) :=
  Q ⊗ₘ glmKernel μ T hT θ

lemma glmMeasure_def {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (Q : Measure 𝒳) (μ : Measure 𝒴) [SigmaFinite μ] (T : 𝒴 → 𝒳 → ℝ)
    (hT : Measurable (Function.uncurry T)) (θ : ℝ) :
    glmMeasure Q μ T hT θ = Q ⊗ₘ glmKernel μ T hT θ := by
  rfl

/-- `glmMeasure Q μ T hT θ` is a probability measure whenever `Q` is a probability measure and `θ`
is an interior natural parameter for every `x : 𝒳`. -/
theorem isProbabilityMeasure_glmMeasure {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (μ : Measure 𝒴) [SigmaFinite μ] [NeZero μ]
    (T : 𝒴 → 𝒳 → ℝ) (hT : Measurable (Function.uncurry T)) {θ : ℝ}
    (hθ : ∀ x, θ ∈ interior (ProbabilityTheory.integrableExpSet (T · x) μ)) :
    IsProbabilityMeasure (glmMeasure Q μ T hT θ) := by
  have : IsMarkovKernel (glmKernel μ T hT θ) := isMarkovKernel_glmKernel μ T hT hθ
  exact ⟨by rw [glmMeasure_def, Measure.compProd_apply_univ, measure_univ]⟩

/-- Measurability of the parameter-to-joint-distribution map `θ ↦ glmMeasure Q μ T hT θ`. -/
theorem measurable_glmMeasure {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (μ : Measure 𝒴) [SigmaFinite μ]
    (T : 𝒴 → 𝒳 → ℝ) (hT : Measurable (Function.uncurry T)) :
    Measurable (glmMeasure Q μ T hT) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have hrew : (fun θ : ℝ ↦ glmMeasure Q μ T hT θ A) =
      fun θ : ℝ ↦ ∫⁻ x, glmKernel μ T hT θ x (Prod.mk x ⁻¹' A) ∂Q := by
    ext θ
    rw [glmMeasure_def, Measure.compProd_apply hA]
  rw [hrew]
  have hS : MeasurableSet {z : ℝ × 𝒳 × 𝒴 | z.2 ∈ A} := measurable_snd hA
  exact (measurable_tilted_mul_param_apply μ hT hS).lintegral_prod_right'

private lemma measurable_cgf_glm {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) [SigmaFinite μ] {T : 𝒴 → 𝒳 → ℝ}
    (hT : Measurable (Function.uncurry T)) :
    Measurable (fun p : ℝ × 𝒳 ↦ ProbabilityTheory.cgf (T · p.2) μ p.1) := by
  have hT_arg : Measurable (fun q : (ℝ × 𝒳) × 𝒴 ↦ q.1.1 * T q.2 q.1.2) :=
    measurable_fst.fst.mul (hT.comp (measurable_snd.prodMk measurable_fst.snd))
  have hexp_meas : Measurable (fun q : (ℝ × 𝒳) × 𝒴 ↦ Real.exp (q.1.1 * T q.2 q.1.2)) :=
    Real.measurable_exp.comp hT_arg
  have hZ_meas : Measurable (fun p : ℝ × 𝒳 ↦ ∫ y, Real.exp (p.1 * T y p.2) ∂μ) :=
    hexp_meas.stronglyMeasurable.integral_prod_right'.measurable
  exact Real.measurable_log.comp hZ_meas

private lemma measurable_deriv_cgf_glm_at {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) [SigmaFinite μ] {T : 𝒴 → 𝒳 → ℝ}
    (hT : Measurable (Function.uncurry T)) (θ : ℝ)
    (hθ : ∀ x, θ ∈ interior (ProbabilityTheory.integrableExpSet (T · x) μ)) :
    Measurable (fun x : 𝒳 ↦ deriv (ProbabilityTheory.cgf (T · x) μ) θ) := by
  have hcgf_meas : Measurable (fun x : 𝒳 ↦ ProbabilityTheory.cgf (T · x) μ θ) :=
    (measurable_cgf_glm μ hT).comp (measurable_const.prodMk measurable_id)
  have hint_meas : Measurable (fun x : 𝒳 ↦
      ∫ y, Real.exp (θ * T y x - ProbabilityTheory.cgf (T · x) μ θ) * T y x ∂μ) := by
    have h1 : Measurable (fun q : 𝒳 × 𝒴 ↦
        Real.exp (θ * T q.2 q.1 - ProbabilityTheory.cgf (T · q.1) μ θ) * T q.2 q.1) :=
      (Real.measurable_exp.comp
        ((measurable_const.mul (hT.comp (measurable_snd.prodMk measurable_fst))).sub
          (hcgf_meas.comp measurable_fst))).mul
        (hT.comp (measurable_snd.prodMk measurable_fst))
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  convert hint_meas using 1
  ext x
  rw [← ProbabilityTheory.integral_tilted_mul_self (hθ x),
    ProbabilityTheory.integral_tilted_mul_eq_cgf _ (interior_subset (hθ x))]
  simp [smul_eq_mul]

private lemma bregman_cgf_nonneg {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴) [NeZero μ]
    (X : 𝒴 → ℝ) {θ θ' : ℝ}
    (hθ : θ ∈ interior (ProbabilityTheory.integrableExpSet X μ))
    (hθ' : θ' ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    0 ≤ ProbabilityTheory.cgf X μ θ' - ProbabilityTheory.cgf X μ θ -
      deriv (ProbabilityTheory.cgf X μ) θ * (θ' - θ) := by
  have h1 := InformationTheory.toReal_klDiv_tilted_mul hθ hθ'
  have h2 : 0 ≤ (klDiv (μ.tilted (θ * X ·)) (μ.tilted (θ' * X ·))).toReal := ENNReal.toReal_nonneg
  linarith

/-- **Conditional KL chain-rule Bregman identity (`ℝ≥0∞` integral form)**
(`sections/glm-example.tex:22-31`): for interior natural parameters `θ, θ'`,
`klDiv (glmMeasure Q μ T hT θ) (glmMeasure Q μ T hT θ')` equals the Lebesgue integral of the
pointwise Bregman divergence. -/
theorem glm_klDiv_eq_lintegral_bregman {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 𝒴]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (μ : Measure 𝒴) [SigmaFinite μ] [NeZero μ]
    (T : 𝒴 → 𝒳 → ℝ) (hT : Measurable (Function.uncurry T)) {θ θ' : ℝ}
    (hθ : ∀ x, θ ∈ interior (ProbabilityTheory.integrableExpSet (T · x) μ))
    (hθ' : ∀ x, θ' ∈ interior (ProbabilityTheory.integrableExpSet (T · x) μ)) :
    klDiv (glmMeasure Q μ T hT θ) (glmMeasure Q μ T hT θ') =
      ∫⁻ x, ENNReal.ofReal (ProbabilityTheory.cgf (T · x) μ θ' -
        ProbabilityTheory.cgf (T · x) μ θ -
        deriv (ProbabilityTheory.cgf (T · x) μ) θ * (θ' - θ)) ∂Q := by
  rw [glmMeasure_def, glmMeasure_def,
    TauCeti.klDiv_compProd_right (μ := Q)
      (κ := glmKernel μ T hT θ) (η := glmKernel μ T hT θ')]
  refine lintegral_congr fun x ↦ ?_
  rw [glmKernel_apply, glmKernel_apply, InformationTheory.klDiv_tilted_mul (hθ x) (hθ' x)]
  congr 1
  ring

/-- **Conditional KL chain-rule Bregman identity** (`sections/glm-example.tex:22-31`):
for interior natural parameters `θ, θ'` with `Q`-integrable pointwise Bregman divergence,
`(klDiv (glmMeasure Q μ T hT θ) (glmMeasure Q μ T hT θ')).toReal =
  ∫ x, (cgf (T · x) μ θ' - cgf (T · x) μ θ - deriv (cgf (T · x) μ) θ * (θ' - θ)) ∂Q`. -/
theorem glm_klDiv_eq_bregman {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 𝒴]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (μ : Measure 𝒴) [SigmaFinite μ] [NeZero μ]
    (T : 𝒴 → 𝒳 → ℝ) (hT : Measurable (Function.uncurry T)) {θ θ' : ℝ}
    (hθ : ∀ x, θ ∈ interior (ProbabilityTheory.integrableExpSet (T · x) μ))
    (hθ' : ∀ x, θ' ∈ interior (ProbabilityTheory.integrableExpSet (T · x) μ))
    (hint : Integrable (fun x ↦ ProbabilityTheory.cgf (T · x) μ θ' -
      ProbabilityTheory.cgf (T · x) μ θ -
      deriv (ProbabilityTheory.cgf (T · x) μ) θ * (θ' - θ)) Q) :
    (klDiv (glmMeasure Q μ T hT θ) (glmMeasure Q μ T hT θ')).toReal =
      ∫ x, (ProbabilityTheory.cgf (T · x) μ θ' - ProbabilityTheory.cgf (T · x) μ θ -
        deriv (ProbabilityTheory.cgf (T · x) μ) θ * (θ' - θ)) ∂Q := by
  let breg : 𝒳 → ℝ := fun x ↦
    ProbabilityTheory.cgf (T · x) μ θ' - ProbabilityTheory.cgf (T · x) μ θ -
      deriv (ProbabilityTheory.cgf (T · x) μ) θ * (θ' - θ)
  have hbreg_nn : ∀ x, 0 ≤ breg x := fun x ↦ bregman_cgf_nonneg μ (T · x) (hθ x) (hθ' x)
  rw [glm_klDiv_eq_lintegral_bregman Q μ T hT hθ hθ',
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hbreg_nn),
    ENNReal.toReal_ofReal (integral_nonneg hbreg_nn)]

/-- Finite-divergence `ℝ≥0∞` form of `glm_klDiv_eq_bregman` when the pointwise Bregman divergence
is `Q`-integrable. -/
theorem glm_klDiv_eq_ofReal_bregman {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 𝒴]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (μ : Measure 𝒴) [SigmaFinite μ] [NeZero μ]
    (T : 𝒴 → 𝒳 → ℝ) (hT : Measurable (Function.uncurry T)) {θ θ' : ℝ}
    (hθ : ∀ x, θ ∈ interior (ProbabilityTheory.integrableExpSet (T · x) μ))
    (hθ' : ∀ x, θ' ∈ interior (ProbabilityTheory.integrableExpSet (T · x) μ))
    (hint : Integrable (fun x ↦ ProbabilityTheory.cgf (T · x) μ θ' -
      ProbabilityTheory.cgf (T · x) μ θ -
      deriv (ProbabilityTheory.cgf (T · x) μ) θ * (θ' - θ)) Q) :
    klDiv (glmMeasure Q μ T hT θ) (glmMeasure Q μ T hT θ') =
      ENNReal.ofReal (∫ x, (ProbabilityTheory.cgf (T · x) μ θ' -
        ProbabilityTheory.cgf (T · x) μ θ -
        deriv (ProbabilityTheory.cgf (T · x) μ) θ * (θ' - θ)) ∂Q) := by
  let breg : 𝒳 → ℝ := fun x ↦
    ProbabilityTheory.cgf (T · x) μ θ' - ProbabilityTheory.cgf (T · x) μ θ -
      deriv (ProbabilityTheory.cgf (T · x) μ) θ * (θ' - θ)
  have hbreg_nn : ∀ x, 0 ≤ breg x := fun x ↦ bregman_cgf_nonneg μ (T · x) (hθ x) (hθ' x)
  rw [glmMeasure_def, glmMeasure_def,
    TauCeti.klDiv_compProd_right (μ := Q)
      (κ := glmKernel μ T hT θ) (η := glmKernel μ T hT θ')]
  calc ∫⁻ x, klDiv (glmKernel μ T hT θ x) (glmKernel μ T hT θ' x) ∂Q
      = ∫⁻ x, ENNReal.ofReal (breg x) ∂Q := by
        refine lintegral_congr fun x ↦ ?_
        rw [glmKernel_apply, glmKernel_apply, InformationTheory.klDiv_tilted_mul (hθ x) (hθ' x)]
        congr 1; dsimp [breg]; ring
    _ = ENNReal.ofReal (∫ x, breg x ∂Q) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hbreg_nn)).symm

private lemma cgf_bregman_eq_intervalIntegral {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    (X : 𝒴 → ℝ) {θ₀ r θ₁ θ₂ : ℝ}
    (hdom : ∀ ϑ ∈ Set.Icc θ₀ (θ₀ + r), ϑ ∈ interior (ProbabilityTheory.integrableExpSet X μ))
    (hθ₁ : θ₁ ∈ Set.Icc θ₀ (θ₀ + r)) (hθ₂ : θ₂ ∈ Set.Icc θ₀ (θ₀ + r)) :
    ProbabilityTheory.cgf X μ θ₂ - ProbabilityTheory.cgf X μ θ₁ -
        deriv (ProbabilityTheory.cgf X μ) θ₁ * (θ₂ - θ₁) =
      (θ₁ - θ₂) ^ 2 * ∫ t in (0 : ℝ)..1,
        (1 - t) * iteratedDeriv 2 (ProbabilityTheory.cgf X μ) (θ₁ + t * (θ₂ - θ₁)) := by
  let U : Set ℝ := interior (ProbabilityTheory.integrableExpSet X μ)
  have hψ_an : AnalyticOnNhd ℝ (ProbabilityTheory.cgf X μ) U := ProbabilityTheory.analyticOnNhd_cgf
  have hψ_c3 : ContDiffOn ℝ 3 (ProbabilityTheory.cgf X μ) U :=
    hψ_an.contDiffOn isOpen_interior.uniqueDiffOn
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ₁ + t * (θ₂ - θ₁) ∈ Set.Icc θ₀ (θ₀ + r) := fun t ht ↦
    ⟨by nlinarith [hθ₁.1, hθ₂.1, ht.1, ht.2], by nlinarith [hθ₁.2, hθ₂.2, ht.1, ht.2]⟩
  have hψ_diff_at : ∀ z ∈ U, DifferentiableAt ℝ (ProbabilityTheory.cgf X μ) z := fun z hz ↦
    (hψ_an z hz).differentiableAt
  have hψ'_diff_at : ∀ z ∈ U, DifferentiableAt ℝ (deriv (ProbabilityTheory.cgf X μ)) z := by
    intro z hz
    have hcd2 : ContDiffOn ℝ 2 (deriv (ProbabilityTheory.cgf X μ)) U :=
      hψ_c3.deriv_of_isOpen isOpen_interior (m := 2) (by norm_num)
    exact (hcd2.contDiffAt (isOpen_interior.mem_nhds hz)).differentiableAt (by norm_num)
  have hψ''_cont : ContinuousOn (iteratedDeriv 2 (ProbabilityTheory.cgf X μ)) U := by
    have hrew : iteratedDeriv 2 (ProbabilityTheory.cgf X μ) =
        deriv (deriv (ProbabilityTheory.cgf X μ)) := by
      ext z; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hrew]
    have hcd2 : ContDiffOn ℝ 2 (deriv (ProbabilityTheory.cgf X μ)) U :=
      hψ_c3.deriv_of_isOpen isOpen_interior (m := 2) (by norm_num)
    exact (hcd2.deriv_of_isOpen isOpen_interior (m := 1) (by norm_num)).continuousOn
  let g : ℝ → ℝ := fun t ↦
    ProbabilityTheory.cgf X μ (θ₁ + t * (θ₂ - θ₁)) +
      (1 - t) * (θ₂ - θ₁) * deriv (ProbabilityTheory.cgf X μ) (θ₁ + t * (θ₂ - θ₁))
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt g ((θ₁ - θ₂) ^ 2 *
        ((1 - t) * iteratedDeriv 2 (ProbabilityTheory.cgf X μ) (θ₁ + t * (θ₂ - θ₁)))) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hz_mem : θ₁ + t * (θ₂ - θ₁) ∈ U := hdom _ (hseg t ht)
    have harg : HasDerivAt (fun s : ℝ ↦ θ₁ + s * (θ₂ - θ₁)) (θ₂ - θ₁) t := by
      simpa using ((hasDerivAt_id t).mul_const (θ₂ - θ₁)).const_add θ₁
    have h1 : HasDerivAt (fun s : ℝ ↦ ProbabilityTheory.cgf X μ (θ₁ + s * (θ₂ - θ₁)))
        (deriv (ProbabilityTheory.cgf X μ) (θ₁ + t * (θ₂ - θ₁)) * (θ₂ - θ₁)) t := by
      change HasDerivAt ((ProbabilityTheory.cgf X μ) ∘ fun s : ℝ ↦ θ₁ + s * (θ₂ - θ₁)) _ t
      exact (hψ_diff_at _ hz_mem).hasDerivAt.comp t harg
    have h2a : HasDerivAt (fun s : ℝ ↦ (1 - s) * (θ₂ - θ₁)) (-(θ₂ - θ₁)) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).mul_const (θ₂ - θ₁)
    have h2b : HasDerivAt (fun s : ℝ ↦ deriv (ProbabilityTheory.cgf X μ) (θ₁ + s * (θ₂ - θ₁)))
        (deriv (deriv (ProbabilityTheory.cgf X μ)) (θ₁ + t * (θ₂ - θ₁)) * (θ₂ - θ₁)) t := by
      change HasDerivAt ((deriv (ProbabilityTheory.cgf X μ)) ∘
        fun s : ℝ ↦ θ₁ + s * (θ₂ - θ₁)) _ t
      exact (hψ'_diff_at _ hz_mem).hasDerivAt.comp t harg
    have h2nd : iteratedDeriv 2 (ProbabilityTheory.cgf X μ) (θ₁ + t * (θ₂ - θ₁)) =
        deriv (deriv (ProbabilityTheory.cgf X μ)) (θ₁ + t * (θ₂ - θ₁)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    convert h1.add (h2a.mul h2b) using 1
    rw [h2nd]
    ring
  have hcont_int : ContinuousOn
      (fun t : ℝ ↦ (θ₁ - θ₂) ^ 2 *
        ((1 - t) * iteratedDeriv 2 (ProbabilityTheory.cgf X μ) (θ₁ + t * (θ₂ - θ₁))))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).mul ?_)
    exact hψ''_cont.comp
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      (fun t ht ↦ hdom _ (hseg t ht))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) hg_deriv
    hcont_int.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  dsimp [g] at hftc
  simp only [zero_mul, add_zero, sub_zero, one_mul, sub_self, add_sub_cancel] at hftc
  linarith

/-- **Local quadratic KL upper bound via cumulant second derivatives**
(`sections/glm-example.tex:38-44`): when `iteratedDeriv 2 (cgf (T · x) μ) ϑ ≤ M x` uniformly for
`ϑ ∈ Set.Icc θ₀ (θ₀ + r)` with `Integrable M Q`, the joint KL divergence satisfies
`klDiv (glmMeasure Q μ T hT θ₁) (glmMeasure Q μ T hT θ₂) ≤
  ENNReal.ofReal (((1 / 2 : ℝ) * ∫ x, M x ∂Q) * (θ₁ - θ₂) ^ 2)`. -/
theorem glm_klDiv_le_of_iteratedDeriv_two_le {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 𝒴]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (μ : Measure 𝒴) [SigmaFinite μ] [NeZero μ]
    (T : 𝒴 → 𝒳 → ℝ) (hT : Measurable (Function.uncurry T))
    {θ₀ r : ℝ} {M : 𝒳 → ℝ}
    (hdom : ∀ ϑ ∈ Set.Icc θ₀ (θ₀ + r), ∀ x,
      ϑ ∈ interior (ProbabilityTheory.integrableExpSet (T · x) μ))
    (hM_int : Integrable M Q)
    (hM_bound : ∀ ϑ ∈ Set.Icc θ₀ (θ₀ + r), ∀ x,
      iteratedDeriv 2 (ProbabilityTheory.cgf (T · x) μ) ϑ ≤ M x)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Set.Icc θ₀ (θ₀ + r)) (hθ₂ : θ₂ ∈ Set.Icc θ₀ (θ₀ + r)) :
    klDiv (glmMeasure Q μ T hT θ₁) (glmMeasure Q μ T hT θ₂) ≤
      ENNReal.ofReal (((1 / 2 : ℝ) * ∫ x, M x ∂Q) * (θ₁ - θ₂) ^ 2) := by
  let breg : 𝒳 → ℝ := fun x ↦
    ProbabilityTheory.cgf (T · x) μ θ₂ - ProbabilityTheory.cgf (T · x) μ θ₁ -
      deriv (ProbabilityTheory.cgf (T · x) μ) θ₁ * (θ₂ - θ₁)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ₁ + t * (θ₂ - θ₁) ∈ Set.Icc θ₀ (θ₀ + r) := fun t ht ↦
    ⟨by nlinarith [hθ₁.1, hθ₂.1, ht.1, ht.2], by nlinarith [hθ₁.2, hθ₂.2, ht.1, ht.2]⟩
  have hbreg_nn : ∀ x, 0 ≤ breg x := fun x ↦
    bregman_cgf_nonneg μ (T · x) (hdom θ₁ hθ₁ x) (hdom θ₂ hθ₂ x)
  have hbreg_le : ∀ x, breg x ≤ ((1 / 2 : ℝ) * (θ₁ - θ₂) ^ 2) * M x := by
    intro x
    rw [show breg x = ProbabilityTheory.cgf (T · x) μ θ₂ - ProbabilityTheory.cgf (T · x) μ θ₁ -
        deriv (ProbabilityTheory.cgf (T · x) μ) θ₁ * (θ₂ - θ₁) from rfl,
      cgf_bregman_eq_intervalIntegral μ (T · x) (fun ϑ hϑ ↦ hdom ϑ hϑ x) hθ₁ hθ₂]
    have hψ_an : AnalyticOnNhd ℝ (ProbabilityTheory.cgf (T · x) μ)
        (interior (ProbabilityTheory.integrableExpSet (T · x) μ)) :=
      ProbabilityTheory.analyticOnNhd_cgf
    have hψ''_cont : ContinuousOn (iteratedDeriv 2 (ProbabilityTheory.cgf (T · x) μ))
        (interior (ProbabilityTheory.integrableExpSet (T · x) μ)) := by
      have hrew : iteratedDeriv 2 (ProbabilityTheory.cgf (T · x) μ) =
          deriv (deriv (ProbabilityTheory.cgf (T · x) μ)) := by
        ext z; rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [hrew]
      have hψ_c3 : ContDiffOn ℝ 3 (ProbabilityTheory.cgf (T · x) μ)
          (interior (ProbabilityTheory.integrableExpSet (T · x) μ)) :=
        hψ_an.contDiffOn isOpen_interior.uniqueDiffOn
      have hcd2 : ContDiffOn ℝ 2 (deriv (ProbabilityTheory.cgf (T · x) μ))
          (interior (ProbabilityTheory.integrableExpSet (T · x) μ)) :=
        hψ_c3.deriv_of_isOpen isOpen_interior (m := 2) (by norm_num)
      exact (hcd2.deriv_of_isOpen isOpen_interior (m := 1) (by norm_num)).continuousOn
    have hint_le : ∫ t in (0 : ℝ)..1,
        (1 - t) * iteratedDeriv 2 (ProbabilityTheory.cgf (T · x) μ) (θ₁ + t * (θ₂ - θ₁)) ≤
        ∫ t in (0 : ℝ)..1, (1 - t) * M x := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t ht ↦ ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        refine (continuousOn_const.sub continuousOn_id).mul ?_
        exact hψ''_cont.comp
          (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
          (fun s hs ↦ hdom _ (hseg s hs) x)
      · exact ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
      · exact mul_le_mul_of_nonneg_left (hM_bound _ (hseg t ht) x) (sub_nonneg.mpr ht.2)
    have hhalf : ∫ t in (0 : ℝ)..1, (1 - t) * M x = (1 / 2 : ℝ) * M x := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ t)
          (intervalIntegrable_const (a := 0) (b := 1))
          (continuous_id.intervalIntegrable 0 1)]
      simp; norm_num
    calc (θ₁ - θ₂) ^ 2 * ∫ t in (0 : ℝ)..1,
          (1 - t) * iteratedDeriv 2 (ProbabilityTheory.cgf (T · x) μ) (θ₁ + t * (θ₂ - θ₁))
        ≤ (θ₁ - θ₂) ^ 2 * ((1 / 2 : ℝ) * M x) :=
          mul_le_mul_of_nonneg_left (hint_le.trans_eq hhalf) (sq_nonneg _)
      _ = ((1 / 2 : ℝ) * (θ₁ - θ₂) ^ 2) * M x := by ring
  have hbreg_meas : Measurable breg := by
    have hc2 : Measurable (fun x : 𝒳 ↦ ProbabilityTheory.cgf (T · x) μ θ₂) :=
      (measurable_cgf_glm μ hT).comp (measurable_const.prodMk measurable_id)
    have hc1 : Measurable (fun x : 𝒳 ↦ ProbabilityTheory.cgf (T · x) μ θ₁) :=
      (measurable_cgf_glm μ hT).comp (measurable_const.prodMk measurable_id)
    exact (hc2.sub hc1).sub
      ((measurable_deriv_cgf_glm_at μ hT θ₁ (fun x ↦ hdom θ₁ hθ₁ x)).mul measurable_const)
  have hbreg_int : Integrable breg Q := by
    refine (hM_int.const_mul ((1 / 2 : ℝ) * (θ₁ - θ₂) ^ 2)).mono'
      hbreg_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hbreg_nn x)]
    exact hbreg_le x
  rw [glm_klDiv_eq_ofReal_bregman Q μ T hT
    (fun x ↦ hdom θ₁ hθ₁ x) (fun x ↦ hdom θ₂ hθ₂ x) hbreg_int]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∫ x, breg x ∂Q
      ≤ ∫ x, ((1 / 2 : ℝ) * (θ₁ - θ₂) ^ 2) * M x ∂Q :=
        integral_mono hbreg_int (hM_int.const_mul _) hbreg_le
    _ = ((1 / 2 : ℝ) * ∫ x, M x ∂Q) * (θ₁ - θ₂) ^ 2 := by
        rw [integral_const_mul]; ring

/-- **Time-uniform lower bound for one-parameter generalized linear models** under a local
conditional variance envelope `Var_{P_{ϑ, x}}(T(Y, x)) ≤ M(x)` (`sections/glm-example.tex:43-58`).
Every `(α, t)` time-uniform estimator satisfies
`t n ≥ (1 / 6) √((1 - α) log log n / ((∫ x, M x ∂Q) * n))` infinitely often. -/
theorem glm_lower_bound {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 𝒴]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (μ : Measure 𝒴) [SigmaFinite μ] [NeZero μ]
    (T : 𝒴 → 𝒳 → ℝ) (hT : Measurable (Function.uncurry T))
    {θ_fn : Measure (𝒳 × 𝒴) → ℝ} {model : Set (Measure (𝒳 × 𝒴))} {Θ : Set ℝ}
    {θ₀ r α : ℝ} {M : 𝒳 → ℝ} {t : ℕ → ℝ} {θHat : (n : ℕ) → (Fin n → 𝒳 × 𝒴) → ℝ}
    (hsub : Set.Icc θ₀ (θ₀ + r) ⊆ Θ)
    (hr : 0 < r)
    (hdom : ∀ ϑ ∈ Θ, ∀ x, ϑ ∈ interior (ProbabilityTheory.integrableExpSet (T · x) μ))
    (hP_mem : ∀ ϑ ∈ Θ, glmMeasure Q μ T hT ϑ ∈ model)
    (hθ_id : ∀ ϑ ∈ Θ, θ_fn (glmMeasure Q μ T hT ϑ) = ϑ)
    (hM_int : Integrable M Q)
    (hM_pos : 0 < ∫ x, M x ∂Q)
    (hM_bound : ∀ ϑ ∈ Set.Icc θ₀ (θ₀ + r), ∀ x,
      ProbabilityTheory.variance (T · x) (μ.tilted (ϑ * T · x)) ≤ M x)
    (hα1 : α < 1)
    (hest : IsTimeUniformEstimator model θ_fn α t θHat) :
    ∃ᶠ n : ℕ in Filter.atTop,
      (1 / 6 : ℝ) *
        Real.sqrt ((1 - α) * Real.log (Real.log (n : ℝ)) / ((∫ x, M x ∂Q) * (n : ℝ))) ≤ t n := by
  have hkl : ∀ θ₁ ∈ Set.Icc θ₀ (θ₀ + r), ∀ θ₂ ∈ Set.Icc θ₀ (θ₀ + r),
      klDiv (glmMeasure Q μ T hT θ₁) (glmMeasure Q μ T hT θ₂) ≤
        ENNReal.ofReal (((1 / 2 : ℝ) * ∫ x, M x ∂Q) * (θ₁ - θ₂) ^ 2) := by
    intro θ₁ hθ₁ θ₂ hθ₂
    refine glm_klDiv_le_of_iteratedDeriv_two_le Q μ T hT (fun ϑ hϑ x ↦ hdom ϑ (hsub hϑ) x)
      hM_int (fun ϑ hϑ x ↦ ?_) hθ₁ hθ₂
    rw [← ProbabilityTheory.variance_tilted_mul (hdom ϑ (hsub hϑ) x)]
    exact hM_bound ϑ hϑ x
  have hM_half : 0 < (1 / 2 : ℝ) * ∫ x, M x ∂Q := by positivity
  refine (cantor_recipe_lower_bound hsub hr hP_mem
    (fun ϑ hϑ ↦ isProbabilityMeasure_glmMeasure Q μ T hT (hdom ϑ hϑ))
    hθ_id (measurable_glmMeasure Q μ T hT) hM_half hα1 hkl hest).mono ?_
  intro n hn
  have h1α : 0 ≤ 1 - α := (sub_pos.mpr hα1).le
  have hsq1 : Real.sqrt ((1 - α) / ∫ x, M x ∂Q) ^ 2 = (1 - α) / ∫ x, M x ∂Q :=
    Real.sq_sqrt (by positivity)
  refine le_trans ?_ hn
  rw [show (1 - α) * Real.log (Real.log (n : ℝ)) / ((∫ x, M x ∂Q) * (n : ℝ)) =
      ((1 - α) / ∫ x, M x ∂Q) * (Real.log (Real.log (n : ℝ)) / (n : ℝ)) by ring,
    Real.sqrt_mul (by positivity), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_of_sq_le_sq ?_ (by positivity)) (Real.sqrt_nonneg _)
  rw [mul_pow, hsq1, Real.sq_sqrt (div_nonneg h1α (by positivity))]
  field_simp [hM_pos.ne']
  norm_num

private lemma measurable_variance_tilted_glm_on {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) [SigmaFinite μ] {T : 𝒴 → 𝒳 → ℝ}
    (hT : Measurable (Function.uncurry T)) {θ₀ r : ℝ}
    (hdom : ∀ ϑ ∈ Set.Icc θ₀ (θ₀ + r), ∀ x,
      ϑ ∈ interior (ProbabilityTheory.integrableExpSet (T · x) μ)) :
    Measurable (fun p : ℝ × 𝒳 ↦
      if p.1 ∈ Set.Icc θ₀ (θ₀ + r) then
        ProbabilityTheory.variance (T · p.2) (μ.tilted (p.1 * T · p.2))
      else 0) := by
  have hcgf_meas := measurable_cgf_glm μ hT
  have hS_meas : MeasurableSet {p : ℝ × 𝒳 | p.1 ∈ Set.Icc θ₀ (θ₀ + r)} :=
    measurable_fst measurableSet_Icc
  have hderiv_meas : Measurable (fun p : ℝ × 𝒳 ↦
      if p.1 ∈ Set.Icc θ₀ (θ₀ + r) then
        deriv (ProbabilityTheory.cgf (T · p.2) μ) p.1
      else 0) := by
    have hint_d : Measurable (fun p : ℝ × 𝒳 ↦
        ∫ y, Real.exp (p.1 * T y p.2 - ProbabilityTheory.cgf (T · p.2) μ p.1) * T y p.2 ∂μ) := by
      have h1 : Measurable (fun q : (ℝ × 𝒳) × 𝒴 ↦
          Real.exp (q.1.1 * T q.2 q.1.2 - ProbabilityTheory.cgf (T · q.1.2) μ q.1.1) *
            T q.2 q.1.2) :=
        (Real.measurable_exp.comp
          ((measurable_fst.fst.mul (hT.comp (measurable_snd.prodMk measurable_fst.snd))).sub
            (hcgf_meas.comp measurable_fst))).mul
          (hT.comp (measurable_snd.prodMk measurable_fst.snd))
      exact h1.stronglyMeasurable.integral_prod_right'.measurable
    convert hint_d.indicator hS_meas using 1
    ext p
    simp only [Set.indicator, Set.mem_ofPred_eq]
    split_ifs with hp
    · rw [← ProbabilityTheory.integral_tilted_mul_self (hdom p.1 hp p.2),
        ProbabilityTheory.integral_tilted_mul_eq_cgf _ (interior_subset (hdom p.1 hp p.2))]
      simp [smul_eq_mul]
    · rfl
  have hint_v : Measurable (fun p : ℝ × 𝒳 ↦
      ∫ y, Real.exp (p.1 * T y p.2 - ProbabilityTheory.cgf (T · p.2) μ p.1) *
        (T y p.2 - (if p.1 ∈ Set.Icc θ₀ (θ₀ + r) then
          deriv (ProbabilityTheory.cgf (T · p.2) μ) p.1 else 0)) ^ 2 ∂μ) := by
    have hT_arg : Measurable (fun q : (ℝ × 𝒳) × 𝒴 ↦ T q.2 q.1.2) :=
      hT.comp (measurable_snd.prodMk measurable_fst.snd)
    have hexp : Measurable (fun q : (ℝ × 𝒳) × 𝒴 ↦
        Real.exp (q.1.1 * T q.2 q.1.2 - ProbabilityTheory.cgf (T · q.1.2) μ q.1.1)) :=
      Real.measurable_exp.comp
        ((measurable_fst.fst.mul hT_arg).sub (hcgf_meas.comp measurable_fst))
    have hsq : Measurable (fun q : (ℝ × 𝒳) × 𝒴 ↦
        (T q.2 q.1.2 - (if q.1.1 ∈ Set.Icc θ₀ (θ₀ + r) then
          deriv (ProbabilityTheory.cgf (T · q.1.2) μ) q.1.1 else 0)) ^ 2) :=
      (hT_arg.sub (hderiv_meas.comp measurable_fst)).pow_const 2
    exact (hexp.mul hsq).stronglyMeasurable.integral_prod_right'.measurable
  convert hint_v.indicator hS_meas using 1
  ext p
  simp only [Set.indicator, Set.mem_ofPred_eq]
  split_ifs with hp
  · have hhp := hdom p.1 hp p.2
    rw [ProbabilityTheory.variance_eq_integral
        (ProbabilityTheory.memLp_tilted_mul hhp 1).aemeasurable,
      ProbabilityTheory.integral_tilted_mul_self hhp,
      ProbabilityTheory.integral_tilted_mul_eq_cgf _ (interior_subset hhp)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
  · rfl

/-- **Corollary (`sections/glm-example.tex:47-58`)**: assume the expected conditional variance
`M_θ ϑ := ∫ x, ProbabilityTheory.variance (T · x) (μ.tilted (ϑ * T · x)) ∂Q` is continuous at `θ₀`
and finite (`Integrable`) in a neighborhood `Θ` of `θ₀`, with `0 < M_θ θ₀`. Extracting `r > 0`
where `M_θ ϑ ≤ 2 * M_θ θ₀` on `Set.Icc θ₀ (θ₀ + r)`, every `(α, t)` time-uniform estimator satisfies
`t n ≥ (1 / 6) √((1 - α) log log n / (2 * M_θ θ₀ * n))` infinitely often. -/
theorem glm_continuous_variance_lower_bound {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 𝒴]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (μ : Measure 𝒴) [SigmaFinite μ] [NeZero μ]
    (T : 𝒴 → 𝒳 → ℝ) (hT : Measurable (Function.uncurry T))
    {θ_fn : Measure (𝒳 × 𝒴) → ℝ} {model : Set (Measure (𝒳 × 𝒴))} {Θ : Set ℝ}
    {θ₀ α : ℝ} {t : ℕ → ℝ} {θHat : (n : ℕ) → (Fin n → 𝒳 × 𝒴) → ℝ}
    (hθ₀ : Θ ∈ 𝓝 θ₀)
    (hdom : ∀ ϑ ∈ Θ, ∀ x, ϑ ∈ interior (ProbabilityTheory.integrableExpSet (T · x) μ))
    (hP_mem : ∀ ϑ ∈ Θ, glmMeasure Q μ T hT ϑ ∈ model)
    (hθ_id : ∀ ϑ ∈ Θ, θ_fn (glmMeasure Q μ T hT ϑ) = ϑ)
    (hvar_int : ∀ ϑ ∈ Θ,
      Integrable (fun x ↦ ProbabilityTheory.variance (T · x) (μ.tilted (ϑ * T · x))) Q)
    (hcont : ContinuousAt
      (fun ϑ ↦ ∫ x, ProbabilityTheory.variance (T · x) (μ.tilted (ϑ * T · x)) ∂Q) θ₀)
    (hpos : 0 < ∫ x, ProbabilityTheory.variance (T · x) (μ.tilted (θ₀ * T · x)) ∂Q)
    (hα1 : α < 1)
    (hest : IsTimeUniformEstimator model θ_fn α t θHat) :
    ∃ᶠ n : ℕ in Filter.atTop,
      (1 / 6 : ℝ) *
        Real.sqrt ((1 - α) * Real.log (Real.log (n : ℝ)) /
          (2 * (∫ x, ProbabilityTheory.variance (T · x) (μ.tilted (θ₀ * T · x)) ∂Q) * (n : ℝ))) ≤
        t n := by
  let M_θ : ℝ → ℝ := fun ϑ ↦ ∫ x, ProbabilityTheory.variance (T · x) (μ.tilted (ϑ * T · x)) ∂Q
  have hev := hcont.eventually (Iio_mem_nhds (by linarith : M_θ θ₀ < 2 * M_θ θ₀))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r₁, hr₁, hr₁_bound⟩ := hev
  rw [Metric.mem_nhds_iff] at hθ₀
  obtain ⟨r₂, hr₂, hr₂_ball⟩ := hθ₀
  let r : ℝ := min r₁ r₂ / 2
  have hr : 0 < r := by positivity
  have hr_lt_r₁ : r < r₁ := by
    have : min r₁ r₂ ≤ r₁ := min_le_left _ _
    dsimp [r]; linarith
  have hr_lt_r₂ : r < r₂ := by
    have : min r₁ r₂ ≤ r₂ := min_le_right _ _
    dsimp [r]; linarith
  have hsub : Set.Icc θ₀ (θ₀ + r) ⊆ Θ := fun ϑ hϑ ↦ hr₂_ball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hϑ.1)]
    linarith [hϑ.2])
  have hM_le : ∀ ϑ ∈ Set.Icc θ₀ (θ₀ + r), M_θ ϑ ≤ 2 * M_θ θ₀ := by
    intro ϑ hϑ
    have hball : ϑ ∈ Metric.ball θ₀ r₁ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hϑ.1)]
      linarith [hϑ.2]
    exact (hr₁_bound hball).le
  have hvar_meas := measurable_variance_tilted_glm_on μ hT (fun ϑ hϑ x ↦ hdom ϑ (hsub hϑ) x)
  have hkl : ∀ θ₁ ∈ Set.Icc θ₀ (θ₀ + r), ∀ θ₂ ∈ Set.Icc θ₀ (θ₀ + r),
      klDiv (glmMeasure Q μ T hT θ₁) (glmMeasure Q μ T hT θ₂) ≤
        ENNReal.ofReal (((1 / 2 : ℝ) * (2 * M_θ θ₀)) * (θ₁ - θ₂) ^ 2) := by
    intro θ₁ hθ₁ θ₂ hθ₂
    let breg : 𝒳 → ℝ := fun x ↦
      ProbabilityTheory.cgf (T · x) μ θ₂ - ProbabilityTheory.cgf (T · x) μ θ₁ -
        deriv (ProbabilityTheory.cgf (T · x) μ) θ₁ * (θ₂ - θ₁)
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ₁ + t * (θ₂ - θ₁) ∈ Set.Icc θ₀ (θ₀ + r) := fun t ht ↦
      ⟨by nlinarith [hθ₁.1, hθ₂.1, ht.1, ht.2], by nlinarith [hθ₁.2, hθ₂.2, ht.1, ht.2]⟩
    let F : ℝ × 𝒳 → ℝ := fun p ↦
      (1 - p.1) *
        (if θ₁ + p.1 * (θ₂ - θ₁) ∈ Set.Icc θ₀ (θ₀ + r) then
          ProbabilityTheory.variance (T · p.2) (μ.tilted ((θ₁ + p.1 * (θ₂ - θ₁)) * T · p.2))
        else 0)
    have hF_meas : Measurable F := by
      have harg : Measurable (fun p : ℝ × 𝒳 ↦ (θ₁ + p.1 * (θ₂ - θ₁), p.2)) :=
        (measurable_const.add (measurable_fst.mul measurable_const)).prodMk measurable_snd
      exact (measurable_const.sub measurable_fst).mul (hvar_meas.comp harg)
    have hF_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : 𝒳,
        F (t, x) = (1 - t) *
          iteratedDeriv 2 (ProbabilityTheory.cgf (T · x) μ) (θ₁ + t * (θ₂ - θ₁)) := by
      intro t ht x
      dsimp [F]
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd (hseg t ht) h'),
        ProbabilityTheory.variance_tilted_mul (hdom _ (hsub (hseg t ht)) x)]
    have hF_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : 𝒳, 0 ≤ F (t, x) := by
      intro t ht x
      dsimp [F]
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd (hseg t ht) h')]
      exact mul_nonneg (sub_nonneg.mpr ht.2) (ProbabilityTheory.variance_nonneg _ _)
    let μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    have hF_int_t : ∀ x : 𝒳, Integrable (fun t : ℝ ↦ F (t, x)) μI := by
      intro x
      have hψ_c3 : ContDiffOn ℝ 3 (ProbabilityTheory.cgf (T · x) μ)
          (interior (ProbabilityTheory.integrableExpSet (T · x) μ)) :=
        ProbabilityTheory.analyticOnNhd_cgf.contDiffOn isOpen_interior.uniqueDiffOn
      have hψ''_cont : ContinuousOn (iteratedDeriv 2 (ProbabilityTheory.cgf (T · x) μ))
          (interior (ProbabilityTheory.integrableExpSet (T · x) μ)) := by
        have hrew : iteratedDeriv 2 (ProbabilityTheory.cgf (T · x) μ) =
            deriv (deriv (ProbabilityTheory.cgf (T · x) μ)) := by
          ext z; rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [hrew]
        have hcd2 : ContDiffOn ℝ 2 (deriv (ProbabilityTheory.cgf (T · x) μ))
            (interior (ProbabilityTheory.integrableExpSet (T · x) μ)) :=
          hψ_c3.deriv_of_isOpen isOpen_interior (m := 2) (by norm_num)
        exact (hcd2.deriv_of_isOpen isOpen_interior (m := 1) (by norm_num)).continuousOn
      have hcont_rhs : ContinuousOn
          (fun t : ℝ ↦ (1 - t) *
            iteratedDeriv 2 (ProbabilityTheory.cgf (T · x) μ) (θ₁ + t * (θ₂ - θ₁)))
          (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine (continuousOn_const.sub continuousOn_id).mul ?_
        exact hψ''_cont.comp
          (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
          (fun t ht ↦ hdom _ (hsub (hseg t ht)) x)
      have hint_Ioc : IntegrableOn
          (fun t : ℝ ↦ (1 - t) *
            iteratedDeriv 2 (ProbabilityTheory.cgf (T · x) μ) (θ₁ + t * (θ₂ - θ₁)))
          (Set.Ioc 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hcont_rhs.intervalIntegrable
      refine hint_Ioc.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
      exact (hF_eq t (Set.Ioc_subset_Icc_self ht) x).symm
    have hchain : klDiv (glmMeasure Q μ T hT θ₁) (glmMeasure Q μ T hT θ₂) =
        ∫⁻ x, ENNReal.ofReal (breg x) ∂Q := by
      rw [glmMeasure_def, glmMeasure_def,
        TauCeti.klDiv_compProd_right (μ := Q)
          (κ := glmKernel μ T hT θ₁) (η := glmKernel μ T hT θ₂)]
      refine lintegral_congr fun x ↦ ?_
      rw [glmKernel_apply, glmKernel_apply,
        InformationTheory.klDiv_tilted_mul (hdom θ₁ (hsub hθ₁) x) (hdom θ₂ (hsub hθ₂) x)]
      congr 1; dsimp [breg]; ring
    have hbreg_ofReal : ∀ x : 𝒳,
        ENNReal.ofReal (breg x) =
          ENNReal.ofReal ((θ₁ - θ₂) ^ 2) * ∫⁻ t, ENNReal.ofReal (F (t, x)) ∂μI := by
      intro x
      have hbreg_eq : breg x = (θ₁ - θ₂) ^ 2 * ∫ t in (0 : ℝ)..1, F (t, x) := by
        rw [show breg x = ProbabilityTheory.cgf (T · x) μ θ₂ - ProbabilityTheory.cgf (T · x) μ θ₁ -
            deriv (ProbabilityTheory.cgf (T · x) μ) θ₁ * (θ₂ - θ₁) from rfl,
          cgf_bregman_eq_intervalIntegral μ (T · x) (fun ϑ hϑ ↦ hdom ϑ (hsub hϑ) x) hθ₁ hθ₂]
        congr 1
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        exact (hF_eq t ht x).symm
      rw [hbreg_eq, ENNReal.ofReal_mul (sq_nonneg _),
        intervalIntegral.integral_of_le zero_le_one,
        ofReal_integral_eq_lintegral_ofReal (hF_int_t x)
          (ae_restrict_of_forall_mem measurableSet_Ioc
            fun t ht ↦ hF_nonneg t (Set.Ioc_subset_Icc_self ht) x)]
    have hswap : ∫⁻ x, (∫⁻ t, ENNReal.ofReal (F (t, x)) ∂μI) ∂Q =
        ∫⁻ t, (∫⁻ x, ENNReal.ofReal (F (t, x)) ∂Q) ∂μI :=
      (lintegral_lintegral_swap (f := fun t x ↦ ENNReal.ofReal (F (t, x)))
        (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable).symm
    have hinner_le : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        ∫⁻ x, ENNReal.ofReal (F (t, x)) ∂Q ≤ ENNReal.ofReal ((1 - t) * (2 * M_θ θ₀)) := by
      intro t ht
      have ht_icc := Set.Ioc_subset_Icc_self ht
      have hpt : (fun x ↦ F (t, x)) =
          fun x ↦ (1 - t) * ProbabilityTheory.variance (T · x)
            (μ.tilted ((θ₁ + t * (θ₂ - θ₁)) * T · x)) := funext fun x ↦ by
        dsimp [F]
        rw [ite_eq_left_iff.mpr (fun h' ↦ absurd (hseg t ht_icc) h')]
      have hFx_int : Integrable (fun x ↦ F (t, x)) Q := by
        rw [hpt]
        exact (hvar_int _ (hsub (hseg t ht_icc))).const_mul (1 - t)
      rw [← ofReal_integral_eq_lintegral_ofReal hFx_int
        (ae_of_all _ fun x ↦ hF_nonneg t ht_icc x), hpt, integral_const_mul]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hM_le _ (hseg t ht_icc)) (sub_nonneg.mpr ht_icc.2))
    have houter_le : ∫⁻ t, (∫⁻ x, ENNReal.ofReal (F (t, x)) ∂Q) ∂μI ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * (2 * M_θ θ₀)) := by
      have hle_lint :=
        lintegral_mono_ae (ae_restrict_of_forall_mem (μ := volume) measurableSet_Ioc hinner_le)
      have hconst_int : Integrable (fun t : ℝ ↦ (1 - t) * (2 * M_θ θ₀)) μI :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
      have hlin : ∫⁻ t, ENNReal.ofReal ((1 - t) * (2 * M_θ θ₀)) ∂μI =
          ENNReal.ofReal ((1 / 2 : ℝ) * (2 * M_θ θ₀)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hconst_int
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
            mul_nonneg (sub_nonneg.mpr ht.2) (by linarith)),
          ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ t)
            (intervalIntegrable_const (a := 0) (b := 1))
            (continuous_id.intervalIntegrable 0 1)]
        simp; ring_nf
      exact hle_lint.trans_eq hlin
    calc klDiv (glmMeasure Q μ T hT θ₁) (glmMeasure Q μ T hT θ₂)
        = ∫⁻ x, ENNReal.ofReal (breg x) ∂Q := hchain
      _ = ∫⁻ x, ENNReal.ofReal ((θ₁ - θ₂) ^ 2) * ∫⁻ t, ENNReal.ofReal (F (t, x)) ∂μI ∂Q :=
          lintegral_congr hbreg_ofReal
      _ = ENNReal.ofReal ((θ₁ - θ₂) ^ 2) * ∫⁻ x, (∫⁻ t, ENNReal.ofReal (F (t, x)) ∂μI) ∂Q :=
          lintegral_const_mul _
            ((ENNReal.measurable_ofReal.comp (hF_meas.comp measurable_swap)).lintegral_prod_right')
      _ = ENNReal.ofReal ((θ₁ - θ₂) ^ 2) * ∫⁻ t, (∫⁻ x, ENNReal.ofReal (F (t, x)) ∂Q) ∂μI := by
          rw [hswap]
      _ ≤ ENNReal.ofReal ((θ₁ - θ₂) ^ 2) * ENNReal.ofReal ((1 / 2 : ℝ) * (2 * M_θ θ₀)) :=
          mul_le_mul_right houter_le _
      _ = ENNReal.ofReal (((1 / 2 : ℝ) * (2 * M_θ θ₀)) * (θ₁ - θ₂) ^ 2) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  exact cantor_recipe_lower_bound_sharp hsub hr hP_mem
    (fun ϑ hϑ ↦ isProbabilityMeasure_glmMeasure Q μ T hT (hdom ϑ hϑ))
    hθ_id (measurable_glmMeasure Q μ T hT) (by positivity) hα1
    (by
      intro θ₁ hθ₁ θ₂ hθ₂
      convert hkl θ₁ hθ₁ θ₂ hθ₂ using 2
      ring)
    hest

end GeneralizedLinearModel

section LogisticRegression

/-- Sufficient statistic `T(y, x) = y * x` with `y ∈ {-1, 1}` encoded via `Bool` (`true ↦ 1`,
`false ↦ -1`) for binary logistic regression (Example 4, `sections/glm-example.tex:125`).
-/
def logisticStat (y : Bool) (x : ℝ) : ℝ :=
  (if y then (1 : ℝ) else -1) * x

lemma logisticStat_def (y : Bool) (x : ℝ) :
    logisticStat y x = (if y then (1 : ℝ) else -1) * x := by
  rfl

@[simp]
theorem logisticStat_apply (y : Bool) (x : ℝ) :
    logisticStat y x = (if y then (1 : ℝ) else -1) * x := by
  rfl

/-- Joint Borel measurability of `Function.uncurry logisticStat` on `Bool × ℝ`. -/
theorem measurable_uncurry_logisticStat : Measurable (Function.uncurry logisticStat) := by
  have h1 : Measurable (fun y : Bool ↦ if y then (1 : ℝ) else -1) := measurable_of_finite _
  exact (h1.comp measurable_fst).mul measurable_snd

/-- Every natural parameter `θ : ℝ` lies in the interior of the exponential-integrability domain of
`logisticStat · x` under counting measure on `Bool`. -/
theorem integrableExpSet_logisticStat (x : ℝ) :
    ProbabilityTheory.integrableExpSet (logisticStat · x) Measure.count = Set.univ := by
  ext θ
  simp only [ProbabilityTheory.integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact Integrable.of_finite

/-- Log-partition function `A(θ | x) = log(e^{-xθ} + e^{xθ})` of binary logistic regression
(`sections/glm-example.tex:127`). -/
theorem cgf_logisticStat (x θ : ℝ) :
    ProbabilityTheory.cgf (logisticStat · x) Measure.count θ =
      Real.log (Real.exp (-x * θ) + Real.exp (x * θ)) := by
  rw [ProbabilityTheory.cgf, ProbabilityTheory.mgf,
    MeasureTheory.integral_count, Fintype.sum_bool]
  simp only [logisticStat_apply, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
  congr 1
  ring_nf

/-- First derivative `A'(θ | x) = x (e^{xθ} - e^{-xθ}) / (e^{-xθ} + e^{xθ})` of the logistic
log-partition function (`sections/glm-example.tex:130-132`). -/
theorem deriv_cgf_logisticStat (x θ : ℝ) :
    deriv (ProbabilityTheory.cgf (logisticStat · x) Measure.count) θ =
      x * (Real.exp (x * θ) - Real.exp (-x * θ)) / (Real.exp (-x * θ) + Real.exp (x * θ)) := by
  have hfun : ProbabilityTheory.cgf (logisticStat · x) Measure.count =
      fun ϑ : ℝ ↦ Real.log (Real.exp (-x * ϑ) + Real.exp (x * ϑ)) :=
    funext fun ϑ ↦ cgf_logisticStat x ϑ
  rw [hfun]
  have hd1 : HasDerivAt (fun ϑ : ℝ ↦ Real.exp (-x * ϑ)) (Real.exp (-x * θ) * (-x)) θ := by
    simpa using (((hasDerivAt_id θ).const_mul (-x)).exp)
  have hd2 : HasDerivAt (fun ϑ : ℝ ↦ Real.exp (x * ϑ)) (Real.exp (x * θ) * x) θ := by
    simpa using (((hasDerivAt_id θ).const_mul x).exp)
  have hden : Real.exp (-x * θ) + Real.exp (x * θ) ≠ 0 := by positivity
  rw [((hd1.fun_add hd2).log hden).deriv]
  ring

/-- Second derivative `A''(θ | x) = x^2 - x^2 (e^{xθ} - e^{-xθ})^2 / (e^{-xθ} + e^{xθ})^2` of
the logistic log-partition function (`sections/glm-example.tex:134-136`). -/
theorem iteratedDeriv_two_cgf_logisticStat (x θ : ℝ) :
    iteratedDeriv 2 (ProbabilityTheory.cgf (logisticStat · x) Measure.count) θ =
      x ^ 2 -
        x ^ 2 * (Real.exp (x * θ) - Real.exp (-x * θ)) ^ 2 /
          (Real.exp (-x * θ) + Real.exp (x * θ)) ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (ProbabilityTheory.cgf (logisticStat · x) Measure.count) =
      fun ϑ : ℝ ↦
        x * (Real.exp (x * ϑ) - Real.exp (-x * ϑ)) / (Real.exp (-x * ϑ) + Real.exp (x * ϑ)) :=
    funext fun ϑ ↦ deriv_cgf_logisticStat x ϑ
  rw [hfun]
  have hnum : HasDerivAt (fun ϑ : ℝ ↦ x * (Real.exp (x * ϑ) - Real.exp (-x * ϑ)))
      (x * (Real.exp (x * θ) * x - Real.exp (-x * θ) * (-x))) θ := by
    have ha : HasDerivAt (fun ϑ : ℝ ↦ Real.exp (x * ϑ)) (Real.exp (x * θ) * x) θ := by
      simpa using (((hasDerivAt_id θ).const_mul x).exp)
    have hb : HasDerivAt (fun ϑ : ℝ ↦ Real.exp (-x * ϑ)) (Real.exp (-x * θ) * (-x)) θ := by
      simpa using (((hasDerivAt_id θ).const_mul (-x)).exp)
    exact (ha.fun_sub hb).const_mul x
  have hden_d : HasDerivAt (fun ϑ : ℝ ↦ Real.exp (-x * ϑ) + Real.exp (x * ϑ))
      (Real.exp (-x * θ) * (-x) + Real.exp (x * θ) * x) θ := by
    have ha : HasDerivAt (fun ϑ : ℝ ↦ Real.exp (-x * ϑ)) (Real.exp (-x * θ) * (-x)) θ := by
      simpa using (((hasDerivAt_id θ).const_mul (-x)).exp)
    have hb : HasDerivAt (fun ϑ : ℝ ↦ Real.exp (x * ϑ)) (Real.exp (x * θ) * x) θ := by
      simpa using (((hasDerivAt_id θ).const_mul x).exp)
    exact ha.fun_add hb
  have hden_ne : Real.exp (-x * θ) + Real.exp (x * θ) ≠ 0 := by positivity
  rw [(hnum.fun_div hden_d hden_ne).deriv]
  field_simp [hden_ne]
  ring

/-- Uniform variance bound `A''(θ | x) ≤ x^2` for binary logistic regression
(`sections/glm-example.tex:136`). -/
theorem iteratedDeriv_two_cgf_logisticStat_le (x θ : ℝ) :
    iteratedDeriv 2 (ProbabilityTheory.cgf (logisticStat · x) Measure.count) θ ≤ x ^ 2 := by
  rw [iteratedDeriv_two_cgf_logisticStat]
  have hnonneg :
      0 ≤ x ^ 2 * (Real.exp (x * θ) - Real.exp (-x * θ)) ^ 2 /
        (Real.exp (-x * θ) + Real.exp (x * θ)) ^ 2 := by
    positivity
  linarith

/-- **Example 4 (Logistic regression, `sections/glm-example.tex:124-143`)**: for binary logistic
regression with covariate distribution `Q` on `ℝ` satisfying `Integrable (fun x : ℝ ↦ x ^ 2) Q`
and `0 < ∫ x : ℝ, x ^ 2 ∂Q`, every `(α, t)` time-uniform estimator satisfies
`t n ≥ (1 / 6) √((1 - α) log log n / ((∫ x : ℝ, x ^ 2 ∂Q) * n))` infinitely often. -/
theorem logistic_regression_lower_bound {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {θ_fn : Measure (ℝ × Bool) → ℝ} {model : Set (Measure (ℝ × Bool))} {Θ : Set ℝ}
    {θ₀ r α : ℝ} {t : ℕ → ℝ} {θHat : (n : ℕ) → (Fin n → ℝ × Bool) → ℝ}
    (hsub : Set.Icc θ₀ (θ₀ + r) ⊆ Θ)
    (hr : 0 < r)
    (hP_mem : ∀ ϑ ∈ Θ,
      glmMeasure Q Measure.count logisticStat measurable_uncurry_logisticStat ϑ ∈ model)
    (hθ_id : ∀ ϑ ∈ Θ,
      θ_fn (glmMeasure Q Measure.count logisticStat measurable_uncurry_logisticStat ϑ) = ϑ)
    (hX2_int : Integrable (fun x : ℝ ↦ x ^ 2) Q)
    (hX2_pos : 0 < ∫ x : ℝ, x ^ 2 ∂Q)
    (hα1 : α < 1)
    (hest : IsTimeUniformEstimator model θ_fn α t θHat) :
    ∃ᶠ n : ℕ in Filter.atTop,
      (1 / 6 : ℝ) *
        Real.sqrt ((1 - α) * Real.log (Real.log (n : ℝ)) / ((∫ x : ℝ, x ^ 2 ∂Q) * (n : ℝ))) ≤
        t n := by
  have hdom : ∀ ϑ ∈ Θ, ∀ x : ℝ,
      ϑ ∈ interior (ProbabilityTheory.integrableExpSet (logisticStat · x) Measure.count) := by
    intro ϑ _ x
    rw [integrableExpSet_logisticStat x, interior_univ]
    exact Set.mem_univ ϑ
  refine glm_lower_bound Q Measure.count logisticStat measurable_uncurry_logisticStat
    hsub hr hdom hP_mem hθ_id hX2_int hX2_pos ?_ hα1 hest
  intro ϑ hϑ x
  rw [ProbabilityTheory.variance_tilted_mul (hdom ϑ (hsub hϑ) x)]
  exact iteratedDeriv_two_cgf_logisticStat_le x ϑ

end LogisticRegression

end Papers.arxiv_2402_08794
