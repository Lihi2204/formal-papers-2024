module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Guille-Escuret, Eugene Ndiaye,
   "Finite Sample Confidence Regions for Linear Regression Parameters Using Arbitrary
   Predictors", arXiv:2401.15254 (v1), https://arxiv.org/abs/2401.15254. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15254.MilpAndBoundedness
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Concrete Noise Models and Conditional Quantile Balance Bounds

This module formalizes concrete noise distributions (symmetric distributions, centered additive
Gaussian noise, multiplicative Gaussian noise, Gaussian outlier mixtures, and nonlinear
sine-perturbed noise) and proves exact conditional quantile-balance bounds in Lean under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2401_15254.condQuantileBalance_ge_half_of_symmetric`,
  `Papers.arxiv_2401_15254.condQuantileBalance_eq_half_of_symmetric`,
  `Papers.arxiv_2401_15254.gaussianReal_zero_map_neg`,
  `Papers.arxiv_2401_15254.condQuantileBalance_gaussianReal_ge_half`,
  `Papers.arxiv_2401_15254.condQuantileBalance_gaussianReal_eq_half`,
  `Papers.arxiv_2401_15254.scaledGaussianKernel`,
  `Papers.arxiv_2401_15254.noiseQuantileBalance_mul_gaussianReal_ae`,
  `Papers.arxiv_2401_15254.outlierNoiseMeasure`,
  `Papers.arxiv_2401_15254.condQuantileBalance_outlierNoiseMeasure_eq_half`: conditional quantile
  balance bounds for symmetric, additive Gaussian, multiplicative Gaussian, and outlier-mixture
  noise models.
* `Papers.arxiv_2401_15254.nonlinearSineResidual`,
  `Papers.arxiv_2401_15254.nonlinearSineBalanceBound`,
  `Papers.arxiv_2401_15254.nonlinearSineKernel`,
  `Papers.arxiv_2401_15254.nonlinearSineBalanceBound_le_condQuantileBalance`,
  `Papers.arxiv_2401_15254.nonlinearSineBalanceBound_le_half`,
  `Papers.arxiv_2401_15254.nonlinearSineBalanceBound_lt_half`,
  `Papers.arxiv_2401_15254.nonlinearSineBalanceBound_pos`,
  `Papers.arxiv_2401_15254.nonlinearSineResidual_noiseQuantileBalance_ae`: quantile balance
  lower bound, strict `< 1 / 2` upper bound, and strict positivity for the nonlinear sine-perturbed
  regression model.

## Source correspondence

* Symmetric, additive Gaussian, multiplicative Gaussian, and outlier Gaussian mixture noise models
  formalize the linear synthetic noise configurations in Guille-Escuret and Ndiaye
  (`arXiv:2401.15254v1`, Section 6).
* `nonlinearSineResidual`, `nonlinearSineBalanceBound`, and their quantile balance bounds formalize
  the nonlinear sine-perturbed regression model in Section 6 of `arXiv:2401.15254v1`.
-/

@[expose] public section

namespace Papers.arxiv_2401_15254

open Finset MeasureTheory ProbabilityTheory

open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory

attribute [local instance] Classical.propDecidable

/-! ### Symmetric, Gaussian, Multiplicative, and Outlier Noise Models -/

/-- Any probability measure on `ℝ` invariant under negation assigns mass at least `1 / 2` to both
`(-∞, 0]` and `[0, ∞)`. -/
theorem measureReal_Iic_zero_ge_half_of_map_neg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsym : μ.map (fun e => -e) = μ) :
    1 / 2 ≤ μ.real (Set.Iic 0) ∧ 1 / 2 ≤ μ.real (Set.Ici 0) := by
  have hpre : (fun e : ℝ => -e) ⁻¹' Set.Iic 0 = Set.Ici (0 : ℝ) := by
    ext e
    simp
  have heq : μ.real (Set.Iic 0) = μ.real (Set.Ici 0) := by
    conv_lhs => rw [← hsym]
    rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Iic, hpre,
      ← measureReal_def]
  have huniv : Set.Iic (0 : ℝ) ∪ Set.Ici (0 : ℝ) = Set.univ :=
    Set.ext fun e => by simp
  have hunion : (1 : ℝ) ≤ μ.real (Set.Iic 0) + μ.real (Set.Ici 0) := by
    calc (1 : ℝ) = μ.real Set.univ := by simp
      _ = μ.real (Set.Iic 0 ∪ Set.Ici 0) := by rw [huniv]
      _ ≤ μ.real (Set.Iic 0) + μ.real (Set.Ici 0) := measureReal_union_le _ _
  exact ⟨by linarith, by linarith⟩

/-- If the fiber `κ x` of a Markov kernel `κ` is invariant under negation, then
`1 / 2 ≤ condQuantileBalance κ x`. -/
theorem condQuantileBalance_ge_half_of_symmetric {α : Type*} [MeasurableSpace α]
    (κ : ProbabilityTheory.Kernel α ℝ) [IsMarkovKernel κ] (x : α)
    (hsym : (κ x).map (fun e => -e) = κ x) :
    1 / 2 ≤ condQuantileBalance κ x := by
  rw [condQuantileBalance_def]
  have h := measureReal_Iic_zero_ge_half_of_map_neg (κ x) hsym
  exact le_min h.1 h.2

/-- If the fiber `κ x` of a Markov kernel `κ` is invariant under negation and gives zero mass to
`{0}`, then `condQuantileBalance κ x = 1 / 2`. -/
theorem condQuantileBalance_eq_half_of_symmetric {α : Type*} [MeasurableSpace α]
    (κ : ProbabilityTheory.Kernel α ℝ) [IsMarkovKernel κ] (x : α)
    (hsym : (κ x).map (fun e => -e) = κ x) (h0 : (κ x) {0} = 0) :
    condQuantileBalance κ x = 1 / 2 :=
  le_antisymm (condQuantileBalance_le_half κ x h0)
    (condQuantileBalance_ge_half_of_symmetric κ x hsym)

/-- For any symmetric probability measure `μ` on `ℝ`, the constant Markov kernel `Kernel.const α μ`
has conditional quantile balance at least `1 / 2` everywhere. -/
theorem condQuantileBalance_const_ge_half_of_symmetric {α : Type*} [MeasurableSpace α]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hsym : μ.map (fun e => -e) = μ) (x : α) :
    1 / 2 ≤ condQuantileBalance (ProbabilityTheory.Kernel.const α μ) x :=
  condQuantileBalance_ge_half_of_symmetric _ x (by simpa using hsym)

/-- For any symmetric probability measure `μ` on `ℝ` with `μ {0} = 0`, the constant Markov kernel
`Kernel.const α μ` has conditional quantile balance equal to `1 / 2` everywhere. -/
theorem condQuantileBalance_const_eq_half_of_symmetric {α : Type*} [MeasurableSpace α]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hsym : μ.map (fun e => -e) = μ)
    (h0 : μ {0} = 0) (x : α) :
    condQuantileBalance (ProbabilityTheory.Kernel.const α μ) x = 1 / 2 :=
  condQuantileBalance_eq_half_of_symmetric _ x (by simpa using hsym) (by simpa using h0)

/-- Every centered real Gaussian distribution `gaussianReal 0 v` is symmetric under negation. -/
theorem gaussianReal_zero_map_neg (v : ℝ≥0) :
    (ProbabilityTheory.gaussianReal 0 v).map (fun e => -e) =
      ProbabilityTheory.gaussianReal 0 v := by
  rw [ProbabilityTheory.gaussianReal_map_neg, neg_zero]

/-- For every variance `v : ℝ≥0`, the centered Gaussian Markov kernel has conditional quantile
balance at least `1 / 2` everywhere. -/
theorem condQuantileBalance_gaussianReal_ge_half {α : Type*} [MeasurableSpace α]
    (v : ℝ≥0) (x : α) :
    1 / 2 ≤ condQuantileBalance
      (ProbabilityTheory.Kernel.const α (ProbabilityTheory.gaussianReal 0 v)) x :=
  condQuantileBalance_const_ge_half_of_symmetric _ (gaussianReal_zero_map_neg v) x

/-- For every positive variance `v ≠ 0`, the centered Gaussian Markov kernel has conditional
quantile balance equal to `1 / 2` everywhere. -/
theorem condQuantileBalance_gaussianReal_eq_half {α : Type*} [MeasurableSpace α]
    {v : ℝ≥0} (hv : v ≠ 0) (x : α) :
    condQuantileBalance
      (ProbabilityTheory.Kernel.const α (ProbabilityTheory.gaussianReal 0 v)) x = 1 / 2 := by
  have hnull : NullSingletonClass (ProbabilityTheory.gaussianReal 0 v) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal hv
  exact condQuantileBalance_const_eq_half_of_symmetric _ (gaussianReal_zero_map_neg v)
    (@measure_singleton _ _ _ hnull 0) x

/-- Additive centered Gaussian noise with standard deviation `1 / 2` (variance `1 / 4`) has
conditional quantile balance equal to `1 / 2` everywhere. -/
theorem additiveGaussian_std_half_balance {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    condQuantileBalance
      (ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin d))
        (ProbabilityTheory.gaussianReal 0 (1 / 4))) x = 1 / 2 :=
  condQuantileBalance_gaussianReal_eq_half (by norm_num) x

/-- Multiplicatively scaled centered Gaussian Markov kernel mapping `x` to the pushforward of
`gaussianReal 0 v` under `e ↦ s x * e`. -/
noncomputable def scaledGaussianKernel {d : ℕ} (v : ℝ≥0)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) (hs : Measurable s) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) ℝ :=
  ((ProbabilityTheory.Kernel.deterministic s hs) ×ₖ
    (ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin d))
      (ProbabilityTheory.gaussianReal 0 v))).map
    (fun p : ℝ × ℝ => p.1 * p.2)

instance isMarkovKernel_scaledGaussianKernel {d : ℕ} (v : ℝ≥0)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) (hs : Measurable s) :
    IsMarkovKernel (scaledGaussianKernel v s hs) :=
  Kernel.IsMarkovKernel.map _ measurable_mul

/-- Fiber evaluation lemma for `scaledGaussianKernel`. -/
@[simp] theorem scaledGaussianKernel_apply {d : ℕ} (v : ℝ≥0)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) (hs : Measurable s)
    (x : EuclideanSpace ℝ (Fin d)) :
    scaledGaussianKernel v s hs x =
      (ProbabilityTheory.gaussianReal 0 v).map (fun e => s x * e) := by
  rw [scaledGaussianKernel, Kernel.map_apply _ measurable_mul, Kernel.prod_apply,
    Kernel.deterministic_apply, Kernel.const_apply]
  ext t ht
  rw [Measure.map_apply measurable_mul ht, Measure.map_apply (measurable_const_mul (s x)) ht,
    Measure.prod_apply (measurable_mul ht),
    lintegral_dirac' _ (measurable_measure_prodMk_left (measurable_mul ht))]
  rfl

/-- Every multiplicatively scaled centered Gaussian Markov kernel has conditional quantile balance
at least `1 / 2` everywhere. -/
theorem condQuantileBalance_scaledGaussianKernel_ge {d : ℕ} (v : ℝ≥0)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) (hs : Measurable s)
    (x : EuclideanSpace ℝ (Fin d)) :
    1 / 2 ≤ condQuantileBalance (scaledGaussianKernel v s hs) x := by
  have hsym : (scaledGaussianKernel v s hs x).map (fun e => -e) =
      scaledGaussianKernel v s hs x := by
    rw [scaledGaussianKernel_apply,
      Measure.map_map measurable_neg (measurable_const_mul (s x)),
      show (fun e : ℝ => -e) ∘ (fun e : ℝ => s x * e) =
          (fun e : ℝ => s x * e) ∘ (fun e : ℝ => -e) from
        funext fun e => by dsimp only [Function.comp_apply]; ring,
      ← Measure.map_map (measurable_const_mul (s x)) measurable_neg,
      gaussianReal_zero_map_neg]
  exact condQuantileBalance_ge_half_of_symmetric _ x hsym

private lemma ae_map_eq_at_atom {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → β} (h : f =ᵐ[μ] g) {x : α} (hx : μ {x} ≠ 0) :
    f x = g x := by
  rw [Filter.EventuallyEq, ae_iff] at h
  by_contra hne
  exact hx (measure_mono_null (Set.singleton_subset_iff.mpr hne) h)

/-- Multiplicative Gaussian noise (`P.map X`-a.e.): if `(η | X) ~ gaussianReal 0 v` and
`ε ω = s (X ω) * η ω` for a measurable function `s`, then `1 / 2 ≤ noiseQuantileBalance ε X P x`
for `P.map X`-almost every `x`. -/
theorem noiseQuantileBalance_mul_gaussianReal_ae {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    {η : Ω → ℝ} (hη : Measurable η) (s : EuclideanSpace ℝ (Fin d) → ℝ) (hs : Measurable s)
    (v : ℝ≥0) {P : Measure Ω} [IsFiniteMeasure P]
    (hη_cond : ProbabilityTheory.condDistrib η X P =ᵐ[P.map X]
      ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin d))
        (ProbabilityTheory.gaussianReal 0 v)) :
    ∀ᵐ x ∂(P.map X), 1 / 2 ≤ noiseQuantileBalance (fun ω => s (X ω) * η ω) X P x := by
  filter_upwards [hη_cond, noiseQuantileBalance_mul_ge η X hX hη s hs P] with x hx_cond hx_mul
  have h1 : 1 / 2 ≤ noiseQuantileBalance η X P x := by
    rw [noiseQuantileBalance_def, condQuantileBalance_def, hx_cond, ← condQuantileBalance_def]
    exact condQuantileBalance_gaussianReal_ge_half v x
  exact h1.trans hx_mul

/-- Multiplicative Gaussian noise at atoms: if `(η | X) ~ gaussianReal 0 v` and
`ε ω = s (X ω) * η ω`, then `1 / 2 ≤ noiseQuantileBalance ε X P x` at every atom `x` with
`(P.map X) {x} ≠ 0`. -/
theorem noiseQuantileBalance_mul_gaussianReal_of_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    {η : Ω → ℝ} (hη : Measurable η) (s : EuclideanSpace ℝ (Fin d) → ℝ) (hs : Measurable s)
    (v : ℝ≥0) {P : Measure Ω} [IsFiniteMeasure P]
    (hη_cond : ProbabilityTheory.condDistrib η X P =ᵐ[P.map X]
      ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin d))
        (ProbabilityTheory.gaussianReal 0 v))
    {x : EuclideanSpace ℝ (Fin d)} (hx : (P.map X) {x} ≠ 0) :
    1 / 2 ≤ noiseQuantileBalance (fun ω => s (X ω) * η ω) X P x := by
  have hx_cond := ae_map_eq_at_atom hη_cond hx
  have h1 : 1 / 2 ≤ noiseQuantileBalance η X P x := by
    rw [noiseQuantileBalance_def, condQuantileBalance_def, hx_cond, ← condQuantileBalance_def]
    exact condQuantileBalance_gaussianReal_ge_half v x
  exact h1.trans (noiseQuantileBalance_mul_ge_of_ne_zero η X hX hη s hs P hx)

/-- Multiplicative Gaussian noise in expectation: if `(η | X) ~ gaussianReal 0 v` and
`ε ω = s (X ω) * η ω` on a probability space, then
`1 / 2 ≤ ∫ ω, noiseQuantileBalance ε X P (X ω) ∂P`. -/
theorem integral_noiseQuantileBalance_mul_gaussianReal_ge {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    {η : Ω → ℝ} (hη : Measurable η) (s : EuclideanSpace ℝ (Fin d) → ℝ) (hs : Measurable s)
    (v : ℝ≥0) {P : Measure Ω} [IsProbabilityMeasure P]
    (hη_cond : ProbabilityTheory.condDistrib η X P =ᵐ[P.map X]
      ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin d))
        (ProbabilityTheory.gaussianReal 0 v)) :
    1 / 2 ≤ ∫ ω, noiseQuantileBalance (fun ω' => s (X ω') * η ω') X P (X ω) ∂P :=
  expectation_ge_of_ae_ge _ X hX P
    (ae_of_ae_map hX.aemeasurable
      (noiseQuantileBalance_mul_gaussianReal_ae hX hη s hs v hη_cond))

/-- Inner-product multiplicative Gaussian noise `ε ω = ⟪θStar, X ω⟫_ℝ * η ω` satisfies
`1 / 2 ≤ noiseQuantileBalance ε X P x` (`P.map X`-a.e.) whenever `(η | X) ~ gaussianReal 0 v`. -/
theorem noiseQuantileBalance_inner_mul_gaussianReal_ae {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) {η : Ω → ℝ} (hη : Measurable η)
    (v : ℝ≥0) {P : Measure Ω} [IsFiniteMeasure P]
    (hη_cond : ProbabilityTheory.condDistrib η X P =ᵐ[P.map X]
      ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin d))
        (ProbabilityTheory.gaussianReal 0 v)) :
    ∀ᵐ x ∂(P.map X),
      1 / 2 ≤ noiseQuantileBalance (fun ω => ⟪θStar, X ω⟫_ℝ * η ω) X P x :=
  noiseQuantileBalance_mul_gaussianReal_ae hX hη (fun x => ⟪θStar, x⟫_ℝ)
    (innerSL ℝ θStar).continuous.measurable v hη_cond

/-- Two-component centered Gaussian outlier mixture `(1 / 10) N(0, v₁) + (9 / 10) N(0, v₂)`. -/
noncomputable def outlierNoiseMeasure (v₁ v₂ : ℝ≥0) : Measure ℝ :=
  (1 / 10 : ℝ≥0∞) • ProbabilityTheory.gaussianReal 0 v₁ +
    (9 / 10 : ℝ≥0∞) • ProbabilityTheory.gaussianReal 0 v₂

/-- Definitional unfolding lemma for `outlierNoiseMeasure`. -/
@[simp] theorem outlierNoiseMeasure_def (v₁ v₂ : ℝ≥0) :
    outlierNoiseMeasure v₁ v₂ =
      (1 / 10 : ℝ≥0∞) • ProbabilityTheory.gaussianReal 0 v₁ +
        (9 / 10 : ℝ≥0∞) • ProbabilityTheory.gaussianReal 0 v₂ := rfl

instance isProbabilityMeasure_outlierNoiseMeasure (v₁ v₂ : ℝ≥0) :
    IsProbabilityMeasure (outlierNoiseMeasure v₁ v₂) where
  measure_univ := by
    rw [outlierNoiseMeasure_def, add_apply, smul_apply, smul_apply,
      measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.add_div,
      show (1 : ℝ≥0∞) + 9 = 10 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Every centered Gaussian outlier mixture `outlierNoiseMeasure v₁ v₂` is symmetric under
negation. -/
theorem outlierNoiseMeasure_map_neg (v₁ v₂ : ℝ≥0) :
    (outlierNoiseMeasure v₁ v₂).map (fun e => -e) = outlierNoiseMeasure v₁ v₂ := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, outlierNoiseMeasure_def, add_apply,
    smul_apply, smul_apply,
    ← Measure.map_apply measurable_neg hs, ← Measure.map_apply measurable_neg hs,
    gaussianReal_zero_map_neg v₁, gaussianReal_zero_map_neg v₂]
  rfl

/-- Every centered Gaussian outlier mixture has conditional quantile balance at least `1 / 2`
everywhere. -/
theorem condQuantileBalance_outlierNoiseMeasure_ge_half {α : Type*} [MeasurableSpace α]
    (v₁ v₂ : ℝ≥0) (x : α) :
    1 / 2 ≤ condQuantileBalance
      (ProbabilityTheory.Kernel.const α (outlierNoiseMeasure v₁ v₂)) x :=
  condQuantileBalance_const_ge_half_of_symmetric _ (outlierNoiseMeasure_map_neg v₁ v₂) x

/-- When both component variances `v₁, v₂` are nonzero, `outlierNoiseMeasure v₁ v₂` has
conditional quantile balance equal to `1 / 2` everywhere. -/
theorem condQuantileBalance_outlierNoiseMeasure_eq_half {α : Type*} [MeasurableSpace α]
    {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (x : α) :
    condQuantileBalance
      (ProbabilityTheory.Kernel.const α (outlierNoiseMeasure v₁ v₂)) x = 1 / 2 := by
  have hnull₁ : NullSingletonClass (ProbabilityTheory.gaussianReal 0 v₁) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal hv₁
  have hnull₂ : NullSingletonClass (ProbabilityTheory.gaussianReal 0 v₂) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal hv₂
  have h0 : outlierNoiseMeasure v₁ v₂ {0} = 0 := by
    rw [outlierNoiseMeasure_def, add_apply, smul_apply, smul_apply,
      @measure_singleton _ _ _ hnull₁ 0, @measure_singleton _ _ _ hnull₂ 0]
    simp
  exact condQuantileBalance_const_eq_half_of_symmetric _ (outlierNoiseMeasure_map_neg v₁ v₂) h0 x

/-- Outlier Gaussian mixture with standard deviations `10` and `0.05` (variances `100` and
`1 / 400`) has conditional quantile balance equal to `1 / 2` everywhere. -/
theorem outlierGaussian_std_10_005_balance {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    condQuantileBalance
      (ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin d))
        (outlierNoiseMeasure 100 (1 / 400))) x = 1 / 2 :=
  condQuantileBalance_outlierNoiseMeasure_eq_half (by norm_num) (by norm_num) x

/-! ### Nonlinear Sine-Perturbed Model -/

/-- Effective residual `vStar * sin (8 * π * ‖x‖) + η` in the nonlinear sine-perturbed model. -/
noncomputable def nonlinearSineResidual {d : ℕ} (vStar : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (η : ℝ) : ℝ :=
  vStar * Real.sin (8 * Real.pi * ‖x‖) + η

/-- Definitional unfolding lemma for `nonlinearSineResidual`. -/
@[simp] theorem nonlinearSineResidual_def {d : ℕ} (vStar : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    nonlinearSineResidual vStar x η = vStar * Real.sin (8 * Real.pi * ‖x‖) + η := rfl

/-- Uniform quantile balance lower bound `min (P(-∞, -|vStar|]) (P[|vStar|, ∞))` under
`N(0, v)` for the nonlinear sine-perturbed model. -/
noncomputable def nonlinearSineBalanceBound (vStar : ℝ) (v : ℝ≥0) : ℝ :=
  min ((ProbabilityTheory.gaussianReal 0 v).real (Set.Iic (-|vStar|)))
    ((ProbabilityTheory.gaussianReal 0 v).real (Set.Ici |vStar|))

/-- Definitional unfolding lemma for `nonlinearSineBalanceBound`. -/
@[simp] theorem nonlinearSineBalanceBound_def (vStar : ℝ) (v : ℝ≥0) :
    nonlinearSineBalanceBound vStar v =
      min ((ProbabilityTheory.gaussianReal 0 v).real (Set.Iic (-|vStar|)))
        ((ProbabilityTheory.gaussianReal 0 v).real (Set.Ici |vStar|)) := rfl

private lemma abs_mul_sin_le (vStar t : ℝ) : |vStar * Real.sin t| ≤ |vStar| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg vStar) (Real.abs_sin_le_one t)

/-- Left-tail preimage inclusion for `nonlinearSineResidual`: if `η ≤ -|vStar|`, then
`nonlinearSineResidual vStar x η ≤ 0`. -/
theorem Iic_neg_abs_subset_preimage_nonlinearSineResidual {d : ℕ} (vStar : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Set.Iic (-|vStar|) ⊆ (fun η => nonlinearSineResidual vStar x η) ⁻¹' Set.Iic 0 := by
  intro η hη
  rw [Set.mem_preimage, Set.mem_Iic, nonlinearSineResidual_def]
  rw [Set.mem_Iic] at hη
  have habs := (abs_le.mp (abs_mul_sin_le vStar (8 * Real.pi * ‖x‖))).2
  linarith

/-- Right-tail preimage inclusion for `nonlinearSineResidual`: if `|vStar| ≤ η`, then
`0 ≤ nonlinearSineResidual vStar x η`. -/
theorem Ici_abs_subset_preimage_nonlinearSineResidual {d : ℕ} (vStar : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Set.Ici |vStar| ⊆ (fun η => nonlinearSineResidual vStar x η) ⁻¹' Set.Ici 0 := by
  intro η hη
  rw [Set.mem_preimage, Set.mem_Ici, nonlinearSineResidual_def]
  rw [Set.mem_Ici] at hη
  have habs := (abs_le.mp (abs_mul_sin_le vStar (8 * Real.pi * ‖x‖))).1
  linarith

private lemma measurable_nonlinearSineResidual_prod {d : ℕ} (vStar : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      nonlinearSineResidual vStar p.1 p.2) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × ℝ => nonlinearSineResidual vStar p.1 p.2) =
      fun p => vStar * Real.sin (8 * Real.pi * ‖p.1‖) + p.2 from
    funext fun p => nonlinearSineResidual_def vStar p.1 p.2]
  exact ((Real.measurable_sin.comp
    ((continuous_norm.measurable.comp measurable_fst).const_mul (8 * Real.pi))).const_mul
    vStar).add measurable_snd

/-- Markov kernel mapping `x` to the pushforward of `gaussianReal 0 v` under
`η ↦ nonlinearSineResidual vStar x η`. -/
noncomputable def nonlinearSineKernel {d : ℕ} (vStar : ℝ) (v : ℝ≥0) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) ℝ :=
  ((ProbabilityTheory.Kernel.deterministic (fun x : EuclideanSpace ℝ (Fin d) => x)
      measurable_id) ×ₖ
    (ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin d))
      (ProbabilityTheory.gaussianReal 0 v))).map
    (fun p : EuclideanSpace ℝ (Fin d) × ℝ => nonlinearSineResidual vStar p.1 p.2)

instance isMarkovKernel_nonlinearSineKernel {d : ℕ} (vStar : ℝ) (v : ℝ≥0) :
    IsMarkovKernel (@nonlinearSineKernel d vStar v) :=
  Kernel.IsMarkovKernel.map _ (@measurable_nonlinearSineResidual_prod d vStar)

/-- Fiber evaluation lemma for `nonlinearSineKernel`. -/
@[simp] theorem nonlinearSineKernel_apply {d : ℕ} (vStar : ℝ) (v : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    nonlinearSineKernel vStar v x =
      (ProbabilityTheory.gaussianReal 0 v).map (nonlinearSineResidual vStar x) := by
  have hmeas := @measurable_nonlinearSineResidual_prod d vStar
  have hmeas_x : Measurable (nonlinearSineResidual vStar x) :=
    (funext (nonlinearSineResidual_def vStar x) :
      nonlinearSineResidual vStar x = fun η => vStar * Real.sin (8 * Real.pi * ‖x‖) + η) ▸
      measurable_const.add measurable_id
  rw [nonlinearSineKernel, Kernel.map_apply _ hmeas, Kernel.prod_apply,
    Kernel.deterministic_apply, Kernel.const_apply]
  ext t ht
  rw [Measure.map_apply hmeas ht, Measure.map_apply hmeas_x ht,
    Measure.prod_apply (hmeas ht),
    lintegral_dirac' _ (measurable_measure_prodMk_left (hmeas ht))]
  rfl

/-- Uniform conditional quantile balance lower bound for the nonlinear sine-perturbed kernel:
`nonlinearSineBalanceBound vStar v ≤ condQuantileBalance (nonlinearSineKernel vStar v) x` for all
`x`. -/
theorem nonlinearSineBalanceBound_le_condQuantileBalance {d : ℕ} (vStar : ℝ) (v : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    nonlinearSineBalanceBound vStar v ≤
      condQuantileBalance (nonlinearSineKernel vStar v) x := by
  have hmeas_x : Measurable (nonlinearSineResidual vStar x) :=
    (funext (nonlinearSineResidual_def vStar x) :
      nonlinearSineResidual vStar x = fun η => vStar * Real.sin (8 * Real.pi * ‖x‖) + η) ▸
      measurable_const.add measurable_id
  rw [nonlinearSineBalanceBound_def, condQuantileBalance_def, nonlinearSineKernel_apply]
  have hleft : (ProbabilityTheory.gaussianReal 0 v).real (Set.Iic (-|vStar|)) ≤
      ((ProbabilityTheory.gaussianReal 0 v).map (nonlinearSineResidual vStar x)).real
        (Set.Iic 0) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hmeas_x measurableSet_Iic]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Iic_neg_abs_subset_preimage_nonlinearSineResidual vStar x))
  have hright : (ProbabilityTheory.gaussianReal 0 v).real (Set.Ici |vStar|) ≤
      ((ProbabilityTheory.gaussianReal 0 v).map (nonlinearSineResidual vStar x)).real
        (Set.Ici 0) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hmeas_x measurableSet_Ici]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Ici_abs_subset_preimage_nonlinearSineResidual vStar x))
  exact min_le_min hleft hright

/-- By symmetry of `gaussianReal 0 v`, `nonlinearSineBalanceBound vStar v` equals
`(gaussianReal 0 v).real (Ici |vStar|)`. -/
theorem nonlinearSineBalanceBound_eq_measureReal_Ici (vStar : ℝ) (v : ℝ≥0) :
    nonlinearSineBalanceBound vStar v =
      (ProbabilityTheory.gaussianReal 0 v).real (Set.Ici |vStar|) := by
  rw [nonlinearSineBalanceBound_def]
  have hpre : (fun e : ℝ => -e) ⁻¹' Set.Iic (-|vStar|) = Set.Ici |vStar| := by
    ext e
    simp
  have heq : (ProbabilityTheory.gaussianReal 0 v).real (Set.Iic (-|vStar|)) =
      (ProbabilityTheory.gaussianReal 0 v).real (Set.Ici |vStar|) := by
    conv_lhs => rw [← gaussianReal_zero_map_neg v]
    rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Iic, hpre,
      ← measureReal_def]
  rw [heq, min_self]

/-- `nonlinearSineBalanceBound vStar v` is always nonnegative. -/
theorem nonlinearSineBalanceBound_nonneg (vStar : ℝ) (v : ℝ≥0) :
    0 ≤ nonlinearSineBalanceBound vStar v := by
  rw [nonlinearSineBalanceBound_eq_measureReal_Ici]
  exact measureReal_nonneg

/-- For every nonzero variance `v ≠ 0`, `nonlinearSineBalanceBound vStar v ≤ 1 / 2`. -/
theorem nonlinearSineBalanceBound_le_half (vStar : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    nonlinearSineBalanceBound vStar v ≤ 1 / 2 := by
  rw [nonlinearSineBalanceBound_eq_measureReal_Ici]
  have hsub : Set.Ici |vStar| ⊆ Set.Ici (0 : ℝ) := fun _ hx => (abs_nonneg vStar).trans hx
  have hle1 : (ProbabilityTheory.gaussianReal 0 v).real (Set.Ici |vStar|) ≤
      (ProbabilityTheory.gaussianReal 0 v).real (Set.Ici 0) :=
    measureReal_mono hsub
  have hnull : NullSingletonClass (ProbabilityTheory.gaussianReal 0 v) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal hv
  have hsym := measureReal_Iic_zero_ge_half_of_map_neg
    (ProbabilityTheory.gaussianReal 0 v) (gaussianReal_zero_map_neg v)
  have hsum := condQuantileBalance_add_eq
    (ProbabilityTheory.Kernel.const Unit (ProbabilityTheory.gaussianReal 0 v)) ()
  have h0 : (ProbabilityTheory.gaussianReal 0 v).real {0} = 0 := by
    simp [measureReal_def, @measure_singleton _ _ _ hnull 0]
  rw [ProbabilityTheory.Kernel.const_apply, h0, add_zero] at hsum
  linarith [hsym.1, hsym.2]

/-- For every nonzero amplitude `vStar ≠ 0` and nonzero variance `v ≠ 0`,
`nonlinearSineBalanceBound vStar v < 1 / 2`. -/
theorem nonlinearSineBalanceBound_lt_half {vStar : ℝ} (hvStar : vStar ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) :
    nonlinearSineBalanceBound vStar v < 1 / 2 := by
  rw [nonlinearSineBalanceBound_eq_measureReal_Ici]
  have habs : 0 < |vStar| := abs_pos.mpr hvStar
  have hdisj : Disjoint (Set.Ioo 0 |vStar|) (Set.Ici |vStar|) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 => not_lt_of_ge hx2 hx1.2
  have hsub : Set.Ioo 0 |vStar| ∪ Set.Ici |vStar| ⊆ Set.Ici (0 : ℝ) := by
    rintro x (hx | hx)
    · exact hx.1.le
    · exact habs.le.trans hx
  have hunion : (ProbabilityTheory.gaussianReal 0 v).real (Set.Ioo 0 |vStar|) +
      (ProbabilityTheory.gaussianReal 0 v).real (Set.Ici |vStar|) ≤
      (ProbabilityTheory.gaussianReal 0 v).real (Set.Ici 0) := by
    rw [← measureReal_union hdisj measurableSet_Ici]
    exact measureReal_mono hsub
  have hvol_pos : (0 : ℝ≥0∞) < volume (Set.Ioo 0 |vStar|) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr habs)
  have hmeas_pos : (0 : ℝ≥0∞) < ProbabilityTheory.gaussianReal 0 v (Set.Ioo 0 |vStar|) := by
    by_contra hle
    rw [not_lt, nonpos_iff_eq_zero] at hle
    exact hvol_pos.ne' (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 hv hle)
  have hreal_pos : 0 < (ProbabilityTheory.gaussianReal 0 v).real (Set.Ioo 0 |vStar|) :=
    ENNReal.toReal_pos hmeas_pos.ne' (measure_ne_top _ _)
  have hnull : NullSingletonClass (ProbabilityTheory.gaussianReal 0 v) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal hv
  have hsym := measureReal_Iic_zero_ge_half_of_map_neg
    (ProbabilityTheory.gaussianReal 0 v) (gaussianReal_zero_map_neg v)
  have hsum := condQuantileBalance_add_eq
    (ProbabilityTheory.Kernel.const Unit (ProbabilityTheory.gaussianReal 0 v)) ()
  have h0 : (ProbabilityTheory.gaussianReal 0 v).real {0} = 0 := by
    simp [measureReal_def, @measure_singleton _ _ _ hnull 0]
  rw [ProbabilityTheory.Kernel.const_apply, h0, add_zero] at hsum
  linarith [hsym.1, hsym.2]

/-- For every nonzero variance `v ≠ 0`, `nonlinearSineBalanceBound vStar v` is strictly positive. -/
theorem nonlinearSineBalanceBound_pos (vStar : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    0 < nonlinearSineBalanceBound vStar v := by
  rw [nonlinearSineBalanceBound_eq_measureReal_Ici]
  have hsub : Set.Icc |vStar| (|vStar| + 1) ⊆ Set.Ici |vStar| := fun _ hx => hx.1
  have hvol_pos : (0 : ℝ≥0∞) < volume (Set.Icc |vStar| (|vStar| + 1)) := by
    rw [Real.volume_Icc]
    simp
  have hmeas_pos : (0 : ℝ≥0∞) <
      ProbabilityTheory.gaussianReal 0 v (Set.Icc |vStar| (|vStar| + 1)) := by
    by_contra hle
    rw [not_lt, nonpos_iff_eq_zero] at hle
    have hvol_zero := ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 hv hle
    rw [hvol_zero] at hvol_pos
    exact lt_irrefl 0 hvol_pos
  have hreal_pos : 0 < (ProbabilityTheory.gaussianReal 0 v).real
      (Set.Icc |vStar| (|vStar| + 1)) :=
    ENNReal.toReal_pos hmeas_pos.ne' (measure_ne_top _ _)
  exact hreal_pos.trans_le (measureReal_mono hsub)

/-- Random-variable quantile balance bound for the nonlinear sine-perturbed regression model
`Y = ⟪θStar, X⟫_ℝ + vStar * sin (8 * π * ‖X‖) + η` with `(η | X) ~ N(0, v)`: the effective
residual `ε = nonlinearSineResidual vStar X η` satisfies `nonlinearSineBalanceBound vStar v ≤
noiseQuantileBalance ε X P x` (`P.map X`-a.e.) and in expectation. -/
theorem nonlinearSineResidual_noiseQuantileBalance_ae {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (vStar : ℝ) {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X) {η : Ω → ℝ} (hη : Measurable η) (v : ℝ≥0)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hη_cond : ProbabilityTheory.condDistrib η X P =ᵐ[P.map X]
      ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin d))
        (ProbabilityTheory.gaussianReal 0 v)) :
    (∀ᵐ x ∂(P.map X), nonlinearSineBalanceBound vStar v ≤
      noiseQuantileBalance (fun ω => nonlinearSineResidual vStar (X ω) (η ω)) X P x) ∧
    nonlinearSineBalanceBound vStar v ≤
      ∫ ω, noiseQuantileBalance (fun ω' => nonlinearSineResidual vStar (X ω') (η ω')) X P
        (X ω) ∂P := by
  let ε : Ω → ℝ := fun ω => nonlinearSineResidual vStar (X ω) (η ω)
  have hε : Measurable ε := ((Real.measurable_sin.comp
    ((continuous_norm.measurable.comp hX).const_mul (8 * Real.pi))).const_mul vStar).add hη
  have hε_cond : ProbabilityTheory.condDistrib ε X P =ᵐ[P.map X]
      nonlinearSineKernel vStar v := by
    have hcomp : (fun ω => (X ω, ε ω)) =
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ => (p.1, nonlinearSineResidual vStar p.1 p.2)) ∘
          (fun ω => (X ω, η ω)) := rfl
    refine condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hε.aemeasurable ?_
    have hf_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        (p.1, nonlinearSineResidual vStar p.1 p.2)) :=
      measurable_fst.prodMk (@measurable_nonlinearSineResidual_prod d vStar)
    rw [hcomp, ← Measure.map_map hf_meas (hX.prodMk hη),
      ← compProd_map_condDistrib hX.aemeasurable hη.aemeasurable,
      Measure.compProd_congr hη_cond]
    ext A hA
    rw [Measure.map_apply hf_meas hA, Measure.compProd_apply (hf_meas hA),
      Measure.compProd_apply hA]
    refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [nonlinearSineKernel_apply, ProbabilityTheory.Kernel.const_apply]
    have hmx : Measurable (nonlinearSineResidual vStar x) :=
      (funext (nonlinearSineResidual_def vStar x) :
        nonlinearSineResidual vStar x = fun e => vStar * Real.sin (8 * Real.pi * ‖x‖) + e) ▸
        measurable_const.add measurable_id
    rw [Measure.map_apply hmx (measurable_prodMk_left hA)]
    rfl
  have hae : ∀ᵐ x ∂(P.map X),
      nonlinearSineBalanceBound vStar v ≤ noiseQuantileBalance ε X P x := by
    filter_upwards [hε_cond] with x hx
    rw [noiseQuantileBalance_def, condQuantileBalance_def, hx, ← condQuantileBalance_def]
    exact nonlinearSineBalanceBound_le_condQuantileBalance vStar v x
  exact ⟨hae, expectation_ge_of_ae_ge ε X hX P (ae_of_ae_map hX.aemeasurable hae)⟩
end Papers.arxiv_2401_15254
