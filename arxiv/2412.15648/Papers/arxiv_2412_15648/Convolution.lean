module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaoru Yoneda, Tsuyoshi Yoneda, "A
   sufficient condition for local limit theorem", arXiv:2412.15648v1,
   https://arxiv.org/abs/2412.15648. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Density
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Convolution.Density
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Density
public import TauCeti.Probability.Distributions.Affine

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Convolution of Probability Density Functions and Rescaled Sums

Formalizes Section 1 and the convolution/scaling constructions of Section 2 of Yoneda–Yoneda,
*A sufficient condition for local limit theorem* (`arXiv:2412.15648v1`).

## Main declarations

* `Papers.arxiv_2412_15648.cdf_bounds` and `Papers.arxiv_2412_15648.prob_Ioc_eq_cdf_sub`:
  elementary CDF bounds and interval-probability increments.
* `Papers.arxiv_2412_15648.discretization_sandwich` and
  `Papers.arxiv_2412_15648.discretization_indep_split`: the discretization grid bounds and
  independence factorization relating the sum `X₁ + X₂` to `ℤ`-indexed strips.
* `Papers.arxiv_2412_15648.hasLaw_add_withDensity_convolution` and
  `Papers.arxiv_2412_15648.hasLaw_sum_withDensity_foldConv`: binary and `n`-fold PDF
  convolution formulas for independent real random variables.
* `Papers.arxiv_2412_15648.scaleDensity`, `Papers.arxiv_2412_15648.iterConv`,
  `Papers.arxiv_2412_15648.stepScale`, and `Papers.arxiv_2412_15648.scaledIterConv`: the
  rescaled density `ρ_ℓ`, `n`-fold convolution, step scale `h_N = √(σ / N)`, and `N`-fold
  convolved density `Φ_N`, together with their integrability, integral, and
  characteristic-function formulas.

## Source correspondence

* `main.tex` lines 160–274 (Section 1 CDF, discretization bounds,
  and Equation (1))
* `main.tex` lines 296–297 and 374–377 (`h_N`, `ρ_ℓ`, and `Φ_N`)
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Convolution ENNReal FourierTransform

namespace Papers.arxiv_2412_15648

section CDFAndDiscretization

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- For a real random variable `X`, the cumulative distribution function `μ(x) = P(X ≤ x)` takes
values in `[0, 1]`. -/
theorem cdf_bounds (X : Ω → ℝ) (x : ℝ) :
    0 ≤ cdf (P.map X) x ∧ cdf (P.map X) x ≤ 1 :=
  ⟨cdf_nonneg _ x, cdf_le_one _ x⟩

/-- For a real random variable `X` and `y ≤ x`, the interval probability `P(y < X ≤ x)` equals
`cdf (P.map X) x - cdf (P.map X) y`. -/
theorem prob_Ioc_eq_cdf_sub [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    {y x : ℝ} (hyx : y ≤ x) :
    P.real {ω | y < X ω ∧ X ω ≤ x} = cdf (P.map X) x - cdf (P.map X) y := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [← Measure.measureReal_Ioc_eq_cdf_sub (P.map X) hyx,
    map_measureReal_apply_of_aemeasurable hX measurableSet_Ioc]
  rfl

private def stripEvent (X₁ X₂ : Ω → ℝ) (x δ₁ δ₂ : ℝ) (j : ℤ) : Set Ω :=
  {ω | x - δ₂ * j - δ₁ / 2 < X₁ ω ∧ X₁ ω ≤ x - δ₂ * j + δ₁ / 2 ∧
    δ₂ * j - δ₂ / 2 < X₂ ω ∧ X₂ ω ≤ δ₂ * j + δ₂ / 2}

private theorem measurableSet_stripEvent {X₁ X₂ : Ω → ℝ} (hX₁ : Measurable X₁)
    (hX₂ : Measurable X₂) (x δ₁ δ₂ : ℝ) (j : ℤ) :
    MeasurableSet (stripEvent X₁ X₂ x δ₁ δ₂ j) := by
  rw [stripEvent]
  have h1 : {ω | x - δ₂ * j - δ₁ / 2 < X₁ ω ∧ X₁ ω ≤ x - δ₂ * j + δ₁ / 2} =
      X₁ ⁻¹' Ioc (x - δ₂ * j - δ₁ / 2) (x - δ₂ * j + δ₁ / 2) := rfl
  have h2 : {ω | δ₂ * j - δ₂ / 2 < X₂ ω ∧ X₂ ω ≤ δ₂ * j + δ₂ / 2} =
      X₂ ⁻¹' Ioc (δ₂ * j - δ₂ / 2) (δ₂ * j + δ₂ / 2) := rfl
  have heq : {ω | x - δ₂ * j - δ₁ / 2 < X₁ ω ∧ X₁ ω ≤ x - δ₂ * j + δ₁ / 2 ∧
      δ₂ * j - δ₂ / 2 < X₂ ω ∧ X₂ ω ≤ δ₂ * j + δ₂ / 2} =
      {ω | x - δ₂ * j - δ₁ / 2 < X₁ ω ∧ X₁ ω ≤ x - δ₂ * j + δ₁ / 2} ∩
      {ω | δ₂ * j - δ₂ / 2 < X₂ ω ∧ X₂ ω ≤ δ₂ * j + δ₂ / 2} := by
    ext ω
    simp [and_assoc]
  rw [heq, h1, h2]
  exact (measurableSet_Ioc.preimage hX₁).inter (measurableSet_Ioc.preimage hX₂)

private theorem pairwise_disjoint_stripEvent (X₁ X₂ : Ω → ℝ) (x δ₁ : ℝ) {δ₂ : ℝ}
    (hδ₂ : 0 < δ₂) :
    Pairwise fun j k ↦ Disjoint (stripEvent X₁ X₂ x δ₁ δ₂ j) (stripEvent X₁ X₂ x δ₁ δ₂ k) := by
  intro j k hjk
  rw [Set.disjoint_left]
  intro ω hj hk
  rw [stripEvent] at hj hk
  have h2j : δ₂ * j - δ₂ / 2 < X₂ ω ∧ X₂ ω ≤ δ₂ * j + δ₂ / 2 := ⟨hj.2.2.1, hj.2.2.2⟩
  have h2k : δ₂ * k - δ₂ / 2 < X₂ ω ∧ X₂ ω ≤ δ₂ * k + δ₂ / 2 := ⟨hk.2.2.1, hk.2.2.2⟩
  have hlt1 : (j : ℝ) < (k : ℝ) + 1 := by
    have : δ₂ * j - δ₂ / 2 < δ₂ * k + δ₂ / 2 := h2j.1.trans_le h2k.2
    nlinarith
  have hlt2 : (k : ℝ) < (j : ℝ) + 1 := by
    have : δ₂ * k - δ₂ / 2 < δ₂ * j + δ₂ / 2 := h2k.1.trans_le h2j.2
    nlinarith
  have hjle : j ≤ k := Int.lt_add_one_iff.mp (by exact_mod_cast hlt1)
  have hkle : k ≤ j := Int.lt_add_one_iff.mp (by exact_mod_cast hlt2)
  exact hjk (le_antisymm hjle hkle)

/-- Discretization sandwich inequality for `Y = X₁ + X₂`: the probability of
`x - δ₁/2 + δ₂/2 < Y ≤ x + δ₁/2 - δ₂/2` is bounded above by the `ℤ`-indexed strip sum, which in
turn is bounded above by the probability of `x - δ₁/2 - δ₂/2 < Y ≤ x + δ₁/2 + δ₂/2`. -/
theorem discretization_sandwich [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (x δ₁ : ℝ) {δ₂ : ℝ} (hδ₂ : 0 < δ₂) :
    P.real {ω | x - δ₁ / 2 + δ₂ / 2 < X₁ ω + X₂ ω ∧
        X₁ ω + X₂ ω ≤ x + δ₁ / 2 - δ₂ / 2} ≤
      ∑' j : ℤ, P.real {ω | x - δ₂ * j - δ₁ / 2 < X₁ ω ∧ X₁ ω ≤ x - δ₂ * j + δ₁ / 2 ∧
        δ₂ * j - δ₂ / 2 < X₂ ω ∧ X₂ ω ≤ δ₂ * j + δ₂ / 2} ∧
    ∑' j : ℤ, P.real {ω | x - δ₂ * j - δ₁ / 2 < X₁ ω ∧ X₁ ω ≤ x - δ₂ * j + δ₁ / 2 ∧
        δ₂ * j - δ₂ / 2 < X₂ ω ∧ X₂ ω ≤ δ₂ * j + δ₂ / 2} ≤
      P.real {ω | x - δ₁ / 2 - δ₂ / 2 < X₁ ω + X₂ ω ∧
        X₁ ω + X₂ ω ≤ x + δ₁ / 2 + δ₂ / 2} := by
  have hdisj := pairwise_disjoint_stripEvent X₁ X₂ x δ₁ hδ₂
  have hmeas := measurableSet_stripEvent hX₁ hX₂ x δ₁ δ₂
  have hunion : P (⋃ j : ℤ, stripEvent X₁ X₂ x δ₁ δ₂ j) =
      ∑' j : ℤ, P (stripEvent X₁ X₂ x δ₁ δ₂ j) :=
    measure_iUnion hdisj hmeas
  have hsum : P.real (⋃ j : ℤ, stripEvent X₁ X₂ x δ₁ δ₂ j) =
      ∑' j : ℤ, P.real (stripEvent X₁ X₂ x δ₁ δ₂ j) := by
    rw [measureReal_def, hunion, ENNReal.tsum_toReal_eq (fun j ↦ measure_ne_top P _)]
    rfl
  have hsub1 : {ω | x - δ₁ / 2 + δ₂ / 2 < X₁ ω + X₂ ω ∧
      X₁ ω + X₂ ω ≤ x + δ₁ / 2 - δ₂ / 2} ⊆ ⋃ j : ℤ, stripEvent X₁ X₂ x δ₁ δ₂ j := by
    intro ω hω
    refine mem_iUnion.mpr ⟨⌈X₂ ω / δ₂ - 1 / 2⌉, ?_⟩
    set j : ℤ := ⌈X₂ ω / δ₂ - 1 / 2⌉
    have hj1 : X₂ ω / δ₂ - 1 / 2 ≤ j := Int.le_ceil _
    have hj2 : (j : ℝ) < X₂ ω / δ₂ - 1 / 2 + 1 := Int.ceil_lt_add_one _
    have hlow : δ₂ * j - δ₂ / 2 < X₂ ω := by
      have hmul := mul_lt_mul_of_pos_left hj2 hδ₂
      have hmul' : δ₂ * (X₂ ω / δ₂ - 1 / 2 + 1) = X₂ ω + δ₂ / 2 := by
        field_simp [hδ₂.ne']
        ring
      linarith
    have hhigh : X₂ ω ≤ δ₂ * j + δ₂ / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hj1 hδ₂.le
      have hmul' : δ₂ * (X₂ ω / δ₂ - 1 / 2) = X₂ ω - δ₂ / 2 := by
        field_simp [hδ₂.ne']
      linarith
    refine ⟨?_, ?_, hlow, hhigh⟩ <;> linarith [hω.1, hω.2]
  have hsub2 : (⋃ j : ℤ, stripEvent X₁ X₂ x δ₁ δ₂ j) ⊆
      {ω | x - δ₁ / 2 - δ₂ / 2 < X₁ ω + X₂ ω ∧ X₁ ω + X₂ ω ≤ x + δ₁ / 2 + δ₂ / 2} := by
    intro ω hω
    obtain ⟨j, hj⟩ := mem_iUnion.mp hω
    exact ⟨by linarith [hj.1, hj.2.2.1], by linarith [hj.2.1, hj.2.2.2]⟩
  constructor
  · exact (measureReal_mono hsub1 (measure_ne_top P _)).trans_eq hsum
  · exact hsum.symm.trans_le (measureReal_mono hsub2 (measure_ne_top P _))

/-- Under independence of `X₁` and `X₂`, each strip probability in the discretization sum factors
as the product of the marginal interval probabilities. -/
theorem discretization_indep_split {X₁ X₂ : Ω → ℝ}
    (hXY : IndepFun X₁ X₂ P) (x δ₁ δ₂ : ℝ) :
    ∑' j : ℤ, P.real {ω | x - δ₂ * j - δ₁ / 2 < X₁ ω ∧ X₁ ω ≤ x - δ₂ * j + δ₁ / 2 ∧
        δ₂ * j - δ₂ / 2 < X₂ ω ∧ X₂ ω ≤ δ₂ * j + δ₂ / 2} =
      ∑' j : ℤ, P.real {ω | x - δ₂ * j - δ₁ / 2 < X₁ ω ∧ X₁ ω ≤ x - δ₂ * j + δ₁ / 2} *
        P.real {ω | δ₂ * j - δ₂ / 2 < X₂ ω ∧ X₂ ω ≤ δ₂ * j + δ₂ / 2} := by
  refine tsum_congr fun j ↦ ?_
  let s₁ : Set ℝ := Ioc (x - δ₂ * j - δ₁ / 2) (x - δ₂ * j + δ₁ / 2)
  let s₂ : Set ℝ := Ioc (δ₂ * j - δ₂ / 2) (δ₂ * j + δ₂ / 2)
  have heq : {ω | x - δ₂ * j - δ₁ / 2 < X₁ ω ∧ X₁ ω ≤ x - δ₂ * j + δ₁ / 2 ∧
      δ₂ * j - δ₂ / 2 < X₂ ω ∧ X₂ ω ≤ δ₂ * j + δ₂ / 2} = X₁ ⁻¹' s₁ ∩ X₂ ⁻¹' s₂ := by
    ext ω
    simp [s₁, s₂, and_assoc]
  have hind := hXY.measure_inter_preimage_eq_mul measurableSet_Ioc measurableSet_Ioc
    (s := s₁) (t := s₂)
  change (P {ω | x - δ₂ * j - δ₁ / 2 < X₁ ω ∧ X₁ ω ≤ x - δ₂ * j + δ₁ / 2 ∧
      δ₂ * j - δ₂ / 2 < X₂ ω ∧ X₂ ω ≤ δ₂ * j + δ₂ / 2}).toReal =
    (P (X₁ ⁻¹' s₁)).toReal * (P (X₂ ⁻¹' s₂)).toReal
  rw [heq, hind, ENNReal.toReal_mul]

end CDFAndDiscretization

section IteratedConvolution

/-- Real convolution `f ⋆[ContinuousLinearMap.mul ℝ ℝ] g` preserves nonnegativity everywhere. -/
theorem convolution_mul_nonneg {f g : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : ℝ) :
    0 ≤ (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x := by
  rw [convolution_def]
  exact integral_nonneg fun t ↦ mul_nonneg (hf t) (hg (x - t))

/-- Real convolution of two integrable probability densities is integrable with integral `1`. -/
theorem integral_convolution_mul_eq_one {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hf1 : ∫ x, f x = 1) (hg1 : ∫ x, g x = 1) :
    ∫ x, (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x = 1 := by
  rw [integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf hg,
    ContinuousLinearMap.mul_apply', hf1, hg1, one_mul]

/-- Convolution of two measures presented by nonnegative integrable densities `ρ₁` and `ρ₂`
equals the measure presented by their Bochner convolution `ρ₁ ⋆ ρ₂`. -/
private theorem conv_withDensity_ofReal_eq {ρ₁ ρ₂ : ℝ → ℝ} (hρ₁_int : Integrable ρ₁)
    (hρ₁_nn : ∀ x, 0 ≤ ρ₁ x) (hρ₂_int : Integrable ρ₂) (hρ₂_nn : ∀ x, 0 ≤ ρ₂ x) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (ρ₁ x)) ∗
        (volume.withDensity fun x ↦ ENNReal.ofReal (ρ₂ x)) =
      volume.withDensity fun x ↦
        ENNReal.ofReal ((ρ₁ ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ₂) x) := by
  let g₁ := fun x ↦ max (hρ₁_int.aestronglyMeasurable.aemeasurable.mk ρ₁ x) 0
  let g₂ := fun x ↦ max (hρ₂_int.aestronglyMeasurable.aemeasurable.mk ρ₂ x) 0
  have h₁ae : ρ₁ =ᵐ[volume] g₁ :=
    hρ₁_int.aestronglyMeasurable.aemeasurable.ae_eq_mk.mono fun x hx ↦ by
      change ρ₁ x = max _ 0
      rw [← hx, max_eq_left (hρ₁_nn x)]
  have h₂ae : ρ₂ =ᵐ[volume] g₂ :=
    hρ₂_int.aestronglyMeasurable.aemeasurable.ae_eq_mk.mono fun x hx ↦ by
      change ρ₂ x = max _ 0
      rw [← hx, max_eq_left (hρ₂_nn x)]
  have h₁m : Measurable g₁ :=
    hρ₁_int.aestronglyMeasurable.aemeasurable.measurable_mk.max measurable_const
  have h₂m : Measurable g₂ :=
    hρ₂_int.aestronglyMeasurable.aemeasurable.measurable_mk.max measurable_const
  have h₁int : Integrable g₁ := hρ₁_int.congr h₁ae
  have h₂int : Integrable g₂ := hρ₂_int.congr h₂ae
  have hconv_ae : (g₁ ⋆[ContinuousLinearMap.mul ℝ ℝ] g₂) =ᵐ[volume]
      (ρ₁ ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ₂) := by
    filter_upwards with x
    refine integral_congr_ae ?_
    have hsub := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae h₂ae
    filter_upwards [h₁ae, hsub] with y hy₁ hy₂
    simp [hy₁, hy₂]
  have hwd1 : (volume.withDensity fun x ↦ ENNReal.ofReal (ρ₁ x)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (g₁ x) :=
    withDensity_congr_ae (h₁ae.mono fun x hx ↦ congrArg ENNReal.ofReal hx)
  have hwd2 : (volume.withDensity fun x ↦ ENNReal.ofReal (ρ₂ x)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (g₂ x) :=
    withDensity_congr_ae (h₂ae.mono fun x hx ↦ congrArg ENNReal.ofReal hx)
  rw [hwd1, hwd2, MeasureTheory.conv_withDensity_ofReal_eq_withDensity_convolution h₁m h₂m
    (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) (h₁int.ae_convolution_exists _ h₂int)]
  exact withDensity_congr_ae (hconv_ae.mono fun x hx ↦ congrArg ENNReal.ofReal hx)

/-- The characteristic function of a measure presented by an integrable nonnegative density `ρ`
is the Fourier integral `∫ x, Complex.exp (t * x * I) * ρ x`. -/
theorem charFun_withDensity_ofReal {ρ : ℝ → ℝ} (hρ_int : Integrable ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (t : ℝ) :
    charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) t =
      ∫ x : ℝ, Complex.exp (t * x * Complex.I) * (ρ x : ℂ) := by
  rw [charFun_apply_real,
    TauCeti.Probability.integral_withDensity_ofReal hρ_int.aestronglyMeasurable.aemeasurable
      (.of_forall hρ_nn)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [Complex.real_smul, mul_comm]

/-- Evaluating the characteristic function of a real density at `-t` flips the sign in the
exponential phase. -/
theorem charFun_withDensity_ofReal_neg {ρ : ℝ → ℝ} (hρ_int : Integrable ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (t : ℝ) :
    charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) (-t) =
      ∫ x : ℝ, Complex.exp (-(t * x * Complex.I)) * (ρ x : ℂ) := by
  rw [charFun_withDensity_ofReal hρ_int hρ_nn (-t)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [neg_mul]

/-- Bridge to Mathlib's `2π`-normalized Fourier transform `𝓕`. -/
theorem charFun_withDensity_ofReal_neg_eq_fourier {ρ : ℝ → ℝ} (hρ_int : Integrable ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (t : ℝ) :
    charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) (-t) =
      𝓕 (fun x : ℝ ↦ (ρ x : ℂ)) ((2 * Real.pi)⁻¹ * t) := by
  rw [charFun_withDensity_ofReal_neg hρ_int hρ_nn t, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- If `X₁` and `X₂` are independent real random variables with nonnegative integrable densities
`ρ₁` and `ρ₂`, then `X₁ + X₂` has law given by the density `ρ₁ ⋆ ρ₂`. -/
theorem hasLaw_add_withDensity_convolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (hXY : IndepFun X₁ X₂ P) (hρ₁_int : Integrable ρ₁) (hρ₁_nn : ∀ x, 0 ≤ ρ₁ x)
    (hρ₂_int : Integrable ρ₂) (hρ₂_nn : ∀ x, 0 ≤ ρ₂ x)
    (hX₁ : HasLaw X₁ (volume.withDensity fun x ↦ ENNReal.ofReal (ρ₁ x)) P)
    (hX₂ : HasLaw X₂ (volume.withDensity fun x ↦ ENNReal.ofReal (ρ₂ x)) P) :
    HasLaw (X₁ + X₂)
      (volume.withDensity fun x ↦ ENNReal.ofReal ((ρ₁ ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ₂) x))
      P := by
  have hconv_law : P.map (X₁ + X₂) =
      volume.withDensity fun x ↦ ENNReal.ofReal ((ρ₁ ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ₂) x) := by
    rw [hXY.map_add_eq_map_conv_map₀ hX₁.aemeasurable hX₂.aemeasurable, hX₁.map_eq, hX₂.map_eq,
      conv_withDensity_ofReal_eq hρ₁_int hρ₁_nn hρ₂_int hρ₂_nn]
  exact ⟨hX₁.aemeasurable.add hX₂.aemeasurable, hconv_law⟩

/-- `HasPDF` and `pdf` version of binary PDF convolution for independent real random variables. -/
theorem pdf_add_eq_convolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (hXY : IndepFun X₁ X₂ P) (hρ₁_int : Integrable ρ₁) (hρ₁_nn : ∀ x, 0 ≤ ρ₁ x)
    (hρ₂_int : Integrable ρ₂) (hρ₂_nn : ∀ x, 0 ≤ ρ₂ x)
    (hX₁ : HasLaw X₁ (volume.withDensity fun x ↦ ENNReal.ofReal (ρ₁ x)) P)
    (hX₂ : HasLaw X₂ (volume.withDensity fun x ↦ ENNReal.ofReal (ρ₂ x)) P) :
    HasPDF (X₁ + X₂) P volume ∧
      pdf (X₁ + X₂) P volume =ᵐ[volume]
        fun x ↦ ENNReal.ofReal ((ρ₁ ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ₂) x) := by
  have hlaw := hasLaw_add_withDensity_convolution hXY hρ₁_int hρ₁_nn hρ₂_int hρ₂_nn hX₁ hX₂
  have hconv_meas : AEMeasurable (fun x ↦ ENNReal.ofReal
      ((ρ₁ ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ₂) x)) volume :=
    (hρ₁_int.aestronglyMeasurable.convolution _
      hρ₂_int.aestronglyMeasurable).aemeasurable.ennreal_ofReal
  exact ⟨TauCeti.Probability.hasPDF_of_hasLaw_withDensity hconv_meas hlaw,
    TauCeti.Probability.pdf_eq_of_hasLaw_withDensity hconv_meas hlaw⟩

/-- `n`-fold convolution of a tuple of real densities `ρ : Fin n → ℝ → ℝ` (for `n ≥ 1`). -/
noncomputable def foldConv : {n : ℕ} → (Fin n → ℝ → ℝ) → ℝ → ℝ
  | 0, _ => 0
  | 1, ρ => ρ 0
  | _ + 2, ρ =>
    foldConv (fun i ↦ ρ i.castSucc) ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ (Fin.last _)

@[simp]
theorem foldConv_zero (ρ : Fin 0 → ℝ → ℝ) (x : ℝ) : foldConv ρ x = 0 := by
  rw [foldConv]
  rfl

@[simp]
theorem foldConv_one (ρ : Fin 1 → ℝ → ℝ) (x : ℝ) : foldConv ρ x = ρ 0 x := by
  rw [foldConv]

@[simp]
theorem foldConv_succ_succ {n : ℕ} (ρ : Fin (n + 2) → ℝ → ℝ) (x : ℝ) :
    foldConv ρ x =
      (foldConv (fun i ↦ ρ i.castSucc) ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ (Fin.last (n + 1))) x := by
  rw [foldConv]

/-- `foldConv ρ` is nonnegative when every `ρ i` is nonnegative. -/
theorem foldConv_nonneg : ∀ {n : ℕ} {ρ : Fin n → ℝ → ℝ},
    (∀ i x, 0 ≤ ρ i x) → ∀ x, 0 ≤ foldConv ρ x
  | 0, _, _, x => by simp
  | 1, _, hnn, x => by simpa using hnn 0 x
  | _ + 2, ρ, hnn, x => by
    rw [foldConv_succ_succ]
    exact convolution_mul_nonneg (foldConv_nonneg fun i y ↦ hnn i.castSucc y) (hnn _) x

/-- `foldConv ρ` is integrable when every `ρ i` is integrable. -/
theorem integrable_foldConv : ∀ {n : ℕ} {ρ : Fin n → ℝ → ℝ},
    (∀ i, Integrable (ρ i)) → Integrable (foldConv ρ)
  | 0, ρ, _ => by
    have : foldConv ρ = 0 := by ext x; simp
    rw [this]
    exact integrable_zero ℝ ℝ volume
  | 1, ρ, hint => by
    have : foldConv ρ = ρ 0 := by ext x; simp
    rw [this]
    exact hint 0
  | _ + 2, ρ, hint => by
    have : foldConv ρ =
        foldConv (fun i ↦ ρ i.castSucc) ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ (Fin.last _) := by
      ext x; simp
    rw [this]
    exact (integrable_foldConv fun i ↦ hint i.castSucc).integrable_convolution
      (ContinuousLinearMap.mul ℝ ℝ) (hint _)

/-- The `n`-fold sum of independent real random variables with nonnegative integrable densities
`ρ i` (`1 ≤ n`) has law given by the `n`-fold convolution density `foldConv ρ`. -/
theorem hasLaw_sum_withDensity_foldConv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] :
    ∀ {n : ℕ} (_ : 1 ≤ n) {X : Fin n → Ω → ℝ} {ρ : Fin n → ℝ → ℝ},
      iIndepFun X P → (∀ i, Integrable (ρ i)) → (∀ i x, 0 ≤ ρ i x) →
      (∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (ρ i x)) P) →
      HasLaw (fun ω ↦ ∑ i, X i ω)
        (volume.withDensity fun x ↦ ENNReal.ofReal (foldConv ρ x)) P
  | 0, hn, _, _, _, _, _, _ => by omega
  | 1, _, X, ρ, _, _, _, hlaw => by
    have hsum : (fun ω ↦ ∑ i : Fin 1, X i ω) = X 0 := by ext ω; simp
    have hfc : (fun x ↦ ENNReal.ofReal (foldConv ρ x)) = fun x ↦ ENNReal.ofReal (ρ 0 x) := by
      ext x; simp
    rw [hsum, hfc]
    exact hlaw 0
  | n + 2, _, X, ρ, hind, hint, hnn, hlaw => by
    have ih := hasLaw_sum_withDensity_foldConv (n := n + 1) (by omega)
      (X := fun i : Fin (n + 1) ↦ X i.castSucc) (ρ := fun i : Fin (n + 1) ↦ ρ i.castSucc)
      (hind.precomp (Fin.castSucc_injective (n + 1))) (fun i ↦ hint i.castSucc)
      (fun i x ↦ hnn i.castSucc x) (fun i ↦ hlaw i.castSucc)
    have hsplit : (fun ω ↦ ∑ i : Fin (n + 2), X i ω) =
        (fun ω ↦ ∑ i : Fin (n + 1), X i.castSucc ω) + X (Fin.last (n + 1)) := by
      ext ω
      simp [Fin.sum_univ_castSucc]
    have hind_last : IndepFun (fun ω ↦ ∑ i : Fin (n + 1), X i.castSucc ω)
        (X (Fin.last (n + 1))) P := by
      let S : Finset (Fin (n + 2)) := Finset.univ.image Fin.castSucc
      have hnot : Fin.last (n + 1) ∉ S := by
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun x ↦ Fin.castSucc_ne_last x
      have hS := hind.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hlaw i).aemeasurable) hnot
      have heq_sum : (∑ j ∈ S, X j) = fun ω ↦ ∑ i : Fin (n + 1), X i.castSucc ω := by
        ext ω
        simp only [Finset.sum_apply, S,
          Finset.sum_image (fun a _ b _ hab ↦ Fin.castSucc_injective _ hab)]
      rwa [heq_sum] at hS
    have hadd := hasLaw_add_withDensity_convolution hind_last
      (integrable_foldConv fun i ↦ hint i.castSucc)
      (fun y ↦ foldConv_nonneg (fun i ↦ hnn i.castSucc) y)
      (hint (Fin.last (n + 1))) (hnn (Fin.last (n + 1))) ih (hlaw (Fin.last (n + 1)))
    simpa only [hsplit, foldConv] using hadd

/-- Iterated `n`-fold convolution of a single function `f : ℝ → ℝ`. For `n = 1` it is `f`; for
`n ≥ 1`, `iterConv f (n + 1) = iterConv f n ⋆ f`. -/
noncomputable def iterConv (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => 0
  | 1 => f
  | n + 2 => iterConv f (n + 1) ⋆[ContinuousLinearMap.mul ℝ ℝ] f

@[simp]
theorem iterConv_zero_apply (f : ℝ → ℝ) (x : ℝ) : iterConv f 0 x = 0 := by
  rw [iterConv]
  rfl

@[simp]
theorem iterConv_one_apply (f : ℝ → ℝ) (x : ℝ) : iterConv f 1 x = f x := by
  rw [iterConv]

theorem iterConv_one (f : ℝ → ℝ) : iterConv f 1 = f := by
  ext x
  exact iterConv_one_apply f x

theorem iterConv_succ_of_pos (f : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    iterConv f (n + 1) = iterConv f n ⋆[ContinuousLinearMap.mul ℝ ℝ] f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [iterConv]

/-- `iterConv f n` agrees with `foldConv (fun _ : Fin n ↦ f)` for every `n`. -/
theorem iterConv_eq_foldConv (f : ℝ → ℝ) :
    ∀ n : ℕ, iterConv f n = foldConv (fun _ : Fin n ↦ f)
  | 0 => by ext x; simp
  | 1 => by ext x; simp
  | n + 2 => by
    rw [iterConv_succ_of_pos f (by omega), iterConv_eq_foldConv f (n + 1)]
    ext x
    simp

theorem iterConv_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∀ n x, 0 ≤ iterConv f n x
  | 0, x => by simp
  | 1, x => by simp [hf x]
  | n + 2, x => by
    rw [iterConv_succ_of_pos f (by omega)]
    exact convolution_mul_nonneg (iterConv_nonneg hf (n + 1)) hf x

theorem integrable_iterConv {f : ℝ → ℝ} (hf : Integrable f) :
    ∀ n, Integrable (iterConv f n)
  | 0 => by
    have : iterConv f 0 = 0 := by ext x; simp
    rw [this]
    exact integrable_zero _ _ _
  | 1 => by rw [iterConv_one]; exact hf
  | n + 2 => by
    rw [iterConv_succ_of_pos f (by omega)]
    exact (integrable_iterConv hf (n + 1)).integrable_convolution
      (ContinuousLinearMap.mul ℝ ℝ) hf

theorem integral_iterConv_eq_one {f : ℝ → ℝ} (hf : Integrable f) (hf1 : ∫ x, f x = 1) :
    ∀ {n : ℕ}, 1 ≤ n → ∫ x, iterConv f n x = 1
  | 0, hn => by omega
  | 1, _ => by rw [iterConv_one]; exact hf1
  | n + 2, _ => by
    rw [iterConv_succ_of_pos f (by omega)]
    exact integral_convolution_mul_eq_one (integrable_iterConv hf (n + 1)) hf
      (integral_iterConv_eq_one hf hf1 (by omega)) hf1

/-- The characteristic function of the `n`-fold convolution density `iterConv f n` (`n ≥ 1`) is
the `n`-th power of the characteristic function of `f`. -/
theorem charFun_withDensity_iterConv {f : ℝ → ℝ} (hf_int : Integrable f)
    (hf_nn : ∀ x, 0 ≤ f x) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ t : ℝ,
      charFun (volume.withDensity fun x ↦ ENNReal.ofReal (iterConv f n x)) t =
        (charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) t) ^ n
  | 0, hn, _ => by omega
  | 1, _, t => by simp
  | n + 2, _, t => by
    have h_rec := iterConv_succ_of_pos f (n := n + 1) (by omega)
    have hind := charFun_withDensity_iterConv hf_int hf_nn (n := n + 1) (by omega) t
    have h1 := integrable_iterConv hf_int (n + 1)
    have h1nn := iterConv_nonneg hf_nn (n + 1)
    have hf_wd : (volume.withDensity fun x ↦ ENNReal.ofReal (iterConv f (n + 2) x)) =
        (volume.withDensity fun x ↦ ENNReal.ofReal (iterConv f (n + 1) x)) ∗
        (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
      rw [h_rec, ← conv_withDensity_ofReal_eq h1 h1nn hf_int hf_nn]
    have hfin₁ : IsFiniteMeasure
        (volume.withDensity fun x ↦ ENNReal.ofReal (iterConv f (n + 1) x)) :=
      ⟨by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal h1 (.of_forall h1nn)]
        exact ENNReal.ofReal_lt_top⟩
    have hfin₂ : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
      ⟨by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall hf_nn)]
        exact ENNReal.ofReal_lt_top⟩
    rw [hf_wd, charFun_conv, hind, ← pow_succ]

end IteratedConvolution

section RescalingAndPhiN

/-- The `ℓ`-rescaled density `ρ_ℓ(x) = ℓ⁻¹ ρ(ℓ⁻¹ x)` for `ℓ > 0`. -/
noncomputable def scaleDensity (ρ : ℝ → ℝ) (ℓ x : ℝ) : ℝ :=
  ℓ⁻¹ * ρ (ℓ⁻¹ * x)

@[simp]
theorem scaleDensity_apply (ρ : ℝ → ℝ) (ℓ x : ℝ) :
    scaleDensity ρ ℓ x = ℓ⁻¹ * ρ (ℓ⁻¹ * x) := by
  rw [scaleDensity]

theorem scaleDensity_nonneg {ρ : ℝ → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (x : ℝ) :
    0 ≤ scaleDensity ρ ℓ x := by
  rw [scaleDensity_apply]
  exact mul_nonneg (inv_nonneg.mpr hℓ) (hρ_nn _)

theorem integrable_scaleDensity {ρ : ℝ → ℝ} (hρ : Integrable ρ) {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    Integrable (scaleDensity ρ ℓ) := by
  rw [show scaleDensity ρ ℓ = fun x ↦ ℓ⁻¹ * ρ (ℓ⁻¹ * x) from funext (scaleDensity_apply ρ ℓ)]
  exact (hρ.comp_mul_left' (inv_ne_zero hℓ)).const_mul ℓ⁻¹

theorem integral_scaleDensity {ρ : ℝ → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ x, scaleDensity ρ ℓ x = ∫ x, ρ x := by
  simp_rw [scaleDensity_apply, integral_const_mul]
  rw [Measure.integral_comp_inv_mul_left ρ ℓ, abs_of_pos hℓ, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hℓ.ne', one_mul]

theorem withDensity_scaleDensity_eq_map {ρ : ℝ → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (scaleDensity ρ ℓ x)) =
      (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map (fun x ↦ ℓ * x) := by
  have hmap := TauCeti.Probability.map_affine_withDensity_volume (a := 0) (b := ℓ)
    (fun x ↦ ENNReal.ofReal (ρ x)) hℓ.ne'
  simp only [zero_add] at hmap
  rw [hmap]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  simp only [TauCeti.Probability.affineDensity_apply, sub_zero, div_eq_inv_mul,
    abs_of_pos hℓ, scaleDensity_apply]
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hℓ.le), mul_comm ℓ⁻¹ y]

theorem charFun_scaleDensity {ρ : ℝ → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) :
    charFun (volume.withDensity fun x ↦ ENNReal.ofReal (scaleDensity ρ ℓ x)) t =
      charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) (ℓ * t) := by
  rw [withDensity_scaleDensity_eq_map hℓ,
    show (fun x : ℝ ↦ ℓ * x) = (fun x ↦ 0 + ℓ * x) by ext; simp,
    TauCeti.Probability.charFun_map_affine]
  simp

/-- The step scaling factor `h_N = √(σ / N)`. -/
noncomputable def stepScale (σ N : ℕ) : ℝ :=
  Real.sqrt ((σ : ℝ) / (N : ℝ))

theorem stepScale_def (σ N : ℕ) : stepScale σ N = Real.sqrt ((σ : ℝ) / (N : ℝ)) := by
  rw [stepScale]

theorem stepScale_pos {σ N : ℕ} (hσ : 1 ≤ σ) (hN : 1 ≤ N) : 0 < stepScale σ N := by
  rw [stepScale_def]
  exact Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hσ) (Nat.cast_pos.mpr hN))

theorem stepScale_sq {σ N : ℕ} : stepScale σ N ^ 2 = (σ : ℝ) / (N : ℝ) := by
  rw [stepScale_def]
  exact Real.sq_sqrt (div_nonneg (Nat.cast_nonneg σ) (Nat.cast_nonneg N))

/-- The `N`-fold convolution `Φ_N = ρ_{h_N} * ⋯ * ρ_{h_N}` with step scale `h_N = √(σ / N)`. -/
noncomputable def scaledIterConv (ρ : ℝ → ℝ) (σ N : ℕ) : ℝ → ℝ :=
  iterConv (scaleDensity ρ (stepScale σ N)) N

theorem scaledIterConv_def (ρ : ℝ → ℝ) (σ N : ℕ) :
    scaledIterConv ρ σ N = iterConv (scaleDensity ρ (stepScale σ N)) N := by
  rw [scaledIterConv]

theorem scaledIterConv_nonneg {ρ : ℝ → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x) (σ N : ℕ) (x : ℝ) :
    0 ≤ scaledIterConv ρ σ N x := by
  rw [scaledIterConv_def, stepScale_def]
  exact iterConv_nonneg (scaleDensity_nonneg hρ_nn (Real.sqrt_nonneg _)) N x

theorem integrable_scaledIterConv {ρ : ℝ → ℝ} (hρ_int : Integrable ρ) {σ N : ℕ}
    (hσ : 1 ≤ σ) (hN : 1 ≤ N) :
    Integrable (scaledIterConv ρ σ N) := by
  rw [scaledIterConv_def]
  exact integrable_iterConv (integrable_scaleDensity hρ_int (stepScale_pos hσ hN).ne') N

theorem integral_scaledIterConv_eq_one {ρ : ℝ → ℝ} (hρ_int : Integrable ρ)
    (hρ_mass : ∫ x, ρ x = 1) {σ N : ℕ} (hσ : 1 ≤ σ) (hN : 1 ≤ N) :
    ∫ x, scaledIterConv ρ σ N x = 1 := by
  have hpos := stepScale_pos hσ hN
  rw [scaledIterConv_def]
  exact integral_iterConv_eq_one (integrable_scaleDensity hρ_int hpos.ne')
    (by rw [integral_scaleDensity hpos, hρ_mass]) hN

/-- Characteristic function of `Φ_N`: `charFun (Φ_N) y = (charFun ρ (h_N * y)) ^ N`. -/
theorem charFun_scaledIterConv {ρ : ℝ → ℝ} (hρ_int : Integrable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    {σ N : ℕ} (hσ : 1 ≤ σ) (hN : 1 ≤ N) (y : ℝ) :
    charFun (volume.withDensity fun x ↦ ENNReal.ofReal (scaledIterConv ρ σ N x)) y =
      (charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) (stepScale σ N * y)) ^ N := by
  have hpos := stepScale_pos hσ hN
  rw [scaledIterConv_def, charFun_withDensity_iterConv
    (integrable_scaleDensity hρ_int hpos.ne') (scaleDensity_nonneg hρ_nn hpos.le) hN y,
    charFun_scaleDensity hpos y]

/-- Probabilistic connection to Section 1: for `N ≥ 1` independent identically distributed random
variables `X₁, …, X_N` with common density `ρ`, the scaled sum `h_N • ∑ i, X_i` has density
`scaledIterConv ρ σ N`. -/
theorem hasLaw_scaled_sum_eq_scaledIterConv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ρ : ℝ → ℝ} (hρ_int : Integrable ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) {σ N : ℕ} (hσ : 1 ≤ σ) (hN : 1 ≤ N)
    {X : Fin N → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) P) :
    HasLaw (fun ω ↦ stepScale σ N * ∑ i, X i ω)
      (volume.withDensity fun x ↦ ENNReal.ofReal (scaledIterConv ρ σ N x)) P := by
  have hpos := stepScale_pos hσ hN
  let Y : Fin N → Ω → ℝ := fun i ω ↦ stepScale σ N * X i ω
  have hY_ind : iIndepFun Y P :=
    hind.comp (fun _ x ↦ stepScale σ N * x) (fun _ ↦ measurable_const_mul _)
  have hmul_law : HasLaw (fun x : ℝ ↦ stepScale σ N * x)
      (volume.withDensity fun x ↦ ENNReal.ofReal (scaleDensity ρ (stepScale σ N) x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) :=
    ⟨(measurable_const_mul _).aemeasurable, (withDensity_scaleDensity_eq_map hpos).symm⟩
  have hY_law : ∀ i, HasLaw (Y i)
      (volume.withDensity fun x ↦ ENNReal.ofReal (scaleDensity ρ (stepScale σ N) x)) P :=
    fun i ↦ hmul_law.comp (hlaw i)
  have hsum_law := hasLaw_sum_withDensity_foldConv hN hY_ind
    (fun _ ↦ integrable_scaleDensity hρ_int hpos.ne')
    (fun _ x ↦ scaleDensity_nonneg hρ_nn hpos.le x) hY_law
  have heq_fn : (fun ω ↦ stepScale σ N * ∑ i, X i ω) = (fun ω ↦ ∑ i, Y i ω) := by
    ext ω
    simp [Y, Finset.mul_sum]
  rw [heq_fn, scaledIterConv_def, iterConv_eq_foldConv]
  exact hsum_law

end RescalingAndPhiN

end Papers.arxiv_2412_15648
