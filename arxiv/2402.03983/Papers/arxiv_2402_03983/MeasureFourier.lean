module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, "A note on the completeness
   of Fourier-based metrics on measures", arXiv:2402.03983, https://arxiv.org/abs/2402.03983v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Defs
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.Jordan
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Complex Borel Measure Fourier Transforms, Moments, and Fourier Metrics

Foundational analytic and measure-theoretic machinery for complex finite Borel measures on
$\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), formalized under standard Lean axioms from Evan
Randles, *A note on the completeness of Fourier-based metrics on measures*
(`arXiv:2402.03983v2`):

1. **Multi-indices and monomials**: order `multiIndexOrder`, multi-factorial
   `multiIndexFactorial`, coordinate monomials `coordMonomial`, and canonical coordinate word
   representations `multiIndexWords`.
2. **Complex Borel measure Fourier transform**: $\widehat{\mu}(\xi) =
   \int_{\mathbb{R}^d} e^{-i \langle x, \xi \rangle}\,\mathrm{d}\mu(x)$ (`fourierTransform`),
   integrability, total-variation bound, continuity, linearity, density formula, and uniqueness
   (`ext_of_fourierTransform`, `fourierTransform_injective`) via real/imaginary Jordan
   decompositions.
3. **Moments, moment spaces, and Fourier metrics**: finite-moment predicate `HasFiniteMoment`,
   multi-index moments `moment`, prescribed-moment spaces `momentMeasureSet` /
   `MomentMeasureSpace`, and the Fourier-based distance `fourierDist`.
4. **Moments and smoothness**: if $\mu$ has finite absolute moment of order $m$, then
   $\widehat{\mu} \in C^m(\mathbb{R}^d)$ (`contDiff_fourierTransform`) and its iterated
   coordinate derivatives satisfy
   $\partial^\alpha \widehat{\mu}(\xi) = (-i)^{|\alpha|} \int_{\mathbb{R}^d}
   x^\alpha e^{-i \langle x, \xi \rangle}\,\mathrm{d}\mu(x)$
   (`coordinateDeriv_fourierTransform`, `multiIndexDeriv_fourierTransform`,
   `multiIndexDeriv_fourierTransform_zero`).

## Main declarations

* `MultiIndex`, `multiIndexOrder`, `multiIndexFactorial`, `coordMonomial`, `multiIndexWords`
* `fourierTransform`, `integrable_exp_neg_inner_I`, `norm_fourierTransform_le`,
  `continuous_fourierTransform`, `fourierTransform_sub`, `fourierTransform_add`,
  `fourierTransform_withDensityᵥ`, `ext_of_fourierTransform`, `fourierTransform_injective`
* `HasFiniteMoment`, `moment`, `momentMeasureSet`, `MomentMeasureSpace`, `fourierDist`,
  `fourierDist_self`, `fourierDist_nonneg`, `fourierDist_comm`, `fourierDist_triangle`
* `contDiff_fourierTransform`, `coordinateDeriv_fourierTransform`,
  `multiIndexDeriv_fourierTransform`, `multiIndexDeriv_fourierTransform_zero`

## Source correspondence

* `main.tex`:
  * Introduction: `fourierTransform`, `ext_of_fourierTransform`, `fourierTransform_injective`,
    `HasFiniteMoment`, `moment`, `momentMeasureSet`, `MomentMeasureSpace`, `fourierDist`
  * `\label{lem:MomentsAndSmoothness}`: `contDiff_fourierTransform`,
    `coordinateDeriv_fourierTransform`, `multiIndexDeriv_fourierTransform`,
    `multiIndexDeriv_fourierTransform_zero`

## Formalization Notes
None.
-/

public section
noncomputable section

open MeasureTheory
open scoped MeasureTheory InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2402_03983

/-! ### 1. Multi-indices and monomials -/

/-- A multi-index of dimension `d`, represented as a tuple of `d` natural numbers. -/
abbrev MultiIndex (d : ℕ) := Fin d → ℕ

/-- The total order `|β| = ∑ j, β j` of a multi-index `β`. -/
@[expose] def multiIndexOrder {d : ℕ} (β : MultiIndex d) : ℕ := ∑ j : Fin d, β j

lemma multiIndexOrder_def {d : ℕ} (β : MultiIndex d) :
    multiIndexOrder β = ∑ j : Fin d, β j := rfl

@[simp]
lemma multiIndexOrder_zero (d : ℕ) : multiIndexOrder (0 : MultiIndex d) = 0 := by
  simp [multiIndexOrder_def]

@[simp]
lemma multiIndexOrder_single {d : ℕ} (j : Fin d) (k : ℕ) :
    multiIndexOrder (Pi.single j k) = k := by
  simp [multiIndexOrder_def]

/-- The multi-index factorial `β! = ∏ j, (β j)!`. -/
@[expose] def multiIndexFactorial {d : ℕ} (β : MultiIndex d) : ℕ :=
  ∏ j : Fin d, Nat.factorial (β j)

lemma multiIndexFactorial_def {d : ℕ} (β : MultiIndex d) :
    multiIndexFactorial β = ∏ j : Fin d, Nat.factorial (β j) := rfl

lemma multiIndexFactorial_pos {d : ℕ} (β : MultiIndex d) : 0 < multiIndexFactorial β :=
  Finset.prod_pos fun j _ ↦ Nat.factorial_pos (β j)

lemma multiIndexFactorial_ne_zero {d : ℕ} (β : MultiIndex d) : multiIndexFactorial β ≠ 0 :=
  (multiIndexFactorial_pos β).ne'

@[simp]
lemma multiIndexFactorial_zero (d : ℕ) : multiIndexFactorial (0 : MultiIndex d) = 1 := by
  simp [multiIndexFactorial_def]

/-- The coordinate monomial `x^β = ∏ j, x j ^ β j` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def coordMonomial {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (β : MultiIndex d) : ℝ :=
  ∏ j : Fin d, x j ^ β j

lemma coordMonomial_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (β : MultiIndex d) :
    coordMonomial x β = ∏ j : Fin d, x j ^ β j := rfl

@[simp]
lemma coordMonomial_zero_right {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    coordMonomial x 0 = 1 := by
  simp [coordMonomial_def]

lemma coordMonomial_zero_left {d : ℕ} {β : MultiIndex d} (hβ : β ≠ 0) :
    coordMonomial (0 : EuclideanSpace ℝ (Fin d)) β = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hβ
  have hj0 : β j ≠ 0 := hj
  rw [coordMonomial_def]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj0])

@[fun_prop]
lemma continuous_coordMonomial {d : ℕ} (β : MultiIndex d) :
    Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ coordMonomial x β := by
  classical
  simp only [coordMonomial_def]
  have hprod : ∀ s : Finset (Fin d),
      Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j ∈ s, x j ^ β j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert j s hj ih =>
      simp_rw [Finset.prod_insert hj]
      exact ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).pow (β j)).mul ih
  exact hprod Finset.univ

lemma abs_coordMonomial_le_pow {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (β : MultiIndex d) :
    |coordMonomial x β| ≤ ‖x‖ ^ multiIndexOrder β := by
  rw [coordMonomial_def, multiIndexOrder_def, Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [abs_pow]
  gcongr with j
  exact PiLp.norm_apply_le x j

/-- The canonical word of coordinate indices repeating each `j : Fin d` `β j` times. -/
@[expose] def multiIndexWords {d : ℕ} (β : MultiIndex d) : List (Fin d) :=
  (List.finRange d).flatMap fun j ↦ List.replicate (β j) j

lemma multiIndexWords_def {d : ℕ} (β : MultiIndex d) :
    multiIndexWords β = (List.finRange d).flatMap fun j ↦ List.replicate (β j) j := rfl

@[simp]
lemma length_multiIndexWords {d : ℕ} (β : MultiIndex d) :
    (multiIndexWords β).length = multiIndexOrder β := by
  rw [multiIndexWords_def, multiIndexOrder_def, List.length_flatMap]
  simp [Fin.sum_univ_def]

@[simp]
lemma count_multiIndexWords {d : ℕ} (β : MultiIndex d) (j : Fin d) :
    (multiIndexWords β).count j = β j := by
  rw [multiIndexWords_def, List.count_flatMap, ← Fin.sum_univ_def]
  simp [List.count_replicate]

@[simp]
lemma multiIndexWords_zero (d : ℕ) : multiIndexWords (0 : MultiIndex d) = [] := by
  simp [multiIndexWords_def, List.flatMap_eq_nil_iff]

private lemma prod_map_multiIndexWords {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (β : MultiIndex d) :
    ((multiIndexWords β).map fun j ↦ (x j : ℂ)).prod = (coordMonomial x β : ℂ) := by
  rw [multiIndexWords_def, List.map_flatMap]
  change (((List.finRange d).map fun j ↦
      (List.replicate (β j) j).map fun i ↦ (x i : ℂ)).flatten).prod =
    (coordMonomial x β : ℂ)
  rw [List.prod_flatten]
  simp only [List.map_map, Function.comp_def, List.map_replicate, List.prod_replicate]
  rw [← Fin.prod_univ_def, coordMonomial_def]
  push_cast
  rfl

/-! ### 2. Complex Borel measure Fourier transform -/

/-- The Fourier transform of a complex finite Borel measure `μ` on `EuclideanSpace ℝ (Fin d)`,
defined by `fourierTransform μ ξ = ∫ᵛ x, exp (-i ⟪x, ξ⟫) ∂[mul ℝ ℂ; μ]`. -/
@[expose] def fourierTransform {d : ℕ}
    (μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ᵛ x, Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

lemma fourierTransform_def {d : ℕ}
    (μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierTransform μ ξ =
      ∫ᵛ x, Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
  rfl

private lemma norm_exp_neg_inner_I {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I))‖ = 1 := by
  rw [show -((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) = ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

lemma integrable_exp_neg_inner_I {d : ℕ}
    (μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    μ.Integrable fun x ↦ Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) := by fun_prop
  exact (MeasureTheory.integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
    (MeasureTheory.ae_of_all _ fun x ↦ by rw [norm_exp_neg_inner_I])

lemma norm_fourierTransform_le {d : ℕ}
    (μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖fourierTransform μ ξ‖ ≤ μ.variation.real Set.univ := by
  rw [fourierTransform_def]
  refine (MeasureTheory.VectorMeasure.norm_integral_le_integral_norm).trans ?_
  have hmul : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ 1 := by
    rw [← coe_nnNorm, ContinuousLinearMap.opNNNorm_mul, NNReal.coe_one]
  calc ‖ContinuousLinearMap.mul ℝ ℂ‖ *
        ∫ x, ‖Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I))‖ ∂μ.variation
      ≤ 1 * ∫ _, (1 : ℝ) ∂μ.variation := by
        refine mul_le_mul hmul (le_of_eq (MeasureTheory.integral_congr_ae
          (MeasureTheory.ae_of_all _ fun x ↦ norm_exp_neg_inner_I x ξ)))
          (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) zero_le_one
    _ = μ.variation.real Set.univ := by simp

private lemma integral_scalarMeasureOfReal_eq {X : Type*} [MeasurableSpace X]
    (σ : MeasureTheory.SignedMeasure X) {f : X → ℂ} (hf : σ.Integrable f) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ;
        (MeasureTheory.VectorMeasure.scalarMeasureOfReal σ : MeasureTheory.ComplexMeasure X)] =
      ∫ x, f x ∂σ.toJordanDecomposition.posPart -
        ∫ x, f x ∂σ.toJordanDecomposition.negPart := by
  set P := σ.toJordanDecomposition.posPart
  set N := σ.toJordanDecomposition.negPart
  have hvar : σ.variation = P + N :=
    (MeasureTheory.SignedMeasure.totalVariation_eq_variation σ).symm
  have hfPN : MeasureTheory.Integrable f (P + N) := hvar ▸ hf
  have hfP : MeasureTheory.Integrable f P := hfPN.left_of_add_measure
  have hfN : MeasureTheory.Integrable f N := hfPN.right_of_add_measure
  have hre : σ.Integrable fun x ↦ (f x).re := hf.re
  have him : σ.Integrable fun x ↦ (f x).im := hf.im
  set ν : MeasureTheory.ComplexMeasure X := MeasureTheory.VectorMeasure.scalarMeasureOfReal σ
  have hre' : ν.Integrable fun x ↦ ((f x).re : ℂ) :=
    (MeasureTheory.VectorMeasure.integrable_scalarMeasureOfReal_iff.2 hre).ofReal
  have him' : ν.Integrable fun x ↦ Complex.I * ((f x).im : ℂ) :=
    ((MeasureTheory.VectorMeasure.integrable_scalarMeasureOfReal_iff.2 him).ofReal).const_mul
      Complex.I
  have hsplit : (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) =
      (∫ᵛ x, ((f x).re : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) +
        Complex.I * (∫ᵛ x, ((f x).im : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) := by
    rw [← MeasureTheory.VectorMeasure.integral_const_mul,
      ← MeasureTheory.VectorMeasure.integral_fun_add hre' him']
    refine MeasureTheory.VectorMeasure.integral_congr_ae (MeasureTheory.ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [mul_comm Complex.I, Complex.re_add_im]
  dsimp only [ν] at hsplit
  have hre_eq : ∫ᵛ x, ((f x).re : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ;
      MeasureTheory.VectorMeasure.scalarMeasureOfReal σ] =
      ∫ᵛ x, (f x).re ∂[ContinuousLinearMap.mul ℝ ℝ; σ] :=
    MeasureTheory.VectorMeasure.integral_ofReal_scalarMeasureOfReal
  have him_eq : ∫ᵛ x, ((f x).im : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ;
      MeasureTheory.VectorMeasure.scalarMeasureOfReal σ] =
      ∫ᵛ x, (f x).im ∂[ContinuousLinearMap.mul ℝ ℝ; σ] :=
    MeasureTheory.VectorMeasure.integral_ofReal_scalarMeasureOfReal
  rw [hsplit, hre_eq, him_eq,
    MeasureTheory.VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ hre,
    MeasureTheory.VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ him,
    ← integral_re_add_im hfP, ← integral_re_add_im hfN]
  change ((∫ x, (f x).re ∂P - ∫ x, (f x).re ∂N : ℝ) : ℂ) +
      Complex.I * ((∫ x, (f x).im ∂P - ∫ x, (f x).im ∂N : ℝ) : ℂ) =
    (((∫ x, (f x).re ∂P : ℝ) : ℂ) + ((∫ x, (f x).im ∂P : ℝ) : ℂ) * Complex.I) -
      (((∫ x, (f x).re ∂N : ℝ) : ℂ) + ((∫ x, (f x).im ∂N : ℝ) : ℂ) * Complex.I)
  push_cast
  ring

private lemma integral_complexMeasure_split {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.ComplexMeasure X) {f : X → ℂ} (hf : μ.Integrable f) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
      (∫ x, f x ∂(MeasureTheory.VectorMeasure.scalarMeasureRealPart
          μ).toJordanDecomposition.posPart -
        ∫ x, f x ∂(MeasureTheory.VectorMeasure.scalarMeasureRealPart
          μ).toJordanDecomposition.negPart) +
      Complex.I *
        (∫ x, f x ∂(MeasureTheory.VectorMeasure.scalarMeasureImagPart
            μ).toJordanDecomposition.posPart -
          ∫ x, f x ∂(MeasureTheory.VectorMeasure.scalarMeasureImagPart
            μ).toJordanDecomposition.negPart) := by
  set σ₁ := MeasureTheory.VectorMeasure.scalarMeasureRealPart μ
  set σ₂ := MeasureTheory.VectorMeasure.scalarMeasureImagPart μ
  have hf₁ : σ₁.Integrable f := hf.scalarMeasureRealPart
  have hf₂ : σ₂.Integrable f := hf.scalarMeasureImagPart
  have hf₁' : (MeasureTheory.VectorMeasure.scalarMeasureOfReal σ₁ :
      MeasureTheory.ComplexMeasure X).Integrable f :=
    MeasureTheory.VectorMeasure.integrable_scalarMeasureOfReal_iff.2 hf₁
  have hf₂' : (MeasureTheory.VectorMeasure.scalarMeasureOfReal σ₂ :
      MeasureTheory.ComplexMeasure X).Integrable f :=
    MeasureTheory.VectorMeasure.integrable_scalarMeasureOfReal_iff.2 hf₂
  have hf₂'' : ((RCLike.I : ℂ) • (MeasureTheory.VectorMeasure.scalarMeasureOfReal σ₂ :
      MeasureTheory.ComplexMeasure X)).Integrable f := by
    rw [MeasureTheory.VectorMeasure.Integrable, MeasureTheory.VectorMeasure.variation_smul,
      ENNReal.smul_def]
    exact hf₂'.smul_measure ENNReal.coe_ne_top
  conv_lhs => rw [← MeasureTheory.VectorMeasure.scalarMeasureOfReal_realPart_add_I_smul_imagPart μ]
  rw [MeasureTheory.VectorMeasure.integral_add_vectorMeasure hf₁' hf₂'',
    MeasureTheory.VectorMeasure.integral_smul_vectorMeasure_mul,
    integral_scalarMeasureOfReal_eq σ₁ hf₁, integral_scalarMeasureOfReal_eq σ₂ hf₂]
  rfl

private lemma integral_exp_neg_inner_I_eq_fourierMeasure {d : ℕ}
    (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ∫ x, Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) ∂P =
      MeasureTheory.fourierMeasure P ((2 * Real.pi)⁻¹ • ξ) := by
  rw [MeasureTheory.fourierMeasure_def]
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all P fun x ↦ ?_)
  dsimp only
  rw [MeasureTheory.expChar_def, real_inner_smul_left, real_inner_comm ξ x]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  congr 1
  push_cast
  field_simp [hpi]

private lemma fourierTransform_eq_fourierMeasure {d : ℕ}
    (μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierTransform μ ξ =
      (MeasureTheory.fourierMeasure (MeasureTheory.VectorMeasure.scalarMeasureRealPart
          μ).toJordanDecomposition.posPart ((2 * Real.pi)⁻¹ • ξ) -
        MeasureTheory.fourierMeasure (MeasureTheory.VectorMeasure.scalarMeasureRealPart
          μ).toJordanDecomposition.negPart ((2 * Real.pi)⁻¹ • ξ)) +
      Complex.I *
        (MeasureTheory.fourierMeasure (MeasureTheory.VectorMeasure.scalarMeasureImagPart
            μ).toJordanDecomposition.posPart ((2 * Real.pi)⁻¹ • ξ) -
          MeasureTheory.fourierMeasure (MeasureTheory.VectorMeasure.scalarMeasureImagPart
            μ).toJordanDecomposition.negPart ((2 * Real.pi)⁻¹ • ξ)) := by
  rw [fourierTransform_def, integral_complexMeasure_split μ (integrable_exp_neg_inner_I μ ξ)]
  simp only [integral_exp_neg_inner_I_eq_fourierMeasure]

@[fun_prop]
lemma continuous_fourierTransform {d : ℕ}
    (μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))) :
    Continuous (fourierTransform μ) := by
  have h : fourierTransform μ = fun ξ ↦
      (MeasureTheory.fourierMeasure (MeasureTheory.VectorMeasure.scalarMeasureRealPart
          μ).toJordanDecomposition.posPart ((2 * Real.pi)⁻¹ • ξ) -
        MeasureTheory.fourierMeasure (MeasureTheory.VectorMeasure.scalarMeasureRealPart
          μ).toJordanDecomposition.negPart ((2 * Real.pi)⁻¹ • ξ)) +
      Complex.I *
        (MeasureTheory.fourierMeasure (MeasureTheory.VectorMeasure.scalarMeasureImagPart
            μ).toJordanDecomposition.posPart ((2 * Real.pi)⁻¹ • ξ) -
          MeasureTheory.fourierMeasure (MeasureTheory.VectorMeasure.scalarMeasureImagPart
            μ).toJordanDecomposition.negPart ((2 * Real.pi)⁻¹ • ξ)) :=
    funext (fourierTransform_eq_fourierMeasure μ)
  rw [h]
  fun_prop

lemma fourierTransform_sub {d : ℕ}
    (μ ν : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierTransform (μ - ν) ξ = fourierTransform μ ξ - fourierTransform ν ξ :=
  MeasureTheory.VectorMeasure.integral_sub_vectorMeasure
    (integrable_exp_neg_inner_I μ ξ) (integrable_exp_neg_inner_I ν ξ)

lemma fourierTransform_add {d : ℕ}
    (μ ν : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierTransform (μ + ν) ξ = fourierTransform μ ξ + fourierTransform ν ξ :=
  MeasureTheory.VectorMeasure.integral_add_vectorMeasure
    (integrable_exp_neg_inner_I μ ξ) (integrable_exp_neg_inner_I ν ξ)

lemma fourierTransform_withDensityᵥ {d : ℕ}
    (ν : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : MeasureTheory.Integrable g ν)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierTransform (ν.withDensityᵥ g) ξ =
      ∫ x, Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) * g x ∂ν := by
  rw [fourierTransform_def, MeasureTheory.VectorMeasure.integral_mul_withDensityᵥ hg]

private lemma signedMeasure_eq_of_jordan_add_eq {X : Type*} [MeasurableSpace X]
    {σ₁ σ₂ : MeasureTheory.SignedMeasure X}
    (h : σ₁.toJordanDecomposition.posPart + σ₂.toJordanDecomposition.negPart =
      σ₂.toJordanDecomposition.posPart + σ₁.toJordanDecomposition.negPart) :
    σ₁ = σ₂ := by
  have hs : (σ₁.toJordanDecomposition.posPart + σ₂.toJordanDecomposition.negPart).toSignedMeasure =
      (σ₂.toJordanDecomposition.posPart + σ₁.toJordanDecomposition.negPart).toSignedMeasure := by
    ext s hs
    simp [MeasureTheory.Measure.toSignedMeasure_apply_measurable hs, h]
  rw [MeasureTheory.Measure.toSignedMeasure_add, MeasureTheory.Measure.toSignedMeasure_add] at hs
  have hsub := sub_eq_sub_iff_add_eq_add.mpr hs
  change σ₁.toJordanDecomposition.toSignedMeasure = σ₂.toJordanDecomposition.toSignedMeasure at hsub
  rwa [σ₁.toSignedMeasure_toJordanDecomposition, σ₂.toSignedMeasure_toJordanDecomposition] at hsub

/-- **Fourier uniqueness for complex Borel measures**: two complex finite Borel measures on
`EuclideanSpace ℝ (Fin d)` with the same Fourier transform are equal. -/
theorem ext_of_fourierTransform {d : ℕ}
    {μ ν : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))}
    (h : fourierTransform μ = fourierTransform ν) : μ = ν := by
  set σ₁ := MeasureTheory.VectorMeasure.scalarMeasureRealPart μ
  set σ₂ := MeasureTheory.VectorMeasure.scalarMeasureImagPart μ
  set τ₁ := MeasureTheory.VectorMeasure.scalarMeasureRealPart ν
  set τ₂ := MeasureTheory.VectorMeasure.scalarMeasureImagPart ν
  have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hneg (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
      (ζ : EuclideanSpace ℝ (Fin d)) :
      (starRingEnd ℂ) (MeasureTheory.fourierMeasure P (-ζ)) =
        MeasureTheory.fourierMeasure P ζ := by
    rw [MeasureTheory.fourierMeasure_neg, ← Complex.star_def, star_star]
  have hre : σ₁ = τ₁ := by
    refine signedMeasure_eq_of_jordan_add_eq (MeasureTheory.Measure.ext_of_fourierMeasure
      (funext fun ζ ↦ ?_))
    set ξ := (2 * Real.pi) • ζ
    have hζ : (2 * Real.pi)⁻¹ • ξ = ζ := by rw [smul_smul, inv_mul_cancel₀ hpi, one_smul]
    have hnegζ : (2 * Real.pi)⁻¹ • (-ξ) = -ζ := by rw [smul_neg, hζ]
    have hplus := congrFun h ξ
    have hminus := congrArg (starRingEnd ℂ) (congrFun h (-ξ))
    simp only [fourierTransform_eq_fourierMeasure, hζ, hnegζ, map_add, map_sub, map_mul,
      hneg, Complex.conj_I] at hplus hminus
    have hdiff :
        2 * (MeasureTheory.fourierMeasure σ₁.toJordanDecomposition.posPart ζ -
          MeasureTheory.fourierMeasure σ₁.toJordanDecomposition.negPart ζ) =
        2 * (MeasureTheory.fourierMeasure τ₁.toJordanDecomposition.posPart ζ -
          MeasureTheory.fourierMeasure τ₁.toJordanDecomposition.negPart ζ) := by
      linear_combination hplus + hminus
    have hsub := mul_left_cancel₀ (two_ne_zero' ℂ) hdiff
    rw [MeasureTheory.fourierMeasure_add, MeasureTheory.fourierMeasure_add]
    exact sub_eq_sub_iff_add_eq_add.mp hsub
  have him : σ₂ = τ₂ := by
    refine signedMeasure_eq_of_jordan_add_eq (MeasureTheory.Measure.ext_of_fourierMeasure
      (funext fun ζ ↦ ?_))
    set ξ := (2 * Real.pi) • ζ
    have hζ : (2 * Real.pi)⁻¹ • ξ = ζ := by rw [smul_smul, inv_mul_cancel₀ hpi, one_smul]
    have hnegζ : (2 * Real.pi)⁻¹ • (-ξ) = -ζ := by rw [smul_neg, hζ]
    have hplus := congrFun h ξ
    have hminus := congrArg (starRingEnd ℂ) (congrFun h (-ξ))
    simp only [fourierTransform_eq_fourierMeasure, hζ, hnegζ, map_add, map_sub, map_mul,
      hneg, Complex.conj_I] at hplus hminus
    have hdiff :
        (2 * Complex.I) * (MeasureTheory.fourierMeasure σ₂.toJordanDecomposition.posPart ζ -
          MeasureTheory.fourierMeasure σ₂.toJordanDecomposition.negPart ζ) =
        (2 * Complex.I) * (MeasureTheory.fourierMeasure τ₂.toJordanDecomposition.posPart ζ -
          MeasureTheory.fourierMeasure τ₂.toJordanDecomposition.negPart ζ) := by
      linear_combination hplus - hminus
    have hsub := mul_left_cancel₀ (mul_ne_zero (two_ne_zero' ℂ) Complex.I_ne_zero) hdiff
    rw [MeasureTheory.fourierMeasure_add, MeasureTheory.fourierMeasure_add]
    exact sub_eq_sub_iff_add_eq_add.mp hsub
  rw [← MeasureTheory.VectorMeasure.scalarMeasureOfReal_realPart_add_I_smul_imagPart μ,
    ← MeasureTheory.VectorMeasure.scalarMeasureOfReal_realPart_add_I_smul_imagPart ν]
  change MeasureTheory.VectorMeasure.scalarMeasureOfReal σ₁ +
      (RCLike.I : ℂ) • MeasureTheory.VectorMeasure.scalarMeasureOfReal σ₂ =
    MeasureTheory.VectorMeasure.scalarMeasureOfReal τ₁ +
      (RCLike.I : ℂ) • MeasureTheory.VectorMeasure.scalarMeasureOfReal τ₂
  rw [hre, him]

/-- The Fourier transform map on complex finite Borel measures is injective. -/
theorem fourierTransform_injective (d : ℕ) : Function.Injective (fourierTransform (d := d)) :=
  fun _ _ h ↦ ext_of_fourierTransform h

/-! ### 3. Moments, $\mathcal{M}_m$, $\mathcal{M}_m^M$, and $d_m$ -/

/-- A complex finite Borel measure `μ` has finite absolute moment of order `m` when
`x ↦ ‖x‖ ^ m` is integrable against `μ.variation`. -/
@[expose] def HasFiniteMoment {d : ℕ}
    (μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))) (m : ℕ) : Prop :=
  μ.Integrable fun x ↦ ‖x‖ ^ m

lemma hasFiniteMoment_def {d : ℕ}
    (μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))) (m : ℕ) :
    HasFiniteMoment μ m ↔ μ.Integrable fun x ↦ ‖x‖ ^ m :=
  Iff.rfl

private lemma integrable_pow_of_le {d : ℕ}
    {P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure P] {m k : ℕ}
    (hP : MeasureTheory.Integrable (fun x ↦ ‖x‖ ^ m) P) (hk : k ≤ m) :
    MeasureTheory.Integrable (fun x ↦ ‖x‖ ^ k) P := by
  refine ((MeasureTheory.integrable_const (1 : ℝ)).add hP).mono' (by fun_prop)
    (MeasureTheory.ae_of_all P fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · exact (pow_le_one₀ (norm_nonneg x) hx).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ hx.le hk).trans (le_add_of_nonneg_left zero_le_one)

lemma HasFiniteMoment.mono {d : ℕ}
    {μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))} {m n : ℕ}
    (h : HasFiniteMoment μ n) (hmn : m ≤ n) : HasFiniteMoment μ m :=
  integrable_pow_of_le h hmn

lemma HasFiniteMoment.integrable_coordMonomial {d : ℕ}
    {μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))} {m : ℕ}
    (hμ : HasFiniteMoment μ m) {β : MultiIndex d} (hβ : multiIndexOrder β ≤ m) :
    μ.Integrable fun x ↦ (coordMonomial x β : ℂ) := by
  refine (hμ.mono hβ).mono'
    (Complex.continuous_ofReal.comp (continuous_coordMonomial β)).aestronglyMeasurable
    (MeasureTheory.ae_of_all _ fun x ↦ ?_)
  simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_coordMonomial_le_pow x β

/-- The multi-index moment `∫ᵛ x, x^β ∂[mul ℝ ℂ; μ]` of a complex Borel measure `μ`. -/
@[expose] def moment {d : ℕ}
    (μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    (β : MultiIndex d) : ℂ :=
  ∫ᵛ x, (coordMonomial x β : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

lemma moment_def {d : ℕ}
    (μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    (β : MultiIndex d) :
    moment μ β = ∫ᵛ x, (coordMonomial x β : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
  rfl

@[simp]
lemma fourierTransform_zero {d : ℕ}
    (μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))) :
    fourierTransform μ 0 = moment μ 0 := by
  simp [fourierTransform_def, moment_def]

/-- The set $\mathcal{M}_m^M$ of complex finite Borel measures on $\mathbb{R}^d$ with finite
moment of order `m` whose moments of order `≤ m` agree with `M`. -/
@[expose] def momentMeasureSet (d m : ℕ) (M : MultiIndex d → ℂ) :
    Set (MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))) :=
  {μ | HasFiniteMoment μ m ∧ ∀ β, multiIndexOrder β ≤ m → moment μ β = M β}

lemma momentMeasureSet_def (d m : ℕ) (M : MultiIndex d → ℂ) :
    momentMeasureSet d m M =
      {μ | HasFiniteMoment μ m ∧ ∀ β, multiIndexOrder β ≤ m → moment μ β = M β} :=
  rfl

@[simp]
lemma mem_momentMeasureSet_iff {d m : ℕ} {M : MultiIndex d → ℂ}
    {μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))} :
    μ ∈ momentMeasureSet d m M ↔
      HasFiniteMoment μ m ∧ ∀ β, multiIndexOrder β ≤ m → moment μ β = M β :=
  Iff.rfl

/-- Type alias for the moment-constrained measure space $\mathcal{M}_m^M$. -/
abbrev MomentMeasureSpace (d m : ℕ) (M : MultiIndex d → ℂ) := momentMeasureSet d m M

/-- The Fourier-based distance `d_m(μ, ν) = sup_{ξ ≠ 0} ‖μ̂(ξ) - ν̂(ξ)‖ / ‖ξ‖^m`. -/
@[expose] def fourierDist {d : ℕ} (m : ℕ)
    (μ ν : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup {r : ℝ | ∃ ξ : EuclideanSpace ℝ (Fin d),
    ξ ≠ 0 ∧ r = ‖fourierTransform μ ξ - fourierTransform ν ξ‖ / ‖ξ‖ ^ m}

lemma fourierDist_def {d : ℕ} (m : ℕ)
    (μ ν : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))) :
    fourierDist m μ ν = sSup {r : ℝ | ∃ ξ : EuclideanSpace ℝ (Fin d),
      ξ ≠ 0 ∧ r = ‖fourierTransform μ ξ - fourierTransform ν ξ‖ / ‖ξ‖ ^ m} :=
  rfl

@[simp]
lemma fourierDist_self {d : ℕ} (m : ℕ)
    (μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))) :
    fourierDist m μ μ = 0 := by
  rw [fourierDist_def]
  exact le_antisymm
    (Real.sSup_le (fun r ⟨ξ, _, hr⟩ ↦ by simp [hr]) le_rfl)
    (Real.sSup_nonneg fun r ⟨ξ, _, hr⟩ ↦ by simp [hr])

lemma fourierDist_nonneg {d : ℕ} (m : ℕ)
    (μ ν : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ fourierDist m μ ν := by
  rw [fourierDist_def]
  exact Real.sSup_nonneg fun r ⟨ξ, _, hr⟩ ↦ hr ▸ by positivity

lemma fourierDist_comm {d : ℕ} (m : ℕ)
    (μ ν : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))) :
    fourierDist m μ ν = fourierDist m ν μ := by
  rw [fourierDist_def, fourierDist_def]
  exact congrArg sSup (Set.ext fun r ↦ by simp only [Set.mem_ofPred_eq, norm_sub_rev])

lemma fourierDist_triangle {d : ℕ} (m : ℕ)
    (μ ν ρ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    (hμν : BddAbove {r : ℝ | ∃ ξ : EuclideanSpace ℝ (Fin d),
      ξ ≠ 0 ∧ r = ‖fourierTransform μ ξ - fourierTransform ν ξ‖ / ‖ξ‖ ^ m})
    (hνρ : BddAbove {r : ℝ | ∃ ξ : EuclideanSpace ℝ (Fin d),
      ξ ≠ 0 ∧ r = ‖fourierTransform ν ξ - fourierTransform ρ ξ‖ / ‖ξ‖ ^ m}) :
    fourierDist m μ ρ ≤ fourierDist m μ ν + fourierDist m ν ρ := by
  rw [fourierDist_def]
  refine Real.sSup_le ?_ (add_nonneg (fourierDist_nonneg m μ ν) (fourierDist_nonneg m ν ρ))
  rintro r ⟨ξ, hξ, rfl⟩
  calc ‖fourierTransform μ ξ - fourierTransform ρ ξ‖ / ‖ξ‖ ^ m
      ≤ (‖fourierTransform μ ξ - fourierTransform ν ξ‖ +
          ‖fourierTransform ν ξ - fourierTransform ρ ξ‖) / ‖ξ‖ ^ m :=
        div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) (by positivity)
    _ = ‖fourierTransform μ ξ - fourierTransform ν ξ‖ / ‖ξ‖ ^ m +
          ‖fourierTransform ν ξ - fourierTransform ρ ξ‖ / ‖ξ‖ ^ m := add_div _ _ _
    _ ≤ fourierDist m μ ν + fourierDist m ν ρ :=
        add_le_add (le_csSup hμν ⟨ξ, hξ, rfl⟩) (le_csSup hνρ ⟨ξ, hξ, rfl⟩)

/-! ### 4. Moments and smoothness of the Fourier transform -/

private def wordProd {d : ℕ} (α : List (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (α.map fun j ↦ (x j : ℂ)).prod

@[simp]
private lemma wordProd_nil {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : wordProd [] x = 1 := rfl

@[simp]
private lemma wordProd_cons {d : ℕ} (j : Fin d) (α : List (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    wordProd (j :: α) x = (x j : ℂ) * wordProd α x := rfl

private lemma norm_wordProd_le {d : ℕ} (α : List (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖wordProd α x‖ ≤ ‖x‖ ^ α.length := by
  induction α with
  | nil => simp
  | cons j js ih =>
    rw [wordProd_cons, norm_mul, Complex.norm_real, Real.norm_eq_abs, List.length_cons, pow_succ']
    exact mul_le_mul (PiLp.norm_apply_le x j) ih (norm_nonneg _) (norm_nonneg _)

@[fun_prop]
private lemma continuous_wordProd {d : ℕ} (α : List (Fin d)) :
    Continuous (wordProd α) := by
  induction α with
  | nil =>
    change Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)
    fun_prop
  | cons j js ih =>
    change Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ (x j : ℂ) * wordProd js x
    exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)).mul ih

private def expKer {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I))

private lemma norm_expKer {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) :
    ‖expKer x ξ‖ = 1 :=
  norm_exp_neg_inner_I x ξ

@[fun_prop]
private lemma continuous_expKer_left {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    Continuous fun x ↦ expKer x ξ := by
  unfold expKer
  fun_prop

@[fun_prop]
private lemma continuous_expKer_right {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (expKer x) := by
  unfold expKer
  fun_prop

private def posMeasureIntegral {d : ℕ}
    (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (α : List (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x, wordProd α x * expKer x ξ ∂P

private lemma integrable_wordProd_mul_expKer {d : ℕ}
    {P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure P] {m : ℕ}
    (hP : MeasureTheory.Integrable (fun x ↦ ‖x‖ ^ m) P)
    {α : List (Fin d)} (hα : α.length ≤ m) (ξ : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.Integrable (fun x ↦ wordProd α x * expKer x ξ) P := by
  refine (integrable_pow_of_le hP hα).mono' (by fun_prop) (MeasureTheory.ae_of_all P fun x ↦ ?_)
  rw [norm_mul, norm_expKer, mul_one]
  exact norm_wordProd_le α x

private def innerCLM {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
  ((-Complex.I) • Complex.ofRealCLM).comp (innerSL ℝ x)

private lemma continuous_innerCLM {d : ℕ} :
    Continuous (innerCLM (d := d)) :=
  (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) ℝ ℂ
    ((-Complex.I) • Complex.ofRealCLM)).continuous.comp (innerSL ℝ).continuous

private def expKerFDeriv {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (innerCLM x ξ))).comp (innerCLM x)

private lemma continuous_expKerFDeriv_left {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    Continuous fun x ↦ expKerFDeriv x ξ := by
  refine Continuous.clm_comp ?_ continuous_innerCLM
  exact (ContinuousLinearMap.mul ℝ ℂ).continuous.comp
    (Complex.continuous_exp.comp (Continuous.clm_apply continuous_innerCLM continuous_const))

private lemma hasFDerivAt_expKer {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (expKer x) (expKerFDeriv x ξ) ξ := by
  have hexp0 : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (Complex.exp (innerCLM x ξ))).restrictScalars ℝ) (innerCLM x ξ) :=
    (Complex.hasDerivAt_exp (innerCLM x ξ)).hasFDerivAt.restrictScalars ℝ
  have hexp : HasFDerivAt Complex.exp
      (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (innerCLM x ξ))) (innerCLM x ξ) :=
    hexp0.congr_fderiv (ContinuousLinearMap.ext fun u ↦ mul_comm u _)
  refine (hexp.comp ξ (innerCLM x).hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)
  change Complex.exp (-((⟪x, y⟫_ℝ : ℂ) * Complex.I)) =
    Complex.exp ((-Complex.I) * (⟪x, y⟫_ℝ : ℂ))
  rw [neg_mul, mul_comm Complex.I]

private lemma expKerFDeriv_apply {d : ℕ} (x ξ v : EuclideanSpace ℝ (Fin d)) :
    expKerFDeriv x ξ v = (-Complex.I) * (⟪x, v⟫_ℝ : ℂ) * expKer x ξ := by
  have h : innerCLM x ξ = -((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) := by
    change (-Complex.I) * (⟪x, ξ⟫_ℝ : ℂ) = -((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)
    ring
  change Complex.exp (innerCLM x ξ) * ((-Complex.I) * (⟪x, v⟫_ℝ : ℂ)) =
    (-Complex.I) * (⟪x, v⟫_ℝ : ℂ) * Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I))
  rw [h, mul_comm]

private lemma norm_wordProd_smul_expKerFDeriv_le {d : ℕ}
    (α : List (Fin d)) (ξ x : EuclideanSpace ℝ (Fin d)) :
    ‖wordProd α x • expKerFDeriv x ξ‖ ≤ ‖x‖ ^ (α.length + 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [smul_apply, smul_eq_mul, expKerFDeriv_apply]
  calc ‖wordProd α x * ((-Complex.I) * (⟪x, v⟫_ℝ : ℂ) * expKer x ξ)‖
      = ‖wordProd α x‖ * (‖-Complex.I‖ * ‖(⟪x, v⟫_ℝ : ℂ)‖ * ‖expKer x ξ‖) := by
        simp only [norm_mul]
    _ = ‖wordProd α x‖ * |⟪x, v⟫_ℝ| := by
        rw [norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, norm_expKer,
          one_mul, mul_one]
    _ ≤ ‖x‖ ^ α.length * (‖x‖ * ‖v‖) :=
        mul_le_mul (norm_wordProd_le α x) (abs_real_inner_le_norm x v)
          (abs_nonneg _) (by positivity)
    _ = ‖x‖ ^ (α.length + 1) * ‖v‖ := by rw [pow_succ, ← mul_assoc]

private def derivCoordMap {d : ℕ} (j : Fin d) :
    ℂ →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) :=
  (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) ℂ
    (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) j)).comp ((-Complex.I) • ContinuousLinearMap.id ℝ ℂ)

private lemma derivCoordMap_apply {d : ℕ} (j : Fin d) (z : ℂ)
    (v : EuclideanSpace ℝ (Fin d)) :
    derivCoordMap j z v = (v j : ℝ) • ((-Complex.I) * z) := by
  simp [derivCoordMap]

private lemma hasFDerivAt_posMeasureIntegral_eq_sum {d : ℕ}
    {P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure P] {m : ℕ}
    (hP : MeasureTheory.Integrable (fun x ↦ ‖x‖ ^ m) P)
    {α : List (Fin d)} (hα : α.length + 1 ≤ m) (ξ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (posMeasureIntegral P α)
      (∑ j : Fin d, derivCoordMap j (posMeasureIntegral P (j :: α) ξ)) ξ := by
  have hcont : Continuous fun x ↦ wordProd α x • expKerFDeriv x ξ :=
    (continuous_wordProd α).smul (continuous_expKerFDeriv_left ξ)
  have hF'int : MeasureTheory.Integrable (fun x ↦ wordProd α x • expKerFDeriv x ξ) P :=
    (integrable_pow_of_le hP hα).mono' hcont.aestronglyMeasurable
      (MeasureTheory.ae_of_all P fun x ↦ norm_wordProd_smul_expKerFDeriv_le α ξ x)
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun y ↦
      (integrable_wordProd_mul_expKer hP (Nat.le_of_succ_le hα) y).aestronglyMeasurable)
    (integrable_wordProd_mul_expKer hP (Nat.le_of_succ_le hα) ξ)
    hcont.aestronglyMeasurable
    (MeasureTheory.ae_of_all P fun x y _ ↦ norm_wordProd_smul_expKerFDeriv_le α y x)
    (integrable_pow_of_le hP hα)
    (MeasureTheory.ae_of_all P fun x y _ ↦ (hasFDerivAt_expKer x y).const_smul (wordProd α x))
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [ContinuousLinearMap.integral_apply hF'int]
  have hv : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
  have hpt : ∀ x, (wordProd α x • expKerFDeriv x ξ) v =
      ∑ j : Fin d, (v j : ℝ) • ((-Complex.I) * (wordProd (j :: α) x * expKer x ξ)) := by
    intro x
    rw [smul_apply, smul_eq_mul, expKerFDeriv_apply]
    conv_lhs => rw [hv, inner_sum]
    push_cast
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    apply Fintype.sum_congr
    intro j
    have hj : ⟪x, v j • EuclideanSpace.single j (1 : ℝ)⟫_ℝ = v j * x j := by
      rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
      simp
    rw [hj, Complex.real_smul, wordProd_cons]
    push_cast
    ring
  simp_rw [hpt]
  have hint_term : ∀ j : Fin d, MeasureTheory.Integrable
      (fun x ↦ (v j : ℝ) • ((-Complex.I) * (wordProd (j :: α) x * expKer x ξ))) P :=
    fun j ↦ ((integrable_wordProd_mul_expKer hP (by simp [hα]) ξ).const_mul (-Complex.I)).smul
      (v j)
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_term j]
  simp only [sum_apply, derivCoordMap_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.integral_smul, MeasureTheory.integral_const_mul]
  rfl

private lemma contDiff_posMeasureIntegral {d : ℕ}
    {P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure P] {m : ℕ}
    (hP : MeasureTheory.Integrable (fun x ↦ ‖x‖ ^ m) P)
    (k : ℕ) (α : List (Fin d)) (hk : k + α.length ≤ m) :
    ContDiff ℝ k (posMeasureIntegral P α) := by
  induction k generalizing α with
  | zero =>
    have hk' : α.length ≤ m := by simpa using hk
    rw [Nat.cast_zero, contDiff_zero]
    refine MeasureTheory.continuous_of_dominated
      (fun ξ ↦ (integrable_wordProd_mul_expKer hP hk' ξ).aestronglyMeasurable)
      (fun ξ ↦ MeasureTheory.ae_of_all P fun x ↦ ?_)
      (integrable_pow_of_le hP hk')
      (MeasureTheory.ae_of_all P fun x ↦ by fun_prop)
    rw [norm_mul, norm_expKer, mul_one]
    exact norm_wordProd_le α x
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun ξ ↦ ∑ j : Fin d, derivCoordMap j (posMeasureIntegral P (j :: α) ξ), ?_,
      fun ξ ↦ hasFDerivAt_posMeasureIntegral_eq_sum hP (by omega) ξ⟩
    exact ContDiff.sum fun j _ ↦ (derivCoordMap j).contDiff.comp (ih (j :: α) (by simp; omega))

private lemma coordinateDeriv_posMeasureIntegral {d : ℕ}
    {P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure P] {m : ℕ}
    (hP : MeasureTheory.Integrable (fun x ↦ ‖x‖ ^ m) P)
    (α : List (Fin d)) (hα : α.length ≤ m) (ξ : EuclideanSpace ℝ (Fin d)) :
    TauCeti.coordinateDeriv α (posMeasureIntegral P []) ξ =
      (-Complex.I) ^ α.length * posMeasureIntegral P α ξ := by
  induction α generalizing ξ with
  | nil => simp
  | cons j js ih =>
    have hjs : js.length ≤ m := by simp at hα; omega
    rw [TauCeti.coordinateDeriv_cons, funext (ih hjs)]
    have hdiff : HasFDerivAt (fun y ↦ (-Complex.I) ^ js.length * posMeasureIntegral P js y)
        ((-Complex.I) ^ js.length •
          ∑ i : Fin d, derivCoordMap i (posMeasureIntegral P (i :: js) ξ)) ξ :=
      (hasFDerivAt_posMeasureIntegral_eq_sum hP hα ξ).const_smul ((-Complex.I) ^ js.length)
    rw [hdiff.fderiv]
    simp only [smul_apply, sum_apply, derivCoordMap_apply, EuclideanSpace.single,
      PiLp.single_apply, smul_eq_mul]
    simp [List.length_cons, pow_succ, mul_assoc]

private lemma jordan_posPart_le_variation {X : Type*} [MeasurableSpace X]
    (σ : MeasureTheory.SignedMeasure X) :
    σ.toJordanDecomposition.posPart ≤ σ.variation := by
  rw [← MeasureTheory.SignedMeasure.totalVariation_eq_variation σ]
  exact MeasureTheory.Measure.le_add_right le_rfl

private lemma jordan_negPart_le_variation {X : Type*} [MeasurableSpace X]
    (σ : MeasureTheory.SignedMeasure X) :
    σ.toJordanDecomposition.negPart ≤ σ.variation := by
  rw [← MeasureTheory.SignedMeasure.totalVariation_eq_variation σ]
  exact MeasureTheory.Measure.le_add_left le_rfl

private lemma integrable_pow_jordan_posPart {d : ℕ}
    {μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))} {m : ℕ}
    (hμ : HasFiniteMoment μ m)
    {σ : MeasureTheory.SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hσ : σ.variation ≤ μ.variation) :
    MeasureTheory.Integrable (fun x ↦ ‖x‖ ^ m) σ.toJordanDecomposition.posPart :=
  hμ.mono_measure ((jordan_posPart_le_variation σ).trans hσ)

private lemma integrable_pow_jordan_negPart {d : ℕ}
    {μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))} {m : ℕ}
    (hμ : HasFiniteMoment μ m)
    {σ : MeasureTheory.SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hσ : σ.variation ≤ μ.variation) :
    MeasureTheory.Integrable (fun x ↦ ‖x‖ ^ m) σ.toJordanDecomposition.negPart :=
  hμ.mono_measure ((jordan_negPart_le_variation σ).trans hσ)

private lemma fourierTransform_eq_posMeasureIntegral {d : ℕ}
    (μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))) :
    fourierTransform μ =
      (posMeasureIntegral
          (MeasureTheory.VectorMeasure.scalarMeasureRealPart μ).toJordanDecomposition.posPart [] -
        posMeasureIntegral
          (MeasureTheory.VectorMeasure.scalarMeasureRealPart
            μ).toJordanDecomposition.negPart []) +
      Complex.I •
        (posMeasureIntegral
            (MeasureTheory.VectorMeasure.scalarMeasureImagPart
              μ).toJordanDecomposition.posPart [] -
          posMeasureIntegral
            (MeasureTheory.VectorMeasure.scalarMeasureImagPart
              μ).toJordanDecomposition.negPart []) := by
  ext ξ
  rw [fourierTransform_def, integral_complexMeasure_split μ (integrable_exp_neg_inner_I μ ξ)]
  simp only [posMeasureIntegral, wordProd_nil, one_mul, expKer, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]

/-- **Moments and smoothness of the Fourier transform**: if a complex finite Borel measure `μ` on
`EuclideanSpace ℝ (Fin d)` has finite absolute moment of order `m`, then `fourierTransform μ` is
`m`-times continuously differentiable on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_fourierTransform {d : ℕ}
    (μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    {m : ℕ} (hμ : HasFiniteMoment μ m) :
    ContDiff ℝ m (fourierTransform μ) := by
  have hP₁ := integrable_pow_jordan_posPart hμ
    (MeasureTheory.VectorMeasure.variation_scalarMeasureRealPart_le μ)
  have hN₁ := integrable_pow_jordan_negPart hμ
    (MeasureTheory.VectorMeasure.variation_scalarMeasureRealPart_le μ)
  have hP₂ := integrable_pow_jordan_posPart hμ
    (MeasureTheory.VectorMeasure.variation_scalarMeasureImagPart_le μ)
  have hN₂ := integrable_pow_jordan_negPart hμ
    (MeasureTheory.VectorMeasure.variation_scalarMeasureImagPart_le μ)
  rw [fourierTransform_eq_posMeasureIntegral μ]
  exact ((contDiff_posMeasureIntegral hP₁ m [] (by simp)).sub
    (contDiff_posMeasureIntegral hN₁ m [] (by simp))).add
    (((contDiff_posMeasureIntegral hP₂ m [] (by simp)).sub
      (contDiff_posMeasureIntegral hN₂ m [] (by simp))).const_smul Complex.I)

/-- Iterated coordinate derivatives of `fourierTransform μ` along any coordinate word `α` of length
`≤ m` equal `(-i)^|α|` times the Fourier integral against the coordinate monomial of `α`. -/
theorem coordinateDeriv_fourierTransform {d : ℕ}
    (μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    {m : ℕ} (hμ : HasFiniteMoment μ m)
    (α : List (Fin d)) (hα : α.length ≤ m) (ξ : EuclideanSpace ℝ (Fin d)) :
    TauCeti.coordinateDeriv α (fourierTransform μ) ξ =
      (-Complex.I) ^ α.length *
        ∫ᵛ x, (α.map fun j ↦ (x j : ℂ)).prod *
          Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  have hP₁ := integrable_pow_jordan_posPart hμ
    (MeasureTheory.VectorMeasure.variation_scalarMeasureRealPart_le μ)
  have hN₁ := integrable_pow_jordan_negPart hμ
    (MeasureTheory.VectorMeasure.variation_scalarMeasureRealPart_le μ)
  have hP₂ := integrable_pow_jordan_posPart hμ
    (MeasureTheory.VectorMeasure.variation_scalarMeasureImagPart_le μ)
  have hN₂ := integrable_pow_jordan_negPart hμ
    (MeasureTheory.VectorMeasure.variation_scalarMeasureImagPart_le μ)
  have hcP₁ := contDiff_posMeasureIntegral hP₁ α.length [] (by simp [hα])
  have hcN₁ := contDiff_posMeasureIntegral hN₁ α.length [] (by simp [hα])
  have hcP₂ := contDiff_posMeasureIntegral hP₂ α.length [] (by simp [hα])
  have hcN₂ := contDiff_posMeasureIntegral hN₂ α.length [] (by simp [hα])
  have hcN₁' : ContDiff ℝ α.length (-posMeasureIntegral _ []) := hcN₁.neg
  have hcN₂' : ContDiff ℝ α.length (-posMeasureIntegral _ []) := hcN₂.neg
  have hc1 : ContDiff ℝ α.length (posMeasureIntegral _ [] - posMeasureIntegral _ []) :=
    hcP₁.sub hcN₁
  have hc2 : ContDiff ℝ α.length
      (Complex.I • (posMeasureIntegral _ [] - posMeasureIntegral _ [])) :=
    (hcP₂.sub hcN₂).const_smul Complex.I
  have hint : μ.Integrable fun x ↦ wordProd α x * expKer x ξ := by
    refine (hμ.mono hα).mono' (by fun_prop) (MeasureTheory.ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, norm_expKer, mul_one]
    exact norm_wordProd_le α x
  rw [fourierTransform_eq_posMeasureIntegral μ, TauCeti.coordinateDeriv_add α hc1 hc2]
  simp only [sub_eq_add_neg]
  rw [TauCeti.coordinateDeriv_add α hcP₁ hcN₁', TauCeti.coordinateDeriv_neg α,
    TauCeti.coordinateDeriv_const_smul α, TauCeti.coordinateDeriv_add α hcP₂ hcN₂',
    TauCeti.coordinateDeriv_neg α]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    coordinateDeriv_posMeasureIntegral hP₁ α hα ξ,
    coordinateDeriv_posMeasureIntegral hN₁ α hα ξ,
    coordinateDeriv_posMeasureIntegral hP₂ α hα ξ,
    coordinateDeriv_posMeasureIntegral hN₂ α hα ξ]
  have hcm := integral_complexMeasure_split μ hint
  change _ = (-Complex.I) ^ α.length * ∫ᵛ x, wordProd α x * expKer x ξ
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
  rw [hcm]
  simp only [posMeasureIntegral]
  ring

/-- Multi-index coordinate derivatives of `fourierTransform μ` for `|β| ≤ m`. -/
theorem multiIndexDeriv_fourierTransform {d : ℕ}
    (μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    {m : ℕ} (hμ : HasFiniteMoment μ m)
    (β : MultiIndex d) (hβ : multiIndexOrder β ≤ m) (ξ : EuclideanSpace ℝ (Fin d)) :
    TauCeti.coordinateDeriv (multiIndexWords β) (fourierTransform μ) ξ =
      (-Complex.I) ^ multiIndexOrder β *
        ∫ᵛ x, (coordMonomial x β : ℂ) *
          Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rw [coordinateDeriv_fourierTransform μ hμ (multiIndexWords β)
      ((length_multiIndexWords β).le.trans hβ) ξ,
    length_multiIndexWords β]
  congr 1
  refine MeasureTheory.VectorMeasure.integral_congr_ae (MeasureTheory.ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [prod_map_multiIndexWords]

/-- Multi-index coordinate derivatives of `fourierTransform μ` evaluated at `0` equal
`(-i)^|β|` times the corresponding multi-index moment `moment μ β`. -/
theorem multiIndexDeriv_fourierTransform_zero {d : ℕ}
    (μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    {m : ℕ} (hμ : HasFiniteMoment μ m)
    (β : MultiIndex d) (hβ : multiIndexOrder β ≤ m) :
    TauCeti.coordinateDeriv (multiIndexWords β) (fourierTransform μ) 0 =
      (-Complex.I) ^ multiIndexOrder β * moment μ β := by
  rw [multiIndexDeriv_fourierTransform μ hμ β hβ 0, moment_def]
  simp

end Papers.arxiv_2402_03983
