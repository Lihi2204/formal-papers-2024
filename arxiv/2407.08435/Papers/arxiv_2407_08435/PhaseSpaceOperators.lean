module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P.K. Ratnakumar, Joachim Toft, Jasson
   Vindas, "Non-isometric translation and modulation invariant Hilbert spaces",
   arXiv:2407.08435, https://arxiv.org/abs/2407.08435v1, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129530. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
public import TauCeti.Analysis.Distribution.TestFunction.Translation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-!
# Phase-Space Operators, Feichtinger Algebra, and Lemma 1.1 (`arXiv:2407.08435`)

This module formalizes the foundational time-frequency analysis operators, Feichtinger's
algebra `S₀(ℝᵈ) = M^{1,1}(ℝᵈ)`, and Lemma 1.1 from P. K.
Ratnakumar, J. Toft, and J. Vindas, *Non-isometric translation and modulation invariant
Hilbert spaces* (`arXiv:2407.08435v1`, Section 0–1 and Section 3).

All results are proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
on canonical `Mathlib` and `TauCeti` carriers:
* `EuclideanSpace ℝ (Fin d)` for `ℝᵈ`,
* `𝓢(EuclideanSpace ℝ (Fin d), ℂ)` and `𝓢'(EuclideanSpace ℝ (Fin d), ℂ)` for Schwartz
  functions and tempered distributions,
* `𝓓'(⊤, ℂ)` on `Ω = (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))` for distributions,
* `Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))` for `L²(ℝᵈ)`.

## Main declarations

* `translateSchwartz`, `modulateSchwartz`, `tfShiftSchwartz`: continuous `ℂ`-linear translation,
  modulation `y ↦ exp(i ⟪y, ξ⟫) φ(y)`, and joint time-frequency shift on `𝓢(ℝᵈ, ℂ)`, with
  group and Heisenberg-Weyl cocycle identities.
* `translateTempered`, `modulateTempered`, `tfShiftTempered`: dual continuous `ℂ`-linear
  operators on `𝓢'(ℝᵈ, ℂ)`, with composition laws and `L²(ℝᵈ)` isometric compatibility
  (`tfShiftLp`, `norm_tfShiftLp`, `toTemperedDistributionCLM_tfShiftLp`).
* `translateDistrib`, `modulateDistrib`, `tfShiftDistrib`: continuous `ℂ`-linear translation,
  modulation, and joint time-frequency shift on `𝓓'(⊤, ℂ)`, with group and cocycle identities.
* `stdGaussianSchwartz`, `stftGaussian`, `InFeichtingerAlgebra`: the standard Gaussian
  `φ₀(x) = exp(-‖x‖² / 2)` in `𝓢(ℝᵈ, ℂ)`, the short-time Fourier transform against `φ₀`,
  Feichtinger's algebra predicate `V_{φ₀} f ∈ L¹(ℝ^{2d})`, and non-vacuity (`stdGaussian_ne_zero`,
  `stdGaussian_inFeichtingerAlgebra`).
* `evalSchwartz_bound_of_continuous_tempered`, `nonGaussAssump_of_continuous_tempered`: Lemma
  1.1, showing that any continuous `ℂ`-linear map
  `ι : H →L[ℂ] 𝓢'(ℝᵈ, ℂ)` satisfies `‖ι f φ₀‖ ≤ C * ‖f‖` for some `C > 0`.

## Source correspondence

* Equations (0.1)–(0.4) & Section 3 (`Proposition 3.2`): `translateSchwartz`,
  `modulateSchwartz`, `tfShiftSchwartz`, `translateTempered`, `modulateTempered`,
  `tfShiftTempered`, `translateDistrib`, `modulateDistrib`, `tfShiftDistrib`.
* Equation (0.3) (`S₀(ℝᵈ) = M^{1,1}(ℝᵈ)`): `stdGaussianSchwartz`, `stftGaussian`,
  `InFeichtingerAlgebra`.
* Lemma 1.1: `nonGaussAssump_of_continuous_tempered`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Complex MeasureTheory SchwartzMap Set TestFunction TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform RealInnerProductSpace

namespace Papers.arxiv_2407_08435

section SchwartzOperators

variable {d : ℕ}

/-- The modulation character `y ↦ exp (i ⟪y, ξ⟫)` on `ℝᵈ` has temperate growth. -/
theorem hasTemperateGrowth_modulation (ξ : EuclideanSpace ℝ (Fin d)) :
    Function.HasTemperateGrowth
      (fun y : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (Complex.I * ⟪y, ξ⟫)) := by
  let ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
    Complex.I • (Complex.ofRealCLM.comp ((innerSL ℝ).flip ξ))
  have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (Complex.I * ⟪y, ξ⟫)) =
      fun y ↦ Complex.exp (ℓ y) := by
    ext y
    dsimp [ℓ]
    congr 2
  rw [hfn]
  refine Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le
    ((((Complex.contDiff_exp (𝕜 := ℂ) (n := ω)).restrict_scalars ℝ).comp ℓ.contDiff).of_le le_top)
    fun n ↦ ⟨‖ℓ‖ ^ n, fun x ↦ ?_⟩
  refine (ℓ.norm_iteratedFDeriv_cexp_comp_le n x).trans_eq ?_
  have hnorm : ‖Complex.exp (ℓ x)‖ = 1 := by
    rw [Complex.norm_exp]
    simp [ℓ]
  rw [hnorm, one_mul]

/-- Translation `(T_x φ)(y) = φ(y - x)` on Schwartz space `𝓢(ℝᵈ, ℂ)`. -/
def translateSchwartz (x : EuclideanSpace ℝ (Fin d)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.compSubConstCLM ℂ x

@[simp]
theorem translateSchwartz_apply (x : EuclideanSpace ℝ (Fin d))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (y : EuclideanSpace ℝ (Fin d)) :
    translateSchwartz x φ y = φ (y - x) :=
  rfl

@[simp]
theorem translateSchwartz_zero :
    translateSchwartz (0 : EuclideanSpace ℝ (Fin d)) = ContinuousLinearMap.id ℂ _ := by
  ext φ y
  simp

theorem translateSchwartz_comp (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    translateSchwartz x₁ ∘L translateSchwartz x₂ = translateSchwartz (x₁ + x₂) := by
  ext φ y
  simp [sub_sub]

theorem translateSchwartz_symm (x : EuclideanSpace ℝ (Fin d)) :
    translateSchwartz (-x) ∘L translateSchwartz x = ContinuousLinearMap.id ℂ _ := by
  rw [translateSchwartz_comp, neg_add_cancel, translateSchwartz_zero]

/-- Modulation `(M_ξ φ)(y) = exp (i ⟪y, ξ⟫) φ(y)` on Schwartz space `𝓢(ℝᵈ, ℂ)`. -/
def modulateSchwartz (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ
    (fun y : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (Complex.I * ⟪y, ξ⟫))

@[simp]
theorem modulateSchwartz_apply (ξ : EuclideanSpace ℝ (Fin d))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (y : EuclideanSpace ℝ (Fin d)) :
    modulateSchwartz ξ φ y = Complex.exp (Complex.I * ⟪y, ξ⟫) * φ y := by
  simp [modulateSchwartz, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_modulation ξ)]

@[simp]
theorem modulateSchwartz_zero :
    modulateSchwartz (0 : EuclideanSpace ℝ (Fin d)) = ContinuousLinearMap.id ℂ _ := by
  ext φ y
  simp

theorem modulateSchwartz_comp (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)) :
    modulateSchwartz ξ₁ ∘L modulateSchwartz ξ₂ = modulateSchwartz (ξ₁ + ξ₂) := by
  ext φ y
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, modulateSchwartz_apply,
    inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]

theorem modulateSchwartz_symm (ξ : EuclideanSpace ℝ (Fin d)) :
    modulateSchwartz (-ξ) ∘L modulateSchwartz ξ = ContinuousLinearMap.id ℂ _ := by
  rw [modulateSchwartz_comp, neg_add_cancel, modulateSchwartz_zero]

/-- Joint time-frequency shift `M_ξ T_x` on `𝓢(ℝᵈ, ℂ)`:
`(M_ξ T_x φ)(y) = exp (i ⟪y, ξ⟫) φ(y - x)`. -/
def tfShiftSchwartz (x ξ : EuclideanSpace ℝ (Fin d)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  modulateSchwartz ξ ∘L translateSchwartz x

@[simp]
theorem tfShiftSchwartz_apply (x ξ : EuclideanSpace ℝ (Fin d))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (y : EuclideanSpace ℝ (Fin d)) :
    tfShiftSchwartz x ξ φ y = Complex.exp (Complex.I * ⟪y, ξ⟫) * φ (y - x) := by
  simp [tfShiftSchwartz]

/-- Weyl-Heisenberg commutation relation `T_x M_ξ = exp (-i ⟪x, ξ⟫) M_ξ T_x` on `𝓢(ℝᵈ, ℂ)`. -/
theorem translateSchwartz_comp_modulateSchwartz (x ξ : EuclideanSpace ℝ (Fin d)) :
    translateSchwartz x ∘L modulateSchwartz ξ =
      Complex.exp (-Complex.I * ⟪x, ξ⟫) • (modulateSchwartz ξ ∘L translateSchwartz x) := by
  ext φ y
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, translateSchwartz_apply,
    modulateSchwartz_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have harg : Complex.I * ⟪y - x, ξ⟫ =
      (-Complex.I * ⟪x, ξ⟫) + (Complex.I * ⟪y, ξ⟫) := by
    simp only [inner_sub_left, Complex.ofReal_sub]
    ring
  rw [harg, Complex.exp_add, mul_assoc]

@[simp]
theorem tfShiftSchwartz_zero :
    tfShiftSchwartz (0 : EuclideanSpace ℝ (Fin d)) 0 = ContinuousLinearMap.id ℂ _ := by
  simp [tfShiftSchwartz]

/-- Heisenberg cocycle law for joint time-frequency shifts on `𝓢(ℝᵈ, ℂ)`:
`(M_{ξ₁} T_{x₁}) ∘ (M_{ξ₂} T_{x₂}) = exp (-i ⟪x₁, ξ₂⟫) M_{ξ₁ + ξ₂} T_{x₁ + x₂}`. -/
theorem tfShiftSchwartz_comp (x₁ ξ₁ x₂ ξ₂ : EuclideanSpace ℝ (Fin d)) :
    tfShiftSchwartz x₁ ξ₁ ∘L tfShiftSchwartz x₂ ξ₂ =
      Complex.exp (-Complex.I * ⟪x₁, ξ₂⟫) • tfShiftSchwartz (x₁ + x₂) (ξ₁ + ξ₂) := by
  ext φ y
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, tfShiftSchwartz_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have harg : Complex.I * ⟪y, ξ₁⟫ + Complex.I * ⟪y - x₁, ξ₂⟫ =
      (-Complex.I * ⟪x₁, ξ₂⟫) + Complex.I * ⟪y, ξ₁ + ξ₂⟫ := by
    simp only [inner_sub_left, inner_add_right, Complex.ofReal_sub, Complex.ofReal_add]
    ring
  calc Complex.exp (Complex.I * ⟪y, ξ₁⟫) *
        (Complex.exp (Complex.I * ⟪y - x₁, ξ₂⟫) * φ (y - x₁ - x₂))
      = (Complex.exp (Complex.I * ⟪y, ξ₁⟫) * Complex.exp (Complex.I * ⟪y - x₁, ξ₂⟫)) *
          φ (y - (x₁ + x₂)) := by
        rw [sub_sub, mul_assoc]
    _ = Complex.exp (Complex.I * ⟪y, ξ₁⟫ + Complex.I * ⟪y - x₁, ξ₂⟫) *
          φ (y - (x₁ + x₂)) := by
        rw [← Complex.exp_add]
    _ = Complex.exp (-Complex.I * ⟪x₁, ξ₂⟫) *
          (Complex.exp (Complex.I * ⟪y, ξ₁ + ξ₂⟫) * φ (y - (x₁ + x₂))) := by
        rw [harg, Complex.exp_add, mul_assoc]

theorem tfShiftSchwartz_symm (x ξ : EuclideanSpace ℝ (Fin d)) :
    tfShiftSchwartz (-x) (-ξ) ∘L tfShiftSchwartz x ξ =
      Complex.exp (Complex.I * ⟪x, ξ⟫) • ContinuousLinearMap.id ℂ _ := by
  rw [tfShiftSchwartz_comp, neg_add_cancel, neg_add_cancel, tfShiftSchwartz_zero]
  simp

end SchwartzOperators

section TemperedOperators

variable {d : ℕ}

/-- Translation `(T_x T)(φ) = T(T_{-x} φ)` on tempered distributions `𝓢'(ℝᵈ, ℂ)`. -/
def translateTempered (x : EuclideanSpace ℝ (Fin d)) :
    𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (translateSchwartz (-x))

@[simp]
theorem translateTempered_apply (x : EuclideanSpace ℝ (Fin d))
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    translateTempered x T φ = T (translateSchwartz (-x) φ) :=
  rfl

@[simp]
theorem translateTempered_zero :
    translateTempered (0 : EuclideanSpace ℝ (Fin d)) = ContinuousLinearMap.id ℂ _ := by
  ext T φ
  simp

theorem translateTempered_comp (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    translateTempered x₁ ∘L translateTempered x₂ = translateTempered (x₁ + x₂) := by
  ext T φ
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, translateTempered_apply]
  have hcomp : translateSchwartz (-x₂) (translateSchwartz (-x₁) φ) =
      translateSchwartz (-(x₁ + x₂)) φ := by
    have h := DFunLike.congr_fun (translateSchwartz_comp (-x₂) (-x₁)) φ
    simpa [add_comm, neg_add] using h
  rw [hcomp]

theorem translateTempered_symm (x : EuclideanSpace ℝ (Fin d)) :
    translateTempered (-x) ∘L translateTempered x = ContinuousLinearMap.id ℂ _ := by
  rw [translateTempered_comp, neg_add_cancel, translateTempered_zero]

/-- Modulation `(M_ξ T)(φ) = T(M_ξ φ)` on tempered distributions `𝓢'(ℝᵈ, ℂ)`. -/
def modulateTempered (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (modulateSchwartz ξ)

@[simp]
theorem modulateTempered_apply (ξ : EuclideanSpace ℝ (Fin d))
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    modulateTempered ξ T φ = T (modulateSchwartz ξ φ) :=
  rfl

@[simp]
theorem modulateTempered_zero :
    modulateTempered (0 : EuclideanSpace ℝ (Fin d)) = ContinuousLinearMap.id ℂ _ := by
  ext T φ
  simp

theorem modulateTempered_comp (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)) :
    modulateTempered ξ₁ ∘L modulateTempered ξ₂ = modulateTempered (ξ₁ + ξ₂) := by
  ext T φ
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, modulateTempered_apply]
  have hcomp : modulateSchwartz ξ₂ (modulateSchwartz ξ₁ φ) = modulateSchwartz (ξ₁ + ξ₂) φ := by
    have h := DFunLike.congr_fun (modulateSchwartz_comp ξ₂ ξ₁) φ
    simpa [add_comm] using h
  rw [hcomp]

theorem modulateTempered_symm (ξ : EuclideanSpace ℝ (Fin d)) :
    modulateTempered (-ξ) ∘L modulateTempered ξ = ContinuousLinearMap.id ℂ _ := by
  rw [modulateTempered_comp, neg_add_cancel, modulateTempered_zero]

/-- Joint time-frequency shift `M_ξ T_x` on tempered distributions `𝓢'(ℝᵈ, ℂ)`, representing
`f ↦ exp (i ⟪·, ξ⟫) f(· - x)`. -/
def tfShiftTempered (x ξ : EuclideanSpace ℝ (Fin d)) :
    𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
  modulateTempered ξ ∘L translateTempered x

@[simp]
theorem tfShiftTempered_apply (x ξ : EuclideanSpace ℝ (Fin d))
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    tfShiftTempered x ξ T φ = T (translateSchwartz (-x) (modulateSchwartz ξ φ)) :=
  rfl

/-- Weyl-Heisenberg commutation relation on `𝓢'(ℝᵈ, ℂ)`:
`T_x M_ξ = exp (-i ⟪x, ξ⟫) M_ξ T_x`. -/
theorem translateTempered_comp_modulateTempered (x ξ : EuclideanSpace ℝ (Fin d)) :
    translateTempered x ∘L modulateTempered ξ =
      Complex.exp (-Complex.I * ⟪x, ξ⟫) • (modulateTempered ξ ∘L translateTempered x) := by
  ext T φ
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, translateTempered_apply,
    modulateTempered_apply, smul_apply, smul_eq_mul]
  have h := DFunLike.congr_fun (translateSchwartz_comp_modulateSchwartz (-x) ξ) φ
  have h' : translateSchwartz (-x) (modulateSchwartz ξ φ) =
      Complex.exp (Complex.I * ⟪x, ξ⟫) • modulateSchwartz ξ (translateSchwartz (-x) φ) := by
    simpa [inner_neg_left, neg_neg] using h
  rw [h', map_smul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  have hzero : (-Complex.I * (⟪x, ξ⟫ : ℂ)) + Complex.I * (⟪x, ξ⟫ : ℂ) = 0 := by ring
  rw [hzero, Complex.exp_zero, one_mul]

@[simp]
theorem tfShiftTempered_zero :
    tfShiftTempered (0 : EuclideanSpace ℝ (Fin d)) 0 = ContinuousLinearMap.id ℂ _ := by
  simp [tfShiftTempered]

/-- Heisenberg cocycle law on `𝓢'(ℝᵈ, ℂ)`:
`(M_{ξ₁} T_{x₁}) ∘ (M_{ξ₂} T_{x₂}) = exp (-i ⟪x₁, ξ₂⟫) M_{ξ₁ + ξ₂} T_{x₁ + x₂}`. -/
theorem tfShiftTempered_comp (x₁ ξ₁ x₂ ξ₂ : EuclideanSpace ℝ (Fin d)) :
    tfShiftTempered x₁ ξ₁ ∘L tfShiftTempered x₂ ξ₂ =
      Complex.exp (-Complex.I * ⟪x₁, ξ₂⟫) • tfShiftTempered (x₁ + x₂) (ξ₁ + ξ₂) := by
  calc (modulateTempered ξ₁ ∘L translateTempered x₁) ∘L
          (modulateTempered ξ₂ ∘L translateTempered x₂)
      = modulateTempered ξ₁ ∘L ((translateTempered x₁ ∘L modulateTempered ξ₂) ∘L
          translateTempered x₂) := by
        simp [ContinuousLinearMap.comp_assoc]
    _ = modulateTempered ξ₁ ∘L ((Complex.exp (-Complex.I * ⟪x₁, ξ₂⟫) •
          (modulateTempered ξ₂ ∘L translateTempered x₁)) ∘L translateTempered x₂) := by
        rw [translateTempered_comp_modulateTempered]
    _ = Complex.exp (-Complex.I * ⟪x₁, ξ₂⟫) •
          ((modulateTempered ξ₁ ∘L modulateTempered ξ₂) ∘L
            (translateTempered x₁ ∘L translateTempered x₂)) := by
        simp [ContinuousLinearMap.comp_assoc]
    _ = Complex.exp (-Complex.I * ⟪x₁, ξ₂⟫) • tfShiftTempered (x₁ + x₂) (ξ₁ + ξ₂) := by
        rw [modulateTempered_comp, translateTempered_comp, tfShiftTempered]

theorem tfShiftTempered_symm (x ξ : EuclideanSpace ℝ (Fin d)) :
    tfShiftTempered (-x) (-ξ) ∘L tfShiftTempered x ξ =
      Complex.exp (Complex.I * ⟪x, ξ⟫) • ContinuousLinearMap.id ℂ _ := by
  rw [tfShiftTempered_comp, neg_add_cancel, neg_add_cancel, tfShiftTempered_zero]
  simp

/-- Time-frequency shifted `L²(ℝᵈ)` functions remain in `L²(ℝᵈ)`. -/
theorem memLp_tfShift_fun (x ξ : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * ⟪y, ξ⟫) * f (y - x)) 2 volume := by
  have htrans : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ f (y - x)) 2 volume :=
    (Lp.memLp f).comp_measurePreserving (measurePreserving_sub_right volume x)
  have hchar : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (Complex.I * ⟪y, ξ⟫)) volume :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).aestronglyMeasurable
  have hnorm : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖Complex.exp (Complex.I * ⟪y, ξ⟫) * f (y - x)‖ = ‖f (y - x)‖ := by
    intro y
    rw [norm_mul, Complex.norm_exp]
    simp
  have haes : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (Complex.I * ⟪y, ξ⟫) * f (y - x)) volume :=
    hchar.mul htrans.aestronglyMeasurable
  change eLpNorm (fun y : EuclideanSpace ℝ (Fin d) ↦
    Complex.exp (Complex.I * ⟪y, ξ⟫) * f (y - x)) 2 volume < ⊤
  rw [eLpNorm_congr_norm_ae haes htrans.aestronglyMeasurable (Filter.Eventually.of_forall hnorm)]
  exact htrans.eLpNorm_lt_top

/-- Joint time-frequency shift `(M_ξ T_x f)(y) = exp (i ⟪y, ξ⟫) f(y - x)` on `L²(ℝᵈ)`. -/
def tfShiftLp (x ξ : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_tfShift_fun x ξ f).toLp _

theorem tfShiftLp_ae_eq (x ξ : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (tfShiftLp x ξ f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun y ↦ Complex.exp (Complex.I * ⟪y, ξ⟫) * f (y - x) :=
  (memLp_tfShift_fun x ξ f).coeFn_toLp

/-- Time-frequency shifts preserve the `L²(ℝᵈ)` norm. -/
theorem norm_tfShiftLp (x ξ : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖tfShiftLp x ξ f‖ = ‖f‖ := by
  simp only [Lp.norm_def]
  rw [eLpNorm_congr_ae (tfShiftLp_ae_eq x ξ f)]
  have htrans : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ f (y - x)) 2 volume :=
    (Lp.memLp f).comp_measurePreserving (measurePreserving_sub_right volume x)
  have hnorm : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖Complex.exp (Complex.I * ⟪y, ξ⟫) * f (y - x)‖ = ‖f (y - x)‖ := by
    intro y
    rw [norm_mul, Complex.norm_exp]
    simp
  rw [eLpNorm_congr_norm_ae (memLp_tfShift_fun x ξ f).aestronglyMeasurable
    htrans.aestronglyMeasurable (Filter.Eventually.of_forall hnorm)]
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x) volume volume :=
    measurePreserving_sub_right volume x
  congr 1
  exact eLpNorm_comp_measurePreserving (Lp.memLp f).aestronglyMeasurable hmp

/-- `tfShiftTempered` restricts to `tfShiftLp` under the canonical embedding
`Lp ℂ 2 volume →L[ℂ] 𝓢'(ℝᵈ, ℂ)`. -/
theorem toTemperedDistributionCLM_tfShiftLp (x ξ : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MeasureTheory.Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) 2
      (tfShiftLp x ξ f) =
      tfShiftTempered x ξ
        (MeasureTheory.Lp.toTemperedDistributionCLM ℂ
          (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 f) := by
  ext φ
  simp only [MeasureTheory.Lp.toTemperedDistributionCLM_apply,
    MeasureTheory.Lp.toTemperedDistribution_apply, tfShiftTempered_apply, smul_eq_mul]
  have h1 : (∫ y : EuclideanSpace ℝ (Fin d),
        φ y * (tfShiftLp x ξ f : EuclideanSpace ℝ (Fin d) → ℂ) y) =
      ∫ y : EuclideanSpace ℝ (Fin d),
        Complex.exp (Complex.I * ⟪y, ξ⟫) * φ y * f (y - x) := by
    refine integral_congr_ae ?_
    filter_upwards [tfShiftLp_ae_eq x ξ f] with y hy
    rw [hy]
    ring
  rw [h1]
  have hsub := integral_sub_right_eq_self (μ := volume)
    (fun u : EuclideanSpace ℝ (Fin d) ↦
      (Complex.exp (Complex.I * ⟪u + x, ξ⟫) * φ (u + x)) * f u) x
  simp only [sub_add_cancel] at hsub
  rw [hsub]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [translateSchwartz_apply, modulateSchwartz_apply, sub_neg_eq_add]

end TemperedOperators

section DistributionOperators

variable {d : ℕ}

/-- Translation of test functions supported in a compact set `K`, as a continuous `ℝ`-linear map. -/
def translateSupportedIn (h : EuclideanSpace ℝ (Fin d))
    (K : Compacts (EuclideanSpace ℝ (Fin d))) :
    𝓓_{K}(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ]
      𝓓_{K.map (fun y ↦ y + h) (continuous_add_const h)}(EuclideanSpace ℝ (Fin d), ℝ) :=
  let P : 𝓓_{K}(EuclideanSpace ℝ (Fin d), ℝ) →ₗ[ℝ]
      𝓓_{K.map (fun y ↦ y + h) (continuous_add_const h)}(EuclideanSpace ℝ (Fin d), ℝ) :=
    { toFun φ := ⟨fun y ↦ φ (y - h), φ.contDiff.comp (contDiff_id.sub contDiff_const),
        fun y hy ↦ Function.notMem_support.1 fun hmem ↦ hy <| by
          rw [Compacts.coe_map]
          exact ⟨y - h, φ.support_subset hmem, sub_add_cancel y h⟩⟩
      map_add' _ _ := ContDiffMapSupportedIn.ext fun _ ↦ rfl
      map_smul' _ _ := ContDiffMapSupportedIn.ext fun _ ↦ rfl }
  { toLinearMap := P
    cont := by
      refine WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ..)
        (ContDiffMapSupportedIn.withSeminorms ..) _ (.of_real fun i ↦ ?_)
      refine ⟨{i}, 1, fun φ ↦ ((P φ).seminorm_le_iff ℝ (by positivity) i).2 fun hi y _ ↦ ?_⟩
      rw [Finset.sup_singleton, one_mul]
      have hderiv : iteratedFDeriv ℝ i (fun z : EuclideanSpace ℝ (Fin d) ↦ φ (z - h)) y =
          iteratedFDeriv ℝ i (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y - h) := by
        simpa [sub_eq_add_neg] using
          iteratedFDeriv_comp_add_right i (-h) y (f := (φ : EuclideanSpace ℝ (Fin d) → ℝ))
      change ‖iteratedFDeriv ℝ i (fun z : EuclideanSpace ℝ (Fin d) ↦ φ (z - h)) y‖ ≤ _
      rw [hderiv]
      exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ hi }

/-- Translation of real test functions on `Ω = ⊤` as a continuous `ℝ`-linear map. -/
def translateTestFunctionCLM (x : EuclideanSpace ℝ (Fin d)) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) →L[ℝ]
      𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
  TestFunction.mkCLM ℝ
    (TauCeti.translateTestFunction (Set.mapsTo_univ (· + x) Set.univ))
    (fun _ _ ↦ by ext y; simp [TauCeti.translateTestFunction_apply])
    (fun _ _ ↦ by ext y; simp [TauCeti.translateTestFunction_apply])
    (fun K _ ↦ by
      have heq : (TauCeti.translateTestFunction (Set.mapsTo_univ (· + x) Set.univ) :
          𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) →
            𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) ∘
          ofSupportedIn (Set.subset_univ _) =
          ofSupportedInCLM ℝ (Set.subset_univ _) ∘L translateSupportedIn x K := by
        ext φ y
        simp [TauCeti.translateTestFunction_apply, translateSupportedIn]
        rfl
      rw [heq]
      exact (ofSupportedInCLM ℝ (Set.subset_univ _) ∘L translateSupportedIn x K).continuous)

@[simp]
theorem translateTestFunctionCLM_apply (x : EuclideanSpace ℝ (Fin d))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (y : EuclideanSpace ℝ (Fin d)) :
    translateTestFunctionCLM x φ y = φ (y - x) := by
  simp [translateTestFunctionCLM, TauCeti.translateTestFunction_apply]

/-- Precomposition of complex-valued distributions on `Ω = ⊤` with a continuous `ℝ`-linear
endomorphism of `𝓓(⊤, ℝ)`. -/
def precompDistribCLM
    (L : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) →L[ℝ]
      𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) →L[ℂ]
      𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) where
  toFun T := L.precompCompactConvergenceCLM ℂ T
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (L.precompCompactConvergenceCLM ℂ).continuous

/-- Translation `(T_x T)(φ) = T(T_{-x} φ)` on distributions `𝓓'(⊤, ℂ)`. -/
def translateDistrib (x : EuclideanSpace ℝ (Fin d)) :
    𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) →L[ℂ]
      𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) :=
  precompDistribCLM (translateTestFunctionCLM (-x))

theorem translateDistrib_apply (x : EuclideanSpace ℝ (Fin d))
    (T : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    translateDistrib x T φ = T (translateTestFunctionCLM (-x) φ) :=
  rfl

@[simp]
theorem translateDistrib_zero :
    translateDistrib (0 : EuclideanSpace ℝ (Fin d)) = ContinuousLinearMap.id ℂ _ := by
  ext T φ
  rw [translateDistrib_apply, ContinuousLinearMap.id_apply]
  congr 1
  ext y
  simp [translateTestFunctionCLM_apply]

theorem translateDistrib_comp (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    translateDistrib x₁ ∘L translateDistrib x₂ = translateDistrib (x₁ + x₂) := by
  ext T φ
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [translateDistrib_apply, translateDistrib_apply, translateDistrib_apply]
  congr 1
  ext y
  simp only [translateTestFunctionCLM_apply, sub_neg_eq_add]
  congr 1
  abel

theorem translateDistrib_symm (x : EuclideanSpace ℝ (Fin d)) :
    translateDistrib (-x) ∘L translateDistrib x = ContinuousLinearMap.id ℂ _ := by
  rw [translateDistrib_comp, neg_add_cancel, translateDistrib_zero]

/-- Modulation `(M_ξ T)(φ) = T(cos ⟪·, ξ⟫ · φ) + i T(sin ⟪·, ξ⟫ · φ)` on `𝓓'(⊤, ℂ)`. -/
def modulateDistrib (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) →L[ℂ]
      𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) :=
  precompDistribCLM
      (TestFunction.smulLeftCLM (F := ℝ) (Real.contDiff_cos.comp ((innerSL ℝ).flip ξ).contDiff)) +
    Complex.I • precompDistribCLM
      (TestFunction.smulLeftCLM (F := ℝ) (Real.contDiff_sin.comp ((innerSL ℝ).flip ξ).contDiff))

theorem modulateDistrib_apply (ξ : EuclideanSpace ℝ (Fin d))
    (T : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    modulateDistrib ξ T φ =
      T (TestFunction.smulLeftCLM (F := ℝ)
          (Real.contDiff_cos.comp ((innerSL ℝ).flip ξ).contDiff) φ) +
        Complex.I * T (TestFunction.smulLeftCLM (F := ℝ)
          (Real.contDiff_sin.comp ((innerSL ℝ).flip ξ).contDiff) φ) :=
  rfl

@[simp]
theorem modulateDistrib_zero :
    modulateDistrib (0 : EuclideanSpace ℝ (Fin d)) = ContinuousLinearMap.id ℂ _ := by
  ext T φ
  rw [modulateDistrib_apply, ContinuousLinearMap.id_apply]
  have hcos : TestFunction.smulLeftCLM (F := ℝ)
      (Real.contDiff_cos.comp ((innerSL ℝ).flip (0 : EuclideanSpace ℝ (Fin d))).contDiff) φ =
      φ := by
    ext y; simp
  have hsin : TestFunction.smulLeftCLM (F := ℝ)
      (Real.contDiff_sin.comp ((innerSL ℝ).flip (0 : EuclideanSpace ℝ (Fin d))).contDiff) φ =
      0 := by
    ext y; simp
  rw [hcos, hsin, map_zero, mul_zero, add_zero]

theorem modulateDistrib_comp (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)) :
    modulateDistrib ξ₁ ∘L modulateDistrib ξ₂ = modulateDistrib (ξ₁ + ξ₂) := by
  ext T φ
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [modulateDistrib_apply, modulateDistrib_apply, modulateDistrib_apply,
    modulateDistrib_apply]
  have h1 : TestFunction.smulLeftCLM (F := ℝ)
          (Real.contDiff_cos.comp ((innerSL ℝ).flip ξ₂).contDiff)
        (TestFunction.smulLeftCLM (F := ℝ)
          (Real.contDiff_cos.comp ((innerSL ℝ).flip ξ₁).contDiff) φ) -
      TestFunction.smulLeftCLM (F := ℝ)
          (Real.contDiff_sin.comp ((innerSL ℝ).flip ξ₂).contDiff)
        (TestFunction.smulLeftCLM (F := ℝ)
          (Real.contDiff_sin.comp ((innerSL ℝ).flip ξ₁).contDiff) φ) =
      TestFunction.smulLeftCLM (F := ℝ)
          (Real.contDiff_cos.comp ((innerSL ℝ).flip (ξ₁ + ξ₂)).contDiff) φ := by
    ext y
    simp only [FunLike.coe_sub, Pi.sub_apply, TestFunction.smulLeftCLM_apply, smul_eq_mul]
    change Real.cos ⟪y, ξ₂⟫ * (Real.cos ⟪y, ξ₁⟫ * φ y) -
        Real.sin ⟪y, ξ₂⟫ * (Real.sin ⟪y, ξ₁⟫ * φ y) =
      Real.cos ⟪y, ξ₁ + ξ₂⟫ * φ y
    simp only [inner_add_right, Real.cos_add]
    ring
  have h2 : TestFunction.smulLeftCLM (F := ℝ)
          (Real.contDiff_sin.comp ((innerSL ℝ).flip ξ₂).contDiff)
        (TestFunction.smulLeftCLM (F := ℝ)
          (Real.contDiff_cos.comp ((innerSL ℝ).flip ξ₁).contDiff) φ) +
      TestFunction.smulLeftCLM (F := ℝ)
          (Real.contDiff_cos.comp ((innerSL ℝ).flip ξ₂).contDiff)
        (TestFunction.smulLeftCLM (F := ℝ)
          (Real.contDiff_sin.comp ((innerSL ℝ).flip ξ₁).contDiff) φ) =
      TestFunction.smulLeftCLM (F := ℝ)
          (Real.contDiff_sin.comp ((innerSL ℝ).flip (ξ₁ + ξ₂)).contDiff) φ := by
    ext y
    simp only [FunLike.coe_add, Pi.add_apply, TestFunction.smulLeftCLM_apply, smul_eq_mul]
    change Real.sin ⟪y, ξ₂⟫ * (Real.cos ⟪y, ξ₁⟫ * φ y) +
        Real.cos ⟪y, ξ₂⟫ * (Real.sin ⟪y, ξ₁⟫ * φ y) =
      Real.sin ⟪y, ξ₁ + ξ₂⟫ * φ y
    simp only [inner_add_right, Real.sin_add]
    ring
  rw [← h1, ← h2, map_sub, map_add]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem modulateDistrib_symm (ξ : EuclideanSpace ℝ (Fin d)) :
    modulateDistrib (-ξ) ∘L modulateDistrib ξ = ContinuousLinearMap.id ℂ _ := by
  rw [modulateDistrib_comp, neg_add_cancel, modulateDistrib_zero]

/-- Joint time-frequency shift `M_ξ T_x` on distributions `𝓓'(⊤, ℂ)`. -/
def tfShiftDistrib (x ξ : EuclideanSpace ℝ (Fin d)) :
    𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) →L[ℂ]
      𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) :=
  modulateDistrib ξ ∘L translateDistrib x

theorem tfShiftDistrib_apply (x ξ : EuclideanSpace ℝ (Fin d))
    (T : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    tfShiftDistrib x ξ T φ =
      translateDistrib x T (TestFunction.smulLeftCLM (F := ℝ)
          (Real.contDiff_cos.comp ((innerSL ℝ).flip ξ).contDiff) φ) +
        Complex.I * translateDistrib x T (TestFunction.smulLeftCLM (F := ℝ)
          (Real.contDiff_sin.comp ((innerSL ℝ).flip ξ).contDiff) φ) :=
  rfl

/-- Weyl-Heisenberg commutation relation on `𝓓'(⊤, ℂ)`:
`T_x M_ξ = exp (-i ⟪x, ξ⟫) M_ξ T_x`. -/
theorem translateDistrib_comp_modulateDistrib (x ξ : EuclideanSpace ℝ (Fin d)) :
    translateDistrib x ∘L modulateDistrib ξ =
      Complex.exp (-Complex.I * ⟪x, ξ⟫) • (modulateDistrib ξ ∘L translateDistrib x) := by
  ext T φ
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply, smul_eq_mul]
  rw [translateDistrib_apply, modulateDistrib_apply, modulateDistrib_apply,
    translateDistrib_apply, translateDistrib_apply]
  let τ := translateTestFunctionCLM (-x)
  have hcos : TestFunction.smulLeftCLM (F := ℝ)
          (Real.contDiff_cos.comp ((innerSL ℝ).flip ξ).contDiff) (τ φ) =
      Real.cos ⟪x, ξ⟫ • τ (TestFunction.smulLeftCLM (F := ℝ)
          (Real.contDiff_cos.comp ((innerSL ℝ).flip ξ).contDiff) φ) +
        Real.sin ⟪x, ξ⟫ • τ (TestFunction.smulLeftCLM (F := ℝ)
          (Real.contDiff_sin.comp ((innerSL ℝ).flip ξ).contDiff) φ) := by
    ext y
    simp only [τ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      TestFunction.smulLeftCLM_apply, translateTestFunctionCLM_apply, smul_eq_mul]
    change Real.cos ⟪y, ξ⟫ * φ (y - -x) =
      Real.cos ⟪x, ξ⟫ * (Real.cos ⟪y - -x, ξ⟫ * φ (y - -x)) +
        Real.sin ⟪x, ξ⟫ * (Real.sin ⟪y - -x, ξ⟫ * φ (y - -x))
    simp only [sub_neg_eq_add]
    have harg : ⟪y, ξ⟫ = ⟪y + x, ξ⟫ - ⟪x, ξ⟫ := by
      simp [inner_add_left]
    rw [harg, Real.cos_sub]
    ring
  have hsin : TestFunction.smulLeftCLM (F := ℝ)
          (Real.contDiff_sin.comp ((innerSL ℝ).flip ξ).contDiff) (τ φ) =
      Real.cos ⟪x, ξ⟫ • τ (TestFunction.smulLeftCLM (F := ℝ)
          (Real.contDiff_sin.comp ((innerSL ℝ).flip ξ).contDiff) φ) -
        Real.sin ⟪x, ξ⟫ • τ (TestFunction.smulLeftCLM (F := ℝ)
          (Real.contDiff_cos.comp ((innerSL ℝ).flip ξ).contDiff) φ) := by
    ext y
    simp only [τ, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      TestFunction.smulLeftCLM_apply, translateTestFunctionCLM_apply, smul_eq_mul]
    change Real.sin ⟪y, ξ⟫ * φ (y - -x) =
      Real.cos ⟪x, ξ⟫ * (Real.sin ⟪y - -x, ξ⟫ * φ (y - -x)) -
        Real.sin ⟪x, ξ⟫ * (Real.cos ⟪y - -x, ξ⟫ * φ (y - -x))
    simp only [sub_neg_eq_add]
    have harg : ⟪y, ξ⟫ = ⟪y + x, ξ⟫ - ⟪x, ξ⟫ := by
      simp [inner_add_left]
    rw [harg, Real.sin_sub]
    ring
  change T (TestFunction.smulLeftCLM (F := ℝ)
        (Real.contDiff_cos.comp ((innerSL ℝ).flip ξ).contDiff) (τ φ)) +
      Complex.I * T (TestFunction.smulLeftCLM (F := ℝ)
        (Real.contDiff_sin.comp ((innerSL ℝ).flip ξ).contDiff) (τ φ)) = _
  rw [hcos, hsin, map_add, map_sub, map_smul, map_smul, map_smul, map_smul,
    Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul]
  have hexp : Complex.exp (-Complex.I * ⟪x, ξ⟫) =
      (Real.cos ⟪x, ξ⟫ : ℂ) - Complex.I * (Real.sin ⟪x, ξ⟫ : ℂ) := by
    have h1 : (-Complex.I * (⟪x, ξ⟫ : ℂ)) = (-⟪x, ξ⟫ : ℝ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I]
    simp [sub_eq_add_neg, mul_comm]
  rw [hexp]
  ring_nf
  simp only [Complex.I_sq]
  ring

@[simp]
theorem tfShiftDistrib_zero :
    tfShiftDistrib (0 : EuclideanSpace ℝ (Fin d)) 0 = ContinuousLinearMap.id ℂ _ := by
  simp [tfShiftDistrib]

/-- Heisenberg cocycle law on `𝓓'(⊤, ℂ)`:
`(M_{ξ₁} T_{x₁}) ∘ (M_{ξ₂} T_{x₂}) = exp (-i ⟪x₁, ξ₂⟫) M_{ξ₁ + ξ₂} T_{x₁ + x₂}`. -/
theorem tfShiftDistrib_comp (x₁ ξ₁ x₂ ξ₂ : EuclideanSpace ℝ (Fin d)) :
    tfShiftDistrib x₁ ξ₁ ∘L tfShiftDistrib x₂ ξ₂ =
      Complex.exp (-Complex.I * ⟪x₁, ξ₂⟫) • tfShiftDistrib (x₁ + x₂) (ξ₁ + ξ₂) := by
  calc (modulateDistrib ξ₁ ∘L translateDistrib x₁) ∘L (modulateDistrib ξ₂ ∘L translateDistrib x₂)
      = modulateDistrib ξ₁ ∘L ((translateDistrib x₁ ∘L modulateDistrib ξ₂) ∘L
          translateDistrib x₂) := by
        simp [ContinuousLinearMap.comp_assoc]
    _ = modulateDistrib ξ₁ ∘L ((Complex.exp (-Complex.I * ⟪x₁, ξ₂⟫) •
          (modulateDistrib ξ₂ ∘L translateDistrib x₁)) ∘L translateDistrib x₂) := by
        rw [translateDistrib_comp_modulateDistrib]
    _ = Complex.exp (-Complex.I * ⟪x₁, ξ₂⟫) •
          ((modulateDistrib ξ₁ ∘L modulateDistrib ξ₂) ∘L
            (translateDistrib x₁ ∘L translateDistrib x₂)) := by
        simp [ContinuousLinearMap.comp_assoc]
    _ = Complex.exp (-Complex.I * ⟪x₁, ξ₂⟫) • tfShiftDistrib (x₁ + x₂) (ξ₁ + ξ₂) := by
        rw [modulateDistrib_comp, translateDistrib_comp, tfShiftDistrib]

theorem tfShiftDistrib_symm (x ξ : EuclideanSpace ℝ (Fin d)) :
    tfShiftDistrib (-x) (-ξ) ∘L tfShiftDistrib x ξ =
      Complex.exp (Complex.I * ⟪x, ξ⟫) • ContinuousLinearMap.id ℂ _ := by
  rw [tfShiftDistrib_comp, neg_add_cancel, neg_add_cancel, tfShiftDistrib_zero]
  simp

end DistributionOperators

section FeichtingerAndNonGauss

open GaussianFourier

variable {d : ℕ}

/-- The standard Gaussian `φ₀(x) = exp (-‖x‖² / 2)` as a Schwartz function on `ℝᵈ`. -/
def stdGaussianSchwartz (d : ℕ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.gaussian (b := (1 / 2 : ℂ)) (by norm_num)

@[simp]
theorem stdGaussianSchwartz_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    stdGaussianSchwartz d x = Complex.exp (-(1 / 2 : ℂ) * ‖x‖ ^ 2) :=
  SchwartzMap.gaussian_apply (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re) x

/-- Short-time Fourier transform of a tempered distribution `f ∈ 𝓢'(ℝᵈ, ℂ)` with respect to the
standard Gaussian window `φ₀ = stdGaussianSchwartz d`:
`(V_{φ₀} f)(x, ξ) = ⟨f, M_{-ξ} T_x φ₀⟩`. -/
def stftGaussian (d : ℕ) (f : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (x ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  f (modulateSchwartz (-ξ) (translateSchwartz x (stdGaussianSchwartz d)))

/-- Feichtinger's algebra `S₀(ℝᵈ) = M^{1,1}(ℝᵈ)`: tempered distributions whose Gaussian STFT
is integrable on `ℝ^{2d}`. -/
def InFeichtingerAlgebra (d : ℕ) (f : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) : Prop :=
  Integrable
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ stftGaussian d f p.1 p.2)
    volume

/-- The standard Gaussian is non-zero as a tempered distribution. -/
theorem stdGaussian_ne_zero (d : ℕ) :
    (stdGaussianSchwartz d : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) ≠ 0 := by
  intro hzero
  have heval := DFunLike.congr_fun hzero (stdGaussianSchwartz d)
  rw [zero_apply, SchwartzMap.coe_apply] at heval
  simp only [smul_eq_mul] at heval
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖x‖ ^ 2)) volume := by
    have h := (integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin d))
      (by norm_num : (0 : ℝ) < (1 : ℂ).re) 0 0).norm
    simpa [Complex.norm_exp, ← Complex.ofReal_pow] using h
  have hre : (∫ x : EuclideanSpace ℝ (Fin d),
      stdGaussianSchwartz d x * stdGaussianSchwartz d x).re =
      ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-‖x‖ ^ 2) := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        stdGaussianSchwartz d x * stdGaussianSchwartz d x =
          ((Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ) := by
      intro x
      simp only [stdGaussianSchwartz_apply, ← Complex.exp_add, Complex.ofReal_exp,
        Complex.ofReal_neg, Complex.ofReal_pow]
      congr 1
      ring
    simp_rw [hpt]
    have hcomm := (Complex.reCLM.integral_comp_comm hint.ofReal).symm
    simp only [Complex.reCLM_apply] at hcomm
    exact hcomm
  have hpos : 0 < ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-‖x‖ ^ 2) := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (Real.exp_pos _).le) hint]
    have hsupp : Function.support (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖x‖ ^ 2)) =
        Set.univ := by
      ext x
      simp [(Real.exp_pos _).ne']
    rw [hsupp]
    exact Measure.measure_univ_pos.mpr (NeZero.ne volume)
  have h0 := congrArg Complex.re heval
  rw [hre, Complex.zero_re] at h0
  linarith

/-- Closed-form Gaussian STFT of the standard Gaussian:
`(V_{φ₀} φ₀)(x, ξ) = π^{d/2} exp (-‖x‖² / 4 - ‖ξ‖² / 4 - i ⟪x, ξ⟫ / 2)`. -/
theorem stftGaussian_stdGaussian (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    stftGaussian d (stdGaussianSchwartz d) x ξ =
      (Real.pi : ℂ) ^ ((d : ℂ) / 2) *
        Complex.exp (-(1 / 4 : ℂ) * (‖x‖ ^ 2 + ‖ξ‖ ^ 2) - Complex.I / 2 * ⟪x, ξ⟫) := by
  simp only [stftGaussian, SchwartzMap.coe_apply, smul_eq_mul, modulateSchwartz_apply,
    translateSchwartz_apply, stdGaussianSchwartz_apply]
  have hadd := integral_add_right_eq_self (μ := volume)
    (fun u : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * ⟪u, -ξ⟫) * Complex.exp (-(1 / 2 : ℂ) * ‖u - x‖ ^ 2) *
        Complex.exp (-(1 / 2 : ℂ) * ‖u‖ ^ 2)) ((1 / 2 : ℝ) • x)
  rw [← hadd]
  have hpt : ∀ u : EuclideanSpace ℝ (Fin d),
      Complex.exp (Complex.I * ⟪u + (1 / 2 : ℝ) • x, -ξ⟫) *
          Complex.exp (-(1 / 2 : ℂ) * ‖u + (1 / 2 : ℝ) • x - x‖ ^ 2) *
          Complex.exp (-(1 / 2 : ℂ) * ‖u + (1 / 2 : ℝ) • x‖ ^ 2) =
        Complex.exp (-(1 / 4 : ℂ) * ‖x‖ ^ 2 - Complex.I / 2 * ⟪x, ξ⟫) *
          (Complex.exp (-2 * Real.pi * Complex.I *
              ⟪u, ((1 / (2 * Real.pi) : ℝ) • ξ)⟫) *
            Complex.exp (-(1 : ℂ) * ‖u‖ ^ 2)) := by
    intro u
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hnorm1 : ((‖u + (1 / 2 : ℝ) • x - x‖ ^ 2 : ℝ) : ℂ) =
        ((‖u‖ ^ 2 - ⟪u, x⟫ + (1 / 4 : ℝ) * ‖x‖ ^ 2 : ℝ) : ℂ) := by
      congr 1
      have heq : u + (1 / 2 : ℝ) • x - x = u - (1 / 2 : ℝ) • x := by
        module
      rw [heq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        inner_smul_right]
      ring
    have hnorm2 : ((‖u + (1 / 2 : ℝ) • x‖ ^ 2 : ℝ) : ℂ) =
        ((‖u‖ ^ 2 + ⟪u, x⟫ + (1 / 4 : ℝ) * ‖x‖ ^ 2 : ℝ) : ℂ) := by
      congr 1
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        inner_smul_right]
      ring
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [← Complex.ofReal_pow, hnorm1, hnorm2, inner_add_left, inner_smul_left,
      inner_smul_right, inner_neg_right, RCLike.conj_to_real]
    push_cast
    field_simp [hpi]
    ring
  simp_rw [hpt, integral_const_mul]
  have hf : (∫ u : EuclideanSpace ℝ (Fin d),
      Complex.exp (-2 * Real.pi * Complex.I * ⟪u, ((1 / (2 * Real.pi) : ℝ) • ξ)⟫) *
        Complex.exp (-(1 : ℂ) * ‖u‖ ^ 2)) =
      𝓕 (fun u : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-(1 : ℂ) * ‖u‖ ^ 2))
        ((1 / (2 * Real.pi) : ℝ) • ξ) := by
    rw [Real.fourier_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [Circle.smul_def, Real.fourierChar_apply, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 2
    ring
  rw [hf, fourier_gaussian_innerProductSpace (by norm_num : (0 : ℝ) < (1 : ℂ).re),
    finrank_euclideanSpace_fin, div_one, mul_left_comm, ← Complex.exp_add]
  have hnormξ : ((‖(1 / (2 * Real.pi) : ℝ) • ξ‖ : ℂ) ^ 2) =
      (‖ξ‖ : ℂ) ^ 2 / (4 * (Real.pi : ℂ) ^ 2) := by
    rw [← Complex.ofReal_pow, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    push_cast
    ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hnormξ]
  congr 2
  field_simp [hpi]
  ring

/-- The standard Gaussian belongs to Feichtinger's algebra `S₀(ℝᵈ)` (non-vacuity). -/
theorem stdGaussian_inFeichtingerAlgebra (d : ℕ) :
    InFeichtingerAlgebra d (stdGaussianSchwartz d) := by
  unfold InFeichtingerAlgebra
  have hnorm : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖stftGaussian d (stdGaussianSchwartz d) p.1 p.2‖ =
        (‖(Real.pi : ℂ) ^ ((d : ℂ) / 2)‖ * Real.exp (-(1 / 4 : ℝ) * ‖p.1‖ ^ 2)) *
          Real.exp (-(1 / 4 : ℝ) * ‖p.2‖ ^ 2) := by
    intro p
    rw [stftGaussian_stdGaussian, norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add]
    congr 2
    have hexp : (-(1 / 4 : ℂ) * ((‖p.1‖ : ℂ) ^ 2 + (‖p.2‖ : ℂ) ^ 2) -
        Complex.I / 2 * (⟪p.1, p.2⟫ : ℂ)) =
        ((-(1 / 4 : ℝ) * ‖p.1‖ ^ 2 + -(1 / 4 : ℝ) * ‖p.2‖ ^ 2 : ℝ) : ℂ) +
          ((-(1 / 2 : ℝ) * ⟪p.1, p.2⟫ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have haes : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        stftGaussian d (stdGaussianSchwartz d) p.1 p.2) volume := by
    simp_rw [stftGaussian_stdGaussian]
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (Complex.ofReal ‖p.1‖) ^ 2 + (Complex.ofReal ‖p.2‖) ^ 2 :=
      ((Complex.continuous_ofReal.comp (continuous_norm.comp continuous_fst)).pow 2).add
        ((Complex.continuous_ofReal.comp (continuous_norm.comp continuous_snd)).pow 2)
    have h2 : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Complex.ofReal ⟪p.1, p.2⟫ :=
      Complex.continuous_ofReal.comp (continuous_inner.comp (continuous_fst.prodMk continuous_snd))
    exact (continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul h1).sub (continuous_const.mul h2)))).aestronglyMeasurable
  rw [← integrable_norm_iff haes]
  simp_rw [hnorm]
  rw [Measure.volume_eq_prod]
  have hbase : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) volume := by
    have h := (integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin d))
      (by norm_num : (0 : ℝ) < (1 / 4 : ℂ).re) 0 0).norm
    simpa [Complex.norm_exp, ← Complex.ofReal_pow] using h
  exact (hbase.const_mul _).mul_prod hbase

/-- Continuity of evaluation against any fixed Schwartz function `φ ∈ 𝓢(ℝᵈ, ℂ)` along a
continuous `ℂ`-linear embedding `ι : H →L[ℂ] 𝓢'(ℝᵈ, ℂ)`. -/
theorem evalSchwartz_bound_of_continuous_tempered {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∃ C > 0, ∀ f : H, ‖ι f φ‖ ≤ C * ‖f‖ := by
  let ev : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] ℂ :=
    PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ
  refine ⟨‖ev.comp ι‖ + 1, by positivity, fun f ↦ ?_⟩
  calc ‖ι f φ‖ = ‖(ev.comp ι) f‖ := rfl
    _ ≤ ‖ev.comp ι‖ * ‖f‖ := (ev.comp ι).le_opNorm f
    _ ≤ (‖ev.comp ι‖ + 1) * ‖f‖ := by gcongr; linarith

/-- **Lemma 1.1**: If `H` is a normed space over `ℂ`
continuously embedded into `𝓢'(ℝᵈ, ℂ)` via `ι`, then there exists `C > 0` such that
`|⟨ι f, φ₀⟩| ≤ C ‖f‖_H` for all `f ∈ H`, where `φ₀(x) = exp(-‖x‖² / 2)`. -/
theorem nonGaussAssump_of_continuous_tempered {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∃ C > 0, ∀ f : H, ‖ι f (stdGaussianSchwartz d)‖ ≤ C * ‖f‖ :=
  evalSchwartz_bound_of_continuous_tempered ι (stdGaussianSchwartz d)

/-- Joint non-vacuity witness on `H = L²(ℝᵈ)`: the canonical embedding into `𝓢'(ℝᵈ, ℂ)` is
continuous and `ℂ`-linear, preserves `L²` norm under time-frequency shifts (`C₀ = 1`),
satisfies the Gaussian pairing bound of Lemma 1.1, and contains the non-zero Feichtinger
element `stdGaussianSchwartz d`. -/
theorem lpTwo_translationModulation_witness (d : ℕ) :
    let ι := MeasureTheory.Lp.toTemperedDistributionCLM ℂ
      (volume : Measure (EuclideanSpace ℝ (Fin d))) 2
    let g₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      (stdGaussianSchwartz d).toLp 2 volume
    (g₀ ≠ 0) ∧ InFeichtingerAlgebra d (ι g₀) ∧
      (∀ (x ξ : EuclideanSpace ℝ (Fin d))
        (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        ι (tfShiftLp x ξ f) = tfShiftTempered x ξ (ι f) ∧ ‖tfShiftLp x ξ f‖ ≤ 1 * ‖f‖) ∧
      (∃ C > 0, ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        ‖ι f (stdGaussianSchwartz d)‖ ≤ C * ‖f‖) := by
  intro ι g₀
  have hg₀_eq : ι g₀ = (stdGaussianSchwartz d : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
    simp [ι, g₀, MeasureTheory.Lp.toTemperedDistributionCLM_apply]
  refine ⟨?_, ?_, ?_, nonGaussAssump_of_continuous_tempered ι⟩
  · intro h0
    apply stdGaussian_ne_zero d
    rw [← hg₀_eq, h0, map_zero]
  · rw [hg₀_eq]
    exact stdGaussian_inFeichtingerAlgebra d
  · intro x ξ f
    refine ⟨toTemperedDistributionCLM_tfShiftLp x ξ f, ?_⟩
    rw [norm_tfShiftLp, one_mul]

end FeichtingerAndNonGauss

end Papers.arxiv_2407_08435
