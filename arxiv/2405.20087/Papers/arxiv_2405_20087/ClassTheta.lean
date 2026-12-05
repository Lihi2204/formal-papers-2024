module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "Characterization of
   probability distributions on some locally compact Abelian groups containing an element of
   order 2", arXiv:2405.20087, https://arxiv.org/abs/2405.20087, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128579. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.20087/README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2405_20087.ProductCharacters

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.VectorMeasure.Order

/-!
# Gaussian Distributions, Signed Convolution on `ZMod 2`, and Class `Θ` on `ℝ × ZMod 2`

Formalization of the Gaussian distributions `γ_{σ,m}` on `ℝ`, the signed-measure convolution group
on `ZMod 2`, the Gaussian-mixture positivity criterion (Lemma 2.4, `\label{le19.01.1}`), and the
class `Θ` of probability distributions on `ℝ × ZMod 2` (Definition 2.5, `\label{de1}`) from
Gennadiy Feldman, *Characterization of probability distributions on some locally compact Abelian
groups containing an element of order 2* (`arXiv:2405.20087`,
`main.tex`):

1. **Gaussian distributions `γ_{σ,m}` on `ℝ`** (`(\ref{y5})`, `(\ref{26.01.1})`): density formula,
   Pontryagin characteristic function `exp(-σ s² + i m s)`, degenerate point-mass limit `σ = 0`,
   and the class `Γ(ℝ)` (`feldmanGaussian`, `IsGaussianReal`).
2. **Convolution group of signed measures on `ZMod 2`** (Theorem 3.1, Step 6): explicit
   parameterization `zmodTwoSignedMeasure c`, convolution multiplicativity, convolution inverses,
   and the probability dichotomy (`either π or π⁻¹ is a probability distribution`).
3. **Gaussian mixtures on `ℝ × ZMod 2` and class `Θ`** (Lemma 2.4 `\label{le19.01.1}`,
   Definition 2.5 `\label{de1}`): target characteristic function `phiGaussianZModTwo`, explicit
   signed measure `realZModTwoGaussianMix`, quadratic density-ratio positivity criterion
   `gaussian_sub_smul_nonneg_iff`, complete probability criterion including the `κ = 0` boundary
   case (`isProb_realZModTwoGaussianMix_iff`, `isProb_realZModTwoGaussianMix_iff_of_ne_zero`,
   `lemma_le19_01_1_kappa_zero_counterexample`), product factorization under `(\ref{08.01.9})`
   (`realZModTwoGaussianMix_eq_conv_of_eq`), and `InClassTheta` membership criteria.

## Main declarations

* `Papers.«arxiv-2405.20087».feldmanGaussian`, `Papers.«arxiv-2405.20087».feldmanGaussian_def`,
  `Papers.«arxiv-2405.20087».isProbabilityMeasure_feldmanGaussian`,
  `Papers.«arxiv-2405.20087».feldmanGaussian_zero`,
  `Papers.«arxiv-2405.20087».feldmanGaussian_density`,
  `Papers.«arxiv-2405.20087».feldmanGaussian_pontryaginCharFun`,
  `Papers.«arxiv-2405.20087».IsGaussianReal`, `Papers.«arxiv-2405.20087».isGaussianReal_iff`,
  `Papers.«arxiv-2405.20087».feldmanGaussian_isGaussianReal`.
* `Papers.«arxiv-2405.20087».zmodTwoSignedMeasure`,
  `Papers.«arxiv-2405.20087».zmodTwoSignedMeasure_singleton_zero`,
  `Papers.«arxiv-2405.20087».zmodTwoSignedMeasure_singleton_one`,
  `Papers.«arxiv-2405.20087».zmodTwoSignedMeasure_pontryaginCharFun_zero`,
  `Papers.«arxiv-2405.20087».zmodTwoSignedMeasure_pontryaginCharFun_one`,
  `Papers.«arxiv-2405.20087».zmodTwoSignedMeasure_one`,
  `Papers.«arxiv-2405.20087».zmodTwoSignedMeasure_neg_one`,
  `Papers.«arxiv-2405.20087».zmodTwoSignedMeasure_conv`,
  `Papers.«arxiv-2405.20087».zmodTwoSignedMeasure_conv_inv`,
  `Papers.«arxiv-2405.20087».zmodTwoProb`,
  `Papers.«arxiv-2405.20087».isFiniteMeasure_zmodTwoProb`,
  `Papers.«arxiv-2405.20087».isProbabilityMeasure_zmodTwoProb`,
  `Papers.«arxiv-2405.20087».zmodTwoProb_toSignedMeasure`,
  `Papers.«arxiv-2405.20087».isProb_zmodTwoSignedMeasure_iff`,
  `Papers.«arxiv-2405.20087».isProb_zmodTwoSignedMeasure_or_inv`,
  `Papers.«arxiv-2405.20087».eq_zmodTwoSignedMeasure_of_pontryaginCharFun_one`,
  `Papers.«arxiv-2405.20087».exists_inv_zmodTwo_signedMeasure`.
* `Papers.«arxiv-2405.20087».phiGaussianZModTwo`,
  `Papers.«arxiv-2405.20087».phiGaussianZModTwo_zero`,
  `Papers.«arxiv-2405.20087».phiGaussianZModTwo_one`,
  `Papers.«arxiv-2405.20087».realZModTwoGaussianMix`,
  `Papers.«arxiv-2405.20087».realZModTwoGaussianMix_pontryaginCharFun`,
  `Papers.«arxiv-2405.20087».gaussian_exponent_completion`,
  `Papers.«arxiv-2405.20087».gaussian_sub_smul_nonneg_iff`,
  `Papers.«arxiv-2405.20087».isProb_realZModTwoGaussianMix_iff`,
  `Papers.«arxiv-2405.20087».isProb_realZModTwoGaussianMix_iff_of_ne_zero`,
  `Papers.«arxiv-2405.20087».realZModTwoGaussianMix_eq_conv_of_eq`,
  `Papers.«arxiv-2405.20087».lemma_le19_01_1_kappa_zero_counterexample`,
  `Papers.«arxiv-2405.20087».InClassTheta`, `Papers.«arxiv-2405.20087».inClassTheta_iff`,
  `Papers.«arxiv-2405.20087».exists_inClassTheta_of_strict`,
  `Papers.«arxiv-2405.20087».exists_inClassTheta_of_eq`,
  `Papers.«arxiv-2405.20087».inClassTheta_of_charFun_eq_phiGaussianZModTwo`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.20087`):
* Section 1 (`main.tex:178-181`) and Section 2 equations `(\ref{y5})`, `(\ref{26.01.1})`
  (`main.tex:323-335`): `feldmanGaussian`, `feldmanGaussian_density`,
  `feldmanGaussian_pontryaginCharFun`, `IsGaussianReal`.
* Section 3, Theorem 3.1 Step 6 (`main.tex:883-890`): `zmodTwoSignedMeasure`,
  `zmodTwoSignedMeasure_conv`, `isProb_zmodTwoSignedMeasure_iff`,
  `exists_inv_zmodTwo_signedMeasure`.
* Section 2, Lemma 2.4 (`\label{le19.01.1}`, `main.tex:245-283`), equations `(\ref{21.01.1})`,
  `(\ref{08.01.8})`, `(\ref{08.01.9})`: `phiGaussianZModTwo`, `realZModTwoGaussianMix`,
  `realZModTwoGaussianMix_pontryaginCharFun`, `isProb_realZModTwoGaussianMix_iff`,
  `isProb_realZModTwoGaussianMix_iff_of_ne_zero`, `realZModTwoGaussianMix_eq_conv_of_eq`,
  `lemma_le19_01_1_kappa_zero_counterexample`.
* Section 2, Definition 2.5 (`\label{de1}`, `main.tex:284-292`): `InClassTheta`,
  `inClassTheta_iff`, `exists_inClassTheta_of_strict`, `exists_inClassTheta_of_eq`,
  `inClassTheta_of_charFun_eq_phiGaussianZModTwo`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal

namespace Papers.arxiv_2405_20087

private lemma zmodTwo_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Part 1: Gaussian Distributions `γ_{σ,m}` on `ℝ` -/

section GaussianReal

private lemma two_mul_toNNReal_ne_zero {σ : ℝ} (hσ : 0 < σ) : (2 * σ).toNNReal ≠ 0 := by
  intro h
  have hcoe : (((2 * σ).toNNReal : ℝ≥0) : ℝ) = 0 := by simp [h]
  rw [Real.coe_toNNReal _ (by positivity)] at hcoe
  linarith

private lemma gaussianPDFReal_eq_feldmanDensity {σ : ℝ} (hσ : 0 < σ) (m t : ℝ) :
    ProbabilityTheory.gaussianPDFReal m (2 * σ).toNNReal t =
      (2 * Real.sqrt (Real.pi * σ))⁻¹ * Real.exp (-((t - m) ^ 2 / (4 * σ))) := by
  simp only [ProbabilityTheory.gaussianPDFReal, Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * σ)]
  have hsqrt : Real.sqrt (2 * Real.pi * (2 * σ)) = 2 * Real.sqrt (Real.pi * σ) := by
    rw [show 2 * Real.pi * (2 * σ) = 4 * (Real.pi * σ) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsqrt]
  congr 2
  ring

/-- Gaussian distribution `γ_{σ, m}` on `ℝ` with characteristic function
`exp(-σ s² + i m s)`, defined as `ProbabilityTheory.gaussianReal m (2 * σ).toNNReal`. -/
def feldmanGaussian (σ m : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal m (2 * σ).toNNReal

/-- Definitional expansion of `feldmanGaussian`. -/
theorem feldmanGaussian_def (σ m : ℝ) :
    feldmanGaussian σ m = ProbabilityTheory.gaussianReal m (2 * σ).toNNReal := by rfl

/-- `feldmanGaussian σ m` is a probability measure for all `σ, m : ℝ`. -/
instance isProbabilityMeasure_feldmanGaussian (σ m : ℝ) :
    IsProbabilityMeasure (feldmanGaussian σ m) :=
  ProbabilityTheory.instIsProbabilityMeasureGaussianReal m (2 * σ).toNNReal

/-- At `σ = 0`, `feldmanGaussian 0 m` is the Dirac point mass at `m`. -/
@[simp]
theorem feldmanGaussian_zero (m : ℝ) : feldmanGaussian 0 m = Measure.dirac m := by
  simp [feldmanGaussian_def]

/-- Density formula for `feldmanGaussian σ m` when `0 < σ`:
`(2 √(π σ))⁻¹ exp(-(t - m)² / (4 σ))` with respect to Lebesgue measure. -/
theorem feldmanGaussian_density {σ : ℝ} (hσ : 0 < σ) (m : ℝ) :
    feldmanGaussian σ m =
      volume.withDensity (fun t ↦
        ENNReal.ofReal ((2 * Real.sqrt (Real.pi * σ))⁻¹ *
          Real.exp (-((t - m) ^ 2 / (4 * σ))))) := by
  rw [feldmanGaussian_def,
    ProbabilityTheory.gaussianReal_of_var_ne_zero m (two_mul_toNNReal_ne_zero hσ)]
  congr 1
  ext t
  simp only [ProbabilityTheory.gaussianPDF, gaussianPDFReal_eq_feldmanDensity hσ m t]

/-- Characteristic function of `feldmanGaussian σ m` (`0 ≤ σ`) at `PontryaginDual.realChar s`:
`exp(-σ s² + i m s)`. -/
theorem feldmanGaussian_pontryaginCharFun {σ : ℝ} (hσ : 0 ≤ σ) (m s : ℝ) :
    (feldmanGaussian σ m).pontryaginCharFun (PontryaginDual.realChar s) =
      Complex.exp (-(σ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (m : ℂ) * (s : ℂ)) := by
  have hchar : (feldmanGaussian σ m).pontryaginCharFun (PontryaginDual.realChar s) =
      charFun (ProbabilityTheory.gaussianReal m (2 * σ).toNNReal) s := by
    rw [Measure.pontryaginCharFun_apply, charFun_apply_real, feldmanGaussian_def]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [PontryaginDual.realChar_apply, Circle.coe_exp]
    congr 1
    push_cast
    ring
  rw [hchar, ProbabilityTheory.charFun_gaussianReal, Real.coe_toNNReal _ (by positivity)]
  congr 1
  push_cast
  ring

/-- The class `Γ(ℝ)` of Gaussian distributions on `ℝ` (including degenerate point masses). -/
def IsGaussianReal (μ : Measure ℝ) : Prop :=
  ∃ σ : ℝ, 0 ≤ σ ∧ ∃ m : ℝ, μ = feldmanGaussian σ m

/-- Characterization of `IsGaussianReal`. -/
theorem isGaussianReal_iff (μ : Measure ℝ) :
    IsGaussianReal μ ↔ ∃ σ : ℝ, 0 ≤ σ ∧ ∃ m : ℝ, μ = feldmanGaussian σ m := by rfl

/-- Every `feldmanGaussian σ m` with `0 ≤ σ` belongs to `IsGaussianReal`. -/
theorem feldmanGaussian_isGaussianReal {σ : ℝ} (hσ : 0 ≤ σ) (m : ℝ) :
    IsGaussianReal (feldmanGaussian σ m) :=
  ⟨σ, hσ, m, rfl⟩

end GaussianReal

/-! ### Part 2: Signed-Measure Convolution Group on `ZMod 2` -/

section ZModTwoSignedGroup

/-- The finite signed measure on `ZMod 2` with total mass `1` and value `c` at the nontrivial
character `zmodTwoChar 1`. -/
def zmodTwoSignedMeasure (c : ℝ) : SignedMeasure (ZMod 2) :=
  ((1 + c) / 2) • (Measure.dirac (0 : ZMod 2)).toSignedMeasure +
    ((1 - c) / 2) • (Measure.dirac (1 : ZMod 2)).toSignedMeasure

/-- Value of `zmodTwoSignedMeasure c` on `{0}`. -/
@[simp]
theorem zmodTwoSignedMeasure_singleton_zero (c : ℝ) :
    zmodTwoSignedMeasure c {0} = (1 + c) / 2 := by
  simp [zmodTwoSignedMeasure, Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _),
    Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _)]

/-- Value of `zmodTwoSignedMeasure c` on `{1}`. -/
@[simp]
theorem zmodTwoSignedMeasure_singleton_one (c : ℝ) :
    zmodTwoSignedMeasure c {1} = (1 - c) / 2 := by
  simp [zmodTwoSignedMeasure, Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _),
    Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _)]

/-- Characteristic function of `zmodTwoSignedMeasure c` at `zmodTwoChar 0` is `1`. -/
theorem zmodTwoSignedMeasure_pontryaginCharFun_zero (c : ℝ) :
    (zmodTwoSignedMeasure c).pontryaginCharFun (zmodTwoChar 0) = 1 := by
  rw [zmodTwoSignedMeasure, SignedMeasure.pontryaginCharFun_add,
    SignedMeasure.pontryaginCharFun_smul, SignedMeasure.pontryaginCharFun_smul,
    Measure.pontryaginCharFun_toSignedMeasure, Measure.pontryaginCharFun_toSignedMeasure,
    Measure.pontryaginCharFun_dirac, Measure.pontryaginCharFun_dirac]
  simp only [zmodTwoChar_zero, PontryaginDual.one_apply, Circle.coe_one, Complex.real_smul, mul_one]
  push_cast
  ring

/-- Characteristic function of `zmodTwoSignedMeasure c` at `zmodTwoChar 1` is `c`. -/
@[simp]
theorem zmodTwoSignedMeasure_pontryaginCharFun_one (c : ℝ) :
    (zmodTwoSignedMeasure c).pontryaginCharFun (zmodTwoChar 1) = (c : ℂ) := by
  rw [zmodTwoSignedMeasure, SignedMeasure.pontryaginCharFun_add,
    SignedMeasure.pontryaginCharFun_smul, SignedMeasure.pontryaginCharFun_smul,
    Measure.pontryaginCharFun_toSignedMeasure, Measure.pontryaginCharFun_toSignedMeasure,
    Measure.pontryaginCharFun_dirac, Measure.pontryaginCharFun_dirac,
    zmodTwoChar_coe_apply, zmodTwoChar_coe_apply]
  simp only [ZMod.val_zero, pow_zero, ZMod.val_one, mul_one, pow_one, Complex.real_smul]
  push_cast
  ring

/-- At `c = 1`, `zmodTwoSignedMeasure 1` is the Dirac measure at `0`. -/
@[simp]
theorem zmodTwoSignedMeasure_one :
    zmodTwoSignedMeasure 1 = (Measure.dirac (0 : ZMod 2)).toSignedMeasure := by
  refine SignedMeasure.ext_of_forall_pontryaginCharFun_eq fun χ ↦ ?_
  obtain ⟨n, rfl, -⟩ := existsUnique_zmodTwoChar χ
  rcases zmodTwo_eq_zero_or_one n with rfl | rfl
  · rw [zmodTwoSignedMeasure_pontryaginCharFun_zero, Measure.pontryaginCharFun_toSignedMeasure,
      Measure.pontryaginCharFun_dirac]
    simp
  · rw [zmodTwoSignedMeasure_pontryaginCharFun_one, Measure.pontryaginCharFun_toSignedMeasure,
      Measure.pontryaginCharFun_dirac, zmodTwoChar_coe_apply]
    simp

/-- At `c = -1`, `zmodTwoSignedMeasure (-1)` is the Dirac measure at `1`. -/
@[simp]
theorem zmodTwoSignedMeasure_neg_one :
    zmodTwoSignedMeasure (-1) = (Measure.dirac (1 : ZMod 2)).toSignedMeasure := by
  refine SignedMeasure.ext_of_forall_pontryaginCharFun_eq fun χ ↦ ?_
  obtain ⟨n, rfl, -⟩ := existsUnique_zmodTwoChar χ
  rcases zmodTwo_eq_zero_or_one n with rfl | rfl
  · rw [zmodTwoSignedMeasure_pontryaginCharFun_zero, Measure.pontryaginCharFun_toSignedMeasure,
      Measure.pontryaginCharFun_dirac]
    simp
  · rw [zmodTwoSignedMeasure_pontryaginCharFun_one, Measure.pontryaginCharFun_toSignedMeasure,
      Measure.pontryaginCharFun_dirac, zmodTwoChar_coe_apply]
    simp [ZMod.val_one]

/-- Convolution of `zmodTwoSignedMeasure c₁` and `zmodTwoSignedMeasure c₂` equals
`zmodTwoSignedMeasure (c₁ * c₂)`. -/
theorem zmodTwoSignedMeasure_conv (c₁ c₂ : ℝ) :
    (zmodTwoSignedMeasure c₁).conv (zmodTwoSignedMeasure c₂) =
      zmodTwoSignedMeasure (c₁ * c₂) := by
  refine SignedMeasure.ext_of_forall_pontryaginCharFun_eq fun χ ↦ ?_
  obtain ⟨n, rfl, -⟩ := existsUnique_zmodTwoChar χ
  rw [SignedMeasure.pontryaginCharFun_conv]
  rcases zmodTwo_eq_zero_or_one n with rfl | rfl
  · rw [zmodTwoSignedMeasure_pontryaginCharFun_zero, zmodTwoSignedMeasure_pontryaginCharFun_zero,
      zmodTwoSignedMeasure_pontryaginCharFun_zero, mul_one]
  · simp

/-- Convolution inverse of `zmodTwoSignedMeasure c` for `c ≠ 0`. -/
theorem zmodTwoSignedMeasure_conv_inv {c : ℝ} (hc : c ≠ 0) :
    (zmodTwoSignedMeasure c).conv (zmodTwoSignedMeasure c⁻¹) =
      (Measure.dirac (0 : ZMod 2)).toSignedMeasure := by
  rw [zmodTwoSignedMeasure_conv, mul_inv_cancel₀ hc, zmodTwoSignedMeasure_one]

/-- Positive measure on `ZMod 2` with masses `((1 + c) / 2)` at `0` and `((1 - c) / 2)` at `1`
(a probability measure whenever `|c| ≤ 1`). -/
def zmodTwoProb (c : ℝ) : Measure (ZMod 2) :=
  ENNReal.ofReal ((1 + c) / 2) • Measure.dirac (0 : ZMod 2) +
    ENNReal.ofReal ((1 - c) / 2) • Measure.dirac (1 : ZMod 2)

/-- `zmodTwoProb c` is a finite measure for every `c : ℝ`. -/
instance isFiniteMeasure_zmodTwoProb (c : ℝ) : IsFiniteMeasure (zmodTwoProb c) := by
  refine ⟨?_⟩
  simp only [zmodTwoProb, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

/-- `zmodTwoProb c` is a probability measure whenever `|c| ≤ 1`. -/
theorem isProbabilityMeasure_zmodTwoProb {c : ℝ} (hc : |c| ≤ 1) :
    IsProbabilityMeasure (zmodTwoProb c) := by
  refine ⟨?_⟩
  have h1 : 0 ≤ (1 + c) / 2 := by linarith [(abs_le.mp hc).1]
  have h2 : 0 ≤ (1 - c) / 2 := by linarith [(abs_le.mp hc).2]
  simp only [zmodTwoProb, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add h1 h2, show (1 + c) / 2 + (1 - c) / 2 = 1 by ring, ENNReal.ofReal_one]

/-- When `|c| ≤ 1`, `(zmodTwoProb c).toSignedMeasure = zmodTwoSignedMeasure c`. -/
theorem zmodTwoProb_toSignedMeasure {c : ℝ} (hc : |c| ≤ 1) :
    (zmodTwoProb c).toSignedMeasure = zmodTwoSignedMeasure c := by
  have h1 : 0 ≤ (1 + c) / 2 := by linarith [(abs_le.mp hc).1]
  have h2 : 0 ≤ (1 - c) / 2 := by linarith [(abs_le.mp hc).2]
  ext A _
  rw [Measure.toSignedMeasure_apply_measurable MeasurableSet.of_discrete]
  simp only [zmodTwoProb, zmodTwoSignedMeasure, Measure.real, add_apply, smul_apply,
    smul_eq_mul, Measure.toSignedMeasure_apply_measurable MeasurableSet.of_discrete]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2]

/-- `zmodTwoSignedMeasure c` comes from a probability measure iff `|c| ≤ 1`. -/
theorem isProb_zmodTwoSignedMeasure_iff (c : ℝ) :
    (∃ (ν : Measure (ZMod 2)) (_ : IsProbabilityMeasure ν),
        ν.toSignedMeasure = zmodTwoSignedMeasure c) ↔ |c| ≤ 1 := by
  constructor
  · rintro ⟨ν, hν, hEq⟩
    have h0 : 0 ≤ (1 + c) / 2 := by
      have h0' := congrArg (fun s : SignedMeasure (ZMod 2) ↦ s {0}) hEq
      rw [zmodTwoSignedMeasure_singleton_zero,
        Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _)] at h0'
      rw [← h0']
      exact measureReal_nonneg
    have h1 : 0 ≤ (1 - c) / 2 := by
      have h1' := congrArg (fun s : SignedMeasure (ZMod 2) ↦ s {1}) hEq
      rw [zmodTwoSignedMeasure_singleton_one,
        Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _)] at h1'
      rw [← h1']
      exact measureReal_nonneg
    rw [abs_le]
    constructor <;> linarith
  · intro hc
    exact ⟨zmodTwoProb c, isProbabilityMeasure_zmodTwoProb hc, zmodTwoProb_toSignedMeasure hc⟩

/-- For every `c : ℝ`, either `zmodTwoSignedMeasure c` or `zmodTwoSignedMeasure c⁻¹` is a
probability distribution. -/
theorem isProb_zmodTwoSignedMeasure_or_inv (c : ℝ) :
    (∃ (ν : Measure (ZMod 2)) (_ : IsProbabilityMeasure ν),
        ν.toSignedMeasure = zmodTwoSignedMeasure c) ∨
      (∃ (ν : Measure (ZMod 2)) (_ : IsProbabilityMeasure ν),
        ν.toSignedMeasure = zmodTwoSignedMeasure c⁻¹) := by
  rw [isProb_zmodTwoSignedMeasure_iff, isProb_zmodTwoSignedMeasure_iff, abs_inv]
  rcases le_total |c| 1 with h | h
  · exact Or.inl h
  · exact Or.inr (inv_le_one_of_one_le₀ h)

/-- Every signed measure `s` on `ZMod 2` with `s.pontryaginCharFun 1 = 1` equals
`zmodTwoSignedMeasure (s {0} - s {1})`. -/
theorem eq_zmodTwoSignedMeasure_of_pontryaginCharFun_one {s : SignedMeasure (ZMod 2)}
    (h1 : s.pontryaginCharFun 1 = 1) :
    s = zmodTwoSignedMeasure (s {0} - s {1}) := by
  have huniv : s Set.univ = 1 := by
    rw [SignedMeasure.pontryaginCharFun_one] at h1
    exact Complex.ofReal_injective h1
  have hunion : (Set.univ : Set (ZMod 2)) = {0} ∪ {1} := by
    ext x
    rcases zmodTwo_eq_zero_or_one x with rfl | rfl <;> simp
  have hdisj : Disjoint ({0} : Set (ZMod 2)) {1} := by simp
  have hsum : s {0} + s {1} = 1 := by
    rw [← VectorMeasure.of_union hdisj (measurableSet_singleton _) (measurableSet_singleton _),
      ← hunion, huniv]
  ext A _
  have hdecomp : A = (A ∩ {0}) ∪ (A ∩ {1}) := by
    ext x
    rcases zmodTwo_eq_zero_or_one x with rfl | rfl <;> simp
  have hdisjA : Disjoint (A ∩ {0}) (A ∩ {1}) :=
    Disjoint.mono Set.inter_subset_right Set.inter_subset_right hdisj
  rw [hdecomp, VectorMeasure.of_union hdisjA MeasurableSet.of_discrete MeasurableSet.of_discrete,
    VectorMeasure.of_union hdisjA MeasurableSet.of_discrete MeasurableSet.of_discrete]
  have hpart : ∀ x : ZMod 2, (A ∩ {x}) = {x} ∨ (A ∩ {x}) = ∅ := fun x ↦ by
    by_cases hx : x ∈ A
    · left; ext y; simp [hx]
    · right; ext y; simp [hx]
  have h0eq : s (A ∩ {0}) = zmodTwoSignedMeasure (s {0} - s {1}) (A ∩ {0}) := by
    rcases hpart 0 with h | h <;> rw [h]
    · rw [zmodTwoSignedMeasure_singleton_zero]; linarith
    · simp
  have h1eq : s (A ∩ {1}) = zmodTwoSignedMeasure (s {0} - s {1}) (A ∩ {1}) := by
    rcases hpart 1 with h | h <;> rw [h]
    · rw [zmodTwoSignedMeasure_singleton_one]; linarith
    · simp
  rw [h0eq, h1eq]

/-- Convolution group property on `ZMod 2`: every signed measure `s` with
`s.pontryaginCharFun 1 = 1` and `s.pontryaginCharFun (zmodTwoChar 1) ≠ 0` has a convolution
inverse `sInv`, and either `s` or `sInv` is a probability distribution. -/
theorem exists_inv_zmodTwo_signedMeasure {s : SignedMeasure (ZMod 2)}
    (h1 : s.pontryaginCharFun 1 = 1)
    (hne : s.pontryaginCharFun (zmodTwoChar 1) ≠ 0) :
    ∃ sInv : SignedMeasure (ZMod 2),
      s.conv sInv = (Measure.dirac (0 : ZMod 2)).toSignedMeasure ∧
      ((∃ (ν : Measure (ZMod 2)) (_ : IsProbabilityMeasure ν), ν.toSignedMeasure = s) ∨
        (∃ (ν : Measure (ZMod 2)) (_ : IsProbabilityMeasure ν),
          ν.toSignedMeasure = sInv)) := by
  have hs := eq_zmodTwoSignedMeasure_of_pontryaginCharFun_one h1
  set c : ℝ := s {0} - s {1}
  have hc : c ≠ 0 := by
    intro hc0
    apply hne
    rw [hs, zmodTwoSignedMeasure_pontryaginCharFun_one, hc0, Complex.ofReal_zero]
  refine ⟨zmodTwoSignedMeasure c⁻¹, ?_, ?_⟩
  · rw [hs, zmodTwoSignedMeasure_conv_inv hc]
  · simpa [← hs] using isProb_zmodTwoSignedMeasure_or_inv c

end ZModTwoSignedGroup

/-! ### Part 3: Lemma 2.4 (`\label{le19.01.1}`) and Definition 2.5 (`\label{de1}`) -/

section GaussianMixZModTwo

/-- Target characteristic function `φ(s, n)` on `ℝ × ZMod 2`:
`exp(-σ s² + i m s)` for `n = 0` and `κ exp(-σ' s² + i m' s)` for `n = 1`. -/
def phiGaussianZModTwo (σ σ' m m' κ : ℝ) (s : ℝ) (n : ZMod 2) : ℂ :=
  if n = 0 then
    Complex.exp (-(σ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (m : ℂ) * (s : ℂ))
  else
    (κ : ℂ) * Complex.exp (-(σ' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (m' : ℂ) * (s : ℂ))

/-- Value of `phiGaussianZModTwo` at `n = 0`. -/
@[simp]
theorem phiGaussianZModTwo_zero (σ σ' m m' κ s : ℝ) :
    phiGaussianZModTwo σ σ' m m' κ s 0 =
      Complex.exp (-(σ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (m : ℂ) * (s : ℂ)) := by
  simp [phiGaussianZModTwo]

/-- Value of `phiGaussianZModTwo` at `n = 1`. -/
@[simp]
theorem phiGaussianZModTwo_one (σ σ' m m' κ s : ℝ) :
    phiGaussianZModTwo σ σ' m m' κ s 1 =
      (κ : ℂ) * Complex.exp (-(σ' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (m' : ℂ) * (s : ℂ)) := by
  simp [phiGaussianZModTwo]

/-- Explicit finite signed measure on `ℝ × ZMod 2` whose characteristic function is
`phiGaussianZModTwo σ σ' m m' κ`. -/
def realZModTwoGaussianMix (σ σ' m m' κ : ℝ) : SignedMeasure (ℝ × ZMod 2) :=
  (1 / 2 : ℝ) •
    (((feldmanGaussian σ m).map (fun t : ℝ ↦ (t, (0 : ZMod 2)))).toSignedMeasure +
      κ • ((feldmanGaussian σ' m').map (fun t : ℝ ↦ (t, (0 : ZMod 2)))).toSignedMeasure) +
  (1 / 2 : ℝ) •
    (((feldmanGaussian σ m).map (fun t : ℝ ↦ (t, (1 : ZMod 2)))).toSignedMeasure -
      κ • ((feldmanGaussian σ' m').map (fun t : ℝ ↦ (t, (1 : ZMod 2)))).toSignedMeasure)

private lemma pontryaginCharFun_map_real_zmodTwo (μ : Measure ℝ)
    (m₀ n : ZMod 2) (s : ℝ) :
    (μ.map (fun t : ℝ ↦ (t, m₀))).pontryaginCharFun (realZModTwoChar s n) =
      (-1 : ℂ) ^ (m₀.val * n.val) * μ.pontryaginCharFun (PontryaginDual.realChar s) := by
  have hmeas : Measurable (fun t : ℝ ↦ (t, m₀)) := measurable_id.prodMk measurable_const
  have hcont : Continuous (fun p : ℝ × ZMod 2 ↦
      (realZModTwoChar s n (Multiplicative.ofAdd p) : ℂ)) :=
    continuous_subtype_val.comp ((map_continuous (realZModTwoChar s n)).comp continuous_ofAdd)
  rw [Measure.pontryaginCharFun_apply, Measure.pontryaginCharFun_apply,
    integral_map hmeas.aemeasurable hcont.aestronglyMeasurable, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [realZModTwoChar_apply, PontryaginDual.realChar_apply, Circle.coe_mul, Circle.coe_pow,
    Circle.coe_neg, Circle.coe_one, mul_comm]

/-- For `0 ≤ σ` and `0 ≤ σ'`, the signed measure `realZModTwoGaussianMix σ σ' m m' κ` has
characteristic function `phiGaussianZModTwo σ σ' m m' κ`. -/
theorem realZModTwoGaussianMix_pontryaginCharFun {σ σ' : ℝ} (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (m m' κ s : ℝ) (n : ZMod 2) :
    (realZModTwoGaussianMix σ σ' m m' κ).pontryaginCharFun (realZModTwoChar s n) =
      phiGaussianZModTwo σ σ' m m' κ s n := by
  rw [realZModTwoGaussianMix, SignedMeasure.pontryaginCharFun_add,
    SignedMeasure.pontryaginCharFun_smul, SignedMeasure.pontryaginCharFun_smul,
    SignedMeasure.pontryaginCharFun_add, SignedMeasure.pontryaginCharFun_sub,
    SignedMeasure.pontryaginCharFun_smul, SignedMeasure.pontryaginCharFun_smul,
    Measure.pontryaginCharFun_toSignedMeasure, Measure.pontryaginCharFun_toSignedMeasure,
    Measure.pontryaginCharFun_toSignedMeasure, Measure.pontryaginCharFun_toSignedMeasure,
    pontryaginCharFun_map_real_zmodTwo, pontryaginCharFun_map_real_zmodTwo,
    pontryaginCharFun_map_real_zmodTwo, pontryaginCharFun_map_real_zmodTwo,
    feldmanGaussian_pontryaginCharFun hσ, feldmanGaussian_pontryaginCharFun hσ']
  rcases zmodTwo_eq_zero_or_one n with rfl | rfl
  · simp only [phiGaussianZModTwo_zero, ZMod.val_zero, mul_zero, pow_zero, one_mul,
      Complex.real_smul]
    push_cast
    ring
  · simp only [phiGaussianZModTwo_one, ZMod.val_zero, pow_zero, one_mul,
      ZMod.val_one, mul_one, pow_one, Complex.real_smul]
    push_cast
    ring

/-- Quadratic completion identity governing the ratio of Gaussian densities for `0 < σ' < σ`. -/
theorem gaussian_exponent_completion {σ σ' : ℝ} (hσ' : 0 < σ') (hσ'σ : σ' < σ)
    (m m' t : ℝ) :
    -((t - m) ^ 2 / (4 * σ)) + (t - m') ^ 2 / (4 * σ') =
      (σ - σ') / (4 * σ * σ') * (t - (σ * m' - σ' * m) / (σ - σ')) ^ 2 -
        (m - m') ^ 2 / (4 * (σ - σ')) := by
  have hσ : 0 < σ := hσ'.trans hσ'σ
  have hdiff : σ - σ' ≠ 0 := sub_ne_zero.mpr hσ'σ.ne'
  field_simp [hσ.ne', hσ'.ne', hdiff]
  ring

private lemma gaussian_density_ratio_eq {σ σ' : ℝ} (hσ' : 0 < σ') (hσ : 0 < σ) (m m' t : ℝ) :
    ((2 * Real.sqrt (Real.pi * σ))⁻¹ * Real.exp (-((t - m) ^ 2 / (4 * σ)))) =
      (Real.sqrt (σ' / σ) * Real.exp (-((t - m) ^ 2 / (4 * σ)) + (t - m') ^ 2 / (4 * σ'))) *
        ((2 * Real.sqrt (Real.pi * σ'))⁻¹ * Real.exp (-((t - m') ^ 2 / (4 * σ')))) := by
  have hsq : Real.sqrt (σ' / σ) * (2 * Real.sqrt (Real.pi * σ'))⁻¹ =
      (2 * Real.sqrt (Real.pi * σ))⁻¹ := by
    rw [Real.sqrt_div hσ'.le, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
    have h1 : Real.sqrt σ' ≠ 0 := (Real.sqrt_pos.mpr hσ').ne'
    have h2 : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
    have h3 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [h1, h2, h3]
  calc ((2 * Real.sqrt (Real.pi * σ))⁻¹ * Real.exp (-((t - m) ^ 2 / (4 * σ))))
      = (Real.sqrt (σ' / σ) * (2 * Real.sqrt (Real.pi * σ'))⁻¹) *
          (Real.exp (-((t - m) ^ 2 / (4 * σ)) + (t - m') ^ 2 / (4 * σ')) *
            Real.exp (-((t - m') ^ 2 / (4 * σ')))) := by
        rw [hsq, ← Real.exp_add]
        congr 2; ring
    _ = _ := by ring

private lemma feldmanGaussian_real_eq_setIntegral {σ : ℝ} (hσ : 0 < σ) (m : ℝ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    (feldmanGaussian σ m).real E =
      ∫ t in E, ((2 * Real.sqrt (Real.pi * σ))⁻¹ * Real.exp (-((t - m) ^ 2 / (4 * σ)))) := by
  rw [feldmanGaussian_def, Measure.real,
    ProbabilityTheory.gaussianReal_apply_eq_integral m (two_mul_toNNReal_ne_zero hσ) E,
    ENNReal.toReal_ofReal (setIntegral_nonneg hE fun _ _ ↦
      ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
  refine setIntegral_congr_fun hE fun t _ ↦ ?_
  exact gaussianPDFReal_eq_feldmanDensity hσ m t

private lemma integrable_feldmanDensity {σ : ℝ} (hσ : 0 < σ) (m : ℝ) :
    Integrable (fun t : ℝ ↦
      (2 * Real.sqrt (Real.pi * σ))⁻¹ * Real.exp (-((t - m) ^ 2 / (4 * σ)))) := by
  have hfun : (fun t : ℝ ↦
      (2 * Real.sqrt (Real.pi * σ))⁻¹ * Real.exp (-((t - m) ^ 2 / (4 * σ)))) =
      ProbabilityTheory.gaussianPDFReal m (2 * σ).toNNReal := by
    ext t
    exact (gaussianPDFReal_eq_feldmanDensity hσ m t).symm
  rw [hfun]
  exact ProbabilityTheory.integrable_gaussianPDFReal m (2 * σ).toNNReal

private lemma continuous_nonneg_of_forall_setIntegral_nonneg {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_int : Integrable f)
    (hnonneg : ∀ E : Set ℝ, MeasurableSet E → 0 ≤ ∫ t in E, f t) :
    ∀ t : ℝ, 0 ≤ f t := by
  intro t
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {x : ℝ | f x < f t / 2} := isOpen_lt hf_cont continuous_const
  have hmem : t ∈ {x : ℝ | f x < f t / 2} := by change f t < f t / 2; linarith
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen t hmem
  have hsub : Set.Ioo (t - δ) (t + δ) ⊆ {x : ℝ | f x < f t / 2} := fun x hx ↦
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2])
  have hIoo_le : ∫ x in Set.Ioo (t - δ) (t + δ), f x ≤
      ∫ _ in Set.Ioo (t - δ) (t + δ), (f t / 2) := by
    refine setIntegral_mono_on hf_int.integrableOn ?_ measurableSet_Ioo fun x hx ↦ (hsub hx).le
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith)] at hIoo_le
  have hpos : 0 ≤ ∫ x in Set.Ioo (t - δ) (t + δ), f x := hnonneg _ measurableSet_Ioo
  nlinarith

private lemma abs_le_density_ratio_of_le {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') (m m' κ : ℝ)
    (hle : ∀ E : Set ℝ, MeasurableSet E →
      |κ| * (feldmanGaussian σ' m').real E ≤ (feldmanGaussian σ m).real E) (t : ℝ) :
    |κ| ≤ Real.sqrt (σ' / σ) *
      Real.exp (-((t - m) ^ 2 / (4 * σ)) + (t - m') ^ 2 / (4 * σ')) := by
  let ρ₁ : ℝ → ℝ := fun u ↦
    (2 * Real.sqrt (Real.pi * σ))⁻¹ * Real.exp (-((u - m) ^ 2 / (4 * σ)))
  let ρ₂ : ℝ → ℝ := fun u ↦
    (2 * Real.sqrt (Real.pi * σ'))⁻¹ * Real.exp (-((u - m') ^ 2 / (4 * σ')))
  have hpt : ∀ u : ℝ, 0 ≤ ρ₁ u - |κ| * ρ₂ u := by
    refine continuous_nonneg_of_forall_setIntegral_nonneg
      (by unfold ρ₁ ρ₂; fun_prop)
      ((integrable_feldmanDensity hσ m).sub
        ((integrable_feldmanDensity hσ' m').const_mul |κ|)) fun E hE ↦ ?_
    rw [integral_sub (integrable_feldmanDensity hσ m).integrableOn
        ((integrable_feldmanDensity hσ' m').const_mul |κ|).integrableOn,
      integral_const_mul |κ| ρ₂, ← feldmanGaussian_real_eq_setIntegral hσ m hE,
      ← feldmanGaussian_real_eq_setIntegral hσ' m' hE]
    linarith [hle E hE]
  have h0 := hpt t
  have hρ₂_pos : 0 < ρ₂ t := by dsimp only [ρ₂]; positivity
  have hdiv := gaussian_density_ratio_eq hσ' hσ m m' t
  have hle' : |κ| * ρ₂ t ≤ ρ₁ t := by linarith
  dsimp only [ρ₁, ρ₂] at hle' hρ₂_pos
  rw [hdiv] at hle'
  exact le_of_mul_le_mul_right hle' hρ₂_pos

/-- Positivity criterion for the difference of two Gaussian measures with `0 < σ' < σ`:
`γ_{σ, m} - κ γ_{σ', m'} ≥ 0` on all Borel sets iff
`κ ≤ √(σ' / σ) * exp(-(m - m')² / (4 (σ - σ')))`. -/
theorem gaussian_sub_smul_nonneg_iff {σ σ' : ℝ} (hσ' : 0 < σ') (hσ'σ : σ' < σ) (m m' κ : ℝ) :
    (∀ E : Set ℝ, MeasurableSet E →
        0 ≤ ((feldmanGaussian σ m).toSignedMeasure -
          κ • (feldmanGaussian σ' m').toSignedMeasure) E) ↔
      κ ≤ Real.sqrt (σ' / σ) * Real.exp (-((m - m') ^ 2 / (4 * (σ - σ')))) := by
  have hσ : 0 < σ := hσ'.trans hσ'σ
  let ρ₁ : ℝ → ℝ := fun t ↦
    (2 * Real.sqrt (Real.pi * σ))⁻¹ * Real.exp (-((t - m) ^ 2 / (4 * σ)))
  let ρ₂ : ℝ → ℝ := fun t ↦
    (2 * Real.sqrt (Real.pi * σ'))⁻¹ * Real.exp (-((t - m') ^ 2 / (4 * σ')))
  have hint₁ : Integrable ρ₁ := integrable_feldmanDensity hσ m
  have hint₂ : Integrable ρ₂ := integrable_feldmanDensity hσ' m'
  have heval : ∀ E : Set ℝ, MeasurableSet E →
      ((feldmanGaussian σ m).toSignedMeasure - κ • (feldmanGaussian σ' m').toSignedMeasure) E =
        ∫ t in E, (ρ₁ t - κ * ρ₂ t) := fun E hE ↦ by
    rw [sub_apply, smul_apply, smul_eq_mul,
      Measure.toSignedMeasure_apply_measurable hE, Measure.toSignedMeasure_apply_measurable hE,
      feldmanGaussian_real_eq_setIntegral hσ m hE, feldmanGaussian_real_eq_setIntegral hσ' m' hE,
      integral_sub hint₁.integrableOn (hint₂.const_mul κ).integrableOn,
      integral_const_mul κ ρ₂]
  constructor
  · intro hnonneg
    have hf_cont : Continuous (fun t ↦ ρ₁ t - κ * ρ₂ t) := by
      unfold ρ₁ ρ₂; fun_prop
    have hpt := continuous_nonneg_of_forall_setIntegral_nonneg hf_cont
      (hint₁.sub (hint₂.const_mul κ)) (fun E hE ↦ by rw [← heval E hE]; exact hnonneg E hE)
    let t₀ : ℝ := (σ * m' - σ' * m) / (σ - σ')
    have h0 := hpt t₀
    have hρ₂_pos : 0 < ρ₂ t₀ := by dsimp only [ρ₂]; positivity
    have hratio := gaussian_density_ratio_eq hσ' hσ m m' t₀
    have hcomp := gaussian_exponent_completion hσ' hσ'σ m m' t₀
    have hsub0 : t₀ - (σ * m' - σ' * m) / (σ - σ') = 0 := sub_self _
    rw [hsub0, zero_pow two_ne_zero, mul_zero, zero_sub] at hcomp
    have hle : κ * ρ₂ t₀ ≤ ρ₁ t₀ := by linarith
    dsimp only [ρ₁, ρ₂] at hle hρ₂_pos
    rw [hratio, hcomp] at hle
    exact le_of_mul_le_mul_right hle hρ₂_pos
  · intro hκ E hE
    rw [heval E hE]
    refine setIntegral_nonneg hE fun t _ ↦ ?_
    have hρ₂_pos : 0 < ρ₂ t := by dsimp only [ρ₂]; positivity
    have hratio := gaussian_density_ratio_eq hσ' hσ m m' t
    have hcomp := gaussian_exponent_completion hσ' hσ'σ m m' t
    have hquad_nonneg : 0 ≤ (σ - σ') / (4 * σ * σ') *
        (t - (σ * m' - σ' * m) / (σ - σ')) ^ 2 := by
      have : 0 < σ - σ' := sub_pos.mpr hσ'σ
      positivity
    have hexp_le : Real.exp (-((m - m') ^ 2 / (4 * (σ - σ')))) ≤
        Real.exp (-((t - m) ^ 2 / (4 * σ)) + (t - m') ^ 2 / (4 * σ')) := by
      rw [hcomp]
      exact Real.exp_le_exp.mpr (by linarith)
    have hκ_le : κ ≤ Real.sqrt (σ' / σ) *
        Real.exp (-((t - m) ^ 2 / (4 * σ)) + (t - m') ^ 2 / (4 * σ')) :=
      hκ.trans (mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _))
    have hmul := mul_le_mul_of_nonneg_right hκ_le hρ₂_pos.le
    have hle : κ * ρ₂ t ≤ ρ₁ t := by
      dsimp only [ρ₁, ρ₂] at hmul ⊢
      rwa [hratio]
    linarith

private lemma realZModTwoGaussianMix_slice_zero (σ σ' m m' κ : ℝ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    realZModTwoGaussianMix σ σ' m m' κ (E ×ˢ ({0} : Set (ZMod 2))) =
      (1 / 2 : ℝ) * ((feldmanGaussian σ m).real E + κ * (feldmanGaussian σ' m').real E) := by
  have hprod : MeasurableSet (E ×ˢ ({0} : Set (ZMod 2))) := hE.prod (measurableSet_singleton _)
  have hmeas0 : Measurable (fun t : ℝ ↦ (t, (0 : ZMod 2))) := measurable_id.prodMk measurable_const
  have hmeas1 : Measurable (fun t : ℝ ↦ (t, (1 : ZMod 2))) := measurable_id.prodMk measurable_const
  have hpre0 : (fun t : ℝ ↦ (t, (0 : ZMod 2))) ⁻¹' (E ×ˢ ({0} : Set (ZMod 2))) = E := by
    ext t; simp
  have hpre1 : (fun t : ℝ ↦ (t, (1 : ZMod 2))) ⁻¹' (E ×ˢ ({0} : Set (ZMod 2))) = ∅ := by
    ext t; simp
  simp only [realZModTwoGaussianMix, add_apply, smul_apply, sub_apply,
    Measure.toSignedMeasure_apply_measurable hprod, Measure.real,
    Measure.map_apply hmeas0 hprod, Measure.map_apply hmeas1 hprod,
    hpre0, hpre1, measure_empty, ENNReal.toReal_zero, smul_eq_mul]
  ring

private lemma realZModTwoGaussianMix_slice_one (σ σ' m m' κ : ℝ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    realZModTwoGaussianMix σ σ' m m' κ (E ×ˢ ({1} : Set (ZMod 2))) =
      (1 / 2 : ℝ) * ((feldmanGaussian σ m).real E - κ * (feldmanGaussian σ' m').real E) := by
  have hprod : MeasurableSet (E ×ˢ ({1} : Set (ZMod 2))) := hE.prod (measurableSet_singleton _)
  have hmeas0 : Measurable (fun t : ℝ ↦ (t, (0 : ZMod 2))) := measurable_id.prodMk measurable_const
  have hmeas1 : Measurable (fun t : ℝ ↦ (t, (1 : ZMod 2))) := measurable_id.prodMk measurable_const
  have hpre0 : (fun t : ℝ ↦ (t, (0 : ZMod 2))) ⁻¹' (E ×ˢ ({1} : Set (ZMod 2))) = ∅ := by
    ext t; simp
  have hpre1 : (fun t : ℝ ↦ (t, (1 : ZMod 2))) ⁻¹' (E ×ˢ ({1} : Set (ZMod 2))) = E := by
    ext t; simp
  simp only [realZModTwoGaussianMix, add_apply, smul_apply, sub_apply,
    Measure.toSignedMeasure_apply_measurable hprod, Measure.real,
    Measure.map_apply hmeas0 hprod, Measure.map_apply hmeas1 hprod,
    hpre0, hpre1, measure_empty, ENNReal.toReal_zero, smul_eq_mul]
  ring

private lemma realZModTwoGaussianMix_univ (σ σ' m m' κ : ℝ) :
    realZModTwoGaussianMix σ σ' m m' κ Set.univ = 1 := by
  have huniv : (Set.univ : Set (ℝ × ZMod 2)) =
      (Set.univ ×ˢ ({0} : Set (ZMod 2))) ∪ (Set.univ ×ˢ ({1} : Set (ZMod 2))) := by
    ext ⟨t, n⟩
    rcases zmodTwo_eq_zero_or_one n with rfl | rfl <;> simp
  have hdisj :
      Disjoint ((Set.univ : Set ℝ) ×ˢ ({0} : Set (ZMod 2)))
        ((Set.univ : Set ℝ) ×ˢ ({1} : Set (ZMod 2))) := by
    rw [Set.disjoint_left]
    rintro ⟨t, n⟩ ⟨_, h0⟩ ⟨_, h1⟩
    simp only [Set.mem_singleton_iff] at h0 h1
    rw [h0] at h1
    exact zero_ne_one h1
  rw [huniv, VectorMeasure.of_union hdisj (MeasurableSet.univ.prod (measurableSet_singleton _))
      (MeasurableSet.univ.prod (measurableSet_singleton _)),
    realZModTwoGaussianMix_slice_zero _ _ _ _ _ MeasurableSet.univ,
    realZModTwoGaussianMix_slice_one _ _ _ _ _ MeasurableSet.univ,
    probReal_univ, probReal_univ]
  ring

private lemma exists_prob_of_signedMeasure_nonneg {α : Type*} [MeasurableSpace α]
    {s : SignedMeasure α} (huniv : s Set.univ = 1)
    (hnonneg : ∀ A : Set α, MeasurableSet A → 0 ≤ s A) :
    ∃ (μ : Measure α) (_ : IsProbabilityMeasure μ), μ.toSignedMeasure = s := by
  have hle : 0 ≤[Set.univ] s := by
    rw [VectorMeasure.le_restrict_univ_iff_le, VectorMeasure.le_iff]
    intro A hA
    simpa using hnonneg A hA
  let μ : Measure α := s.toMeasureOfZeroLE Set.univ MeasurableSet.univ hle
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, SignedMeasure.toMeasureOfZeroLE_apply s hle MeasurableSet.univ MeasurableSet.univ,
      Set.inter_univ, huniv]
    rfl
  exact ⟨μ, hprob, SignedMeasure.toMeasureOfZeroLE_toSignedMeasure s hle⟩

private lemma realZModTwoGaussianMix_isProb_iff_abs_le (σ σ' m m' κ : ℝ) :
    (∃ (μ : Measure (ℝ × ZMod 2)) (_ : IsProbabilityMeasure μ),
        μ.toSignedMeasure = realZModTwoGaussianMix σ σ' m m' κ) ↔
      ∀ E : Set ℝ, MeasurableSet E →
        |κ| * (feldmanGaussian σ' m').real E ≤ (feldmanGaussian σ m).real E := by
  constructor
  · rintro ⟨μ, hμ, hEq⟩ E hE
    have h0 : 0 ≤ realZModTwoGaussianMix σ σ' m m' κ (E ×ˢ ({0} : Set (ZMod 2))) := by
      rw [← hEq, Measure.toSignedMeasure_apply_measurable (hE.prod (measurableSet_singleton _))]
      exact measureReal_nonneg
    have h1 : 0 ≤ realZModTwoGaussianMix σ σ' m m' κ (E ×ˢ ({1} : Set (ZMod 2))) := by
      rw [← hEq, Measure.toSignedMeasure_apply_measurable (hE.prod (measurableSet_singleton _))]
      exact measureReal_nonneg
    rw [realZModTwoGaussianMix_slice_zero _ _ _ _ _ hE] at h0
    rw [realZModTwoGaussianMix_slice_one _ _ _ _ _ hE] at h1
    rcases le_total 0 κ with hκ | hκ
    · rw [abs_of_nonneg hκ]; linarith
    · rw [abs_of_nonpos hκ]; linarith
  · intro hle
    refine exists_prob_of_signedMeasure_nonneg (realZModTwoGaussianMix_univ σ σ' m m' κ) ?_
    intro A hA
    let A₀ : Set ℝ := (fun t : ℝ ↦ (t, (0 : ZMod 2))) ⁻¹' A
    let A₁ : Set ℝ := (fun t : ℝ ↦ (t, (1 : ZMod 2))) ⁻¹' A
    have hA₀ : MeasurableSet A₀ := hA.preimage (measurable_id.prodMk measurable_const)
    have hA₁ : MeasurableSet A₁ := hA.preimage (measurable_id.prodMk measurable_const)
    have hsplit : A = (A₀ ×ˢ ({0} : Set (ZMod 2))) ∪ (A₁ ×ˢ ({1} : Set (ZMod 2))) := by
      ext ⟨t, n⟩
      rcases zmodTwo_eq_zero_or_one n with rfl | rfl <;> simp [A₀, A₁]
    have hdisj : Disjoint (A₀ ×ˢ ({0} : Set (ZMod 2))) (A₁ ×ˢ ({1} : Set (ZMod 2))) := by
      rw [Set.disjoint_left]
      rintro ⟨t, n⟩ ⟨_, h0⟩ ⟨_, h1⟩
      simp only [Set.mem_singleton_iff] at h0 h1
      rw [h0] at h1
      exact zero_ne_one h1
    rw [hsplit, VectorMeasure.of_union hdisj (hA₀.prod (measurableSet_singleton _))
        (hA₁.prod (measurableSet_singleton _)),
      realZModTwoGaussianMix_slice_zero _ _ _ _ _ hA₀,
      realZModTwoGaussianMix_slice_one _ _ _ _ _ hA₁]
    have hle0 := hle A₀ hA₀
    have hle1 := hle A₁ hA₁
    have h0 : 0 ≤ (feldmanGaussian σ m).real A₀ + κ * (feldmanGaussian σ' m').real A₀ := by
      have : -|κ| * (feldmanGaussian σ' m').real A₀ ≤ κ * (feldmanGaussian σ' m').real A₀ :=
        mul_le_mul_of_nonneg_right (neg_abs_le κ) measureReal_nonneg
      linarith
    have h1 : 0 ≤ (feldmanGaussian σ m).real A₁ - κ * (feldmanGaussian σ' m').real A₁ := by
      have : κ * (feldmanGaussian σ' m').real A₁ ≤ |κ| * (feldmanGaussian σ' m').real A₁ :=
        mul_le_mul_of_nonneg_right (le_abs_self κ) measureReal_nonneg
      linarith
    linarith

private lemma feldmanGaussian_singleton_zero {σ : ℝ} (hσ : 0 < σ) (m x : ℝ) :
    (feldmanGaussian σ m).real {x} = 0 := by
  have : NullSingletonClass (feldmanGaussian σ m) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (two_mul_toNNReal_ne_zero hσ)
  simp [Measure.real, measure_singleton]

/-- Complete Gaussian-mixture criterion on `ℝ × ZMod 2` for all `0 ≤ σ`, `0 ≤ σ'`,
`m, m', κ : ℝ`: `realZModTwoGaussianMix σ σ' m m' κ` is a probability distribution iff either
`κ = 0`, or the strict-variance inequality holds, or `(σ, m) = (σ', m')` with `|κ| ≤ 1`. -/
theorem isProb_realZModTwoGaussianMix_iff {σ σ' : ℝ} (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (m m' κ : ℝ) :
    (∃ (μ : Measure (ℝ × ZMod 2)) (_ : IsProbabilityMeasure μ),
        μ.toSignedMeasure = realZModTwoGaussianMix σ σ' m m' κ) ↔
      κ = 0 ∨
        (0 < σ' ∧ σ' < σ ∧ 0 < |κ| ∧
          |κ| ≤ Real.sqrt (σ' / σ) * Real.exp (-((m - m') ^ 2 / (4 * (σ - σ'))))) ∨
        (σ = σ' ∧ m = m' ∧ |κ| ≤ 1) := by
  rw [realZModTwoGaussianMix_isProb_iff_abs_le]
  by_cases hκ0 : κ = 0
  · subst hκ0
    simp [measureReal_nonneg]
  have habs_pos : 0 < |κ| := abs_pos.mpr hκ0
  constructor
  · intro hle
    rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · rcases eq_or_lt_of_le hσ' with rfl | hσ'_pos
      · right; right
        have h1 := hle {m'} (measurableSet_singleton _)
        simp only [feldmanGaussian_zero, Measure.real,
          Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem
            (Set.mem_singleton _), Pi.one_apply, ENNReal.toReal_one, mul_one] at h1
        have hmm' : m = m' := by
          by_contra hne
          rw [Set.indicator_of_notMem (by simpa using hne), ENNReal.toReal_zero] at h1
          linarith
        subst hmm'
        simp only [Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply,
          ENNReal.toReal_one] at h1
        exact ⟨rfl, rfl, h1⟩
      · exfalso
        have h1 := hle ({m}ᶜ : Set ℝ) (measurableSet_singleton _).compl
        have hcompl_dirac : (feldmanGaussian 0 m).real ({m}ᶜ : Set ℝ) = 0 := by
          simp [feldmanGaussian_zero, Measure.real,
            Measure.dirac_apply' _ (measurableSet_singleton _).compl]
        have hcompl_g : (feldmanGaussian σ' m').real ({m}ᶜ : Set ℝ) = 1 := by
          rw [measureReal_compl (measurableSet_singleton _), probReal_univ,
            feldmanGaussian_singleton_zero hσ'_pos, sub_zero]
        rw [hcompl_dirac, hcompl_g, mul_one] at h1
        linarith
    · rcases eq_or_lt_of_le hσ' with rfl | hσ'_pos
      · exfalso
        have h1 := hle {m'} (measurableSet_singleton _)
        rw [feldmanGaussian_singleton_zero hσ_pos, feldmanGaussian_zero] at h1
        simp only [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, ENNReal.toReal_one,
          mul_one] at h1
        linarith
      · rcases lt_trichotomy σ' σ with hlt | rfl | hgt
        · right; left
          refine ⟨hσ'_pos, hlt, habs_pos, ?_⟩
          rw [← gaussian_sub_smul_nonneg_iff hσ'_pos hlt m m' |κ|]
          intro E hE
          rw [sub_apply, smul_apply, Measure.toSignedMeasure_apply_measurable hE,
            Measure.toSignedMeasure_apply_measurable hE, smul_eq_mul]
          linarith [hle E hE]
        · right; right
          have hratio : ∀ t : ℝ,
              |κ| ≤ Real.exp ((2 * (m - m') * t + (m' ^ 2 - m ^ 2)) / (4 * σ')) := by
            intro t
            have h0 := abs_le_density_ratio_of_le hσ_pos hσ_pos m m' κ hle t
            rw [div_self hσ_pos.ne', Real.sqrt_one, one_mul] at h0
            have hexp_eq : -((t - m) ^ 2 / (4 * σ')) + (t - m') ^ 2 / (4 * σ') =
                (2 * (m - m') * t + (m' ^ 2 - m ^ 2)) / (4 * σ') := by
              field_simp [hσ_pos.ne']; ring
            rwa [hexp_eq] at h0
          have hmm' : m = m' := by
            by_contra hne
            have hdiff : 2 * (m - m') ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne)
            let t : ℝ := (4 * σ' * (Real.log |κ| - 1) - (m' ^ 2 - m ^ 2)) / (2 * (m - m'))
            have ht := hratio t
            have hlin : (2 * (m - m') * t + (m' ^ 2 - m ^ 2)) / (4 * σ') = Real.log |κ| - 1 := by
              dsimp only [t]
              field_simp [hdiff, hσ_pos.ne']
              ring
            rw [hlin, Real.exp_sub, Real.exp_log habs_pos] at ht
            have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
            have hlt' : |κ| / Real.exp 1 < |κ| := div_lt_self habs_pos he1
            linarith
          subst hmm'
          have h0 := hratio 0
          simp only [sub_self, mul_zero, add_zero, zero_div, Real.exp_zero] at h0
          exact ⟨rfl, rfl, h0⟩
        · exfalso
          have hratio := abs_le_density_ratio_of_le hσ_pos hσ'_pos m m' κ hle
          have hneg : ∀ t : ℝ, -((t - m) ^ 2 / (4 * σ)) + (t - m') ^ 2 / (4 * σ') =
              -((σ' - σ) / (4 * σ' * σ) * (t - (σ' * m - σ * m') / (σ' - σ)) ^ 2 -
                (m' - m) ^ 2 / (4 * (σ' - σ))) := fun t ↦ by
            have h := gaussian_exponent_completion hσ_pos hgt m' m t
            linarith
          let c : ℝ := (σ' - σ) / (4 * σ' * σ)
          have hc_pos : 0 < c := by
            have : 0 < σ' - σ := sub_pos.mpr hgt
            positivity
          let B : ℝ := |Real.log (|κ| / Real.sqrt (σ' / σ))| +
            (m' - m) ^ 2 / (4 * (σ' - σ)) + 1
          have hB_pos : 0 < B := by
            have : 0 < σ' - σ := sub_pos.mpr hgt
            positivity
          let t : ℝ := (σ' * m - σ * m') / (σ' - σ) + Real.sqrt (B / c)
          have ht := hratio t
          rw [hneg t] at ht
          have hsq : (t - (σ' * m - σ * m') / (σ' - σ)) ^ 2 = B / c := by
            dsimp only [t]
            rw [add_sub_cancel_left, Real.sq_sqrt (by positivity)]
          rw [hsq, show c * (B / c) = B by field_simp [hc_pos.ne']] at ht
          have hsqrt_pos : 0 < Real.sqrt (σ' / σ) := Real.sqrt_pos.mpr (by positivity)
          have hdiv_le : |κ| / Real.sqrt (σ' / σ) ≤
              Real.exp (-(B - (m' - m) ^ 2 / (4 * (σ' - σ)))) :=
            (div_le_iff₀' hsqrt_pos).mpr ht
          have hlog_le := Real.log_le_log (by positivity) hdiv_le
          rw [Real.log_exp] at hlog_le
          have hneg_abs : -|Real.log (|κ| / Real.sqrt (σ' / σ))| ≤
              Real.log (|κ| / Real.sqrt (σ' / σ)) := neg_abs_le _
          dsimp only [B] at hlog_le
          linarith
  · rintro (rfl | ⟨hσ'_pos, hlt, -, hκ_le⟩ | ⟨rfl, rfl, hκ_le⟩)
    · exact absurd rfl hκ0
    · intro E hE
      have h := (gaussian_sub_smul_nonneg_iff hσ'_pos hlt m m' |κ|).mpr hκ_le E hE
      rw [sub_apply, smul_apply, Measure.toSignedMeasure_apply_measurable hE,
        Measure.toSignedMeasure_apply_measurable hE, smul_eq_mul] at h
      linarith
    · intro E _
      exact mul_le_of_le_one_left measureReal_nonneg hκ_le

/-- Under `κ ≠ 0`, `realZModTwoGaussianMix σ σ' m m' κ` is a probability distribution iff either
the strict-variance inequality or the equal-parameter condition holds. -/
theorem isProb_realZModTwoGaussianMix_iff_of_ne_zero {σ σ' : ℝ} (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (m m' : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    (∃ (μ : Measure (ℝ × ZMod 2)) (_ : IsProbabilityMeasure μ),
        μ.toSignedMeasure = realZModTwoGaussianMix σ σ' m m' κ) ↔
      (0 < σ' ∧ σ' < σ ∧ 0 < |κ| ∧
          |κ| ≤ Real.sqrt (σ' / σ) * Real.exp (-((m - m') ^ 2 / (4 * (σ - σ'))))) ∨
        (σ = σ' ∧ m = m' ∧ |κ| ≤ 1) := by
  rw [isProb_realZModTwoGaussianMix_iff hσ hσ' m m' κ]
  simp [hκ]

/-- Under equal parameters `σ = σ'`, `m = m'`, and `|κ| ≤ 1`, `realZModTwoGaussianMix σ σ m m κ`
factors as the convolution of `feldmanGaussian σ m` on `ℝ` and `zmodTwoProb κ` on `ZMod 2`. -/
theorem realZModTwoGaussianMix_eq_conv_of_eq {σ m κ : ℝ} (hσ : 0 ≤ σ) (hκ : |κ| ≤ 1) :
    (((feldmanGaussian σ m).map (ContinuousAddMonoidHom.inl ℝ (ZMod 2))) ∗
        ((zmodTwoProb κ).map (ContinuousAddMonoidHom.inr ℝ (ZMod 2)))).toSignedMeasure =
      realZModTwoGaussianMix σ σ m m κ := by
  refine SignedMeasure.ext_of_forall_pontryaginCharFun_eq fun χ ↦ ?_
  obtain ⟨⟨s, n⟩, rfl, -⟩ := existsUnique_realZModTwoChar χ
  rw [Measure.pontryaginCharFun_toSignedMeasure, Measure.pontryaginCharFun_conv,
    Measure.pontryaginCharFun_map, Measure.pontryaginCharFun_map,
    realZModTwoGaussianMix_pontryaginCharFun hσ hσ m m κ s n]
  have h1 : PontryaginDual.map (ContinuousAddMonoidHom.inl ℝ (ZMod 2)).toMultiplicative
      (realZModTwoChar s n) = PontryaginDual.realChar s := by
    refine PontryaginDual.ext fun t ↦ ?_
    rw [← ofAdd_toAdd t, PontryaginDual.realChar_apply]
    simp [ContinuousAddMonoidHom.inl]
  have h2 : PontryaginDual.map (ContinuousAddMonoidHom.inr ℝ (ZMod 2)).toMultiplicative
      (realZModTwoChar s n) = zmodTwoChar n := by
    refine PontryaginDual.ext fun x ↦ ?_
    rw [← ofAdd_toAdd x, zmodTwoChar_apply]
    simp [ContinuousAddMonoidHom.inr]
  rw [h1, h2, feldmanGaussian_pontryaginCharFun hσ m s,
    ← Measure.pontryaginCharFun_toSignedMeasure, zmodTwoProb_toSignedMeasure hκ]
  rcases zmodTwo_eq_zero_or_one n with rfl | rfl
  · rw [zmodTwoSignedMeasure_pontryaginCharFun_zero, phiGaussianZModTwo_zero, mul_one]
  · simp [mul_comm]

/-- Counterexample showing that at `κ = 0`, `σ = 1`, `σ' = 0`, `m = m' = 0`, the signed measure
`realZModTwoGaussianMix 1 0 0 0 0` is a probability distribution with characteristic function
`phiGaussianZModTwo 1 0 0 0 0`, while neither the strict-variance inequality nor the
equal-parameter condition holds. -/
theorem lemma_le19_01_1_kappa_zero_counterexample :
    (∃ (μ : Measure (ℝ × ZMod 2)) (_ : IsProbabilityMeasure μ),
        μ.toSignedMeasure = realZModTwoGaussianMix 1 0 0 0 0 ∧
        ∀ s n, μ.pontryaginCharFun (realZModTwoChar s n) =
          phiGaussianZModTwo 1 0 0 0 0 s n) ∧
      ¬ ((0 < (0 : ℝ) ∧ (0 : ℝ) < 1 ∧ 0 < |(0 : ℝ)| ∧
            |(0 : ℝ)| ≤ Real.sqrt ((0 : ℝ) / 1) *
              Real.exp (-(((0 : ℝ) - 0) ^ 2 / (4 * (1 - 0))))) ∨
          ((1 : ℝ) = 0 ∧ (0 : ℝ) = 0 ∧ |(0 : ℝ)| ≤ 1)) := by
  refine ⟨?_, by norm_num⟩
  obtain ⟨μ, hμ, hEq⟩ := (isProb_realZModTwoGaussianMix_iff (by norm_num : (0 : ℝ) ≤ 1)
    le_rfl 0 0 0).mpr (Or.inl rfl)
  refine ⟨μ, hμ, hEq, fun s n ↦ ?_⟩
  rw [← Measure.pontryaginCharFun_toSignedMeasure, hEq,
    realZModTwoGaussianMix_pontryaginCharFun (by norm_num) le_rfl 0 0 0 s n]

/-- Class `Θ` of probability distributions on `ℝ × ZMod 2` whose characteristic functions have the
Gaussian-mixture form `phiGaussianZModTwo` under the strict-variance or equal-parameter regime. -/
def InClassTheta (μ : Measure (ℝ × ZMod 2)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∃ σ σ' m m' κ : ℝ, 0 ≤ σ ∧ 0 ≤ σ' ∧
      (∀ s n, μ.pontryaginCharFun (realZModTwoChar s n) =
        phiGaussianZModTwo σ σ' m m' κ s n) ∧
      ((0 < σ' ∧ σ' < σ ∧ 0 < |κ| ∧
          |κ| ≤ Real.sqrt (σ' / σ) * Real.exp (-((m - m') ^ 2 / (4 * (σ - σ'))))) ∨
        (σ = σ' ∧ m = m' ∧ |κ| ≤ 1))

/-- Characterization of `InClassTheta`. -/
theorem inClassTheta_iff (μ : Measure (ℝ × ZMod 2)) :
    InClassTheta μ ↔
      IsProbabilityMeasure μ ∧
        ∃ σ σ' m m' κ : ℝ, 0 ≤ σ ∧ 0 ≤ σ' ∧
          (∀ s n, μ.pontryaginCharFun (realZModTwoChar s n) =
            phiGaussianZModTwo σ σ' m m' κ s n) ∧
          ((0 < σ' ∧ σ' < σ ∧ 0 < |κ| ∧
              |κ| ≤ Real.sqrt (σ' / σ) * Real.exp (-((m - m') ^ 2 / (4 * (σ - σ'))))) ∨
            (σ = σ' ∧ m = m' ∧ |κ| ≤ 1)) := by rfl

/-- Every parameter tuple satisfying the strict-variance inequality produces a probability
distribution in `InClassTheta`. -/
theorem exists_inClassTheta_of_strict {σ σ' m m' κ : ℝ} (hσ' : 0 < σ') (hσ'σ : σ' < σ)
    (hκ_pos : 0 < |κ|)
    (hκ_le : |κ| ≤ Real.sqrt (σ' / σ) * Real.exp (-((m - m') ^ 2 / (4 * (σ - σ'))))) :
    ∃ (μ : Measure (ℝ × ZMod 2)) (_ : IsProbabilityMeasure μ),
      InClassTheta μ ∧ μ.toSignedMeasure = realZModTwoGaussianMix σ σ' m m' κ := by
  have hσ : 0 ≤ σ := (hσ'.trans hσ'σ).le
  obtain ⟨μ, hμ, hEq⟩ := (isProb_realZModTwoGaussianMix_iff hσ hσ'.le m m' κ).mpr
    (Or.inr (Or.inl ⟨hσ', hσ'σ, hκ_pos, hκ_le⟩))
  refine ⟨μ, hμ, ⟨hμ, σ, σ', m, m', κ, hσ, hσ'.le, fun s n ↦ ?_,
    Or.inl ⟨hσ', hσ'σ, hκ_pos, hκ_le⟩⟩, hEq⟩
  rw [← Measure.pontryaginCharFun_toSignedMeasure, hEq,
    realZModTwoGaussianMix_pontryaginCharFun hσ hσ'.le m m' κ s n]

/-- Every equal-parameter tuple `(σ, m, κ)` with `0 ≤ σ` and `|κ| ≤ 1` produces a probability
distribution in `InClassTheta`. -/
theorem exists_inClassTheta_of_eq {σ m κ : ℝ} (hσ : 0 ≤ σ) (hκ : |κ| ≤ 1) :
    ∃ (μ : Measure (ℝ × ZMod 2)) (_ : IsProbabilityMeasure μ),
      InClassTheta μ ∧ μ.toSignedMeasure = realZModTwoGaussianMix σ σ m m κ := by
  obtain ⟨μ, hμ, hEq⟩ := (isProb_realZModTwoGaussianMix_iff hσ hσ m m κ).mpr
    (Or.inr (Or.inr ⟨rfl, rfl, hκ⟩))
  refine ⟨μ, hμ, ⟨hμ, σ, σ, m, m, κ, hσ, hσ, fun s n ↦ ?_, Or.inr ⟨rfl, rfl, hκ⟩⟩, hEq⟩
  rw [← Measure.pontryaginCharFun_toSignedMeasure, hEq,
    realZModTwoGaussianMix_pontryaginCharFun hσ hσ m m κ s n]

/-- Any probability distribution on `ℝ × ZMod 2` whose characteristic function equals
`phiGaussianZModTwo σ σ' m m' κ` with `0 ≤ σ` and `0 ≤ σ'` belongs to `InClassTheta` (including
when `κ = 0`, by reparameterizing `(σ', m') := (σ, m)`). -/
theorem inClassTheta_of_charFun_eq_phiGaussianZModTwo {μ : Measure (ℝ × ZMod 2)}
    [hμ : IsProbabilityMeasure μ] {σ σ' m m' κ : ℝ} (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (hchar : ∀ s n, μ.pontryaginCharFun (realZModTwoChar s n) =
      phiGaussianZModTwo σ σ' m m' κ s n) :
    InClassTheta μ := by
  have hEq : μ.toSignedMeasure = realZModTwoGaussianMix σ σ' m m' κ := by
    refine SignedMeasure.ext_of_forall_pontryaginCharFun_eq fun χ ↦ ?_
    obtain ⟨⟨s, n⟩, rfl, -⟩ := existsUnique_realZModTwoChar χ
    rw [Measure.pontryaginCharFun_toSignedMeasure, hchar s n,
      realZModTwoGaussianMix_pontryaginCharFun hσ hσ' m m' κ s n]
  rcases (isProb_realZModTwoGaussianMix_iff hσ hσ' m m' κ).mp ⟨μ, hμ, hEq⟩ with
    rfl | hstrict | heq
  · refine ⟨hμ, σ, σ, m, m, 0, hσ, hσ, fun s n ↦ ?_, Or.inr ⟨rfl, rfl, by norm_num⟩⟩
    rw [hchar s n]
    rcases zmodTwo_eq_zero_or_one n with rfl | rfl <;> simp
  · exact ⟨hμ, σ, σ', m, m', κ, hσ, hσ', hchar, Or.inl hstrict⟩
  · exact ⟨hμ, σ, σ', m, m', κ, hσ, hσ', hchar, Or.inr heq⟩

end GaussianMixZModTwo

end Papers.arxiv_2405_20087

end
