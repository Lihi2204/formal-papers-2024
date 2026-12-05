module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Maleki Almani, Foad Shokrollahi,
   Tommi Sottinen, "Hedging in Jump Diffusion Model with Transaction Costs", arXiv:2408.10785
   (v1), https://arxiv.org/abs/2408.10785. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Tilted

/-!
# Gaussian Integral Identities for European Call Option Pricing

This module formalizes the normal-distribution integral identities from Section 5 (European
Vanilla Call Option, Lemma 5.1) of Almani, Shokrollahi, and Sottinen, *Hedging in Jump Diffusion
Model with Transaction Costs* (`arXiv:2408.10785v1`), proved under standard Lean axioms on
canonical `Mathlib` and `TauCeti` carriers:

* `Papers.«arxiv-2408.10785».stdNormalPDF` and `Papers.«arxiv-2408.10785».stdNormalCDF`: the
  standard normal density `φ(z) = gaussianPDFReal 0 1 z` and cumulative distribution function
  `Φ(z) = cdf (gaussianReal 0 1) z`.
* `Papers.«arxiv-2408.10785».integral_cdf_gaussianReal`: Fubini/affine-Gaussian convolution
  identity `∫ z, Φ(a * z + b) ∂N(m, v) = Φ((a * m + b) / √(1 + a ^ 2 * v))`.
* `Papers.«arxiv-2408.10785».integral_erf_gaussianReal` and
  `Papers.«arxiv-2408.10785».integral_erf_mul_gaussianPDFReal`: the Ng--Geller (1969, Section 4.3,
  Formula 13) error-function Gaussian integral identity
  `∫ u, erf(A * u + B) * φ_{m, ν²}(u) du = erf((A * m + B) / √(1 + 2 * A ^ 2 * ν²))`.
* `Papers.«arxiv-2408.10785».integral_exp_mul_cdf_gaussianReal`,
  `Papers.«arxiv-2408.10785».integral_exp_mul_cdf_mul_gaussianPDFReal`,
  `Papers.«arxiv-2408.10785».integral_exp_mul_cdf_gaussianReal_zero_one`,
  `Papers.«arxiv-2408.10785».integral_exp_mul_cdf_mul_stdNormalPDF`, and
  `Papers.«arxiv-2408.10785».integral_cdf_mul_gaussianPDFReal`: Lemma 5.1 (`lmm: Eint`),
  giving `∫ z, exp(α * z) * Φ(a * z + b) * φ_{μ, σ²}(z) dz` in closed form, together with its
  standard-normal (`μ = 0, σ = 1`) and zero-tilt (`α = 0`) specializations and integrability
  lemmas.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace Papers.arxiv_2408_10785

/-! ### Standard Normal Density and Cumulative Distribution Function -/

/-- The standard normal probability density function `φ(z) = (2π)⁻¹ᐟ² exp(-z² / 2)`. -/
@[expose] def stdNormalPDF (z : ℝ) : ℝ :=
  gaussianPDFReal 0 1 z

/-- The standard normal cumulative distribution function `Φ(z) = P(Z ≤ z)` for `Z ~ N(0, 1)`. -/
@[expose] def stdNormalCDF (z : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) z

/-- Unapplied defining equation for `stdNormalPDF`. -/
theorem stdNormalPDF_def : stdNormalPDF = gaussianPDFReal 0 1 := rfl

/-- Pointwise defining equation for `stdNormalPDF`. -/
@[simp]
theorem stdNormalPDF_apply (z : ℝ) : stdNormalPDF z = gaussianPDFReal 0 1 z := rfl

/-- Unapplied defining equation for `stdNormalCDF`. -/
theorem stdNormalCDF_def : stdNormalCDF = cdf (gaussianReal 0 1) := rfl

/-- Pointwise defining equation for `stdNormalCDF`. -/
@[simp]
theorem stdNormalCDF_apply (z : ℝ) : stdNormalCDF z = cdf (gaussianReal 0 1) z := rfl

/-! ### Integrability Lemmas -/

/-- The shifted standard normal CDF `z ↦ Φ(a * z + b)` is integrable against any real Gaussian
law `gaussianReal m v`. -/
theorem integrable_cdf_gaussianReal (m a b : ℝ) (v : ℝ≥0) :
    Integrable (fun z => cdf (gaussianReal 0 1) (a * z + b)) (gaussianReal m v) := by
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun z => ?_)
  · exact ((monotone_cdf (gaussianReal 0 1)).measurable.comp
      ((measurable_const.mul measurable_id).add measurable_const)).aestronglyMeasurable
  · exact (Real.norm_of_nonneg (cdf_nonneg _ _)).trans_le (cdf_le_one _ _)

/-- The exponentially tilted shifted standard normal CDF `z ↦ exp(α * z) * Φ(a * z + b)` is
integrable against any real Gaussian law `gaussianReal μ v`. -/
theorem integrable_exp_mul_cdf_gaussianReal (μ α a b : ℝ) (v : ℝ≥0) :
    Integrable (fun z => Real.exp (α * z) * cdf (gaussianReal 0 1) (a * z + b))
      (gaussianReal μ v) := by
  have h : Integrable (fun z => cdf (gaussianReal 0 1) (a * z + b) * Real.exp (α * z))
      (gaussianReal μ v) := by
    refine (integrable_exp_mul_gaussianReal (μ := μ) (v := v) α).bdd_mul (c := 1) ?_
      (ae_of_all _ fun z => ?_)
    · exact ((monotone_cdf (gaussianReal 0 1)).measurable.comp
        ((measurable_const.mul measurable_id).add measurable_const)).aestronglyMeasurable
    · exact (Real.norm_of_nonneg (cdf_nonneg _ _)).trans_le (cdf_le_one _ _)
  exact h.congr (ae_of_all _ fun z => mul_comm _ _)

/-- At nonzero variance `v ≠ 0`, `z ↦ exp(α * z) * Φ(a * z + b) * gaussianPDFReal μ v z` is
Lebesgue integrable on `ℝ`. -/
theorem integrable_exp_mul_cdf_mul_gaussianPDFReal (μ α a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun z =>
      Real.exp (α * z) * cdf (gaussianReal 0 1) (a * z + b) * gaussianPDFReal μ v z) := by
  have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp
    (integrable_exp_mul_cdf_gaussianReal μ α a b v)
  refine h.congr (ae_of_all _ fun z => ?_)
  simp [smul_eq_mul, mul_comm]

/-- For `σ > 0`, `z ↦ Φ(a * z + b) * gaussianPDFReal μ ⟨σ ^ 2, _⟩ z` is Lebesgue integrable. -/
theorem integrable_cdf_mul_gaussianPDFReal (μ a b : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun z =>
      cdf (gaussianReal 0 1) (a * z + b) * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ z) := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have h0 : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact hσ.ne' (sq_eq_zero_iff.mp h0)
  simpa using integrable_exp_mul_cdf_mul_gaussianPDFReal μ 0 a b hv

/-! ### Gaussian Convolution of Standard Normal CDF and Error Function -/

/-- Expectation of a shifted standard normal CDF under an arbitrary real Gaussian law:
`∫ z, Φ(a * z + b) ∂N(m, v) = Φ((a * m + b) / √(1 + a ^ 2 * v))`.

Proved by Fubini's theorem on the product law `N(0, 1) × N(m, v)` and affine invariance of
real Gaussian convolutions. -/
theorem integral_cdf_gaussianReal (m a b : ℝ) (v : ℝ≥0) :
    ∫ z, cdf (gaussianReal 0 1) (a * z + b) ∂gaussianReal m v =
      cdf (gaussianReal 0 1) ((a * m + b) / √(1 + a ^ 2 * (v : ℝ))) := by
  let μ₁ : Measure ℝ := gaussianReal 0 1
  let μ₂ : Measure ℝ := gaussianReal m v
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ a * p.2 + b}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_fst ((measurable_const.mul measurable_snd).add measurable_const)
  have hint : Integrable (S.indicator (fun _ : ℝ × ℝ => (1 : ℝ))) (μ₁.prod μ₂) :=
    (integrable_const (1 : ℝ)).indicator hS
  have h1 : ∫ p, S.indicator (fun _ : ℝ × ℝ => (1 : ℝ)) p ∂(μ₁.prod μ₂) =
      ∫ z, cdf (gaussianReal 0 1) (a * z + b) ∂gaussianReal m v := by
    rw [integral_prod_symm _ hint]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hsec : ∀ x, S.indicator (fun _ : ℝ × ℝ => (1 : ℝ)) (x, z) =
        (Set.Iic (a * z + b)).indicator (fun _ : ℝ => (1 : ℝ)) x := by
      intro x
      simp [S, Set.indicator]
    simp_rw [hsec]
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one, cdf_eq_real]
  have h2 : ∫ p, S.indicator (fun _ : ℝ × ℝ => (1 : ℝ)) p ∂(μ₁.prod μ₂) =
      (μ₁.prod μ₂).real S := by
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
  let L : ℝ × ℝ → ℝ := fun p => p.1 + (-a) * p.2
  have hL : Measurable L := measurable_fst.add (measurable_const.mul measurable_snd)
  have hSL : S = L ⁻¹' Set.Iic b := by
    ext p
    simp only [S, L, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro h <;> linarith
  have hmap : (μ₁.prod μ₂).map L =
      gaussianReal ((-a) * m) (1 + ⟨(-a) ^ 2, sq_nonneg (-a)⟩ * v) := by
    have hconv : (μ₁.prod μ₂).map L = μ₁ ∗ (μ₂.map (fun y => (-a) * y)) := by
      rw [Measure.conv]
      conv_rhs => rw [← Measure.map_id (μ := μ₁)]
      rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
        Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [hconv, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal, zero_add]
    rfl
  let v' : ℝ≥0 := 1 + ⟨(-a) ^ 2, sq_nonneg (-a)⟩ * v
  have hv'_coe : (v' : ℝ) = 1 + a ^ 2 * (v : ℝ) := by
    simp only [v', NNReal.coe_add, NNReal.coe_one, neg_sq]
    rfl
  have hv' : v' ≠ 0 := by
    intro h
    have h0 : (v' : ℝ) = 0 := congrArg NNReal.toReal h
    rw [hv'_coe] at h0
    nlinarith [v.coe_nonneg, sq_nonneg a]
  rw [← h1, h2, hSL, ← map_measureReal_apply hL measurableSet_Iic, ← cdf_eq_real, hmap,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one ((-a) * m) hv' b, hv'_coe]
  congr 1
  ring

/-- Ng--Geller (1969, Section 4.3, Formula 13) identity in Gaussian measure form:
`∫ u, erf(A * u + B) ∂N(m, v) = erf((A * m + B) / √(1 + 2 * A ^ 2 * v))`. -/
theorem integral_erf_gaussianReal (A B m : ℝ) (v : ℝ≥0) :
    ∫ u, TauCeti.Real.erf (A * u + B) ∂gaussianReal m v =
      TauCeti.Real.erf ((A * m + B) / √(1 + 2 * A ^ 2 * (v : ℝ))) := by
  have herf_eq (x : ℝ) : TauCeti.Real.erf x = 2 * cdf (gaussianReal 0 1) (√2 * x) - 1 := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one,
      mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr zero_lt_two)]
    ring
  have hlin : (fun u => TauCeti.Real.erf (A * u + B)) =
      fun u => 2 * cdf (gaussianReal 0 1) ((√2 * A) * u + √2 * B) - 1 := by
    funext u
    rw [herf_eq, show √2 * (A * u + B) = (√2 * A) * u + √2 * B by ring]
  rw [hlin, integral_sub ((integrable_cdf_gaussianReal m (√2 * A) (√2 * B) v).const_mul 2)
    (integrable_const 1), integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_cdf_gaussianReal, TauCeti.Probability.cdf_gaussianReal_zero_one]
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hden : (√2 * A) ^ 2 * (v : ℝ) = 2 * A ^ 2 * (v : ℝ) := by
    calc (√2 * A) ^ 2 * (v : ℝ) = √2 ^ 2 * A ^ 2 * (v : ℝ) := by ring
      _ = 2 * A ^ 2 * (v : ℝ) := by rw [hsq2]
  have harg : (((√2 * A) * m + √2 * B) / √(1 + (√2 * A) ^ 2 * (v : ℝ))) / √2 =
      (A * m + B) / √(1 + 2 * A ^ 2 * (v : ℝ)) := by
    rw [hden, div_div, mul_comm (√(1 + 2 * A ^ 2 * (v : ℝ))) √2, ← div_div,
      show (√2 * A) * m + √2 * B = √2 * (A * m + B) by ring,
      mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr zero_lt_two)]
  rw [harg]
  ring

/-- Ng--Geller (1969, Section 4.3, Formula 13) density integral identity for `ν > 0`:
`∫ u, erf(A * u + B) * gaussianPDFReal m ⟨ν ^ 2, _⟩ u = erf((A * m + B) / √(1 + 2 * A ^ 2 * ν²))`.
-/
theorem integral_erf_mul_gaussianPDFReal (A B m : ℝ) {nu : ℝ} (hnu : 0 < nu) :
    ∫ u, TauCeti.Real.erf (A * u + B) * gaussianPDFReal m ⟨nu ^ 2, sq_nonneg nu⟩ u =
      TauCeti.Real.erf ((A * m + B) / √(1 + 2 * A ^ 2 * nu ^ 2)) := by
  let v : ℝ≥0 := ⟨nu ^ 2, sq_nonneg nu⟩
  have hv : v ≠ 0 := by
    intro h
    have h0 : (v : ℝ) = 0 := congrArg NNReal.toReal h
    dsimp only [v] at h0
    exact hnu.ne' (sq_eq_zero_iff.mp h0)
  have hmeas := integral_erf_gaussianReal A B m v
  rw [integral_gaussianReal_eq_integral_smul hv] at hmeas
  have hcomm : (∫ x, gaussianPDFReal m v x • TauCeti.Real.erf (A * x + B)) =
      ∫ u, TauCeti.Real.erf (A * u + B) * gaussianPDFReal m v u := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp [smul_eq_mul, mul_comm]
  rw [hcomm] at hmeas
  dsimp only [v] at hmeas
  exact hmeas

/-! ### Lemma 5.1 (`lmm: Eint`): Exponentially Tilted Gaussian CDF Integrals -/

/-- Lemma 5.1 (`lmm: Eint`) in measure form for arbitrary variance `v : ℝ≥0`:
`∫ z, exp(α * z) * Φ(a * z + b) ∂N(μ, v) =`
`exp(α * μ + α² * v / 2) * Φ((a * (μ + α * v) + b) / √(1 + a² * v))`. -/
theorem integral_exp_mul_cdf_gaussianReal (μ α a b : ℝ) (v : ℝ≥0) :
    ∫ z, Real.exp (α * z) * cdf (gaussianReal 0 1) (a * z + b) ∂gaussianReal μ v =
      Real.exp (α * μ + α ^ 2 * (v : ℝ) / 2) *
        cdf (gaussianReal 0 1) ((a * (μ + α * (v : ℝ)) + b) / √(1 + a ^ 2 * (v : ℝ))) := by
  have hZ : ∫ x, Real.exp (α * x) ∂gaussianReal μ v =
      Real.exp (μ * α + (v : ℝ) * α ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := μ) (v := v)) α
  have htilt := MeasureTheory.integral_tilted (μ := gaussianReal μ v) (α * ·)
    (fun z => cdf (gaussianReal 0 1) (a * z + b))
  rw [TauCeti.Probability.gaussianReal_tilted_mul, hZ, integral_cdf_gaussianReal] at htilt
  simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div] at htilt
  have hpos : 0 < Real.exp (μ * α + (v : ℝ) * α ^ 2 / 2) := Real.exp_pos _
  have hmul := congrArg (fun x => Real.exp (μ * α + (v : ℝ) * α ^ 2 / 2) * x) htilt
  rw [mul_div_cancel₀ _ hpos.ne'] at hmul
  rw [← hmul]
  congr 1
  · congr 1
    ring
  · congr 1
    ring

/-- Lemma 5.1 (`lmm: Eint`, Equation `eq: int_Phi`) in Lebesgue density form for `σ > 0`:
`∫ z, exp(α * z) * Φ(a * z + b) * φ_{μ, σ²}(z) dz =`
`exp(α * μ + α² * σ² / 2) * Φ((a * (μ + α * σ²) + b) / √(1 + a² * σ²))`. -/
theorem integral_exp_mul_cdf_mul_gaussianPDFReal (μ α a b : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ z, Real.exp (α * z) * cdf (gaussianReal 0 1) (a * z + b) *
        gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ z =
      Real.exp (α * μ + α ^ 2 * σ ^ 2 / 2) *
        cdf (gaussianReal 0 1) ((a * (μ + α * σ ^ 2) + b) / √(1 + a ^ 2 * σ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have h0 : (v : ℝ) = 0 := congrArg NNReal.toReal h
    dsimp only [v] at h0
    exact hσ.ne' (sq_eq_zero_iff.mp h0)
  have hmeas := integral_exp_mul_cdf_gaussianReal μ α a b v
  rw [integral_gaussianReal_eq_integral_smul hv] at hmeas
  have hcomm : (∫ x, gaussianPDFReal μ v x •
      (Real.exp (α * x) * cdf (gaussianReal 0 1) (a * x + b))) =
      ∫ z, Real.exp (α * z) * cdf (gaussianReal 0 1) (a * z + b) * gaussianPDFReal μ v z := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp [smul_eq_mul, mul_comm]
  rw [hcomm] at hmeas
  dsimp only [v] at hmeas
  exact hmeas

/-- Lemma 5.1 specialization to the standard normal measure (`μ = 0`, `v = 1`):
`∫ z, exp(α * z) * Φ(a * z + b) ∂N(0, 1) = exp(α² / 2) * Φ((a * α + b) / √(1 + a²))`. -/
theorem integral_exp_mul_cdf_gaussianReal_zero_one (α a b : ℝ) :
    ∫ z, Real.exp (α * z) * cdf (gaussianReal 0 1) (a * z + b) ∂gaussianReal 0 1 =
      Real.exp (α ^ 2 / 2) * cdf (gaussianReal 0 1) ((a * α + b) / √(1 + a ^ 2)) := by
  simpa using integral_exp_mul_cdf_gaussianReal 0 α a b 1

/-- Lemma 5.1 specialization to the standard normal density (`μ = 0`, `σ = 1`):
`∫ z, exp(α * z) * Φ(a * z + b) * φ(z) dz = exp(α² / 2) * Φ((a * α + b) / √(1 + a²))`. -/
theorem integral_exp_mul_cdf_mul_stdNormalPDF (α a b : ℝ) :
    ∫ z, Real.exp (α * z) * cdf (gaussianReal 0 1) (a * z + b) * stdNormalPDF z =
      Real.exp (α ^ 2 / 2) * cdf (gaussianReal 0 1) ((a * α + b) / √(1 + a ^ 2)) := by
  have hv : (⟨(1 : ℝ) ^ 2, sq_nonneg (1 : ℝ)⟩ : ℝ≥0) = 1 := by
    ext
    simp
  have h := integral_exp_mul_cdf_mul_gaussianPDFReal 0 α a b zero_lt_one
  rw [hv] at h
  simp only [mul_zero, zero_add, one_pow, mul_one, stdNormalPDF_apply] at h ⊢
  exact h

/-- Lemma 5.1 specialization at `α = 0` in density form for `σ > 0`:
`∫ z, Φ(a * z + b) * φ_{μ, σ²}(z) dz = Φ((a * μ + b) / √(1 + a² * σ²))`. -/
theorem integral_cdf_mul_gaussianPDFReal (μ a b : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ z, cdf (gaussianReal 0 1) (a * z + b) * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ z =
      cdf (gaussianReal 0 1) ((a * μ + b) / √(1 + a ^ 2 * σ ^ 2)) := by
  simpa using integral_exp_mul_cdf_mul_gaussianPDFReal μ 0 a b hσ

end Papers.arxiv_2408_10785
