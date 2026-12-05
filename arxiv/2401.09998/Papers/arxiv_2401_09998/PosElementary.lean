module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Renming Song, and Yuan Tan,
   "On the anti-concentration functions of some familiar families of distributions",
   arXiv:2401.09998 (2024-01-18), https://arxiv.org/abs/2401.09998.
   Original paper copyright (c) 2024 Ze-Chun Hu, Renming Song, and Yuan Tan, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2401_09998.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Elementary Positive Anti-Concentration Functions

Explicit anti-concentration probabilities and anti-concentration functions for the uniform,
exponential, and non-degenerate Gaussian distribution families studied in Ze-Chun Hu, Renming Song,
and Yuan Tan, *On the anti-concentration functions of some familiar families of distributions*
(`arXiv:2401.09998`, staged at `main.tex`, dated `2024-01-18`).

## Main declarations

- `Papers.arxiv_2401_09998.antiConcProb_uniformMeasure`,
  `Papers.arxiv_2401_09998.HasLaw.antiConcProb_uniformMeasure`,
  `Papers.arxiv_2401_09998.antiConcFun_uniformMeasure`,
  `Papers.arxiv_2401_09998.antiConcFun_uniform`: explicit formula
  `max 0 (1 - y / √3)` (written piecewise at `y < √3`) for uniform distributions on `[a, b]`
  with `a < b`.
- `Papers.arxiv_2401_09998.antiConcProb_expMeasure`,
  `Papers.arxiv_2401_09998.HasLaw.antiConcProb_expMeasure`,
  `Papers.arxiv_2401_09998.antiConcFun_expMeasure`,
  `Papers.arxiv_2401_09998.antiConcFun_exp`: explicit piecewise formula
  `1 - exp (-(1 - y)) + exp (-(1 + y))` for `y < 1` and `exp (-(1 + y))` for `1 ≤ y` for
  exponential distributions with positive rate.
- `Papers.arxiv_2401_09998.antiConcProb_gaussianReal`,
  `Papers.arxiv_2401_09998.HasLaw.antiConcProb_gaussianReal`,
  `Papers.arxiv_2401_09998.HasLaw.antiConcProb_gaussian_stdDev`,
  `Papers.arxiv_2401_09998.HasLaw.antiConcProb_eq_measureReal_abs_sub_ge_gaussian_stdDev`,
  `Papers.arxiv_2401_09998.HasLaw.measureReal_abs_sub_ge_gaussian_stdDev`,
  `Papers.arxiv_2401_09998.antiConcFun_gaussianReal`,
  `Papers.arxiv_2401_09998.antiConcFun_gaussian`: explicit formula `2 * Φ (-y)` for non-degenerate
  Gaussian distributions.

## Source correspondence

- `main.tex`, Sections 2.1–2.3 (`lines 131-213`):
  - Section 2.1 (`\label{thmuniform}`, `\label{pro-2.1-a}`): `antiConcProb_uniformMeasure`,
    `HasLaw.antiConcProb_uniformMeasure`, `antiConcFun_uniformMeasure`, `antiConcFun_uniform`.
  - Section 2.2 (`\label{thmexponential}`, `\label{thmexponential-1}`):
    `antiConcProb_expMeasure`, `HasLaw.antiConcProb_expMeasure`, `antiConcFun_expMeasure`,
    `antiConcFun_exp`.
  - Section 2.3 (`\label{thmnormal}`): `antiConcProb_gaussianReal`,
    `HasLaw.antiConcProb_gaussianReal`, `HasLaw.antiConcProb_gaussian_stdDev`,
    `HasLaw.measureReal_abs_sub_ge_gaussian_stdDev`, `antiConcFun_gaussianReal`,
    `antiConcFun_gaussian`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

namespace Papers.arxiv_2401_09998

/-! ### Uniform Distribution on `[a, b]` with `a < b` -/

section Uniform

private lemma nullSingletonClass_uniformMeasure {a b : ℝ} :
    NullSingletonClass (uniformMeasure a b) := by
  rw [uniformMeasure_eq_withDensity]
  infer_instance

/-- The standardized anti-concentration probability of the uniform distribution on `(a, b]` with
`a < b` equals `1 - y / √3` for `0 ≤ y < √3` and `0` for `√3 ≤ y`. -/
theorem antiConcProb_uniformMeasure {a b : ℝ} (hab : a < b) {y : ℝ} (hy : 0 ≤ y) :
    antiConcProb (uniformMeasure a b) id y = if y < √3 then 1 - y / √3 else 0 := by
  have hprob : IsProbabilityMeasure (uniformMeasure a b) := isProbabilityMeasure_uniformMeasure hab
  have hnull : NullSingletonClass (uniformMeasure a b) := nullSingletonClass_uniformMeasure
  rw [antiConcProb_eq_cdf_add_one_sub_cdf (uniformMeasure a b) hy,
    integral_id_uniformMeasure hab, variance_id_uniformMeasure hab]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsqrt : √((b - a) ^ 2 / 12) = (b - a) / (2 * √3) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hba.le,
      show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  have h3pos : (0 : ℝ) < √3 := by positivity
  split_ifs with hy3
  · have hlt : y * ((b - a) / (2 * √3)) < (b - a) / 2 := by
      calc
        y * ((b - a) / (2 * √3)) < √3 * ((b - a) / (2 * √3)) := by gcongr
        _ = (b - a) / 2 := by field_simp
    have hnonneg : 0 ≤ y * ((b - a) / (2 * √3)) := by positivity
    have hlow_gt : a < (a + b) / 2 - y * ((b - a) / (2 * √3)) := by linarith
    have hlow_lt : (a + b) / 2 - y * ((b - a) / (2 * √3)) < b := by linarith
    have hhigh_gt : a < (a + b) / 2 + y * ((b - a) / (2 * √3)) := by linarith
    have hhigh_lt : (a + b) / 2 + y * ((b - a) / (2 * √3)) < b := by linarith
    rw [cdf_uniformMeasure hab, cdf_uniformMeasure hab,
      ite_eq_right (not_le.mpr hlow_gt), ite_eq_right (not_le.mpr hlow_lt),
      ite_eq_right (not_le.mpr hhigh_gt), ite_eq_right (not_le.mpr hhigh_lt)]
    field_simp
    ring
  · have hy3' : √3 ≤ y := le_of_not_gt hy3
    have hge : (b - a) / 2 ≤ y * ((b - a) / (2 * √3)) := by
      calc
        (b - a) / 2 = √3 * ((b - a) / (2 * √3)) := by field_simp
        _ ≤ y * ((b - a) / (2 * √3)) := by gcongr
    have hlow_le : (a + b) / 2 - y * ((b - a) / (2 * √3)) ≤ a := by linarith
    have hhigh_ge : b ≤ (a + b) / 2 + y * ((b - a) / (2 * √3)) := by linarith
    have hhigh_gt : a < (a + b) / 2 + y * ((b - a) / (2 * √3)) := hab.trans_le hhigh_ge
    rw [cdf_uniformMeasure hab, cdf_uniformMeasure hab,
      ite_eq_left hlow_le, ite_eq_right (not_le.mpr hhigh_gt), ite_eq_left hhigh_ge]
    ring

/-- Any random variable distributed uniformly on `[a, b]` with `a < b` has standardized
anti-concentration probability `1 - y / √3` for `0 ≤ y < √3` and `0` for `√3 ≤ y`. -/
theorem HasLaw.antiConcProb_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {a b : ℝ} (hU : HasLaw U (uniformMeasure a b) P) (hab : a < b)
    {y : ℝ} (hy : 0 ≤ y) :
    antiConcProb P U y = if y < √3 then 1 - y / √3 else 0 := by
  rw [HasLaw.antiConcProb_eq hU y, Papers.arxiv_2401_09998.antiConcProb_uniformMeasure hab hy]

/-- The anti-concentration function of the canonical family of uniform distributions on `[a, b]`
with `a < b`, for `y > 0`. -/
theorem antiConcFun_uniformMeasure {y : ℝ} (hy : 0 < y) :
    antiConcFun (fun p : {p : ℝ × ℝ // p.1 < p.2} ↦ uniformMeasure p.1.1 p.1.2)
        (fun _ ↦ id) y =
      if y < √3 then 1 - y / √3 else 0 := by
  have hne : Nonempty {p : ℝ × ℝ // p.1 < p.2} := ⟨⟨(0, 1), zero_lt_one⟩⟩
  exact antiConcFun_eq_const _ _ fun p ↦ antiConcProb_uniformMeasure p.2 hy.le

/-- The anti-concentration function of any family of uniform random variables on `[a, b]` with
`a < b`, for `y > 0`. -/
theorem antiConcFun_uniform {Ω : {p : ℝ × ℝ // p.1 < p.2} → Type*}
    [∀ p, MeasurableSpace (Ω p)] (P : ∀ p, Measure (Ω p)) (U : ∀ p, Ω p → ℝ)
    (hU : ∀ p, HasLaw (U p) (uniformMeasure p.1.1 p.1.2) (P p)) {y : ℝ} (hy : 0 < y) :
    antiConcFun P U y = if y < √3 then 1 - y / √3 else 0 := by
  rw [antiConcFun_congr_law hU, antiConcFun_uniformMeasure hy]

end Uniform

/-! ### Exponential Distribution -/

section Exponential

/-- The standardized anti-concentration probability of the exponential distribution with positive
rate `lam` equals `1 - exp (-(1 - y)) + exp (-(1 + y))` for `0 ≤ y < 1` and `exp (-(1 + y))` for
`1 ≤ y`. -/
theorem antiConcProb_expMeasure {lam : ℝ} (hlam : 0 < lam) {y : ℝ} (hy : 0 ≤ y) :
    antiConcProb (expMeasure lam) id y =
      if y < 1 then 1 - Real.exp (-(1 - y)) + Real.exp (-(1 + y)) else Real.exp (-(1 + y)) := by
  have hprob : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hnull : NullSingletonClass (expMeasure lam) := nullSingletonClass_expMeasure lam
  rw [antiConcProb_eq_cdf_add_one_sub_cdf (expMeasure lam) hy,
    integral_id_expMeasure hlam, variance_id_expMeasure hlam]
  have hsqrt : √((lam ^ 2)⁻¹) = lam⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_sq hlam.le]
  rw [hsqrt]
  have hhigh : 0 ≤ lam⁻¹ + y * lam⁻¹ := by positivity
  have hexp_high : -(lam * (lam⁻¹ + y * lam⁻¹)) = -(1 + y) := by
    field_simp
  rw [cdf_expMeasure_eq hlam (lam⁻¹ + y * lam⁻¹), ite_eq_left hhigh, hexp_high]
  split_ifs with hy1
  · have hlow : 0 ≤ lam⁻¹ - y * lam⁻¹ := by
      have hy1_le : y ≤ 1 := hy1.le
      nlinarith [inv_pos.mpr hlam]
    have hexp_low : -(lam * (lam⁻¹ - y * lam⁻¹)) = -(1 - y) := by
      field_simp
    rw [cdf_expMeasure_eq hlam (lam⁻¹ - y * lam⁻¹), ite_eq_left hlow, hexp_low]
    ring
  · have hy1' : 1 ≤ y := le_of_not_gt hy1
    rw [cdf_expMeasure_eq hlam (lam⁻¹ - y * lam⁻¹)]
    have hlow_zero :
        (if 0 ≤ lam⁻¹ - y * lam⁻¹ then 1 - Real.exp (-(lam * (lam⁻¹ - y * lam⁻¹))) else 0) =
          0 := by
      split_ifs with hnonneg
      · have hy_eq : y = 1 := by
          have hmul : 0 ≤ (1 - y) * lam⁻¹ := by linarith
          have h1y : 0 ≤ 1 - y := nonneg_of_mul_nonneg_left hmul (inv_pos.mpr hlam)
          linarith
        subst hy_eq
        simp
      · rfl
    rw [hlow_zero]
    ring

/-- Any random variable with an exponential distribution of positive rate `lam` has standardized
anti-concentration probability `1 - exp (-(1 - y)) + exp (-(1 + y))` for `0 ≤ y < 1` and
`exp (-(1 + y))` for `1 ≤ y`. -/
theorem HasLaw.antiConcProb_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {lam : ℝ} (hX : HasLaw X (expMeasure lam) P) (hlam : 0 < lam)
    {y : ℝ} (hy : 0 ≤ y) :
    antiConcProb P X y =
      if y < 1 then 1 - Real.exp (-(1 - y)) + Real.exp (-(1 + y)) else Real.exp (-(1 + y)) := by
  rw [HasLaw.antiConcProb_eq hX y, Papers.arxiv_2401_09998.antiConcProb_expMeasure hlam hy]

/-- The anti-concentration function of the canonical family of positive-rate exponential
distributions, for `y > 0`. -/
theorem antiConcFun_expMeasure {y : ℝ} (hy : 0 < y) :
    antiConcFun (fun lam : {lam : ℝ // 0 < lam} ↦ expMeasure lam.1) (fun _ ↦ id) y =
      if y < 1 then 1 - Real.exp (-(1 - y)) + Real.exp (-(1 + y)) else Real.exp (-(1 + y)) := by
  have hne : Nonempty {lam : ℝ // 0 < lam} := ⟨⟨1, zero_lt_one⟩⟩
  exact antiConcFun_eq_const _ _ fun lam ↦ antiConcProb_expMeasure lam.2 hy.le

/-- The anti-concentration function of any family of positive-rate exponential random variables,
for `y > 0`. -/
theorem antiConcFun_exp {Ω : {lam : ℝ // 0 < lam} → Type*}
    [∀ lam, MeasurableSpace (Ω lam)] (P : ∀ lam, Measure (Ω lam))
    (X : ∀ lam, Ω lam → ℝ) (hX : ∀ lam, HasLaw (X lam) (expMeasure lam.1) (P lam))
    {y : ℝ} (hy : 0 < y) :
    antiConcFun P X y =
      if y < 1 then 1 - Real.exp (-(1 - y)) + Real.exp (-(1 + y)) else Real.exp (-(1 + y)) := by
  rw [antiConcFun_congr_law hX, antiConcFun_expMeasure hy]

end Exponential

/-! ### Non-Degenerate Gaussian Distribution -/

section Gaussian

/-- The standardized anti-concentration probability of a non-degenerate Gaussian distribution
`N(μ, v)` (`v ≠ 0`) equals `2 * Φ (-y)` for `0 ≤ y`. -/
theorem antiConcProb_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {y : ℝ} (hy : 0 ≤ y) :
    antiConcProb (gaussianReal μ v) id y = 2 * cdf (gaussianReal 0 1) (-y) := by
  have hnull : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt_ne : √(v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hvpos).ne'
  rw [antiConcProb_eq_cdf_add_one_sub_cdf (gaussianReal μ v) hy,
    integral_id_gaussianReal, variance_id_gaussianReal,
    cdf_gaussianReal_eq_cdf_zero_one μ hv, cdf_gaussianReal_eq_cdf_zero_one μ hv]
  have harg1 : (μ - y * √(v : ℝ) - μ) / √(v : ℝ) = -y := by
    field_simp
    ring
  have harg2 : (μ + y * √(v : ℝ) - μ) / √(v : ℝ) = y := by
    field_simp
    ring
  rw [harg1, harg2, cdf_gaussianReal_zero_one_neg y]
  ring

/-- Any random variable with a non-degenerate Gaussian distribution `N(μ, v)` (`v ≠ 0`) has
standardized anti-concentration probability `2 * Φ (-y)` for `0 ≤ y`. -/
theorem HasLaw.antiConcProb_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) (hv : v ≠ 0)
    {y : ℝ} (hy : 0 ≤ y) :
    antiConcProb P X y = 2 * cdf (gaussianReal 0 1) (-y) := by
  rw [HasLaw.antiConcProb_eq hX y, Papers.arxiv_2401_09998.antiConcProb_gaussianReal μ hv hy]

/-- Any Gaussian random variable `N` with mean `μ` and positive standard deviation `σ` has
standardized anti-concentration probability `2 * Φ (-y)` for `0 ≤ y`. -/
theorem HasLaw.antiConcProb_gaussian_stdDev {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → ℝ} {μ σ : ℝ} (hN : HasLaw N (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hσ : 0 < σ) {y : ℝ} (hy : 0 ≤ y) :
    antiConcProb P N y = 2 * cdf (gaussianReal 0 1) (-y) := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
    simp [hσ.ne']
  exact HasLaw.antiConcProb_gaussianReal hN hv hy

/-- For a Gaussian random variable `N` with mean `μ` and positive standard deviation `σ`,
`antiConcProb P N y` agrees with `P.real {ω | y * σ ≤ |N ω - μ|}`. -/
theorem HasLaw.antiConcProb_eq_measureReal_abs_sub_ge_gaussian_stdDev {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → ℝ} {μ σ : ℝ}
    (hN : HasLaw N (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) (hσ : 0 < σ) (y : ℝ) :
    antiConcProb P N y = P.real {ω | y * σ ≤ |N ω - μ|} := by
  have hint : P[N] = μ := hN.integral_eq.trans integral_id_gaussianReal
  have hvar : Var[N; P] = σ ^ 2 := (hN.variance_eq.trans variance_id_gaussianReal).trans rfl
  rw [antiConcProb_def, hint, hvar, Real.sqrt_sq hσ.le]

/-- A Gaussian random variable `N` with mean `μ` and positive standard deviation `σ` satisfies
`P(|N - μ| ≥ y * σ) = 2 * Φ (-y)` for `0 ≤ y`. -/
theorem HasLaw.measureReal_abs_sub_ge_gaussian_stdDev {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → ℝ} {μ σ : ℝ}
    (hN : HasLaw N (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) (hσ : 0 < σ)
    {y : ℝ} (hy : 0 ≤ y) :
    P.real {ω | y * σ ≤ |N ω - μ|} = 2 * cdf (gaussianReal 0 1) (-y) := by
  rw [← HasLaw.antiConcProb_eq_measureReal_abs_sub_ge_gaussian_stdDev hN hσ y,
    HasLaw.antiConcProb_gaussian_stdDev hN hσ hy]

/-- The anti-concentration function of the canonical family of non-degenerate Gaussian
distributions `gaussianReal μ v` with `v ≠ 0`, for `y > 0`. -/
theorem antiConcFun_gaussianReal {y : ℝ} (hy : 0 < y) :
    antiConcFun (fun p : {p : ℝ × ℝ≥0 // p.2 ≠ 0} ↦ gaussianReal p.1.1 p.1.2)
        (fun _ ↦ id) y =
      2 * cdf (gaussianReal 0 1) (-y) := by
  have hne : Nonempty {p : ℝ × ℝ≥0 // p.2 ≠ 0} := ⟨⟨(0, 1), one_ne_zero⟩⟩
  exact antiConcFun_eq_const _ _ fun p ↦ antiConcProb_gaussianReal p.1.1 p.2 hy.le

/-- The anti-concentration function of any family of non-degenerate Gaussian random variables
parametrized by `(μ, σ)` with `0 < σ`, for `y > 0`. -/
theorem antiConcFun_gaussian {Ω : {p : ℝ × ℝ // 0 < p.2} → Type*}
    [∀ p, MeasurableSpace (Ω p)] (P : ∀ p, Measure (Ω p)) (N : ∀ p, Ω p → ℝ)
    (hN : ∀ p, HasLaw (N p) (gaussianReal p.1.1 ⟨p.1.2 ^ 2, sq_nonneg p.1.2⟩) (P p))
    {y : ℝ} (hy : 0 < y) :
    antiConcFun P N y = 2 * cdf (gaussianReal 0 1) (-y) := by
  have hne : Nonempty {p : ℝ × ℝ // 0 < p.2} := ⟨⟨(0, 1), zero_lt_one⟩⟩
  exact antiConcFun_eq_const _ _ fun p ↦ HasLaw.antiConcProb_gaussian_stdDev (hN p) p.2 hy.le

end Gaussian

end Papers.arxiv_2401_09998

end
