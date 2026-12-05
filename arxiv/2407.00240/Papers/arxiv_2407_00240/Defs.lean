module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Rebecca Morrison and Estelle Basor, "Exact mean and covariance formulas after diagonal
   transformations of a multivariate normal", arXiv:2407.00240 (v1),
   https://arxiv.org/abs/2407.00240v1. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Distributions.Gaussian.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Core Definitions for Diagonal Transformations of a Multivariate Normal

This module defines the standing transformation-class predicates, transformed moments and
covariances on Mathlib's `multivariateGaussian 0 S`, the series and Fourier coefficient
functions `smoothF`, `smoothG`, `fourierFStar`, `fourierGStar`, the odd/even decomposition
`oddPart`/`evenPart`, and non-vacuous benchmark witnesses on the `2 × 2` covariance matrix
of Section 7.

## Main declarations

* `HasGaussianIntegrability`, `hasGaussianIntegrability_def`, `hasGaussianIntegrability_iff`:
  Section 2 Gaussian decay integrability condition (1).
* `HasDerivativeGrowth`, `hasDerivativeGrowth_def`, `hasDerivativeGrowth_iff`:
  Section 3 exponential derivative bound `(\ref{der.est})`.
* `HasSmoothTaylor`, `hasSmoothTaylor_def`, `hasSmoothTaylor_iff`:
  Section 3 derivative growth coupled with Maclaurin series convergence.
* `transformedMean`, `transformedCovPair`, `transformedCov`: transformed mean `ν_i` and
  covariance entries `τ_{ij}` under `multivariateGaussian 0 S`.
* `smoothF`, `smoothG`, `fourierFStar`, `fourierGStar`: series and Fourier transform
  coefficient functions `F_{ki}`, `G_{kij}`, `F^*_{ki}`, `G^*_{kij}`.
* `oddPart`, `evenPart`, `bivariateCovMatrix`: odd/even decomposition and `2 × 2` symmetric
  covariance builder.

## Source correspondence (`paper.tex`)

* Section 2 (Eq. (1), `ν_i`, `τ_{ij}`, `f_{io}`, `f_{ie}`): `HasGaussianIntegrability`,
  `transformedMean`, `transformedCovPair`, `transformedCov`, `oddPart`, `evenPart`.
* Section 3 (Eq. `(\ref{der.est})`, `F_{ki}`, `G_{kij}`): `HasDerivativeGrowth`,
  `HasSmoothTaylor`, `smoothF`, `smoothG`.
* Section 4 (`F^*_{ki}`, `G^*_{kij}`): `fourierFStar`, `fourierGStar`.
* Section 7 (`σ_{ii} = 1`, `σ_{ij} = 1/4`) & `ex:cos`: `section7CovMatrix_posDef`,
  `hasSmoothTaylor_cos`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

namespace Papers.arxiv_2407_00240

/-! ### 1. Integrability and Smoothness Conditions -/

/-- Condition (1) of Section 2: `x ↦ f x * exp (-a * x ^ 2)` is Lebesgue integrable on `ℝ` for
every `a > 0`. -/
def HasGaussianIntegrability (f : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → Integrable (fun x : ℝ ↦ f x * Real.exp (-a * x ^ 2))

theorem hasGaussianIntegrability_def (f : ℝ → ℝ) :
    HasGaussianIntegrability f =
      ∀ a : ℝ, 0 < a → Integrable (fun x : ℝ ↦ f x * Real.exp (-a * x ^ 2)) := rfl

@[simp, grind =]
theorem hasGaussianIntegrability_iff (f : ℝ → ℝ) :
    HasGaussianIntegrability f ↔
      ∀ a : ℝ, 0 < a → Integrable (fun x : ℝ ↦ f x * Real.exp (-a * x ^ 2)) := Iff.rfl

namespace HasGaussianIntegrability

theorem integrable_exp_neg_mul_sq {f : ℝ → ℝ} (hf : HasGaussianIntegrability f)
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ f x * Real.exp (-a * x ^ 2)) :=
  hf a ha

theorem aestronglyMeasurable {f : ℝ → ℝ} (hf : HasGaussianIntegrability f) :
    AEStronglyMeasurable f volume := by
  have hint := hf 1 zero_lt_one
  have hmul : AEStronglyMeasurable
      (fun x : ℝ ↦ (f x * Real.exp (-1 * x ^ 2)) * Real.exp (x ^ 2)) volume :=
    hint.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (x ^ 2)).aestronglyMeasurable
  refine hmul.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [mul_assoc, ← Real.exp_add]
  simp

theorem integrable_abs_exp_neg_mul_sq {f : ℝ → ℝ} (hf : HasGaussianIntegrability f)
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ |f x| * Real.exp (-a * x ^ 2)) := by
  refine (hf a ha).norm.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

theorem integrable_gaussianReal {f : ℝ → ℝ} (hf : HasGaussianIntegrability f)
    {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable f (gaussianReal 0 v) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv]
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have ha : (0 : ℝ) < (2 * (v : ℝ))⁻¹ := by positivity
  have hscaled := (hf ((2 * (v : ℝ))⁻¹) ha).const_mul (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  refine hscaled.congr (.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, gaussianPDFReal, sub_zero]
  have hexp : -(x ^ 2) / (2 * (v : ℝ)) = -((2 * (v : ℝ))⁻¹ * x ^ 2) := by ring
  rw [hexp]
  ring_nf

theorem add {f g : ℝ → ℝ} (hf : HasGaussianIntegrability f) (hg : HasGaussianIntegrability g) :
    HasGaussianIntegrability (f + g) := fun a ha ↦ by
  refine ((hf a ha).add (hg a ha)).congr (.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  ring

theorem neg {f : ℝ → ℝ} (hf : HasGaussianIntegrability f) :
    HasGaussianIntegrability (-f) := fun a ha ↦ by
  simpa [Pi.neg_apply, neg_mul] using (hf a ha).neg

theorem sub {f g : ℝ → ℝ} (hf : HasGaussianIntegrability f) (hg : HasGaussianIntegrability g) :
    HasGaussianIntegrability (f - g) := fun a ha ↦ by
  refine ((hf a ha).sub (hg a ha)).congr (.of_forall fun x ↦ ?_)
  dsimp only [Pi.sub_apply]
  ring

theorem smul (c : ℝ) {f : ℝ → ℝ} (hf : HasGaussianIntegrability f) :
    HasGaussianIntegrability (fun x ↦ c * f x) := fun a ha ↦ by
  simpa [mul_assoc] using (hf a ha).const_mul c

theorem comp_neg {f : ℝ → ℝ} (hf : HasGaussianIntegrability f) :
    HasGaussianIntegrability (fun x ↦ f (-x)) := fun a ha ↦ by
  have h := (hf a ha).comp_neg
  refine h.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [neg_sq]

theorem const (c : ℝ) : HasGaussianIntegrability (fun _ ↦ c) := fun a ha ↦ by
  simpa only [← neg_mul] using (_root_.integrable_exp_neg_mul_sq ha).const_mul c

/-- Any `f ∈ L²(ℝ)` automatically satisfies Condition (1) (`HasGaussianIntegrability f`) by
Cauchy–Schwarz against `x ↦ exp(-a x^2) ∈ L²(ℝ)`. -/
theorem of_memLp_two {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    HasGaussianIntegrability f := fun a ha ↦ by
  have hexp_l2 : MemLp (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
    refine (_root_.integrable_exp_neg_mul_sq (by positivity : 0 < 2 * a)).congr
      (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  exact hf.integrable_mul hexp_l2

/-- Any real function `f : ℝ → ℝ` whose complex cast is in `L²(ℝ)` satisfies
`HasGaussianIntegrability f`. -/
theorem of_memLp_two_ofReal {f : ℝ → ℝ}
    (hf : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 volume) :
    HasGaussianIntegrability f := by
  have hf_real : MemLp f 2 volume := by
    have hmeas : AEStronglyMeasurable f volume := by
      simpa only [Function.comp_def, Complex.ofReal_re] using
        Complex.continuous_re.comp_aestronglyMeasurable hf.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    have hc := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    refine hc.congr (.of_forall fun x ↦ ?_)
    simp [Complex.norm_real]
  exact of_memLp_two hf_real

end HasGaussianIntegrability

/-- Exponential derivative growth bound `(\ref{der.est})`: `f` is `C^∞` on `ℝ` and
`|iteratedDeriv a f 0| ≤ C * K ^ a` for all `a : ℕ`. -/
def HasDerivativeGrowth (f : ℝ → ℝ) (C K : ℝ) : Prop :=
  ContDiff ℝ ⊤ f ∧ ∀ a : ℕ, |iteratedDeriv a f 0| ≤ C * K ^ a

theorem hasDerivativeGrowth_def (f : ℝ → ℝ) (C K : ℝ) :
    HasDerivativeGrowth f C K =
      (ContDiff ℝ ⊤ f ∧ ∀ a : ℕ, |iteratedDeriv a f 0| ≤ C * K ^ a) := rfl

@[simp, grind =]
theorem hasDerivativeGrowth_iff (f : ℝ → ℝ) (C K : ℝ) :
    HasDerivativeGrowth f C K ↔
      ContDiff ℝ ⊤ f ∧ ∀ a : ℕ, |iteratedDeriv a f 0| ≤ C * K ^ a := Iff.rfl

namespace HasDerivativeGrowth

theorem contDiff {f : ℝ → ℝ} {C K : ℝ} (h : HasDerivativeGrowth f C K) :
    ContDiff ℝ ⊤ f := h.1

theorem bound {f : ℝ → ℝ} {C K : ℝ} (h : HasDerivativeGrowth f C K) (a : ℕ) :
    |iteratedDeriv a f 0| ≤ C * K ^ a := h.2 a

theorem nonneg_const {f : ℝ → ℝ} {C K : ℝ} (h : HasDerivativeGrowth f C K) : 0 ≤ C := by
  have h0 := h.2 0
  simp only [pow_zero, mul_one] at h0
  exact (abs_nonneg _).trans h0

theorem bound_max {f : ℝ → ℝ} {C K : ℝ} (h : HasDerivativeGrowth f C K) (a : ℕ) :
    |iteratedDeriv a f 0| ≤ C * (max K 0) ^ a := by
  rcases h.nonneg_const.eq_or_lt with rfl | hC_pos
  · have h0 := h.2 a
    simp only [zero_mul] at h0 ⊢
    exact h0
  · have hK : 0 ≤ K := by
      by_contra hK_lt
      have h1 := h.2 1
      rw [pow_one] at h1
      have hneg : C * K < 0 := mul_neg_of_pos_of_neg hC_pos (lt_of_not_ge hK_lt)
      linarith [abs_nonneg (iteratedDeriv 1 f 0)]
    rw [max_eq_left hK]
    exact h.2 a

end HasDerivativeGrowth

/-- Section 3 smooth analytic transformation class: derivative growth `(\ref{der.est})` together
with pointwise Taylor expansion `f x = ∑' a, f^(a)(0) / a! * x^a` on `ℝ`. -/
def HasSmoothTaylor (f : ℝ → ℝ) (C K : ℝ) : Prop :=
  HasDerivativeGrowth f C K ∧
    ∀ x : ℝ, HasSum (fun a : ℕ ↦ iteratedDeriv a f 0 / (a.factorial : ℝ) * x ^ a) (f x)

theorem hasSmoothTaylor_def (f : ℝ → ℝ) (C K : ℝ) :
    HasSmoothTaylor f C K =
      (HasDerivativeGrowth f C K ∧
        ∀ x : ℝ, HasSum (fun a : ℕ ↦ iteratedDeriv a f 0 / (a.factorial : ℝ) * x ^ a) (f x)) :=
  rfl

@[simp, grind =]
theorem hasSmoothTaylor_iff (f : ℝ → ℝ) (C K : ℝ) :
    HasSmoothTaylor f C K ↔
      HasDerivativeGrowth f C K ∧
        ∀ x : ℝ, HasSum (fun a : ℕ ↦ iteratedDeriv a f 0 / (a.factorial : ℝ) * x ^ a) (f x) :=
  Iff.rfl

namespace HasSmoothTaylor

theorem derivativeGrowth {f : ℝ → ℝ} {C K : ℝ} (h : HasSmoothTaylor f C K) :
    HasDerivativeGrowth f C K := h.1

theorem hasSum {f : ℝ → ℝ} {C K : ℝ} (h : HasSmoothTaylor f C K) (x : ℝ) :
    HasSum (fun a : ℕ ↦ iteratedDeriv a f 0 / (a.factorial : ℝ) * x ^ a) (f x) := h.2 x

theorem summable_abs {f : ℝ → ℝ} {C K : ℝ} (h : HasSmoothTaylor f C K) (x : ℝ) :
    Summable (fun a : ℕ ↦ |iteratedDeriv a f 0 / (a.factorial : ℝ) * x ^ a|) := by
  let M : ℝ := max K 0
  have hM : 0 ≤ M := le_max_right K 0
  have hC : 0 ≤ C := h.1.nonneg_const
  have hexp : Summable (fun a : ℕ ↦ C * ((M * |x|) ^ a / (a.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (M * |x|)).mul_left C
  refine hexp.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun a ↦ ?_
  rw [abs_mul, abs_div, Nat.abs_cast, abs_pow, mul_pow]
  have hb := h.1.bound_max a
  have hle : |iteratedDeriv a f 0| / (a.factorial : ℝ) * |x| ^ a ≤
      (C * M ^ a) / (a.factorial : ℝ) * |x| ^ a := by gcongr
  refine hle.trans_eq ?_
  ring

theorem abs_le_exp {f : ℝ → ℝ} {C K : ℝ} (h : HasSmoothTaylor f C K) (x : ℝ) :
    |f x| ≤ C * Real.exp (max K 0 * |x|) := by
  let M : ℝ := max K 0
  have hC : 0 ≤ C := h.1.nonneg_const
  have hexp_hasSum : HasSum (fun a : ℕ ↦ C * ((M * |x|) ^ a / (a.factorial : ℝ)))
      (C * Real.exp (M * |x|)) := by
    have htsum : (∑' a : ℕ, (M * |x|) ^ a / (a.factorial : ℝ)) = Real.exp (M * |x|) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hsum := ((Real.summable_pow_div_factorial (M * |x|)).hasSum).mul_left C
    rwa [htsum] at hsum
  have hterm : ∀ a : ℕ, |iteratedDeriv a f 0 / (a.factorial : ℝ) * x ^ a| ≤
      C * ((M * |x|) ^ a / (a.factorial : ℝ)) := fun a ↦ by
    rw [abs_mul, abs_div, Nat.abs_cast, abs_pow, mul_pow]
    have hb := h.1.bound_max a
    have hle : |iteratedDeriv a f 0| / (a.factorial : ℝ) * |x| ^ a ≤
        (C * M ^ a) / (a.factorial : ℝ) * |x| ^ a := by gcongr
    exact hle.trans_eq (by ring)
  have hs := h.hasSum x
  have hsum_norm : Summable (fun a : ℕ ↦ ‖iteratedDeriv a f 0 / (a.factorial : ℝ) * x ^ a‖) := by
    simpa only [Real.norm_eq_abs] using h.summable_abs x
  have hnorm : |f x| ≤ ∑' a : ℕ, |iteratedDeriv a f 0 / (a.factorial : ℝ) * x ^ a| := by
    rw [← hs.tsum_eq]
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
  exact hnorm.trans ((h.summable_abs x).tsum_le_tsum hterm hexp_hasSum.summable |>.trans_eq
    hexp_hasSum.tsum_eq)

private lemma integrable_exp_shift_gaussian {a b : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Real.exp (b * x) * Real.exp (-a * x ^ 2)) := by
  have hshift := (_root_.integrable_exp_neg_mul_sq ha).comp_sub_right (b / (2 * a))
  have hscaled := hshift.const_mul (Real.exp (b ^ 2 / (4 * a)))
  refine hscaled.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp [ha.ne']
  ring

theorem hasGaussianIntegrability {f : ℝ → ℝ} {C K : ℝ} (h : HasSmoothTaylor f C K) :
    HasGaussianIntegrability f := fun a ha ↦ by
  let M : ℝ := max K 0
  have hM : 0 ≤ M := le_max_right K 0
  have hC : 0 ≤ C := h.1.nonneg_const
  have hexp_int : Integrable (fun x : ℝ ↦ C * (Real.exp (M * |x|) * Real.exp (-a * x ^ 2))) := by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (M * x) * Real.exp (-a * x ^ 2)) :=
      integrable_exp_shift_gaussian ha
    have h2 : Integrable (fun x : ℝ ↦ Real.exp (-M * x) * Real.exp (-a * x ^ 2)) :=
      integrable_exp_shift_gaussian ha
    refine ((h1.add h2).const_mul C).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hmax : Real.exp (M * |x|) ≤ Real.exp (M * x) + Real.exp (-M * x) := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
        linarith [Real.exp_pos (-M * x)]
      · rw [abs_of_neg hx, mul_neg, ← neg_mul]
        linarith [Real.exp_pos (M * x)]
    have hexp_pos : 0 ≤ Real.exp (-a * x ^ 2) := (Real.exp_pos _).le
    calc C * (Real.exp (M * |x|) * Real.exp (-a * x ^ 2))
        ≤ C * ((Real.exp (M * x) + Real.exp (-M * x)) * Real.exp (-a * x ^ 2)) := by gcongr
      _ = C * (Real.exp (M * x) * Real.exp (-a * x ^ 2) +
            Real.exp (-M * x) * Real.exp (-a * x ^ 2)) := by ring
  refine hexp_int.mono' (h.1.contDiff.continuous.aestronglyMeasurable.mul (by fun_prop))
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |f x| * Real.exp (-a * x ^ 2)
      ≤ (C * Real.exp (M * |x|)) * Real.exp (-a * x ^ 2) := by gcongr; exact h.abs_le_exp x
    _ = C * (Real.exp (M * |x|) * Real.exp (-a * x ^ 2)) := by ring

theorem memLp_two_gaussianReal {f : ℝ → ℝ} {C K : ℝ} (h : HasSmoothTaylor f C K) (v : ℝ≥0) :
    MemLp f 2 (gaussianReal 0 v) := by
  let M : ℝ := max K 0
  have hC : 0 ≤ C := h.1.nonneg_const
  have hexp : Integrable (fun x : ℝ ↦ Real.exp ((2 * M) * |x|)) (gaussianReal 0 v) :=
    integrable_exp_mul_abs (integrable_exp_mul_gaussianReal (2 * M))
      (integrable_exp_mul_gaussianReal (-(2 * M)))
  refine (memLp_two_iff_integrable_sq_norm
    h.1.contDiff.continuous.aestronglyMeasurable).mpr ?_
  refine (hexp.const_mul (C ^ 2)).mono'
    (h.1.contDiff.continuous.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
  have hx := h.abs_le_exp x
  calc f x ^ 2 = |f x| ^ 2 := (sq_abs _).symm
    _ ≤ (C * Real.exp (M * |x|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
    _ = C ^ 2 * Real.exp (2 * M * |x|) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring

end HasSmoothTaylor

/-! ### 2. Transformed Moments, Covariance, Coefficients, and Parity Split -/

/-- Transformed marginal mean `ν_i = E[f(X_i)]` for `X_i ~ N(0, v)`
(`gaussianReal 0 v.toNNReal`). -/
def transformedMean (v : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, f x ∂(gaussianReal 0 v.toNNReal)

theorem transformedMean_def (v : ℝ) (f : ℝ → ℝ) :
    transformedMean v f = ∫ x : ℝ, f x ∂(gaussianReal 0 v.toNNReal) := rfl

/-- Transformed covariance `τ_{ij} = Cov(f(X_i), g(X_j))` under `X ~ N(0, S)`. -/
def transformedCovPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (i j : ι) (f g : ℝ → ℝ) : ℝ :=
  cov[fun x : EuclideanSpace ℝ ι ↦ f (x i), fun x : EuclideanSpace ℝ ι ↦ g (x j);
    multivariateGaussian 0 S]

theorem transformedCovPair_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (i j : ι) (f g : ℝ → ℝ) :
    transformedCovPair S i j f g =
      cov[fun x : EuclideanSpace ℝ ι ↦ f (x i), fun x : EuclideanSpace ℝ ι ↦ g (x j);
        multivariateGaussian 0 S] := rfl

/-- Transformed covariance entry `τ_{ij}` for a coordinate-wise family `f : ι → ℝ → ℝ`. -/
def transformedCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (f : ι → ℝ → ℝ) (i j : ι) : ℝ :=
  transformedCovPair S i j (f i) (f j)

theorem transformedCov_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (f : ι → ℝ → ℝ) (i j : ι) :
    transformedCov S f i j = transformedCovPair S i j (f i) (f j) := rfl

/-- Covariance identity `Cov(X, Y) = E[X Y] - E[X] E[Y]` under plain `L¹` integrability of `X`,
`Y`, and `X * Y` (without requiring `MemLp 2`). -/
theorem covariance_eq_sub_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Integrable X μ) (hY : Integrable Y μ) (hXY : Integrable (fun ω ↦ X ω * Y ω) μ) :
    cov[X, Y; μ] = ∫ ω, X ω * Y ω ∂μ - (∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ := by
  change ∫ ω, (X ω - ∫ t, X t ∂μ) * (Y ω - ∫ t, Y t ∂μ) ∂μ = _
  set mX : ℝ := ∫ t, X t ∂μ
  set mY : ℝ := ∫ t, Y t ∂μ
  have h1 : Integrable (fun ω ↦ X ω * Y ω - mX * Y ω) μ := hXY.sub (hY.const_mul mX)
  have h2 : Integrable (fun ω ↦ mY * X ω - mX * mY) μ := (hX.const_mul mY).sub (integrable_const _)
  have hfun : (fun ω ↦ (X ω - mX) * (Y ω - mY)) =
      fun ω ↦ (X ω * Y ω - mX * Y ω) - (mY * X ω - mX * mY) := by
    ext ω; ring
  rw [hfun, integral_sub h1 h2, integral_sub hXY (hY.const_mul mX),
    integral_sub (hX.const_mul mY) (integrable_const _), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  change (∫ ω, X ω * Y ω ∂μ - mX * mY) - (mY * mX - mX * mY) =
    ∫ ω, X ω * Y ω ∂μ - mX * mY
  ring

/-- `HasLaw` transport of `transformedMean` from a multivariate Gaussian vector. -/
theorem HasLaw.integral_comp_coord_eq_transformedMean {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {X : Ω → EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef)
    (i : ι) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (gaussianReal 0 (S i i).toNNReal)) :
    ∫ ω, f (X ω i) ∂P = transformedMean (S i i) f := by
  have hcoord : (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map (fun x ↦ x i) =
      gaussianReal 0 (S i i).toNNReal := by
    simpa using (measurePreserving_eval_multivariateGaussian (μ := 0) (i := i) hS).map_eq
  have hlaw : HasLaw (fun ω ↦ X ω i) (gaussianReal 0 (S i i).toNNReal) P :=
    (⟨(EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aemeasurable, hcoord⟩ :
      HasLaw (fun x : EuclideanSpace ℝ ι ↦ x i) (gaussianReal 0 (S i i).toNNReal)
        (multivariateGaussian 0 S)).fun_comp hX
  rw [transformedMean_def]
  exact hlaw.integral_comp hf

/-- `HasLaw` transport of `transformedCovPair` from any random vector with law
`multivariateGaussian 0 S`. -/
theorem HasLaw.cov_comp_eq_transformedCovPair {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {X : Ω → EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hX : HasLaw X (multivariateGaussian 0 S) P) (i j : ι)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    cov[fun ω ↦ f (X ω i), fun ω ↦ g (X ω j); P] = transformedCovPair S i j f g := by
  rw [transformedCovPair_def]
  have h1 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ f (x i))
      (multivariateGaussian 0 S) :=
    (hf.comp (EuclideanSpace.proj i).continuous.measurable).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ g (x j))
      (multivariateGaussian 0 S) :=
    (hg.comp (EuclideanSpace.proj j).continuous.measurable).aestronglyMeasurable
  have hmap := covariance_map_fun (μ := P) (Z := X)
    (X := fun x : EuclideanSpace ℝ ι ↦ f (x i)) (Y := fun x : EuclideanSpace ℝ ι ↦ g (x j))
    (by rwa [hX.map_eq]) (by rwa [hX.map_eq]) hX.aemeasurable
  simpa only [Function.comp_def, hX.map_eq] using hmap.symm

/-- Series coefficient function `F_{ki}(x) = ∑' u, f^(2u + k)(0) / u! * x^u`. -/
def smoothF (k : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' u : ℕ, iteratedDeriv (2 * u + k) f 0 / (u.factorial : ℝ) * x ^ u

theorem smoothF_def (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    smoothF k f x = ∑' u : ℕ, iteratedDeriv (2 * u + k) f 0 / (u.factorial : ℝ) * x ^ u := rfl

/-- Product series coefficient `G_{kij}(x) = F_{ki}(σ_{ii} * x) * F_{kj}(σ_{jj} * x)`. -/
def smoothG (k : ℕ) (f g : ℝ → ℝ) (σii σjj x : ℝ) : ℝ :=
  smoothF k f (σii * x) * smoothF k g (σjj * x)

theorem smoothG_def (k : ℕ) (f g : ℝ → ℝ) (σii σjj x : ℝ) :
    smoothG k f g σii σjj x = smoothF k f (σii * x) * smoothF k g (σjj * x) := rfl

/-- Fourier coefficient function `F^*_{ki}(x) = (2π)⁻¹ (-i)^k ∫ g(y) y^k e^{-y^2 x} dy`. -/
def fourierFStar (k : ℕ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ k *
    ∫ y : ℝ, g y * (y : ℂ) ^ k * Complex.exp (-((y : ℂ) ^ 2 * (x : ℂ)))

theorem fourierFStar_def (k : ℕ) (g : ℝ → ℂ) (x : ℝ) :
    fourierFStar k g x =
      (2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ k *
        ∫ y : ℝ, g y * (y : ℂ) ^ k * Complex.exp (-((y : ℂ) ^ 2 * (x : ℂ))) := rfl

/-- Fourier product coefficient `G^*_{kij}(x) = F^*_{ki}(σ_{ii} * x) * F^*_{kj}(σ_{jj} * x)`. -/
def fourierGStar (k : ℕ) (g₁ g₂ : ℝ → ℂ) (σii σjj x : ℝ) : ℂ :=
  fourierFStar k g₁ (σii * x) * fourierFStar k g₂ (σjj * x)

theorem fourierGStar_def (k : ℕ) (g₁ g₂ : ℝ → ℂ) (σii σjj x : ℝ) :
    fourierGStar k g₁ g₂ σii σjj x =
      fourierFStar k g₁ (σii * x) * fourierFStar k g₂ (σjj * x) := rfl

/-- Odd part `f_o(x) = (f(x) - f(-x)) / 2`. -/
def oddPart (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f x - f (-x)) / 2

theorem oddPart_def (f : ℝ → ℝ) (x : ℝ) : oddPart f x = (f x - f (-x)) / 2 := rfl

/-- Even part `f_e(x) = (f(x) + f(-x)) / 2`. -/
def evenPart (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f x + f (-x)) / 2

theorem evenPart_def (f : ℝ → ℝ) (x : ℝ) : evenPart f x = (f x + f (-x)) / 2 := rfl

@[simp]
theorem oddPart_neg (f : ℝ → ℝ) (x : ℝ) : oddPart f (-x) = -oddPart f x := by
  simp only [oddPart_def, neg_neg]; ring

@[simp]
theorem evenPart_neg (f : ℝ → ℝ) (x : ℝ) : evenPart f (-x) = evenPart f x := by
  simp only [evenPart_def, neg_neg]; ring

@[simp]
theorem oddPart_add_evenPart (f : ℝ → ℝ) (x : ℝ) : oddPart f x + evenPart f x = f x := by
  simp only [oddPart_def, evenPart_def]; ring

theorem oddPart_add_evenPart_eq (f : ℝ → ℝ) : oddPart f + evenPart f = f :=
  funext (oddPart_add_evenPart f)

/-- `2 × 2` real symmetric matrix with diagonal `(v₁, v₂)` and off-diagonal `c`. -/
def bivariateCovMatrix (v₁ v₂ c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then v₁ else v₂) else c

theorem bivariateCovMatrix_def (v₁ v₂ c : ℝ) :
    bivariateCovMatrix v₁ v₂ c =
      Matrix.of fun i j ↦ if i = j then (if i = 0 then v₁ else v₂) else c := rfl

@[simp]
theorem bivariateCovMatrix_zero_zero (v₁ v₂ c : ℝ) : bivariateCovMatrix v₁ v₂ c 0 0 = v₁ := rfl

@[simp]
theorem bivariateCovMatrix_one_one (v₁ v₂ c : ℝ) : bivariateCovMatrix v₁ v₂ c 1 1 = v₂ := rfl

@[simp]
theorem bivariateCovMatrix_zero_one (v₁ v₂ c : ℝ) : bivariateCovMatrix v₁ v₂ c 0 1 = c := rfl

@[simp]
theorem bivariateCovMatrix_one_zero (v₁ v₂ c : ℝ) : bivariateCovMatrix v₁ v₂ c 1 0 = c := rfl

theorem posDef_bivariateCovMatrix {v₁ v₂ c : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hdet : 0 < v₁ * v₂ - c ^ 2) : (bivariateCovMatrix v₁ v₂ c).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hquad : star x ⬝ᵥ (bivariateCovMatrix v₁ v₂ c).mulVec x =
        v₁ * (x 0 + (c / v₁) * x 1) ^ 2 + ((v₁ * v₂ - c ^ 2) / v₁) * x 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
        bivariateCovMatrix_zero_zero, bivariateCovMatrix_zero_one,
        bivariateCovMatrix_one_zero, bivariateCovMatrix_one_one]
      field_simp [hv₁.ne']
      ring
    rw [hquad]
    rcases eq_or_ne (x 1) 0 with hx1 | hx1
    · have hx0 : x 0 ≠ 0 := by
        intro hx0; apply hx; ext i; fin_cases i <;> assumption
      rw [hx1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
      exact mul_pos hv₁ (sq_pos_iff.mpr hx0)
    · have h1 : 0 ≤ v₁ * (x 0 + (c / v₁) * x 1) ^ 2 := mul_nonneg hv₁.le (sq_nonneg _)
      have h2 : 0 < ((v₁ * v₂ - c ^ 2) / v₁) * x 1 ^ 2 :=
        mul_pos (div_pos hdet hv₁) (sq_pos_iff.mpr hx1)
      have h3 : 0 < v₁ * v₂ := mul_pos hv₁ hv₂
      linarith

theorem posSemidef_bivariateCovMatrix {v₁ v₂ c : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hdet : 0 ≤ v₁ * v₂ - c ^ 2) : (bivariateCovMatrix v₁ v₂ c).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
      bivariateCovMatrix_zero_zero, bivariateCovMatrix_zero_one,
      bivariateCovMatrix_one_zero, bivariateCovMatrix_one_one]
    rcases hv₁.eq_or_lt with rfl | hv1_pos
    · have hc0 : c = 0 := by nlinarith [sq_nonneg c]
      subst hc0
      calc (0 : ℝ) ≤ v₂ * x 1 ^ 2 := mul_nonneg hv₂ (sq_nonneg _)
        _ = x 0 * (0 * x 0 + 0 * x 1) + x 1 * (0 * x 0 + v₂ * x 1) := by ring
    · have hquad : x 0 * (v₁ * x 0 + c * x 1) + x 1 * (c * x 0 + v₂ * x 1) =
          v₁ * (x 0 + (c / v₁) * x 1) ^ 2 + ((v₁ * v₂ - c ^ 2) / v₁) * x 1 ^ 2 := by
        field_simp [hv1_pos.ne']
        ring
      rw [hquad]
      exact add_nonneg (mul_nonneg hv1_pos.le (sq_nonneg _))
        (mul_nonneg (div_nonneg hdet hv1_pos.le) (sq_nonneg _))

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Canonical `2 × 2` benchmark covariance matrix `[[1, 1/4], [1/4, 1]]` from Section 7. -/
def section7Cov : Matrix (Fin 2) (Fin 2) ℝ :=
  bivariateCovMatrix 1 1 (1 / 4)

theorem section7Cov_def : section7Cov = bivariateCovMatrix 1 1 (1 / 4) := rfl

@[simp]
theorem section7Cov_zero_zero : section7Cov 0 0 = 1 := rfl

@[simp]
theorem section7Cov_one_one : section7Cov 1 1 = 1 := rfl

@[simp]
theorem section7Cov_zero_one : section7Cov 0 1 = 1 / 4 := rfl

@[simp]
theorem section7Cov_one_zero : section7Cov 1 0 = 1 / 4 := rfl

/-- Canonical `2 × 2` covariance matrix `σ_{00} = σ_{11} = 1`, `σ_{01} = 1/4` from Section 7 is
symmetric positive definite with determinant `15 / 16 > 0`. -/
theorem section7CovMatrix_posDef : section7Cov.PosDef :=
  posDef_bivariateCovMatrix zero_lt_one zero_lt_one (by norm_num)

theorem section7Cov_posSemidef : section7Cov.PosSemidef :=
  section7CovMatrix_posDef.posSemidef

/-- Iterated derivatives of `Real.cos` cycle modulo 4. -/
theorem iteratedDeriv_cos_eq (n : ℕ) :
    iteratedDeriv n Real.cos =
      match n % 4 with
      | 0 => Real.cos
      | 1 => fun x ↦ -Real.sin x
      | 2 => fun x ↦ -Real.cos x
      | _ => Real.sin := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    have hmod : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
    rcases Nat.mod_lt n (by decide : 0 < 4) with _
    interval_cases h : n % 4
    · simp only [Nat.zero_add, hmod]
      ext x; exact (Real.hasDerivAt_cos x).deriv
    · simp only [hmod]
      ext x; rw [deriv.fun_neg, (Real.hasDerivAt_sin x).deriv]
    · simp only [hmod]
      ext x; rw [deriv.fun_neg, (Real.hasDerivAt_cos x).deriv, neg_neg]
    · simp only [hmod]
      ext x; exact (Real.hasDerivAt_sin x).deriv

/-- `Real.cos` satisfies `HasSmoothTaylor Real.cos 1 1` (and hence `HasGaussianIntegrability`). -/
theorem hasSmoothTaylor_cos : HasSmoothTaylor Real.cos 1 1 := by
  refine ⟨⟨contDiff_cos, fun a ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [iteratedDeriv_cos_eq a, one_pow, mul_one]
    rcases Nat.mod_lt a (by decide : 0 < 4) with _
    interval_cases h : a % 4
    · simpa only [Real.cos_zero, abs_one] using Real.abs_cos_le_one 0
    · simpa only [abs_neg, Real.sin_zero, abs_zero] using Real.abs_sin_le_one 0
    · simpa only [Real.cos_zero, abs_neg, abs_one] using Real.abs_cos_le_one 0
    · simpa only [Real.sin_zero, abs_zero] using Real.abs_sin_le_one 0
  · have hcos := Real.hasSum_cos x
    have hfull : HasSum (fun n : ℕ ↦
        if Even n then (-1 : ℝ) ^ (n / 2) / (n.factorial : ℝ) * x ^ n else 0) (Real.cos x) := by
      have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) :=
        mul_right_injective₀ two_ne_zero
      have hiff := hinj.hasSum_iff (a := Real.cos x) (f := fun n : ℕ ↦
        if Even n then (-1 : ℝ) ^ (n / 2) / (n.factorial : ℝ) * x ^ n else 0) ?_
      · refine hiff.mp ?_
        refine hcos.congr_fun fun m ↦ ?_
        simp [Nat.mul_div_right _ two_pos]; ring
      · intro n hn
        have hodd : ¬ Even n := by
          intro hev
          obtain ⟨m, rfl⟩ := hev
          exact hn ⟨m, by ring⟩
        simp [hodd]
    refine hfull.congr_fun fun n ↦ ?_
    rw [iteratedDeriv_cos_eq n]
    rcases Nat.mod_lt n (by decide : 0 < 4) with _
    interval_cases h : n % 4
    · have hev : Even n := ⟨n / 4 * 2, by omega⟩
      have hm2 : Even (n / 2) := ⟨n / 4, by omega⟩
      simp [hev, hm2.neg_one_pow]
    · have hodd : ¬ Even n := by
        rw [Nat.not_even_iff_odd]; exact ⟨2 * (n / 4), by omega⟩
      simp [hodd]
    · have hev : Even n := ⟨n / 4 * 2 + 1, by omega⟩
      have hm2 : Odd (n / 2) := ⟨n / 4, by omega⟩
      simp [hev, hm2.neg_one_pow, neg_div]
    · have hodd : ¬ Even n := by
        rw [Nat.not_even_iff_odd]; exact ⟨2 * (n / 4) + 1, by omega⟩
      simp [hodd]

theorem hasGaussianIntegrability_cos : HasGaussianIntegrability Real.cos :=
  hasSmoothTaylor_cos.hasGaussianIntegrability

end Papers.arxiv_2407_00240
