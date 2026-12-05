module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Rebecca Morrison and Estelle Basor, "Exact mean and covariance formulas after diagonal
   transformations of a multivariate normal", arXiv:2407.00240 (v1),
   https://arxiv.org/abs/2407.00240v1. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_00240.Defs

import PaperLib.Probability.Moments.Isserlis
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Section 3 (Part I): Smooth Coefficient Bounds, Univariate Moments, and Double-Sum Convergence

This module formalizes the first half of Section 3 of *Exact mean and covariance formulas after
diagonal transformations of a multivariate normal*:

1. **Univariate Gaussian moments** `(\ref{eq:moms})` and double-factorial identities.
2. **Smooth coefficient bounds and univariate moments**: absolute summability and exponential
   bounds for `smoothF` and `smoothG`, first-moment Taylor expansion (`ν_i`),
   Lemma `\ref{lem:zeroth}` (`ν_i = F_{0i}(σ_{ii}/2)`), its corollary for `ν_i ν_j`,
   and second central moment series (`τ_{ii}`).
3. **Double-sum convergence Lemma** (ratio test + Cauchy–Schwarz bound on `E[X_i^k X_j^l]`) and
   mixed-moment Taylor series `(\ref{eq:mom})`.

## Main declarations

* `doubleFactorial_two_mul_sub_one_div_factorial`, `integral_pow_gaussianReal_of_odd`,
  `integral_pow_two_mul_gaussianReal`, `integral_pow_gaussianReal_eq`,
  `integral_eval_pow_multivariateGaussian`: double-factorial identity and Eq. `(\ref{eq:moms})`.
* `summable_smoothF_abs`, `summable_smoothF`, `abs_smoothF_le`, `abs_smoothG_le`:
  summability and exponential bounds on `smoothF` and `smoothG`.
* `transformedMean_eq_tsum_moments`, `transformedMean_eq_tsum_even`,
  `transformedMean_eq_smoothF_zero`, `transformedMean_mul_eq_smoothG_zero`,
  `transformedCovPair_self_eq_tsum_even`: univariate moments, Lemma `\ref{lem:zeroth}`, and
  Corollary.
* `summable_double_taylor_moment_norm`, `summable_double_taylor_moment`,
  `integral_mul_eq_tsum_double_taylor_moment`, `transformedCovPair_eq_tsum_double_taylor_sub`:
  Section 3 convergence Lemma and Eq. `(\ref{eq:mom})`.

## Source correspondence (`paper.tex`)

* Section 3 (Eq. `(\ref{eq:moms})`, Section 3.1 univariate moments, Convergence Lemma,
  Lemma `\ref{lem:zeroth}`, Corollary, Eq. `(\ref{eq:mom})`): all main declarations above.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators Nat NNReal Topology

namespace Papers.arxiv_2407_00240

/-! ### 1. Double Factorials and Univariate Gaussian Moments `(\ref{eq:moms})` -/

/-- Double-factorial simplification `(2m - 1)‼ / (2m)! = (2^m * m!)⁻¹`. -/
theorem doubleFactorial_two_mul_sub_one_div_factorial (m : ℕ) :
    ((2 * m - 1 : ℕ)‼ : ℝ) / ((2 * m).factorial : ℝ) = ((2 : ℝ) ^ m * (m.factorial : ℝ))⁻¹ := by
  have hden : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * m).factorial_ne_zero
  have hnat : (2 * m).factorial = 2 ^ m * m.factorial * (2 * m - 1)‼ := by
    cases m with
    | zero => simp
    | succ k =>
      have h := Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
        h, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.doubleFactorial_two_mul]
  have hr : ((2 * m).factorial : ℝ) =
      (2 : ℝ) ^ m * (m.factorial : ℝ) * ((2 * m - 1 : ℕ)‼ : ℝ) := by
    exact_mod_cast hnat
  refine eq_inv_of_mul_eq_one_left ?_
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq hden, hr]
  ring

/-- Odd raw moment of a centered real Gaussian vanishes (`(\ref{eq:moms})`, odd case). -/
theorem integral_pow_gaussianReal_of_odd (v : ℝ) {k : ℕ} (hk : Odd k) :
    ∫ x : ℝ, x ^ k ∂(gaussianReal 0 v.toNNReal) = 0 := by
  obtain ⟨m, rfl⟩ := hk
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v.toNNReal m
  simpa only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
    sub_zero] using h

/-- Even raw moment of a centered real Gaussian (`(\ref{eq:moms})`, even case). -/
theorem integral_pow_two_mul_gaussianReal {v : ℝ} (hv : 0 ≤ v) (m : ℕ) :
    ∫ x : ℝ, x ^ (2 * m) ∂(gaussianReal 0 v.toNNReal) = v ^ m * ((2 * m - 1 : ℕ)‼ : ℝ) := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_gaussianReal 0 v.toNNReal m
  simpa only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
    sub_zero, Real.coe_toNNReal v hv] using h

/-- Combined Section 3 Equation `(\ref{eq:moms})` for `gaussianReal 0 v.toNNReal`. -/
theorem integral_pow_gaussianReal_eq {v : ℝ} (hv : 0 ≤ v) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(gaussianReal 0 v.toNNReal) =
      if Even k then v ^ (k / 2) * ((k - 1 : ℕ)‼ : ℝ) else 0 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hk
  · simp only [← two_mul, even_two_mul, ↓reduceIte, Nat.mul_div_right m two_pos]
    exact integral_pow_two_mul_gaussianReal hv m
  · have hnot : ¬ Even k := Nat.not_even_iff_odd.mpr hk
    simp only [hnot, ↓reduceIte]
    exact integral_pow_gaussianReal_of_odd v hk

/-- Coordinate moment formula `(\ref{eq:moms})` under `multivariateGaussian 0 S`. -/
theorem integral_eval_pow_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) (k : ℕ) :
    ∫ x : EuclideanSpace ℝ ι, x i ^ k ∂(multivariateGaussian 0 S) =
      if Even k then S i i ^ (k / 2) * ((k - 1 : ℕ)‼ : ℝ) else 0 := by
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ ι)) hS (i := i)
  have h0 : (0 : EuclideanSpace ℝ ι) i = 0 := rfl
  rw [h0] at hmp
  have hcomp := integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact (continuous_pow k).aestronglyMeasurable)
  rw [hmp.map_eq] at hcomp
  simpa only [Function.comp_def, integral_pow_gaussianReal_eq hS.diag_nonneg k] using hcomp.symm

/-! ### 2. `smoothF` and `smoothG` Bounds, Univariate Moments, and Lemma `\ref{lem:zeroth}` -/

/-- Absolute summability of the series defining `smoothF k f x` under `HasDerivativeGrowth`. -/
theorem summable_smoothF_abs {f : ℝ → ℝ} {C K : ℝ} (hf : HasDerivativeGrowth f C K)
    (k : ℕ) (x : ℝ) :
    Summable fun u : ℕ ↦ |iteratedDeriv (2 * u + k) f 0 / (u.factorial : ℝ) * x ^ u| := by
  have hC : 0 ≤ C := hf.nonneg_const
  have hexp : Summable fun u : ℕ ↦
      C * (max K 0) ^ k * (((max K 0) ^ 2 * |x|) ^ u / (u.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ((max K 0) ^ 2 * |x|)).mul_left (C * (max K 0) ^ k)
  refine hexp.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun u ↦ ?_
  have hb := hf.bound_max (2 * u + k)
  rw [abs_mul, abs_div, Nat.abs_cast, abs_pow]
  have hpow : (max K 0) ^ (2 * u + k) = (max K 0) ^ k * ((max K 0) ^ 2) ^ u := by
    rw [pow_add, pow_mul, mul_comm]
  calc |iteratedDeriv (2 * u + k) f 0| / (u.factorial : ℝ) * |x| ^ u
      ≤ (C * (max K 0) ^ (2 * u + k)) / (u.factorial : ℝ) * |x| ^ u := by gcongr
    _ = C * (max K 0) ^ k * (((max K 0) ^ 2 * |x|) ^ u / (u.factorial : ℝ)) := by
        rw [hpow, mul_pow]; ring

theorem summable_smoothF {f : ℝ → ℝ} {C K : ℝ} (hf : HasDerivativeGrowth f C K)
    (k : ℕ) (x : ℝ) :
    Summable fun u : ℕ ↦ iteratedDeriv (2 * u + k) f 0 / (u.factorial : ℝ) * x ^ u :=
  (summable_smoothF_abs hf k x).of_abs

/-- Exponential bound on `smoothF k f x` (Section 5, lines 743–744):
`|F_{ki}(x)| ≤ C * (max K 0) ^ k * exp ((max K 0) ^ 2 * |x|)`. -/
theorem abs_smoothF_le {f : ℝ → ℝ} {C K : ℝ} (hf : HasDerivativeGrowth f C K) (k : ℕ) (x : ℝ) :
    |smoothF k f x| ≤ C * (max K 0) ^ k * Real.exp ((max K 0) ^ 2 * |x|) := by
  have hC : 0 ≤ C := hf.nonneg_const
  have hsum_abs := summable_smoothF_abs hf k x
  have hnorm_sum : Summable fun u : ℕ ↦
      ‖iteratedDeriv (2 * u + k) f 0 / (u.factorial : ℝ) * x ^ u‖ := by
    simpa only [Real.norm_eq_abs] using hsum_abs
  have hexp_hs : HasSum
      (fun u : ℕ ↦ C * (max K 0) ^ k * (((max K 0) ^ 2 * |x|) ^ u / (u.factorial : ℝ)))
      (C * (max K 0) ^ k * Real.exp ((max K 0) ^ 2 * |x|)) := by
    have hts : (∑' u : ℕ, ((max K 0) ^ 2 * |x|) ^ u / (u.factorial : ℝ)) =
        Real.exp ((max K 0) ^ 2 * |x|) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have h := ((Real.summable_pow_div_factorial ((max K 0) ^ 2 * |x|)).hasSum).mul_left
      (C * (max K 0) ^ k)
    rwa [hts] at h
  have hle_term : ∀ u : ℕ, |iteratedDeriv (2 * u + k) f 0 / (u.factorial : ℝ) * x ^ u| ≤
      C * (max K 0) ^ k * (((max K 0) ^ 2 * |x|) ^ u / (u.factorial : ℝ)) := fun u ↦ by
    have hb := hf.bound_max (2 * u + k)
    rw [abs_mul, abs_div, Nat.abs_cast, abs_pow]
    have hpow : (max K 0) ^ (2 * u + k) = (max K 0) ^ k * ((max K 0) ^ 2) ^ u := by
      rw [pow_add, pow_mul, mul_comm]
    calc |iteratedDeriv (2 * u + k) f 0| / (u.factorial : ℝ) * |x| ^ u
        ≤ (C * (max K 0) ^ (2 * u + k)) / (u.factorial : ℝ) * |x| ^ u := by gcongr
      _ = C * (max K 0) ^ k * (((max K 0) ^ 2 * |x|) ^ u / (u.factorial : ℝ)) := by
          rw [hpow, mul_pow]; ring
  rw [smoothF_def]
  have h1 : |∑' u : ℕ, iteratedDeriv (2 * u + k) f 0 / (u.factorial : ℝ) * x ^ u| ≤
      ∑' u : ℕ, |iteratedDeriv (2 * u + k) f 0 / (u.factorial : ℝ) * x ^ u| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
  exact h1.trans ((hsum_abs.tsum_le_tsum hle_term hexp_hs.summable).trans_eq hexp_hs.tsum_eq)

/-- Exponential bound on `smoothG k f g σii σjj x`. -/
theorem abs_smoothG_le {f g : ℝ → ℝ} {Cf Kf Cg Kg : ℝ}
    (hf : HasDerivativeGrowth f Cf Kf) (hg : HasDerivativeGrowth g Cg Kg)
    (k : ℕ) (σii σjj x : ℝ) :
    |smoothG k f g σii σjj x| ≤
      Cf * Cg * (max Kf 0 * max Kg 0) ^ k *
        Real.exp ((max Kf 0 ^ 2 * |σii| + max Kg 0 ^ 2 * |σjj|) * |x|) := by
  rw [smoothG_def, abs_mul]
  have hf_le := abs_smoothF_le hf k (σii * x)
  have hg_le := abs_smoothF_le hg k (σjj * x)
  have hCf : 0 ≤ Cf := hf.nonneg_const
  calc |smoothF k f (σii * x)| * |smoothF k g (σjj * x)|
      ≤ (Cf * (max Kf 0) ^ k * Real.exp ((max Kf 0) ^ 2 * |σii * x|)) *
          (Cg * (max Kg 0) ^ k * Real.exp ((max Kg 0) ^ 2 * |σjj * x|)) :=
        mul_le_mul hf_le hg_le (abs_nonneg _) (by positivity)
    _ = Cf * Cg * (max Kf 0 * max Kg 0) ^ k *
          (Real.exp ((max Kf 0) ^ 2 * (|σii| * |x|)) *
            Real.exp ((max Kg 0) ^ 2 * (|σjj| * |x|))) := by
        rw [abs_mul, abs_mul, mul_pow]; ring
    _ = _ := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- Ratio-test summability of `(B ^ k / k!) * √((2k - 1)‼)` for every real constant `B ≥ 0`
(Section 3, lines 361–365). -/
theorem summable_pow_div_factorial_mul_sqrt_doubleFactorial {B : ℝ} (hB : 0 ≤ B) :
    Summable fun k : ℕ ↦ (B ^ k / (k.factorial : ℝ)) * Real.sqrt ((2 * k - 1 : ℕ)‼ : ℝ) := by
  rcases hB.eq_or_lt with rfl | hB_pos
  · exact (hasSum_single 0 fun k hk ↦ by simp [zero_pow hk]).summable
  · let u : ℕ → ℝ := fun k ↦ (B ^ k / (k.factorial : ℝ)) * Real.sqrt ((2 * k - 1 : ℕ)‼ : ℝ)
    have hu_pos : ∀ k : ℕ, 0 < u k := fun k ↦ by
      have hdf : 0 < (2 * k - 1 : ℕ)‼ := Nat.doubleFactorial_pos _
      positivity
    have hratio : ∀ k : ℕ,
        ‖u (k + 1)‖ / ‖u k‖ = B * Real.sqrt ((2 * (k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2) := by
      intro k
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hdf_pos : (0 : ℝ) < ((2 * k - 1 : ℕ)‼ : ℝ) := by
        exact_mod_cast Nat.doubleFactorial_pos (2 * k - 1)
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hB_ne : B ^ k ≠ 0 := (pow_pos hB_pos k).ne'
      have hstep_df : ((2 * (k + 1) - 1 : ℕ)‼ : ℝ) =
          (2 * (k : ℝ) + 1) * ((2 * k - 1 : ℕ)‼ : ℝ) := by
        have hnat : (2 * (k + 1) - 1 : ℕ)‼ = (2 * k + 1) * (2 * k - 1)‼ := by
          rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_one]
        exact_mod_cast hnat
      have hstep_fac : (((k + 1).factorial : ℕ) : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [Real.norm_eq_abs, abs_of_pos (hu_pos (k + 1)), Real.norm_eq_abs, abs_of_pos (hu_pos k)]
      dsimp only [u]
      rw [pow_succ, hstep_fac, hstep_df, Real.sqrt_mul (by positivity : 0 ≤ 2 * (k : ℝ) + 1)]
      have hsq : Real.sqrt ((2 * (k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2) =
          Real.sqrt (2 * (k : ℝ) + 1) / ((k : ℝ) + 1) := by
        rw [Real.sqrt_div (by positivity : 0 ≤ 2 * (k : ℝ) + 1),
          Real.sqrt_sq (by positivity : 0 ≤ (k : ℝ) + 1)]
      rw [hsq]
      field_simp [hk1, hfac_ne, hB_ne, (Real.sqrt_pos.mpr hdf_pos).ne']
    have htend : Tendsto (fun k : ℕ ↦ ‖u (k + 1)‖ / ‖u k‖) atTop (𝓝 0) := by
      simp_rw [hratio]
      have hfrac : Tendsto (fun k : ℕ ↦ (2 * (k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
        have hrew : (fun k : ℕ ↦ (2 * (k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2) =
            fun k : ℕ ↦ (2 : ℝ) * (((k : ℝ) + 1)⁻¹) - (((k : ℝ) + 1)⁻¹) ^ 2 := by
          ext k
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hk1]
          ring
        rw [hrew]
        have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv).sub (hinv.pow 2)
      have hsq : Tendsto (fun k : ℕ ↦ Real.sqrt ((2 * (k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2))
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hfrac
      simpa using (tendsto_const_nhds (x := B)).mul hsq
    exact summable_of_ratio_test_tendsto_lt_one zero_lt_one
      (Eventually.of_forall fun k ↦ (hu_pos k).ne') htend

private lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih]

private lemma abs_integral_mul_le_sqrt_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, |f ω * g ω| ∂μ ≤ Real.sqrt ((∫ ω, f ω ^ 2 ∂μ) * ∫ ω, g ω ^ 2 ∂μ) := by
  have hfn : MemLp (fun ω ↦ ‖f ω‖) (ENNReal.ofReal 2) μ := by simpa using hf.norm
  have hgn : MemLp (fun ω ↦ ‖g ω‖) (ENNReal.ofReal 2) μ := by simpa using hg.norm
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun _ ↦ norm_nonneg _) hfn hgn
  have h1 : ∫ ω, |f ω * g ω| ∂μ = ∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ :=
    integral_congr_ae (.of_forall fun ω ↦ by simp only [Real.norm_eq_abs, abs_mul])
  have h2 : (∫ ω, ‖f ω‖ ^ (2 : ℝ) ∂μ) = ∫ ω, f ω ^ 2 ∂μ :=
    integral_congr_ae (.of_forall fun ω ↦ by simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs])
  have h3 : (∫ ω, ‖g ω‖ ^ (2 : ℝ) ∂μ) = ∫ ω, g ω ^ 2 ∂μ :=
    integral_congr_ae (.of_forall fun ω ↦ by simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs])
  rw [h1]
  refine hH.trans_eq ?_
  rw [h2, h3, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma memLp_two_pow_gaussianReal (v : ℝ≥0) (k : ℕ) :
    MemLp (fun x : ℝ ↦ x ^ k) 2 (gaussianReal 0 v) := by
  refine (memLp_two_iff_integrable_sq_norm (continuous_pow k).aestronglyMeasurable).mpr ?_
  have hpow : (fun x : ℝ ↦ ‖x ^ k‖ ^ 2) = fun x : ℝ ↦ x ^ (2 * k) := by
    ext x; rw [Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm k 2]
  rw [hpow]
  exact TauCeti.integrable_pow_gaussianReal 0 v (2 * k)

private lemma memLp_two_pow_eval_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (i : ι) (k : ℕ) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ x i ^ k) 2 (multivariateGaussian 0 S) := by
  refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
  have hpow : (fun x : EuclideanSpace ℝ ι ↦ ‖x i ^ k‖ ^ 2) =
      fun x : EuclideanSpace ℝ ι ↦ ∏ _ : Fin (2 * k), x i := by
    ext x
    rw [Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm k 2, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hpow]
  exact integrable_prod_eval_multivariateGaussian_zero S (Finset.univ : Finset (Fin (2 * k)))
    (fun _ ↦ i)

private lemma integral_abs_pow_gaussianReal_le {v : ℝ} (hv : 0 ≤ v) (k : ℕ) :
    ∫ x : ℝ, |x ^ k| ∂(gaussianReal 0 v.toNNReal) ≤
      (Real.sqrt v) ^ k * Real.sqrt ((2 * k - 1 : ℕ)‼ : ℝ) := by
  have h1 : (fun x : ℝ ↦ |x ^ k|) = fun x : ℝ ↦ |1 * x ^ k| := by ext x; rw [one_mul]
  rw [h1]
  have hcs := abs_integral_mul_le_sqrt_sq (μ := gaussianReal 0 v.toNNReal)
    (memLp_const (1 : ℝ)) (memLp_two_pow_gaussianReal v.toNNReal k)
  have hcone : ∫ x : ℝ, (1 : ℝ) ^ 2 ∂(gaussianReal 0 v.toNNReal) = 1 := by simp
  have hpow2 : (fun x : ℝ ↦ (x ^ k) ^ 2) = fun x : ℝ ↦ x ^ (2 * k) := by
    ext x; rw [← pow_mul, mul_comm k 2]
  rw [hcone, one_mul, hpow2, integral_pow_two_mul_gaussianReal hv k,
    Real.sqrt_mul (pow_nonneg hv k), sqrt_pow_eq hv k] at hcs
  exact hcs

/-- Summability of the norms of Taylor moment terms under `gaussianReal 0 v.toNNReal`. -/
theorem summable_taylor_norm_mul_gaussianReal {f : ℝ → ℝ} {C K : ℝ}
    (hf : HasDerivativeGrowth f C K) {v : ℝ} (hv : 0 ≤ v) :
    Summable fun k : ℕ ↦
      ∫ x : ℝ, ‖iteratedDeriv k f 0 / (k.factorial : ℝ) * x ^ k‖ ∂(gaussianReal 0 v.toNNReal) := by
  have hC : 0 ≤ C := hf.nonneg_const
  let B : ℝ := max K 0 * Real.sqrt v
  have hB : 0 ≤ B := by positivity
  have hsum := (summable_pow_div_factorial_mul_sqrt_doubleFactorial hB).mul_left C
  refine hsum.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hrew : ∫ x : ℝ, ‖iteratedDeriv k f 0 / (k.factorial : ℝ) * x ^ k‖
        ∂(gaussianReal 0 v.toNNReal) =
      (|iteratedDeriv k f 0| / (k.factorial : ℝ)) *
        ∫ x : ℝ, |x ^ k| ∂(gaussianReal 0 v.toNNReal) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast]
  rw [hrew]
  have hb := hf.bound_max k
  have hm := integral_abs_pow_gaussianReal_le hv k
  calc (|iteratedDeriv k f 0| / (k.factorial : ℝ)) * ∫ x : ℝ, |x ^ k| ∂(gaussianReal 0 v.toNNReal)
      ≤ ((C * (max K 0) ^ k) / (k.factorial : ℝ)) *
          ((Real.sqrt v) ^ k * Real.sqrt ((2 * k - 1 : ℕ)‼ : ℝ)) := by gcongr
    _ = C * ((B ^ k / (k.factorial : ℝ)) * Real.sqrt ((2 * k - 1 : ℕ)‼ : ℝ)) := by
        dsimp only [B]; rw [mul_pow]; ring

/-- Section 3 line 309: `ν_i = ∑' k, f^(k)(0) / k! * E[X_i^k]` for `0 ≤ v`. -/
theorem transformedMean_eq_tsum_moments {f : ℝ → ℝ} {C K : ℝ} (hf : HasSmoothTaylor f C K)
    {v : ℝ} (hv : 0 ≤ v) :
    transformedMean v f =
      ∑' k : ℕ, iteratedDeriv k f 0 / (k.factorial : ℝ) *
        ∫ x : ℝ, x ^ k ∂(gaussianReal 0 v.toNNReal) := by
  have hF_int : ∀ k : ℕ,
      Integrable (fun x : ℝ ↦ iteratedDeriv k f 0 / (k.factorial : ℝ) * x ^ k)
        (gaussianReal 0 v.toNNReal) :=
    fun k ↦ (TauCeti.integrable_pow_gaussianReal 0 v.toNNReal k).const_mul _
  have hF_sum : Summable fun k : ℕ ↦
      ∫ x : ℝ, ‖iteratedDeriv k f 0 / (k.factorial : ℝ) * x ^ k‖ ∂(gaussianReal 0 v.toNNReal) :=
    summable_taylor_norm_mul_gaussianReal hf.derivativeGrowth hv
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hpoint : (fun x : ℝ ↦ ∑' k : ℕ, iteratedDeriv k f 0 / (k.factorial : ℝ) * x ^ k) = f :=
    funext fun x ↦ (hf.hasSum x).tsum_eq
  conv_lhs => rw [transformedMean_def, ← hpoint]
  rw [← hswap]
  exact tsum_congr fun k ↦ integral_const_mul _ _

/-- Section 3 lines 310–311: `ν_i = ∑' m, f^(2m)(0) * (2m - 1)‼ / (2m)! * v^m`. -/
theorem transformedMean_eq_tsum_even {f : ℝ → ℝ} {C K : ℝ} (hf : HasSmoothTaylor f C K)
    {v : ℝ} (hv : 0 ≤ v) :
    transformedMean v f =
      ∑' m : ℕ, iteratedDeriv (2 * m) f 0 * ((2 * m - 1 : ℕ)‼ : ℝ) /
        ((2 * m).factorial : ℝ) * v ^ m := by
  have hF_sum : Summable fun k : ℕ ↦
      iteratedDeriv k f 0 / (k.factorial : ℝ) * ∫ x : ℝ, x ^ k ∂(gaussianReal 0 v.toNNReal) := by
    refine (summable_taylor_norm_mul_gaussianReal hf.derivativeGrowth hv).of_norm_bounded fun k ↦ ?_
    rw [Real.norm_eq_abs, ← integral_const_mul (iteratedDeriv k f 0 / (k.factorial : ℝ))
      (fun x : ℝ ↦ x ^ k)]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun x : ℝ ↦ iteratedDeriv k f 0 / (k.factorial : ℝ) * x ^ k)
  have hzero : ∀ k : ℕ, k ∉ Set.range (fun m : ℕ ↦ 2 * m) →
      iteratedDeriv k f 0 / (k.factorial : ℝ) *
        ∫ x : ℝ, x ^ k ∂(gaussianReal 0 v.toNNReal) = 0 := by
    intro k hk
    have hodd : Odd k := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hk'
      · exact False.elim (hk ⟨m, by ring⟩)
      · exact hk'
    rw [integral_pow_gaussianReal_of_odd v hodd, mul_zero]
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := mul_right_injective₀ two_ne_zero
  have hsub : HasSum (fun m : ℕ ↦ iteratedDeriv (2 * m) f 0 / ((2 * m).factorial : ℝ) *
        ∫ x : ℝ, x ^ (2 * m) ∂(gaussianReal 0 v.toNNReal))
      (∑' k : ℕ, iteratedDeriv k f 0 / (k.factorial : ℝ) *
        ∫ x : ℝ, x ^ k ∂(gaussianReal 0 v.toNNReal)) :=
    (hinj.hasSum_iff (fun k hk ↦ hzero k hk)).mpr hF_sum.hasSum
  rw [transformedMean_eq_tsum_moments hf hv, ← hsub.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [integral_pow_two_mul_gaussianReal hv m]
  ring

/-- **Lemma `\ref{lem:zeroth}`** (Section 3, line 382): for `0 ≤ v` and `HasSmoothTaylor f C K`,
`transformedMean v f = smoothF 0 f (v / 2)`. -/
theorem transformedMean_eq_smoothF_zero {f : ℝ → ℝ} {C K : ℝ} (hf : HasSmoothTaylor f C K)
    {v : ℝ} (hv : 0 ≤ v) :
    transformedMean v f = smoothF 0 f (v / 2) := by
  rw [transformedMean_eq_tsum_even hf hv, smoothF_def]
  refine tsum_congr fun m ↦ ?_
  rw [add_zero, show iteratedDeriv (2 * m) f 0 * ((2 * m - 1 : ℕ)‼ : ℝ) / ((2 * m).factorial : ℝ) *
      v ^ m = iteratedDeriv (2 * m) f 0 * (((2 * m - 1 : ℕ)‼ : ℝ) / ((2 * m).factorial : ℝ)) *
      v ^ m by ring,
    doubleFactorial_two_mul_sub_one_div_factorial m, div_pow, mul_inv]
  ring

/-- **Corollary to Lemma `\ref{lem:zeroth}`** (Section 3, line 393):
`ν_i * ν_j = G_{0ij}(1 / 2)`. -/
theorem transformedMean_mul_eq_smoothG_zero {f g : ℝ → ℝ} {Cf Kf Cg Kg : ℝ}
    (hf : HasSmoothTaylor f Cf Kf) (hg : HasSmoothTaylor g Cg Kg)
    {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    transformedMean v₁ f * transformedMean v₂ g = smoothG 0 f g v₁ v₂ (1 / 2) := by
  rw [transformedMean_eq_smoothF_zero hf hv₁, transformedMean_eq_smoothF_zero hg hv₂, smoothG_def]
  ring_nf

/-! ### 3. Double-Sum Convergence Lemma and Mixed-Moment Expansion `(\ref{eq:mom})` -/

/-- Under `S.PosSemidef`, any `HasSmoothTaylor` coordinate transformation `f (x i)` is in
`L²(multivariateGaussian 0 S)` (without requiring `0 < S i i` or `0 < det`). -/
theorem HasSmoothTaylor.memLp_two_eval_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι)
    {f : ℝ → ℝ} {C K : ℝ} (hf : HasSmoothTaylor f C K) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ f (x i)) 2 (multivariateGaussian 0 S) := by
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ ι)) hS (i := i)
  have h0 : (0 : EuclideanSpace ℝ ι) i = 0 := rfl
  rw [h0] at hmp
  exact (hf.memLp_two_gaussianReal (S i i).toNNReal).comp_measurePreserving hmp

/-- Under `S.PosSemidef`, any pair of `HasSmoothTaylor` coordinate functions has integrable
product under `multivariateGaussian 0 S`. -/
theorem HasSmoothTaylor.integrable_mul_eval_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι)
    {f g : ℝ → ℝ} {Cf Kf Cg Kg : ℝ}
    (hf : HasSmoothTaylor f Cf Kf) (hg : HasSmoothTaylor g Cg Kg) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ f (x i) * g (x j)) (multivariateGaussian 0 S) :=
  (hf.memLp_two_eval_multivariateGaussian hS i).integrable_mul
    (hg.memLp_two_eval_multivariateGaussian hS j)

private lemma integral_abs_pow_mul_pow_multivariateGaussian_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) (p q : ℕ) :
    ∫ x : EuclideanSpace ℝ ι, |x i ^ p * x j ^ q| ∂(multivariateGaussian 0 S) ≤
      (Real.sqrt (S i i)) ^ p * Real.sqrt ((2 * p - 1 : ℕ)‼ : ℝ) *
        ((Real.sqrt (S j j)) ^ q * Real.sqrt ((2 * q - 1 : ℕ)‼ : ℝ)) := by
  have hcs := abs_integral_mul_le_sqrt_sq (μ := multivariateGaussian 0 S)
    (memLp_two_pow_eval_multivariateGaussian S i p)
    (memLp_two_pow_eval_multivariateGaussian S j q)
  have hp_sq : ∫ x : EuclideanSpace ℝ ι, (x i ^ p) ^ 2 ∂(multivariateGaussian 0 S) =
      S i i ^ p * ((2 * p - 1 : ℕ)‼ : ℝ) := by
    have hpow : (fun x : EuclideanSpace ℝ ι ↦ (x i ^ p) ^ 2) =
        fun x : EuclideanSpace ℝ ι ↦ x i ^ (2 * p) := by
      ext x; rw [← pow_mul, mul_comm p 2]
    rw [hpow, integral_eval_pow_multivariateGaussian hS i (2 * p)]
    simp only [even_two_mul, ↓reduceIte, Nat.mul_div_right p two_pos]
  have hq_sq : ∫ x : EuclideanSpace ℝ ι, (x j ^ q) ^ 2 ∂(multivariateGaussian 0 S) =
      S j j ^ q * ((2 * q - 1 : ℕ)‼ : ℝ) := by
    have hpow : (fun x : EuclideanSpace ℝ ι ↦ (x j ^ q) ^ 2) =
        fun x : EuclideanSpace ℝ ι ↦ x j ^ (2 * q) := by
      ext x; rw [← pow_mul, mul_comm q 2]
    rw [hpow, integral_eval_pow_multivariateGaussian hS j (2 * q)]
    simp only [even_two_mul, ↓reduceIte, Nat.mul_div_right q two_pos]
  rw [hp_sq, hq_sq] at hcs
  have hii := hS.diag_nonneg (i := i)
  have hjj := hS.diag_nonneg (i := j)
  refine hcs.trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg (pow_nonneg hii p) (Nat.cast_nonneg _)),
    Real.sqrt_mul (pow_nonneg hii p), Real.sqrt_mul (pow_nonneg hjj q),
    ← sqrt_pow_eq hii p, ← sqrt_pow_eq hjj q]

/-- **Section 3 Double-Sum Convergence Lemma** (lines 341–367): under `(\ref{der.est})`
(`HasDerivativeGrowth`), the double series
`∑_{k,l} |f_i^(k)(0) f_j^(l)(0) / (k! l!) E[X_i^k X_j^l]|` (and hence the double
series itself) converges on `ℕ × ℕ` for every `S.PosSemidef` and all `i, j`. -/
theorem summable_double_taylor_moment_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι)
    {f g : ℝ → ℝ} {Cf Kf Cg Kg : ℝ}
    (hf : HasDerivativeGrowth f Cf Kf) (hg : HasDerivativeGrowth g Cg Kg) :
    Summable fun pq : ℕ × ℕ ↦
      ∫ x : EuclideanSpace ℝ ι,
        ‖(iteratedDeriv pq.1 f 0 / (pq.1.factorial : ℝ) * x i ^ pq.1) *
          (iteratedDeriv pq.2 g 0 / (pq.2.factorial : ℝ) * x j ^ pq.2)‖
        ∂(multivariateGaussian 0 S) := by
  have hCf : 0 ≤ Cf := hf.nonneg_const
  have hCg : 0 ≤ Cg := hg.nonneg_const
  let Bf : ℝ := max Kf 0 * Real.sqrt (S i i)
  let Bg : ℝ := max Kg 0 * Real.sqrt (S j j)
  let uf : ℕ → ℝ := fun p ↦ Cf * ((Bf ^ p / (p.factorial : ℝ)) * Real.sqrt ((2 * p - 1 : ℕ)‼ : ℝ))
  let vg : ℕ → ℝ := fun q ↦ Cg * ((Bg ^ q / (q.factorial : ℝ)) * Real.sqrt ((2 * q - 1 : ℕ)‼ : ℝ))
  have huf : Summable uf :=
    (summable_pow_div_factorial_mul_sqrt_doubleFactorial (by positivity)).mul_left Cf
  have hvg : Summable vg :=
    (summable_pow_div_factorial_mul_sqrt_doubleFactorial (by positivity)).mul_left Cg
  have hprod_sum : Summable fun pq : ℕ × ℕ ↦ uf pq.1 * vg pq.2 :=
    huf.mul_of_nonneg hvg (fun _ ↦ by dsimp only [uf]; positivity)
      (fun _ ↦ by dsimp only [vg]; positivity)
  refine hprod_sum.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun pq ↦ ?_
  have hrew : ∫ x : EuclideanSpace ℝ ι,
        ‖(iteratedDeriv pq.1 f 0 / (pq.1.factorial : ℝ) * x i ^ pq.1) *
          (iteratedDeriv pq.2 g 0 / (pq.2.factorial : ℝ) * x j ^ pq.2)‖
        ∂(multivariateGaussian 0 S) =
      (|iteratedDeriv pq.1 f 0| / (pq.1.factorial : ℝ) *
        (|iteratedDeriv pq.2 g 0| / (pq.2.factorial : ℝ))) *
        ∫ x : EuclideanSpace ℝ ι, |x i ^ pq.1 * x j ^ pq.2| ∂(multivariateGaussian 0 S) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul (iteratedDeriv pq.1 f 0 / _ * _) _, abs_mul _ (x i ^ pq.1),
      abs_mul _ (x j ^ pq.2), abs_mul (x i ^ pq.1) (x j ^ pq.2), abs_div, abs_div,
      Nat.abs_cast, Nat.abs_cast]
    ring
  rw [hrew]
  have hbf := hf.bound_max pq.1
  have hbg := hg.bound_max pq.2
  have hm := integral_abs_pow_mul_pow_multivariateGaussian_le hS i j pq.1 pq.2
  calc (|iteratedDeriv pq.1 f 0| / (pq.1.factorial : ℝ) *
          (|iteratedDeriv pq.2 g 0| / (pq.2.factorial : ℝ))) *
          ∫ x : EuclideanSpace ℝ ι, |x i ^ pq.1 * x j ^ pq.2| ∂(multivariateGaussian 0 S)
      ≤ ((Cf * (max Kf 0) ^ pq.1 / (pq.1.factorial : ℝ)) *
          (Cg * (max Kg 0) ^ pq.2 / (pq.2.factorial : ℝ))) *
          ((Real.sqrt (S i i)) ^ pq.1 * Real.sqrt ((2 * pq.1 - 1 : ℕ)‼ : ℝ) *
            ((Real.sqrt (S j j)) ^ pq.2 * Real.sqrt ((2 * pq.2 - 1 : ℕ)‼ : ℝ))) := by gcongr
    _ = uf pq.1 * vg pq.2 := by
        dsimp only [uf, vg, Bf, Bg]
        rw [mul_pow, mul_pow]
        ring

/-- Summability of the signed double moment series
`∑_{p, q} f^(p)(0) g^(q)(0) / (p! q!) E[X_i^p X_j^q]` under `HasDerivativeGrowth`
(Lemma 3.1, lines 341–346). -/
theorem summable_double_taylor_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι)
    {f g : ℝ → ℝ} {Cf Kf Cg Kg : ℝ}
    (hf : HasDerivativeGrowth f Cf Kf) (hg : HasDerivativeGrowth g Cg Kg) :
    Summable fun pq : ℕ × ℕ ↦
      (iteratedDeriv pq.1 f 0 * iteratedDeriv pq.2 g 0 /
        ((pq.1.factorial : ℝ) * (pq.2.factorial : ℝ))) *
        ∫ x : EuclideanSpace ℝ ι, x i ^ pq.1 * x j ^ pq.2 ∂(multivariateGaussian 0 S) := by
  have hnorm := summable_double_taylor_moment_norm hS i j hf hg
  refine hnorm.of_norm_bounded fun pq ↦ ?_
  have hrew : (iteratedDeriv pq.1 f 0 * iteratedDeriv pq.2 g 0 /
        ((pq.1.factorial : ℝ) * (pq.2.factorial : ℝ))) *
        ∫ x : EuclideanSpace ℝ ι, x i ^ pq.1 * x j ^ pq.2 ∂(multivariateGaussian 0 S) =
      ∫ x : EuclideanSpace ℝ ι,
        (iteratedDeriv pq.1 f 0 / (pq.1.factorial : ℝ) * x i ^ pq.1) *
          (iteratedDeriv pq.2 g 0 / (pq.2.factorial : ℝ) * x j ^ pq.2)
        ∂(multivariateGaussian 0 S) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  rw [hrew]
  exact norm_integral_le_integral_norm _

/-- Section 3 mixed moment Taylor expansion (`(\ref{eq:mom})`, lines 332–337):
`E[f(X_i) g(X_j)] = ∑' (p, q), f^(p)(0) g^(q)(0) / (p! q!) E[X_i^p X_j^q]`. -/
theorem integral_mul_eq_tsum_double_taylor_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι)
    {f g : ℝ → ℝ} {Cf Kf Cg Kg : ℝ}
    (hf : HasSmoothTaylor f Cf Kf) (hg : HasSmoothTaylor g Cg Kg) :
    ∫ x : EuclideanSpace ℝ ι, f (x i) * g (x j) ∂(multivariateGaussian 0 S) =
      ∑' pq : ℕ × ℕ, (iteratedDeriv pq.1 f 0 * iteratedDeriv pq.2 g 0 /
        ((pq.1.factorial : ℝ) * (pq.2.factorial : ℝ))) *
        ∫ x : EuclideanSpace ℝ ι, x i ^ pq.1 * x j ^ pq.2 ∂(multivariateGaussian 0 S) := by
  have hF_int : ∀ pq : ℕ × ℕ, Integrable
      (fun x : EuclideanSpace ℝ ι ↦
        (iteratedDeriv pq.1 f 0 / (pq.1.factorial : ℝ) * x i ^ pq.1) *
          (iteratedDeriv pq.2 g 0 / (pq.2.factorial : ℝ) * x j ^ pq.2))
      (multivariateGaussian 0 S) := fun pq ↦ by
    have hpow : Integrable (fun x : EuclideanSpace ℝ ι ↦ x i ^ pq.1 * x j ^ pq.2)
        (multivariateGaussian 0 S) :=
      (memLp_two_pow_eval_multivariateGaussian S i pq.1).integrable_mul
        (memLp_two_pow_eval_multivariateGaussian S j pq.2)
    refine (hpow.const_mul (iteratedDeriv pq.1 f 0 / (pq.1.factorial : ℝ) *
      (iteratedDeriv pq.2 g 0 / (pq.2.factorial : ℝ)))).congr (.of_forall fun x ↦ ?_)
    dsimp only; ring
  have hF_sum := summable_double_taylor_moment_norm hS i j hf.derivativeGrowth hg.derivativeGrowth
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hpoint : (fun x : EuclideanSpace ℝ ι ↦ ∑' pq : ℕ × ℕ,
      (iteratedDeriv pq.1 f 0 / (pq.1.factorial : ℝ) * x i ^ pq.1) *
        (iteratedDeriv pq.2 g 0 / (pq.2.factorial : ℝ) * x j ^ pq.2)) =
      fun x : EuclideanSpace ℝ ι ↦ f (x i) * g (x j) := by
    ext x
    have hsf := hf.summable_abs (x i)
    have hsg := hg.summable_abs (x j)
    have hprod_abs : Summable fun pq : ℕ × ℕ ↦
        |iteratedDeriv pq.1 f 0 / (pq.1.factorial : ℝ) * x i ^ pq.1| *
          |iteratedDeriv pq.2 g 0 / (pq.2.factorial : ℝ) * x j ^ pq.2| :=
      hsf.mul_of_nonneg hsg (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    have hprod_sum : Summable fun pq : ℕ × ℕ ↦
        (iteratedDeriv pq.1 f 0 / (pq.1.factorial : ℝ) * x i ^ pq.1) *
          (iteratedDeriv pq.2 g 0 / (pq.2.factorial : ℝ) * x j ^ pq.2) :=
      hprod_abs.of_norm_bounded fun pq ↦ by rw [Real.norm_eq_abs, abs_mul]
    have hts := (hsf.of_abs).tsum_mul_tsum (hsg.of_abs) hprod_sum
    rw [(hf.hasSum (x i)).tsum_eq, (hg.hasSum (x j)).tsum_eq] at hts
    exact hts.symm
  conv_lhs => rw [← hpoint]
  rw [← hswap]
  refine tsum_congr fun pq ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; ring

/-- Section 3 Equation `(\ref{eq:mom})`:
`τ_{ij} = ∑'_k ∑'_l f_i^(k)(0) f_j^(l)(0) / (k! l!) E[X_i^k X_j^l] - ν_i ν_j`. -/
theorem transformedCovPair_eq_tsum_double_taylor_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι)
    {f g : ℝ → ℝ} {Cf Kf Cg Kg : ℝ}
    (hf : HasSmoothTaylor f Cf Kf) (hg : HasSmoothTaylor g Cg Kg) :
    transformedCovPair S i j f g =
      (∑' k : ℕ, ∑' l : ℕ, (iteratedDeriv k f 0 * iteratedDeriv l g 0 /
        ((k.factorial : ℝ) * (l.factorial : ℝ))) *
        ∫ x : EuclideanSpace ℝ ι, x i ^ k * x j ^ l ∂(multivariateGaussian 0 S)) -
      transformedMean (S i i) f * transformedMean (S j j) g := by
  have hf_l1 : Integrable (fun x : EuclideanSpace ℝ ι ↦ f (x i)) (multivariateGaussian 0 S) :=
    (hf.memLp_two_eval_multivariateGaussian hS i).integrable (by norm_num)
  have hg_l1 : Integrable (fun x : EuclideanSpace ℝ ι ↦ g (x j)) (multivariateGaussian 0 S) :=
    (hg.memLp_two_eval_multivariateGaussian hS j).integrable (by norm_num)
  have hmul := hf.integrable_mul_eval_multivariateGaussian hS i j hg
  have hlaw : HasLaw (fun x : EuclideanSpace ℝ ι ↦ x) (multivariateGaussian 0 S)
      (multivariateGaussian 0 S) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hmean_i : ∫ x : EuclideanSpace ℝ ι, f (x i) ∂(multivariateGaussian 0 S) =
      transformedMean (S i i) f :=
    HasLaw.integral_comp_coord_eq_transformedMean hlaw hS i
      hf.derivativeGrowth.contDiff.continuous.aestronglyMeasurable
  have hmean_j : ∫ x : EuclideanSpace ℝ ι, g (x j) ∂(multivariateGaussian 0 S) =
      transformedMean (S j j) g :=
    HasLaw.integral_comp_coord_eq_transformedMean hlaw hS j
      hg.derivativeGrowth.contDiff.continuous.aestronglyMeasurable
  have hdouble0 := summable_double_taylor_moment hS i j hf.derivativeGrowth hg.derivativeGrowth
  have hmul_int0 := integral_mul_eq_tsum_double_taylor_moment hS i j hf hg
  generalize hterm : (fun (k l : ℕ) ↦
    (iteratedDeriv k f 0 * iteratedDeriv l g 0 /
      ((k.factorial : ℝ) * (l.factorial : ℝ))) *
      ∫ x : EuclideanSpace ℝ ι, x i ^ k * x j ^ l ∂(multivariateGaussian 0 S)) = term
  have hdouble : Summable (fun pq : ℕ × ℕ ↦ term pq.1 pq.2) := by
    rw [← hterm]; exact hdouble0
  have hmul_int : (∫ x : EuclideanSpace ℝ ι, f (x i) * g (x j) ∂(multivariateGaussian 0 S)) =
      ∑' pq : ℕ × ℕ, term pq.1 pq.2 := by
    rw [← hterm]; exact hmul_int0
  have hinner : ∀ k : ℕ, Summable (fun l : ℕ ↦ term k l) := fun k ↦ by
    have hcomp : Summable ((fun pq : ℕ × ℕ ↦ term pq.1 pq.2) ∘ fun l : ℕ ↦ (k, l)) :=
      hdouble.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).2
    exact hcomp
  have htsum_eq : (∑' pq : ℕ × ℕ, term pq.1 pq.2) = ∑' k : ℕ, ∑' l : ℕ, term k l :=
    hdouble.tsum_prod' hinner
  rw [transformedCovPair_def]
  calc cov[fun x : EuclideanSpace ℝ ι ↦ f (x i), fun x : EuclideanSpace ℝ ι ↦ g (x j);
        multivariateGaussian 0 S]
      = (∫ x : EuclideanSpace ℝ ι, f (x i) * g (x j) ∂(multivariateGaussian 0 S)) -
          (∫ x : EuclideanSpace ℝ ι, f (x i) ∂(multivariateGaussian 0 S)) *
            (∫ x : EuclideanSpace ℝ ι, g (x j) ∂(multivariateGaussian 0 S)) :=
        covariance_eq_sub_of_integrable hf_l1 hg_l1 hmul
    _ = (∑' pq : ℕ × ℕ, term pq.1 pq.2) -
          transformedMean (S i i) f * transformedMean (S j j) g :=
        congrArg₂ (· - ·) hmul_int (congrArg₂ (· * ·) hmean_i hmean_j)
    _ = (∑' k : ℕ, ∑' l : ℕ, term k l) -
          transformedMean (S i i) f * transformedMean (S j j) g := by
        rw [htsum_eq]
    _ = _ := by
        rw [← hterm]

/-- Diagonal second central moment formula (Section 3, lines 316–322):
`τ_{ii} = (∑'_k ∑'_l f^(k)(0) f^(l)(0) / (k! l!) E[X_i^{k+l}]) - ν_i^2`, with even `(k + l)`
simplification
`∑'_k ∑'_{l, k+l even} f^(k)(0) f^(l)(0) (k+l-1)‼ / (k! l!) σ_{ii}^{(k+l)/2} - ν_i^2`. -/
theorem transformedCovPair_self_eq_tsum_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι)
    {f : ℝ → ℝ} {C K : ℝ} (hf : HasSmoothTaylor f C K) :
    transformedCovPair S i i f f =
      (∑' k : ℕ, ∑' l : ℕ,
        if Even (k + l) then
          iteratedDeriv k f 0 * iteratedDeriv l f 0 * ((k + l - 1 : ℕ)‼ : ℝ) /
            ((k.factorial : ℝ) * (l.factorial : ℝ)) * S i i ^ ((k + l) / 2)
        else 0) -
      transformedMean (S i i) f ^ 2 := by
  rw [transformedCovPair_eq_tsum_double_taylor_sub hS i i hf hf, sq]
  congr 1
  refine tsum_congr fun k ↦ tsum_congr fun l ↦ ?_
  have hpow : (fun x : EuclideanSpace ℝ ι ↦ x i ^ k * x i ^ l) =
      fun x : EuclideanSpace ℝ ι ↦ x i ^ (k + l) := by
    ext x; rw [pow_add]
  rw [hpow, integral_eval_pow_multivariateGaussian hS i (k + l)]
  split_ifs with hev
  · ring
  · ring

end Papers.arxiv_2407_00240
