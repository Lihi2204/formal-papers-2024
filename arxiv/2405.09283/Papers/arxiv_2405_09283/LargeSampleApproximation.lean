module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Berggren, "Bounds and
   Approximations for the Distribution of a Sum of Lognormal Random Variables", arXiv:2405.09283
   (v1), https://arxiv.org/abs/2405.09283. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import Papers.arxiv_2405_09283.CdfBound
public import Papers.arxiv_2405_09283.ShiftedLogNormalProduct
public import Papers.arxiv_2405_09283.TangentialMean

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Independence.InfinitePi

/-!
# Large-$N$ CLT Approximation, Gauss–Hermite Quadrature, and Farley's Bound (`arXiv:2405.09283`)

This module formalizes the large-$N$ central limit theorem approximation, Gauss–Hermite quadrature
representation, and fixed-threshold large-$N$ left-tail behavior from Section III.C, Farley's
lower bound on the complementary cumulative distribution function of a sum of independent lognormal
random variables from Section IV.B, and the fixed-$N$, $\delta \to \infty$ asymptotics and
non-lower-bound / non-convergence properties of the CLT approximation from Section IV.C of Fredrik
Berggren, *Bounds and Approximations for the Distribution of a Sum of Lognormal Random Variables*
(`arXiv:2405.09283v1`), under standard Lean axioms.

## Main declarations

* `geomShiftedLogNormal`, `geomShiftedLogNormalMeasure`: geometric-mean shifted lognormal random
  variable $\tilde{Z}_N = Z_N^{1/N}$ and its independent law, with `geomShiftedLogNormal_pos`,
  `geomShiftedLogNormal_eq_tangentialMean_add`, `log_geomShiftedLogNormal_eq_sum`,
  `cdf_prodShiftedLogNormal_pow_eq_cdf_geomShiftedLogNormal`, and
  `cdf_prodShiftedLogNormalMeasure_pow_eq_cdf_geomShiftedLogNormalMeasure`.
* `tildeMu`, `tildeVarUnit`, `tildeSigmaSq`: single-summand log-mean $\tilde{\mu}$, unit
  log-variance, and $N$-sample variance $\tilde{\sigma}^2$ of $\ln(\delta + e^X)$ under
  `gaussianReal m v`, with `memLp_log_add_exp_gaussianReal`, `tildeVarUnit_eq_variance`,
  `tildeVarUnit_pos`, and `log_lt_tildeMu`.
* `tendstoInDistribution_standardized_log_geomShiftedLogNormal`,
  `tendsto_cdf_standardized_log_geomShiftedLogNormal`, `largeNCdfApprox`, `cltScaleGamma`,
  `tendsto_cdf_prodShiftedLogNormalMeasure_cltScale`,
  `tendsto_cdf_sub_largeNCdfApprox_cltScale`, `tendsto_largeNCdfApprox_fixed_gamma`,
  `tendsto_cdf_prodShiftedLogNormalMeasure_fixed_gamma`: Lindeberg–Lévy CLT for $\ln \tilde{Z}_N$,
  CLT-scale consistency, and fixed-$\gamma, \delta > 0$, $N \to \infty$ left-tail behavior
  complementing `tendsto_cdf_sub_largeNCdfApprox_cltScale`.
* `gaussHermiteNode`, `gaussHermiteWeight`, `gaussHermiteTildeMu`, `gaussHermiteTildeSigmaSq`:
  Gauss–Hermite quadrature nodes, weights, and moment approximations of order $M$, with
  `gaussHermiteWeight_pos`, `sum_gaussHermiteWeight`, `integral_gaussianReal_eq_hermite_weight`,
  `gaussHermite_exact_of_natDegree_lt`, `gaussHermiteTildeMu_zero`, and
  `gaussHermiteTildeSigmaSq_zero`.
* `sum_exp_le_subset_iInter`, `farley_cdf_upper_bound_measure`, `farley_ccdf_lower_bound_measure`,
  `farley_cdf_upper_bound_indep`, `farley_ccdf_lower_bound_indep`, `farley_ccdf_lower_bound_iid`:
  Farley's lower bound on the CCDF of a sum of independent lognormal random variables.
* `largeNDeltaLimitCdf`, `tendsto_mul_tildeMu_sub_log_atTop`, `tendsto_sq_mul_tildeVarUnit_atTop`,
  `tendsto_sq_mul_tildeSigmaSq_atTop`, `tendsto_largeNCdfApprox_atTop_delta`,
  `tendsto_ccdf_largeNCdfApprox_atTop_delta`, `not_tendsto_largeNCdfApprox_sumCdf_of_nonpos`,
  `exists_pos_gamma_not_tendsto_ccdf_largeNCdfApprox`, `largeNDeltaLimitCdf_one_at_mean`,
  `pow_le_cdf_sumLogNormalMeasure`, `exists_pos_delta_ccdf_one_lt_ccdf_largeNCdfApprox`,
  `exists_pos_ccdf_lt_ccdf_largeNCdfApprox`: fixed-$N$, $\delta \to \infty$ asymptotics of the CLT
  moments and normal approximation, non-convergence to the exact sum CDF/CCDF, and witnesses that
  the CLT CCDF approximation is not a lower bound on the true CCDF.

## Source correspondence

`Bounds_and_approximations_on_the_sum_of_lognormal_RVs.tex`
(`arXiv:2405.09283v1`):
* Section III.C, lines 340–358 ($\tilde{Z}_N = Z_N^{1/N}$, CLT moments, Gauss–Hermite Eqs.
  (56)–(62), `\label{eq:gh1}`, `\label{eq:gh2}`, `\label{eq:appro}`, together with CLT-scale
  consistency and fixed-$\gamma, \delta > 0$, $N \to \infty$ left-tail behavior).
* Section IV.B, lines 373–377 (Farley's CCDF lower bound Eq. (63), `\label{eq:farley}`).
* Section IV.C, lines 411–412 and Fig. 8 (`approx_v2.eps`, line 436: fixed-$N$, $\delta \to \infty$
  limit of `\label{eq:appro}`, non-convergence to the sum CCDF, and non-lower-bound witnesses).

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Polynomial Topology

namespace Papers.arxiv_2405_09283

/-! ### Geometric-mean shifted lognormal random variable and CDF equivalence -/

/-- Geometric-mean shifted lognormal random variable `(prodShiftedLogNormal n δ X ω) ^ (n⁻¹)`. -/
def geomShiftedLogNormal {Ω : Type*} (n : ℕ) (δ : ℝ) (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (prodShiftedLogNormal n δ X ω) ^ ((n : ℝ)⁻¹)

/-- Defining formula for `geomShiftedLogNormal`. -/
theorem geomShiftedLogNormal_def {Ω : Type*} (n : ℕ) (δ : ℝ) (X : Fin n → Ω → ℝ) (ω : Ω) :
    geomShiftedLogNormal n δ X ω = (prodShiftedLogNormal n δ X ω) ^ ((n : ℝ)⁻¹) := by
  rw [geomShiftedLogNormal]

/-- For `0 ≤ δ`, the product `prodShiftedLogNormal n δ X ω` is strictly positive for all `n`. -/
theorem prodShiftedLogNormal_pos {Ω : Type*} (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (X : Fin n → Ω → ℝ) (ω : Ω) : 0 < prodShiftedLogNormal n δ X ω := by
  rw [prodShiftedLogNormal_def]
  exact Finset.prod_pos fun i _ ↦ add_pos_of_nonneg_of_pos hδ (Real.exp_pos (X i ω))

/-- For `0 ≤ δ`, the geometric-mean shifted lognormal random variable is strictly positive. -/
theorem geomShiftedLogNormal_pos {Ω : Type*} (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (X : Fin n → Ω → ℝ) (ω : Ω) : 0 < geomShiftedLogNormal n δ X ω := by
  rw [geomShiftedLogNormal_def]; exact Real.rpow_pos_of_pos (prodShiftedLogNormal_pos n hδ X ω) _

/-- `geomShiftedLogNormal n δ X ω` equals the tangential mean of `i ↦ exp (X i ω)` plus `δ`. -/
theorem geomShiftedLogNormal_eq_tangentialMean_add {Ω : Type*} (n : ℕ) (δ : ℝ)
    (X : Fin n → Ω → ℝ) (ω : Ω) :
    geomShiftedLogNormal n δ X ω = tangentialMean (fun i ↦ Real.exp (X i ω)) δ + δ := by
  rw [geomShiftedLogNormal_def, prodShiftedLogNormal_def, tangentialMean_def, sub_add_cancel]

/-- For `0 ≤ δ`, the logarithm of `geomShiftedLogNormal n δ X ω` equals the average
`(1 / n) * ∑ i, log (δ + exp (X i ω))`. -/
theorem log_geomShiftedLogNormal_eq_sum {Ω : Type*} (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (X : Fin n → Ω → ℝ) (ω : Ω) :
    Real.log (geomShiftedLogNormal n δ X ω) =
      (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (δ + Real.exp (X i ω)) := by
  rw [geomShiftedLogNormal_def, Real.log_rpow (prodShiftedLogNormal_pos n hδ X ω),
    prodShiftedLogNormal_def,
    Real.log_prod fun i _ ↦ (add_pos_of_nonneg_of_pos hδ (Real.exp_pos (X i ω))).ne', one_div]

/-- Law of the geometric-mean shifted lognormal random variable `(∏ i, Y_i) ^ (1 / n)` for `n`
independent shifted lognormal factors with parameters `(m i, v i, δ)`. -/
def geomShiftedLogNormalMeasure (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0) (δ : ℝ) : Measure ℝ :=
  (prodShiftedLogNormalMeasure n m v δ).map (fun z : ℝ ↦ z ^ ((n : ℝ)⁻¹))

/-- Defining pushforward formula for `geomShiftedLogNormalMeasure`. -/
theorem geomShiftedLogNormalMeasure_def (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0) (δ : ℝ) :
    geomShiftedLogNormalMeasure n m v δ =
      (prodShiftedLogNormalMeasure n m v δ).map (fun z : ℝ ↦ z ^ ((n : ℝ)⁻¹)) := by
  rw [geomShiftedLogNormalMeasure]

/-- `geomShiftedLogNormalMeasure n m v δ` is a probability measure. -/
instance isProbabilityMeasure_geomShiftedLogNormalMeasure
    (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0) (δ : ℝ) :
    IsProbabilityMeasure (geomShiftedLogNormalMeasure n m v δ) := by
  rw [geomShiftedLogNormalMeasure_def]; infer_instance

/-- When `X : Fin n → Ω → ℝ` are independent with `X i ∼ gaussianReal (m i) (v i)`,
`geomShiftedLogNormal n δ X` has law `geomShiftedLogNormalMeasure n m v δ`. -/
theorem hasLaw_geomShiftedLogNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {m : Fin n → ℝ} {v : Fin n → ℝ≥0} {δ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    HasLaw (geomShiftedLogNormal n δ X) (geomShiftedLogNormalMeasure n m v δ) P := by
  rw [show geomShiftedLogNormal n δ X =
      (fun z : ℝ ↦ z ^ ((n : ℝ)⁻¹)) ∘ prodShiftedLogNormal n δ X from
    funext (geomShiftedLogNormal_def n δ X), geomShiftedLogNormalMeasure_def]
  exact (hasLaw_map (by fun_prop : Measurable fun z : ℝ ↦ z ^ ((n : ℝ)⁻¹)).aemeasurable).comp
    (hasLaw_prodShiftedLogNormal hindep hX)

private lemma le_pow_iff_rpow_inv_le {n : ℕ} (hn : 0 < n) {z u : ℝ} (hz : 0 < z) (hu : 0 ≤ u) :
    z ≤ u ^ n ↔ z ^ ((n : ℝ)⁻¹) ≤ u := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Real.pow_rpow_inv_natCast hu hn.ne'] using
      Real.rpow_le_rpow hz.le h (inv_nonneg.mpr (Nat.cast_nonneg n))
  · have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hz.le _) h n
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hz.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one] at hpow

/-- Exact CDF identity between `prodShiftedLogNormal n δ X` at `(γ / n + δ) ^ n` and
`geomShiftedLogNormal n δ X` at `γ / n + δ` for any almost-everywhere measurable family `X`. -/
theorem cdf_prodShiftedLogNormal_pow_eq_cdf_geomShiftedLogNormal
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    cdf (P.map (prodShiftedLogNormal n δ X)) ((γ / n + δ) ^ n) =
      cdf (P.map (geomShiftedLogNormal n δ X)) (γ / n + δ) := by
  have hprod_m : AEMeasurable (prodShiftedLogNormal n δ X) P := by
    rw [funext (prodShiftedLogNormal_def n δ X)]
    exact Finset.univ.aemeasurable_fun_prod fun i _ ↦
      (measurable_const.add measurable_exp).comp_aemeasurable (hX i)
  have hgeom_m : AEMeasurable (geomShiftedLogNormal n δ X) P := by
    rw [show geomShiftedLogNormal n δ X =
        (fun z : ℝ ↦ z ^ ((n : ℝ)⁻¹)) ∘ prodShiftedLogNormal n δ X from
      funext (geomShiftedLogNormal_def n δ X)]
    exact (by fun_prop : Measurable fun z : ℝ ↦ z ^ ((n : ℝ)⁻¹)).comp_aemeasurable hprod_m
  rw [Measure.cdf_map P _ hprod_m, Measure.cdf_map P _ hgeom_m]
  congr 1; ext ω; simp only [mem_preimage, mem_Iic, geomShiftedLogNormal_def]
  exact le_pow_iff_rpow_inv_le hn (prodShiftedLogNormal_pos n hδ X ω)
    (add_nonneg (div_nonneg hγ (Nat.cast_nonneg n)) hδ)

/-- Measure-level CDF identity between `prodShiftedLogNormalMeasure` at `(γ / n + δ) ^ n` and
`geomShiftedLogNormalMeasure` at `γ / n + δ`. -/
theorem cdf_prodShiftedLogNormalMeasure_pow_eq_cdf_geomShiftedLogNormalMeasure
    {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ) (v : Fin n → ℝ≥0)
    {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) :
    cdf (prodShiftedLogNormalMeasure n m v δ) ((γ / n + δ) ^ n) =
      cdf (geomShiftedLogNormalMeasure n m v δ) (γ / n + δ) := by
  rw [geomShiftedLogNormalMeasure_def,
    Measure.cdf_map _ _ (by fun_prop : Measurable fun z : ℝ ↦ z ^ ((n : ℝ)⁻¹)).aemeasurable,
    cdf_eq_real]
  refine measureReal_congr ?_
  filter_upwards [ae_gt_prodShiftedLogNormalMeasure hn m v hδ] with z hz
  exact le_pow_iff_rpow_inv_le hn ((pow_nonneg hδ n).trans_lt hz)
    (add_nonneg (div_nonneg hγ (Nat.cast_nonneg n)) hδ)

/-! ### Log-shifted lognormal moments and Lindeberg–Lévy central limit theorem -/

/-- Expectation `∫ x, log (δ + exp x) ∂gaussianReal m v` of a log-shifted lognormal summand. -/
def tildeMu (m : ℝ) (v : ℝ≥0) (δ : ℝ) : ℝ :=
  ∫ x : ℝ, Real.log (δ + Real.exp x) ∂gaussianReal m v

/-- Defining integral formula for `tildeMu`. -/
theorem tildeMu_def (m : ℝ) (v : ℝ≥0) (δ : ℝ) :
    tildeMu m v δ = ∫ x : ℝ, Real.log (δ + Real.exp x) ∂gaussianReal m v := by rw [tildeMu]

/-- For nonzero Gaussian variance `v ≠ 0`, `tildeMu m v δ` equals the Lebesgue integral against
`gaussianPDFReal m v`. -/
theorem tildeMu_eq_integral_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (δ : ℝ) :
    tildeMu m v δ = ∫ x : ℝ, Real.log (δ + Real.exp x) * gaussianPDFReal m v x := by
  rw [tildeMu_def, integral_gaussianReal_eq_integral_smul hv]; simp_rw [smul_eq_mul, mul_comm]

/-- Pushforward representation `tildeMu m v δ = ∫ y, log y ∂shiftedLogNormalMeasure m v δ`. -/
theorem tildeMu_eq_integral_shiftedLogNormalMeasure (m : ℝ) (v : ℝ≥0) (δ : ℝ) :
    tildeMu m v δ = ∫ y : ℝ, Real.log y ∂shiftedLogNormalMeasure m v δ := by
  rw [tildeMu_def, shiftedLogNormalMeasure_eq_map_exp,
    integral_map (by fun_prop) measurable_log.aestronglyMeasurable]

/-- At shift `δ = 0`, `tildeMu m v 0` reduces to the Gaussian mean `m`. -/
@[simp]
theorem tildeMu_zero (m : ℝ) (v : ℝ≥0) : tildeMu m v 0 = m := by
  rw [tildeMu_def]; simp_rw [zero_add, Real.log_exp]; exact integral_id_gaussianReal

private lemma abs_log_add_exp_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |Real.log (δ + Real.exp x)| ≤ (|Real.log δ| + |Real.log (δ + 1)|) + |x| := by
  have hpos : 0 < δ + Real.exp x := add_pos hδ (Real.exp_pos x)
  have hlow : Real.log δ ≤ Real.log (δ + Real.exp x) :=
    Real.log_le_log hδ (lt_add_of_pos_right δ (Real.exp_pos x)).le
  have hup : Real.log (δ + Real.exp x) ≤ Real.log (δ + 1) + |x| := by
    have harg : δ + Real.exp x ≤ (δ + 1) * Real.exp |x| := by
      nlinarith [Real.one_le_exp (abs_nonneg x), Real.exp_le_exp.mpr (le_abs_self x)]
    exact (Real.log_le_log hpos harg).trans_eq <| by
      rw [Real.log_mul (by linarith) (Real.exp_pos |x|).ne', Real.log_exp]
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le (Real.log δ), abs_nonneg (Real.log (δ + 1)), abs_nonneg x],
    by linarith [le_abs_self (Real.log (δ + 1)), abs_nonneg (Real.log δ)]⟩

/-- For `0 ≤ δ` and every finite exponent `p : ℝ≥0`, `x ↦ log (δ + exp x)` belongs to
`L^p(gaussianReal m v)`. -/
theorem memLp_log_add_exp_gaussianReal (m : ℝ) (v : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) (p : ℝ≥0) :
    MemLp (fun x : ℝ ↦ Real.log (δ + Real.exp x)) p (gaussianReal m v) := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · rw [show (fun x : ℝ ↦ Real.log ((0 : ℝ) + Real.exp x)) = id from funext fun x ↦ by simp]
    exact memLp_id_gaussianReal p
  · refine ((memLp_const (|Real.log δ| + |Real.log (δ + 1)|)).add
      (memLp_id_gaussianReal p).abs).mono'
      (measurable_log.comp (measurable_const.add measurable_exp)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]; exact abs_log_add_exp_le hδ_pos x

/-- For `0 ≤ δ`, `x ↦ log (δ + exp x)` is square-integrable under `gaussianReal m v`. -/
theorem memLp_two_log_add_exp_gaussianReal (m : ℝ) (v : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) :
    MemLp (fun x : ℝ ↦ Real.log (δ + Real.exp x)) 2 (gaussianReal m v) :=
  memLp_log_add_exp_gaussianReal m v hδ 2

/-- For `0 < δ`, the log-shifted expectation `tildeMu m v δ` is strictly greater than `log δ`. -/
theorem log_lt_tildeMu (m : ℝ) (v : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    Real.log δ < tildeMu m v δ := by
  have hint1 : Integrable (fun x : ℝ ↦ Real.log (δ + Real.exp x)) (gaussianReal m v) :=
    (memLp_two_log_add_exp_gaussianReal m v hδ.le).integrable one_le_two
  have hpt : ∀ x : ℝ, 0 < Real.log (δ + Real.exp x) - Real.log δ := fun x ↦
    sub_pos.mpr (Real.log_lt_log hδ (lt_add_of_pos_right δ (Real.exp_pos x)))
  have hsupp : Function.support (fun x : ℝ ↦ Real.log (δ + Real.exp x) - Real.log δ) = univ :=
    eq_univ_of_forall fun x ↦ (hpt x).ne'
  have hpos : 0 < ∫ x : ℝ, (Real.log (δ + Real.exp x) - Real.log δ) ∂gaussianReal m v := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hpt x).le) (hint1.sub (integrable_const _)),
      hsupp]; simp
  rw [integral_sub hint1 (integrable_const _), integral_const, probReal_univ, one_smul,
    ← tildeMu_def] at hpos
  linarith

/-- Single-summand variance `(∫ x, (log (δ + exp x)) ^ 2 ∂gaussianReal m v) - (tildeMu m v δ) ^ 2`
of `log (δ + exp X)` under `gaussianReal m v`. -/
def tildeVarUnit (m : ℝ) (v : ℝ≥0) (δ : ℝ) : ℝ :=
  (∫ x : ℝ, (Real.log (δ + Real.exp x)) ^ 2 ∂gaussianReal m v) - (tildeMu m v δ) ^ 2

/-- Defining formula for `tildeVarUnit`. -/
theorem tildeVarUnit_def (m : ℝ) (v : ℝ≥0) (δ : ℝ) :
    tildeVarUnit m v δ =
      (∫ x : ℝ, (Real.log (δ + Real.exp x)) ^ 2 ∂gaussianReal m v) - (tildeMu m v δ) ^ 2 := by
  rw [tildeVarUnit]

/-- Variance `(tildeVarUnit m v δ) / n` of the `n`-sample average `log (geomShiftedLogNormal)`. -/
def tildeSigmaSq (n : ℕ) (m : ℝ) (v : ℝ≥0) (δ : ℝ) : ℝ := tildeVarUnit m v δ / n

/-- Defining formula for `tildeSigmaSq`. -/
theorem tildeSigmaSq_def (n : ℕ) (m : ℝ) (v : ℝ≥0) (δ : ℝ) :
    tildeSigmaSq n m v δ = tildeVarUnit m v δ / n := by rw [tildeSigmaSq]

/-- For `0 ≤ δ`, `tildeVarUnit m v δ` equals `Var[fun x ↦ log (δ + exp x); gaussianReal m v]`. -/
theorem tildeVarUnit_eq_variance (m : ℝ) (v : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) :
    tildeVarUnit m v δ = Var[fun x : ℝ ↦ Real.log (δ + Real.exp x); gaussianReal m v] := by
  rw [variance_eq_sub (memLp_two_log_add_exp_gaussianReal m v hδ), tildeVarUnit_def, tildeMu_def]
  rfl

/-- At shift `δ = 0`, `tildeVarUnit m v 0` reduces to the Gaussian variance `v`. -/
@[simp]
theorem tildeVarUnit_zero (m : ℝ) (v : ℝ≥0) : tildeVarUnit m v 0 = v := by
  rw [tildeVarUnit_eq_variance m v le_rfl]; simp_rw [zero_add, Real.log_exp]
  exact variance_fun_id_gaussianReal

/-- At shift `δ = 0`, `tildeSigmaSq n m v 0` reduces to `v / n`. -/
@[simp]
theorem tildeSigmaSq_zero (n : ℕ) (m : ℝ) (v : ℝ≥0) : tildeSigmaSq n m v 0 = (v : ℝ) / n := by
  rw [tildeSigmaSq_def, tildeVarUnit_zero]

/-- For `0 ≤ δ`, `tildeVarUnit m v δ` is nonnegative. -/
theorem tildeVarUnit_nonneg (m : ℝ) (v : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ tildeVarUnit m v δ := by
  rw [tildeVarUnit_eq_variance m v hδ]; exact variance_nonneg _ _

/-- For `0 ≤ δ`, `tildeSigmaSq n m v δ` is nonnegative. -/
theorem tildeSigmaSq_nonneg (n : ℕ) (m : ℝ) (v : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ tildeSigmaSq n m v δ := by
  rw [tildeSigmaSq_def]; exact div_nonneg (tildeVarUnit_nonneg m v hδ) (Nat.cast_nonneg n)

private lemma measure_pos_of_compl_null {μ : Measure ℝ} {s : Set ℝ}
    (hc : μ sᶜ = 0) (hu : μ univ ≠ 0) : 0 < μ s := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ hu (nonpos_iff_eq_zero.mp ?_)
  simpa only [union_compl_self, h0, hc, add_zero] using measure_union_le (μ := μ) s sᶜ

/-- For nonzero Gaussian variance `v ≠ 0` and `0 ≤ δ`, `tildeVarUnit m v δ` is strictly
positive. -/
theorem tildeVarUnit_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 < tildeVarUnit m v δ := by
  have _ : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  let f : ℝ → ℝ := fun x ↦ Real.log (δ + Real.exp x)
  have hf : StrictMono f := fun x y hxy ↦ Real.log_lt_log
    (add_pos_of_nonneg_of_pos hδ (Real.exp_pos x)) (by linarith [Real.exp_lt_exp.mpr hxy])
  have hmem : MemLp f 2 (gaussianReal m v) := memLp_two_log_add_exp_gaussianReal m v hδ
  rw [tildeVarUnit_eq_variance m v hδ, variance_eq_integral hmem.aemeasurable]
  set c : ℝ := ∫ x, f x ∂gaussianReal m v
  have hint_sq : Integrable (fun x ↦ (f x - c) ^ 2) (gaussianReal m v) :=
    (hmem.sub (memLp_const c)).integrable_sq
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq]
  refine measure_pos_of_compl_null ?_ (by simp)
  have hsub : (Function.support fun x ↦ (f x - c) ^ 2)ᶜ ⊆ {x : ℝ | f x = c} := fun x hx ↦ by
    change f x = c
    simpa only [mem_compl_iff, Function.mem_support, not_not, sq_eq_zero_iff,
      sub_eq_zero] using hx
  have hsing : {x : ℝ | f x = c}.Subsingleton := fun x hx y hy ↦ hf.injective (hx.trans hy.symm)
  exact measure_mono_null hsub (hsing.finite.measure_zero _)

/-- For `0 < n`, `v ≠ 0`, and `0 ≤ δ`, `tildeSigmaSq n m v δ` is strictly positive. -/
theorem tildeSigmaSq_pos {n : ℕ} (hn : 0 < n) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ) : 0 < tildeSigmaSq n m v δ := by
  rw [tildeSigmaSq_def]; exact div_pos (tildeVarUnit_pos m hv hδ) (Nat.cast_pos.mpr hn)

private lemma standardized_sum_eq_sum_range {Ω : Type*} (N : ℕ) (m : ℝ) (v : ℝ≥0) (δ : ℝ)
    (hv : v ≠ 0) (hδ : 0 ≤ δ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    (((1 / ((N + 1 : ℕ) : ℝ)) * ∑ i : Fin (N + 1), Real.log (δ + Real.exp (X i ω))) -
        tildeMu m v δ) / √(tildeSigmaSq (N + 1) m v δ) =
      ∑ j ∈ Finset.range (N + 1), (√((N : ℝ) + 1))⁻¹ *
        ((Real.log (δ + Real.exp (X j ω)) - tildeMu m v δ) / √(tildeVarUnit m v δ)) := by
  have hn_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := Nat.cast_succ N
  have hσ_pos : 0 < √(tildeVarUnit m v δ) := Real.sqrt_pos.mpr (tildeVarUnit_pos m hv hδ)
  have hsqrt_n : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.mpr hn_pos
  have hmean : tildeMu m v δ =
      (1 / ((N + 1 : ℕ) : ℝ)) * ∑ _ : Fin (N + 1), tildeMu m v δ := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div,
      inv_mul_cancel_left₀ (hcast ▸ hn_pos.ne')]
  rw [tildeSigmaSq_def, Real.sqrt_div (tildeVarUnit_nonneg m v hδ), ← Fin.sum_univ_eq_sum_range]
  conv_lhs => rw [hmean, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [hcast]
  have hcoef : ∀ S : ℝ,
      ((1 / ((N : ℝ) + 1)) * S) / (√(tildeVarUnit m v δ) / √((N : ℝ) + 1)) =
        (√((N : ℝ) + 1))⁻¹ * (S / √(tildeVarUnit m v δ)) := fun S ↦ by
    field_simp [hσ_pos.ne', hsqrt_n.ne', hn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring
  rw [hcoef, Finset.sum_div, Finset.mul_sum]

/-- **Central limit theorem in distribution for `log (geomShiftedLogNormal)`.** For an i.i.d.
Gaussian sequence `X : ℕ → Ω → ℝ` with `X i ∼ gaussianReal m v` (`v ≠ 0`, `0 ≤ δ`), the
standardized log-averages converge in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_standardized_log_geomShiftedLogNormal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal m v) P) :
    TendstoInDistribution
      (fun N ω ↦
        (((1 / ((N + 1 : ℕ) : ℝ)) * ∑ i : Fin (N + 1), Real.log (δ + Real.exp (X i ω))) -
          tildeMu m v δ) / √(tildeSigmaSq (N + 1) m v δ))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  let φ : ℝ → ℝ := fun x ↦ (Real.log (δ + Real.exp x) - tildeMu m v δ) / √(tildeVarUnit m v δ)
  have hφ_meas : Measurable φ :=
    ((measurable_log.comp (measurable_const.add measurable_exp)).sub measurable_const).div_const _
  let U : ℕ → Ω → ℝ := fun j ω ↦ φ (X j ω)
  have hU_indep : iIndepFun U P := hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hU_ident : ∀ j, IdentDistrib (U j) (U 0) P P := fun j ↦
    (IdentDistrib.mk (hX j).aemeasurable (hX 0).aemeasurable
      ((hX j).map_eq.trans (hX 0).map_eq.symm)).comp hφ_meas
  have hU0_mean : ∫ ω, U 0 ω ∂P = 0 := by
    change ∫ ω, φ (X 0 ω) ∂P = 0
    rw [← integral_map (hX 0).aemeasurable hφ_meas.aestronglyMeasurable, (hX 0).map_eq]
    dsimp only [φ]
    rw [integral_div, integral_sub
      ((memLp_two_log_add_exp_gaussianReal m v hδ).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul, ← tildeMu_def, sub_self, zero_div]
  have hU0_sq : ∫ ω, U 0 ω ^ 2 ∂P = 1 := by
    change ∫ ω, (fun x ↦ φ x ^ 2) (X 0 ω) ∂P = 1
    rw [← integral_map (hX 0).aemeasurable (hφ_meas.pow_const 2).aestronglyMeasurable,
      (hX 0).map_eq]
    dsimp only [φ]; simp_rw [div_pow, integral_div]
    have hvar : ∫ x, (Real.log (δ + Real.exp x) - tildeMu m v δ) ^ 2 ∂gaussianReal m v =
        tildeVarUnit m v δ := by
      rw [tildeVarUnit_eq_variance m v hδ,
        variance_eq_integral (memLp_two_log_add_exp_gaussianReal m v hδ).aemeasurable,
        tildeMu_def]
    rw [hvar, Real.sq_sqrt (tildeVarUnit_nonneg m v hδ), div_self (tildeVarUnit_pos m hv hδ).ne']
  let c : ℕ → ℕ → ℝ := fun N _ ↦ (√((N : ℝ) + 1))⁻¹
  have hc_sq : Tendsto (fun N ↦ ∑ j ∈ Finset.range (N + 1), c N j ^ 2)
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr fun N ↦ ?_
    have hpos : 0 < (N : ℝ) + 1 := by positivity
    simp only [c, Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt hpos.le, NNReal.coe_one, Nat.cast_succ, mul_inv_cancel₀ hpos.ne']
  have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ j < N + 1, |c N j| ≤ ε := fun ε hε ↦ by
    have hlim : Tendsto (fun N : ℕ ↦ (√((N : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp <| Real.tendsto_sqrt_atTop.comp <|
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    filter_upwards [(tendsto_order.mp hlim).2 ε hε] with N hN _ _
    exact (abs_of_nonneg (by positivity)).trans_le hN.le
  have hclt := tendstoInDistribution_sum_mul_of_identDistrib hU0_mean hU0_sq hU_indep hU_ident
    hc_sq hc_max ⟨aemeasurable_id, Measure.map_id⟩
  rwa [show (fun N ω ↦ ∑ j ∈ Finset.range (N + 1), c N j * U j ω) = fun N ω ↦
      (((1 / ((N + 1 : ℕ) : ℝ)) * ∑ i : Fin (N + 1), Real.log (δ + Real.exp (X i ω))) -
        tildeMu m v δ) / √(tildeSigmaSq (N + 1) m v δ) from
    funext fun N ↦ funext fun ω ↦ (standardized_sum_eq_sum_range N m v δ hv hδ X ω).symm] at hclt

/-- **Pointwise CDF convergence in the central limit theorem for `log (geomShiftedLogNormal)`.**
For an i.i.d. sequence `X i ∼ gaussianReal m v` (`v ≠ 0`, `0 ≤ δ`) and every `z : ℝ`, the
standardized CDF converges to `1 - gaussianQ z`. -/
theorem tendsto_cdf_standardized_log_geomShiftedLogNormal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal m v) P) (z : ℝ) :
    Tendsto
      (fun N : ℕ ↦ P.real {ω |
        (((1 / ((N + 1 : ℕ) : ℝ)) * ∑ i : Fin (N + 1), Real.log (δ + Real.exp (X i ω))) -
          tildeMu m v δ) / √(tildeSigmaSq (N + 1) m v δ) ≤ z})
      atTop (𝓝 (1 - gaussianQ z)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have _ : NullSingletonClass ((gaussianReal 0 1).map (id : ℝ → ℝ)) := by
    rw [Measure.map_id]; exact nullSingletonClass_gaussianReal one_ne_zero
  have hdist := tendstoInDistribution_standardized_log_geomShiftedLogNormal hv hδ hindep hX
  have hcdf := hdist.tendsto_cdf z
  rw [Measure.map_id, ← sub_sub_cancel 1 (cdf (gaussianReal 0 1) z),
    ← gaussianQ_eq_one_sub_cdf] at hcdf
  exact hcdf.congr fun N ↦ Measure.cdf_map P _ (hdist.forall_aemeasurable N) z

/-- Normal tail approximation `1 - gaussianQ ((log (γ / n + δ) - tildeMu m v δ) /
√(tildeSigmaSq n m v δ))` to `cdf (prodShiftedLogNormalMeasure n _ _ δ) ((γ / n + δ) ^ n)`. -/
def largeNCdfApprox (n : ℕ) (m : ℝ) (v : ℝ≥0) (δ γ : ℝ) : ℝ :=
  1 - gaussianQ ((Real.log (γ / n + δ) - tildeMu m v δ) / √(tildeSigmaSq n m v δ))

/-- Defining formula for `largeNCdfApprox`. -/
theorem largeNCdfApprox_def (n : ℕ) (m : ℝ) (v : ℝ≥0) (δ γ : ℝ) :
    largeNCdfApprox n m v δ γ =
      1 - gaussianQ ((Real.log (γ / n + δ) - tildeMu m v δ) / √(tildeSigmaSq n m v δ)) := by
  rw [largeNCdfApprox]

/-- Central-limit scaling threshold `n * (exp (tildeMu m v δ + z * √(tildeSigmaSq n m v δ)) - δ)`
associated with standardized quantile `z`. -/
def cltScaleGamma (n : ℕ) (m : ℝ) (v : ℝ≥0) (δ z : ℝ) : ℝ :=
  (n : ℝ) * (Real.exp (tildeMu m v δ + z * √(tildeSigmaSq n m v δ)) - δ)

/-- Defining formula for `cltScaleGamma`. -/
theorem cltScaleGamma_def (n : ℕ) (m : ℝ) (v : ℝ≥0) (δ z : ℝ) :
    cltScaleGamma n m v δ z =
      (n : ℝ) * (Real.exp (tildeMu m v δ + z * √(tildeSigmaSq n m v δ)) - δ) := by
  rw [cltScaleGamma]

/-- At `γ = cltScaleGamma n m v δ z` (`0 < n`, `v ≠ 0`, `0 ≤ δ`), `largeNCdfApprox` evaluates
identically to `1 - gaussianQ z`. -/
theorem largeNCdfApprox_cltScaleGamma {n : ℕ} (hn : 0 < n) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (z : ℝ) :
    largeNCdfApprox n m v δ (cltScaleGamma n m v δ z) = 1 - gaussianQ z := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hσ : 0 < √(tildeSigmaSq n m v δ) := Real.sqrt_pos.mpr (tildeSigmaSq_pos hn m hv hδ)
  rw [largeNCdfApprox_def, cltScaleGamma_def, mul_div_cancel_left₀ _ hn0, sub_add_cancel,
    Real.log_exp, add_sub_cancel_left, mul_div_cancel_right₀ z hσ.ne']

/-- Along the central-limit scaling `cltScaleGamma (N + 1) m v δ z`, the exact shifted-product CDF
`cdf (prodShiftedLogNormalMeasure (N + 1) _ _ δ) ((γ_N / (N + 1) + δ) ^ (N + 1))` converges to
`1 - gaussianQ z`. -/
theorem tendsto_cdf_prodShiftedLogNormalMeasure_cltScale
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) (z : ℝ) :
    Tendsto
      (fun N : ℕ ↦
        cdf (prodShiftedLogNormalMeasure (N + 1) (fun _ ↦ m) (fun _ ↦ v) δ)
          ((cltScaleGamma (N + 1) m v δ z / ((N + 1 : ℕ) : ℝ) + δ) ^ (N + 1)))
      atTop (𝓝 (1 - gaussianQ z)) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal m v
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hindep : iIndepFun X P := iIndepFun_eval_infinitePi fun _ : ℕ ↦ gaussianReal m v
  have hX : ∀ i, HasLaw (X i) (gaussianReal m v) P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  refine (tendsto_cdf_standardized_log_geomShiftedLogNormal hv hδ hindep hX z).congr fun N ↦ ?_
  have hn : 0 < N + 1 := Nat.succ_pos N
  have hn0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hlaw := hasLaw_prodShiftedLogNormal (δ := δ) (hindep.precomp Fin.val_injective)
    fun i : Fin (N + 1) ↦ hX i
  rw [← hlaw.map_eq, Measure.cdf_map P _ hlaw.aemeasurable]
  congr 1; ext ω; simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
  set u : ℝ := Real.exp (tildeMu m v δ + z * √(tildeSigmaSq (N + 1) m v δ))
  have hu : cltScaleGamma (N + 1) m v δ z / ((N + 1 : ℕ) : ℝ) + δ = u := by
    rw [cltScaleGamma_def, mul_div_cancel_left₀ _ hn0, sub_add_cancel]
  have hσ : 0 < √(tildeSigmaSq (N + 1) m v δ) := Real.sqrt_pos.mpr (tildeSigmaSq_pos hn m hv hδ)
  rw [hu, le_pow_iff_rpow_inv_le hn (prodShiftedLogNormal_pos (N + 1) hδ _ ω) (Real.exp_pos _).le,
    ← geomShiftedLogNormal_def,
    ← Real.log_le_log_iff (geomShiftedLogNormal_pos (N + 1) hδ _ ω) (Real.exp_pos _),
    log_geomShiftedLogNormal_eq_sum (N + 1) hδ,
    show Real.log u = tildeMu m v δ + z * √(tildeSigmaSq (N + 1) m v δ) from Real.log_exp _,
    div_le_iff₀ hσ, sub_le_iff_le_add']

/-- Along the central-limit scaling `cltScaleGamma (N + 1) m v δ z`, the difference between
`cdf (prodShiftedLogNormalMeasure (N + 1) _ _ δ) ((γ_N / (N + 1) + δ) ^ (N + 1))` and
`largeNCdfApprox (N + 1) m v δ γ_N` converges to `0` as `N → ∞`. -/
theorem tendsto_cdf_sub_largeNCdfApprox_cltScale
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) (z : ℝ) :
    Tendsto
      (fun N : ℕ ↦
        cdf (prodShiftedLogNormalMeasure (N + 1) (fun _ ↦ m) (fun _ ↦ v) δ)
          ((cltScaleGamma (N + 1) m v δ z / ((N + 1 : ℕ) : ℝ) + δ) ^ (N + 1)) -
        largeNCdfApprox (N + 1) m v δ (cltScaleGamma (N + 1) m v δ z))
      atTop (𝓝 0) := by
  have h := (tendsto_cdf_prodShiftedLogNormalMeasure_cltScale m hv hδ z).sub
    (tendsto_const_nhds (x := 1 - gaussianQ z))
  rw [sub_self] at h
  exact h.congr fun N ↦ by rw [largeNCdfApprox_cltScaleGamma (Nat.succ_pos N) m hv hδ z]

private lemma tendsto_natSucc_real_atTop :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)) atTop atTop :=
  (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).congr fun N ↦
    (Nat.cast_succ N).symm

/-- **Fixed-threshold degeneracy of `largeNCdfApprox`.** For any fixed `γ : ℝ` and strictly
positive shift `δ > 0` (`v ≠ 0`), `largeNCdfApprox (N + 1) m v δ γ → 0` as `N → ∞`. -/
theorem tendsto_largeNCdfApprox_fixed_gamma
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) :
    Tendsto (fun N : ℕ ↦ largeNCdfApprox (N + 1) m v δ γ) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun N : ℕ ↦ γ / ((N + 1 : ℕ) : ℝ) + δ) atTop (𝓝 δ) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop tendsto_natSucc_real_atTop).add (tendsto_const_nhds (x := δ))
  have hnum : Tendsto (fun N : ℕ ↦ Real.log (γ / ((N + 1 : ℕ) : ℝ) + δ) - tildeMu m v δ)
      atTop (𝓝 (Real.log δ - tildeMu m v δ)) :=
    (((Real.continuousAt_log hδ.ne').tendsto.comp hdiv).congr fun _ ↦ rfl).sub tendsto_const_nhds
  have hσ₀ : 0 < √(tildeVarUnit m v δ) := Real.sqrt_pos.mpr (tildeVarUnit_pos m hv hδ.le)
  have hratio : Tendsto
      (fun N : ℕ ↦ (Real.log (γ / ((N + 1 : ℕ) : ℝ) + δ) - tildeMu m v δ) /
        √(tildeSigmaSq (N + 1) m v δ))
      atTop atBot := by
    rw [tendsto_atBot]; intro B
    have hneg : Real.log δ - tildeMu m v δ < 0 := sub_neg.mpr (log_lt_tildeMu m v hδ)
    set c : ℝ := (Real.log δ - tildeMu m v δ) / 2
    have hc : c < 0 := by dsimp only [c]; linarith
    have hsqrt_top : Tendsto (fun N : ℕ ↦ √((N + 1 : ℕ) : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natSucc_real_atTop).congr fun _ ↦ rfl
    filter_upwards [(tendsto_order.mp hnum).2 c (by dsimp only [c]; linarith),
      (tendsto_atTop.mp hsqrt_top) (max 1 (B * √(tildeVarUnit m v δ) / c))] with N hN_num hN_sq
    have hsq_pos : 0 < √((N + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hN_sq)
    rw [tildeSigmaSq_def, Real.sqrt_div (tildeVarUnit_nonneg m v hδ.le), div_div_eq_mul_div,
      div_le_iff₀ hσ₀]
    have hmul := mul_le_mul_of_nonpos_left ((le_max_right _ _).trans hN_sq) hc.le
    rw [mul_div_cancel₀ _ hc.ne] at hmul
    exact (mul_le_mul_of_nonneg_right hN_num.le hsq_pos.le).trans hmul
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_gaussianQ_atBot.comp hratio)
  rw [sub_self] at hlim
  exact hlim.congr fun N ↦ (largeNCdfApprox_def (N + 1) m v δ γ).symm

/-- **Fixed-threshold degeneracy of the shifted-product CDF.** For fixed `γ ≥ 0` and `δ > 0`
(`v ≠ 0`), `cdf (prodShiftedLogNormalMeasure (N + 1) _ _ δ) ((γ / (N + 1) + δ) ^ (N + 1)) → 0`
as `N → ∞`. -/
theorem tendsto_cdf_prodShiftedLogNormalMeasure_fixed_gamma
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 ≤ γ) :
    Tendsto
      (fun N : ℕ ↦
        cdf (prodShiftedLogNormalMeasure (N + 1) (fun _ ↦ m) (fun _ ↦ v) δ)
          ((γ / ((N + 1 : ℕ) : ℝ) + δ) ^ (N + 1)))
      atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ .of_forall fun N ↦ ha.trans_le (cdf_nonneg _ _),
    fun ε hε ↦ ?_⟩
  have hq_lim : Tendsto (fun z : ℝ ↦ 1 - gaussianQ z) atBot (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_gaussianQ_atBot
  obtain ⟨z, hz⟩ := ((tendsto_order.mp hq_lim).2 ε hε).exists
  have hlhs : Tendsto (fun N : ℕ ↦ γ / ((N + 1 : ℕ) : ℝ) + δ) atTop (𝓝 δ) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop tendsto_natSucc_real_atTop).add (tendsto_const_nhds (x := δ))
  have hrhs : Tendsto
      (fun N : ℕ ↦ cltScaleGamma (N + 1) m v δ z / ((N + 1 : ℕ) : ℝ) + δ)
      atTop (𝓝 (Real.exp (tildeMu m v δ))) := by
    have hσ0 : Tendsto (fun N : ℕ ↦ √(tildeSigmaSq (N + 1) m v δ)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, tildeSigmaSq_def] using
        (tendsto_const_nhds (x := tildeVarUnit m v δ).div_atTop tendsto_natSucc_real_atTop).sqrt
    have harg : Tendsto (fun N : ℕ ↦ tildeMu m v δ + z * √(tildeSigmaSq (N + 1) m v δ))
        atTop (𝓝 (tildeMu m v δ)) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hσ0)
    refine (Real.continuous_exp.continuousAt.tendsto.comp harg).congr fun N ↦ ?_
    have hn0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    dsimp only [Function.comp_def]
    rw [cltScaleGamma_def, mul_div_cancel_left₀ _ hn0, sub_add_cancel]
  have hδ_lt : δ < Real.exp (tildeMu m v δ) :=
    (Real.log_lt_iff_lt_exp hδ).mp (log_lt_tildeMu m v hδ)
  set mid : ℝ := (δ + Real.exp (tildeMu m v δ)) / 2
  filter_upwards [(tendsto_order.mp hlhs).2 mid (by dsimp only [mid]; linarith),
    (tendsto_order.mp hrhs).1 mid (by dsimp only [mid]; linarith),
    (tendsto_order.mp (tendsto_cdf_prodShiftedLogNormalMeasure_cltScale m hv hδ.le z)).2 ε hz]
    with N hN1 hN2 hN_cdf
  exact (monotone_cdf _ (pow_le_pow_left₀
    (add_nonneg (div_nonneg hγ (Nat.cast_nonneg _)) hδ.le) (hN1.le.trans hN2.le) _)).trans_lt
    hN_cdf

/-! ### Gauss–Hermite quadrature representation and polynomial exactness -/

/-- `j`-th Gauss–Hermite quadrature node of order `M` (zero of `physicistsHermiteR M`). -/
def gaussHermiteNode (M : ℕ) (j : Fin M) : ℝ := Polynomial.hermiteZero M j

/-- Defining formula for `gaussHermiteNode`. -/
theorem gaussHermiteNode_def (M : ℕ) (j : Fin M) :
    gaussHermiteNode M j = Polynomial.hermiteZero M j := by rw [gaussHermiteNode]

/-- The Gauss–Hermite nodes of order `M` are strictly increasing in `j : Fin M`. -/
theorem strictMono_gaussHermiteNode (M : ℕ) : StrictMono (gaussHermiteNode M) := by
  rw [funext (gaussHermiteNode_def M)]; exact Polynomial.strictMono_hermiteZero M

/-- `j`-th Gauss–Hermite quadrature weight of order `M` against `exp (-t ^ 2)`. -/
def gaussHermiteWeight (M : ℕ) (j : Fin M) : ℝ :=
  Polynomial.christoffelNumber Polynomial.hermiteIntegralLinearMap (Polynomial.hermiteZero M) j

/-- Defining formula for `gaussHermiteWeight`. -/
theorem gaussHermiteWeight_def (M : ℕ) (j : Fin M) :
    gaussHermiteWeight M j =
      Polynomial.christoffelNumber Polynomial.hermiteIntegralLinearMap
        (Polynomial.hermiteZero M) j := by
  rw [gaussHermiteWeight]

private lemma physicistsHermiteR_eq_C_mul_nodal (M : ℕ) :
    Polynomial.physicistsHermiteR M =
      Polynomial.C ((2 : ℝ) ^ M) * Lagrange.nodal Finset.univ (Polynomial.hermiteZero M) := by
  have hsub : Finset.univ.image (Polynomial.hermiteZero M) ⊆
      (Polynomial.physicistsHermiteR M).roots.toFinset := fun x hx ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.physicistsHermiteR_ne_zero M),
      Polynomial.IsRoot.def]
    exact Polynomial.eval_hermiteZero M j
  have himg : Finset.univ.image (Polynomial.hermiteZero M) =
      (Polynomial.physicistsHermiteR M).roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub <| by
      rw [Polynomial.card_roots_toFinset_physicistsHermiteR,
        Finset.card_image_of_injective _ (Polynomial.strictMono_hermiteZero M).injective,
        Finset.card_fin]
  have hval : (Polynomial.physicistsHermiteR M).roots.toFinset.val =
      (Polynomial.physicistsHermiteR M).roots :=
    Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots_physicistsHermiteR M)
  conv_lhs =>
    rw [(Polynomial.splits_physicistsHermiteR M).eq_prod_roots,
      Polynomial.leadingCoeff_physicistsHermiteR, ← hval]
  congr 1; rw [← himg, Lagrange.nodal]
  exact Finset.prod_image fun _ _ _ _ hij ↦ (Polynomial.strictMono_hermiteZero M).injective hij

private lemma hermiteIntegralLinearMap_mul_eq_zero_of_degree_lt (M : ℕ) {Q : ℝ[X]}
    (hQ : Q.degree < M) :
    Polynomial.hermiteIntegralLinearMap (Polynomial.physicistsHermiteR M * Q) = 0 := by
  suffices ∀ n < M, ∀ R : ℝ[X], R.natDegree = n → R ≠ 0 →
      Polynomial.hermiteIntegralLinearMap (Polynomial.physicistsHermiteR M * R) = 0 by
    rcases eq_or_ne Q 0 with rfl | hQ0
    · simp
    · exact this Q.natDegree
        (WithBot.coe_lt_coe.mp ((Polynomial.degree_eq_natDegree hQ0).symm.trans_lt hQ)) Q rfl hQ0
  intro n; refine Nat.strongRecOn n fun d ih hdM R hdeg hR0 ↦ ?_
  set c : ℝ := R.leadingCoeff / (2 : ℝ) ^ d
  set R' : ℝ[X] := R - Polynomial.C c * Polynomial.physicistsHermiteR d
  have hsub : R'.degree < R.degree := by
    have hc0 : c ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hR0) (by positivity)
    have hCH_deg : (Polynomial.C c * Polynomial.physicistsHermiteR d).degree = R.degree := by
      rw [Polynomial.degree_C_mul hc0, Polynomial.degree_physicistsHermiteR,
        Polynomial.degree_eq_natDegree hR0, hdeg]
    have hCH_lc : (Polynomial.C c * Polynomial.physicistsHermiteR d).leadingCoeff =
        R.leadingCoeff := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_physicistsHermiteR]
      exact div_mul_cancel₀ R.leadingCoeff (by positivity)
    exact Polynomial.degree_sub_lt_left hCH_deg.symm hR0 hCH_lc.symm
  have hR' : Polynomial.hermiteIntegralLinearMap (Polynomial.physicistsHermiteR M * R') = 0 := by
    rcases eq_or_ne R' 0 with h0 | h0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hR0, hdeg] at hsub
      have hlt : R'.natDegree < d := WithBot.coe_lt_coe.mp hsub
      exact ih R'.natDegree hlt (hlt.trans hdM) R' rfl h0
  rw [show R = R' + Polynomial.C c * Polynomial.physicistsHermiteR d from
      (sub_add_cancel _ _).symm,
    mul_add, map_add, hR', zero_add, ← Polynomial.smul_eq_C_mul, Algebra.mul_smul_comm, map_smul,
    Polynomial.hermiteIntegralLinearMap_apply]
  have h0 := Polynomial.integral_physicistsHermiteR_mul_exp_neg_sq M d
  simp only [Nat.ne_of_gt hdM, ↓reduceIte, Polynomial.eval_mul] at h0 ⊢
  rw [h0, smul_zero]

/-- **Exact Gauss–Hermite quadrature on `ℝ[X]` against `exp (-t ^ 2)`.** Every polynomial `P` of
degree `< 2 * M` is integrated exactly by the `M`-point Gauss–Hermite rule. -/
theorem hermiteIntegral_eq_sum_gaussHermite {M : ℕ} {P : ℝ[X]} (hP : P.degree < 2 * M) :
    (∫ t : ℝ, P.eval t * Real.exp (-t ^ 2)) =
      ∑ j : Fin M, gaussHermiteWeight M j * P.eval (gaussHermiteNode M j) := by
  rw [← Polynomial.hermiteIntegralLinearMap_apply,
    Polynomial.quadrature_exact_of_degree_lt_two_mul (I := Polynomial.hermiteIntegralLinearMap)
      (c := (2 : ℝ) ^ M) (by positivity) (Polynomial.strictMono_hermiteZero M).injective
      (physicistsHermiteR_eq_C_mul_nodal M)
      (fun _ hQ ↦ hermiteIntegralLinearMap_mul_eq_zero_of_degree_lt M hQ) hP]
  simp_rw [gaussHermiteWeight_def, gaussHermiteNode_def]

/-- Every Gauss–Hermite Christoffel weight `gaussHermiteWeight M j` is strictly positive. -/
theorem gaussHermiteWeight_pos {M : ℕ} (j : Fin M) : 0 < gaussHermiteWeight M j := by
  rw [gaussHermiteWeight_def]
  refine Polynomial.christoffelNumber_pos (I := Polynomial.hermiteIntegralLinearMap)
    (c := (2 : ℝ) ^ M) (by positivity) (Polynomial.strictMono_hermiteZero M).injective
    (physicistsHermiteR_eq_C_mul_nodal M)
    (fun _ hQ ↦ hermiteIntegralLinearMap_mul_eq_zero_of_degree_lt M hQ) (fun q hq ↦ ?_) j
  rw [Polynomial.hermiteIntegralLinearMap_apply,
    integral_pos_iff_support_of_nonneg
      (fun _ ↦ mul_nonneg (by rw [Polynomial.eval_pow]; exact sq_nonneg _) (Real.exp_pos _).le)
      (Polynomial.integrable_eval_mul_exp_neg_sq (q ^ 2))]
  have hfin : {x : ℝ | q.eval x = 0}.Finite :=
    Set.Finite.subset q.roots.toFinset.finite_toSet fun x hx ↦ by
      rwa [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot.def]
  refine measure_pos_of_compl_null (measure_mono_null (fun x hx ↦ ?_) (hfin.measure_zero volume))
    (by simp)
  change q.eval x = 0
  simpa only [mem_compl_iff, Function.mem_support, not_not, Polynomial.eval_pow, mul_eq_zero,
    sq_eq_zero_iff, (Real.exp_pos _).ne', or_false] using hx

/-- For `0 < M`, the Gauss–Hermite weights of order `M` sum to `√π`. -/
theorem sum_gaussHermiteWeight {M : ℕ} (hM : 0 < M) :
    ∑ j : Fin M, gaussHermiteWeight M j = √Real.pi := by
  have hdeg : (1 : ℝ[X]).degree < 2 * M := by
    rw [Polynomial.degree_one]; exact_mod_cast (by omega : 0 < 2 * M)
  have hex := hermiteIntegral_eq_sum_gaussHermite hdeg
  have h0 := Polynomial.integral_physicistsHermiteR_mul_exp_neg_sq 0 0
  simp only [↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
    Polynomial.physicistsHermiteR_zero, Polynomial.eval_one] at h0
  simp only [Polynomial.eval_one, mul_one, one_mul] at hex
  linarith

/-- Gauss–Hermite quadrature approximation of order `M` to `tildeMu` under `N(m, σ^2)`. -/
def gaussHermiteTildeMu (M : ℕ) (m σ δ : ℝ) : ℝ :=
  (√Real.pi)⁻¹ *
    ∑ j : Fin M, gaussHermiteWeight M j *
      Real.log (δ + Real.exp (√2 * σ * gaussHermiteNode M j + m))

/-- Defining formula for `gaussHermiteTildeMu`. -/
theorem gaussHermiteTildeMu_def (M : ℕ) (m σ δ : ℝ) :
    gaussHermiteTildeMu M m σ δ =
      (√Real.pi)⁻¹ *
        ∑ j : Fin M, gaussHermiteWeight M j *
          Real.log (δ + Real.exp (√2 * σ * gaussHermiteNode M j + m)) := by
  rw [gaussHermiteTildeMu]

/-- Gauss–Hermite quadrature approximation of order `M` to `tildeSigmaSq` under `N(m, σ^2)`. -/
def gaussHermiteTildeSigmaSq (n M : ℕ) (m σ δ : ℝ) : ℝ :=
  (1 / (n : ℝ)) *
    ((√Real.pi)⁻¹ *
        ∑ j : Fin M, gaussHermiteWeight M j *
          (Real.log (δ + Real.exp (√2 * σ * gaussHermiteNode M j + m))) ^ 2 -
      (gaussHermiteTildeMu M m σ δ) ^ 2)

/-- Defining formula for `gaussHermiteTildeSigmaSq`. -/
theorem gaussHermiteTildeSigmaSq_def (n M : ℕ) (m σ δ : ℝ) :
    gaussHermiteTildeSigmaSq n M m σ δ =
      (1 / (n : ℝ)) *
        ((√Real.pi)⁻¹ *
            ∑ j : Fin M, gaussHermiteWeight M j *
              (Real.log (δ + Real.exp (√2 * σ * gaussHermiteNode M j + m))) ^ 2 -
          (gaussHermiteTildeMu M m σ δ) ^ 2) := by
  rw [gaussHermiteTildeSigmaSq]

/-- Gaussian change-of-variables identity `x = √2 * σ * t + m` (`0 < σ`) transforming expectation
under `gaussianReal m (σ ^ 2)` into integration against `(√π)⁻¹ * exp (-t ^ 2)`. -/
theorem integral_gaussianReal_eq_hermite_weight (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (φ : ℝ → ℝ) :
    ∫ x : ℝ, φ x ∂gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ)) =
      (√Real.pi)⁻¹ * ∫ t : ℝ, φ (√2 * σ * t + m) * Real.exp (-t ^ 2) := by
  set v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := fun h0 ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h0))
  set a : ℝ := √2 * σ
  have ha : 0 < a := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ
  rw [integral_gaussianReal_eq_integral_smul hv]; simp_rw [smul_eq_mul]
  have htrans : (∫ x : ℝ, gaussianPDFReal m v x * φ x) =
      ∫ u : ℝ, gaussianPDFReal m v (u + m) * φ (u + m) :=
    (integral_add_right_eq_self (fun x : ℝ ↦ gaussianPDFReal m v x * φ x) m).symm
  have hscale : (∫ t : ℝ, gaussianPDFReal m v (a * t + m) * φ (a * t + m)) =
      a⁻¹ * ∫ u : ℝ, gaussianPDFReal m v (u + m) * φ (u + m) := by
    simpa only [smul_eq_mul, abs_of_pos (inv_pos.mpr ha)] using
      Measure.integral_comp_mul_left (fun u : ℝ ↦ gaussianPDFReal m v (u + m) * φ (u + m)) a
  rw [htrans, show (∫ u : ℝ, gaussianPDFReal m v (u + m) * φ (u + m)) =
      a * ∫ t : ℝ, gaussianPDFReal m v (a * t + m) * φ (a * t + m) by
    rw [hscale, mul_inv_cancel_left₀ ha.ne'], ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  rw [gaussianPDFReal_def]; dsimp only [v, a]
  have hsqrt_den : √(2 * Real.pi * σ ^ 2) = √2 * σ * √Real.pi := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le]; ring
  have hexp_eq : -((√2 * σ * t + m - m) ^ 2) / (2 * σ ^ 2) = -t ^ 2 := by
    rw [add_sub_cancel_right, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; field_simp [hσ.ne']
  rw [NNReal.coe_mk, hsqrt_den, hexp_eq]
  field_simp [hσ.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']

/-- **Exact Gauss–Hermite quadrature under `gaussianReal m (σ ^ 2)`.** For `0 < σ` and any real
polynomial `P` with `P.natDegree < 2 * M`, `M`-point Gauss–Hermite quadrature integrates `P`
without error. -/
theorem gaussHermite_exact_of_natDegree_lt {M : ℕ} {P : ℝ[X]} (hP : P.natDegree < 2 * M)
    (m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, P.eval x ∂gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ)) =
      (√Real.pi)⁻¹ *
        ∑ j : Fin M, gaussHermiteWeight M j * P.eval (√2 * σ * gaussHermiteNode M j + m) := by
  let L : ℝ[X] := Polynomial.C (√2 * σ) * Polynomial.X + Polynomial.C m
  let Q : ℝ[X] := P.comp L
  have hL_deg : L.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans <|
    max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp)
  have hQ_nat : Q.natDegree < 2 * M := Polynomial.natDegree_comp_le.trans_lt <|
    (Nat.mul_le_mul_left P.natDegree hL_deg).trans_lt (by simpa using hP)
  have hQ_deg : Q.degree < 2 * M := by
    rcases eq_or_ne Q 0 with hQ0 | hQ0
    · rw [hQ0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe (2 * M)
    · rw [Polynomial.degree_eq_natDegree hQ0]; exact_mod_cast hQ_nat
  rw [integral_gaussianReal_eq_hermite_weight m hσ]
  simp_rw [show ∀ t : ℝ, P.eval (√2 * σ * t + m) = Q.eval t from fun t ↦ by
    simp [Q, L, Polynomial.eval_comp]]
  rw [hermiteIntegral_eq_sum_gaussHermite hQ_deg]

/-- At shift `δ = 0`, quadrature order `1 ≤ M`, and `0 < σ`, `gaussHermiteTildeMu M m σ 0`
equals `m` (and coincides with `tildeMu m (σ ^ 2) 0`). -/
theorem gaussHermiteTildeMu_zero {M : ℕ} (hM : 1 ≤ M) (m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    gaussHermiteTildeMu M m σ 0 = m ∧
      gaussHermiteTildeMu M m σ 0 = tildeMu m (NNReal.mk (σ ^ 2) (sq_nonneg σ)) 0 := by
  have heq : gaussHermiteTildeMu M m σ 0 = m := by
    rw [gaussHermiteTildeMu_def]; simp_rw [zero_add, Real.log_exp]
    have hex := gaussHermite_exact_of_natDegree_lt (M := M) (P := Polynomial.X)
      (by rw [Polynomial.natDegree_X]; omega) m hσ
    simp only [Polynomial.eval_X] at hex
    rw [← hex, integral_id_gaussianReal]
  exact ⟨heq, heq.trans (tildeMu_zero m _).symm⟩

/-- At shift `δ = 0`, quadrature order `2 ≤ M`, and `0 < σ`,
`gaussHermiteTildeSigmaSq n M m σ 0` equals `σ ^ 2 / n` (and coincides with
`tildeSigmaSq n m (σ ^ 2) 0`). -/
theorem gaussHermiteTildeSigmaSq_zero (n : ℕ) {M : ℕ} (hM : 2 ≤ M) (m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    gaussHermiteTildeSigmaSq n M m σ 0 = σ ^ 2 / n ∧
      gaussHermiteTildeSigmaSq n M m σ 0 =
        tildeSigmaSq n m (NNReal.mk (σ ^ 2) (sq_nonneg σ)) 0 := by
  set v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have heq : gaussHermiteTildeSigmaSq n M m σ 0 = σ ^ 2 / n := by
    rw [gaussHermiteTildeSigmaSq_def, (gaussHermiteTildeMu_zero (by omega) m hσ).1]
    simp_rw [zero_add, Real.log_exp]
    have hex := gaussHermite_exact_of_natDegree_lt (M := M) (P := Polynomial.X ^ 2)
      (by rw [Polynomial.natDegree_X_pow]; omega) m hσ
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at hex
    have hvar := variance_eq_sub (memLp_id_gaussianReal (μ := m) (v := v) 2)
    simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal, variance_id_gaussianReal] at hvar
    rw [← hex, ← hvar, one_div_mul_eq_div]; rfl
  exact ⟨heq, by rw [heq, tildeSigmaSq_zero, NNReal.coe_mk]⟩

/-! ### Farley's lower bound on the CCDF of a sum of independent lognormal random variables -/

/-- For `0 < n`, the sum `∑ i : Fin n, exp (X i ω)` equals `n * arithMean (i ↦ exp (X i ω))`. -/
theorem sum_exp_eq_mul_arithMean {Ω : Type*} {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ) (ω : Ω) :
    ∑ i : Fin n, Real.exp (X i ω) = (n : ℝ) * arithMean (fun i ↦ Real.exp (X i ω)) := by
  rw [arithMean_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Deterministic inclusion `{ω | ∑ i, exp (X i ω) ≤ γ} ⊆ ⋂ i, {ω | exp (X i ω) ≤ γ}` resulting
from strict positivity of every exponential summand. -/
theorem sum_exp_le_subset_iInter {Ω : Type*} (n : ℕ) (X : Fin n → Ω → ℝ) (γ : ℝ) :
    {ω | ∑ i : Fin n, Real.exp (X i ω) ≤ γ} ⊆ ⋂ i : Fin n, {ω | Real.exp (X i ω) ≤ γ} := by
  intro ω hω; simp only [mem_ofPred_eq, mem_iInter] at hω ⊢
  exact fun i ↦
    (Finset.single_le_sum (fun j _ ↦ (Real.exp_pos (X j ω)).le) (Finset.mem_univ i)).trans hω

/-- For `0 < n` and `γ ≤ 0`, the CDF of `∑ i : Fin n, exp (X i ω)` is `0` and its CCDF is `1`. -/
theorem cdf_and_ccdf_sum_exp_of_nonpos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : γ ≤ 0)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    cdf (P.map (fun ω ↦ ∑ i : Fin n, Real.exp (X i ω))) γ = 0 ∧
      1 - cdf (P.map (fun ω ↦ ∑ i : Fin n, Real.exp (X i ω))) γ = 1 := by
  have hS : AEMeasurable (fun ω ↦ ∑ i : Fin n, Real.exp (X i ω)) P :=
    Finset.univ.aemeasurable_fun_sum fun i _ ↦ measurable_exp.comp_aemeasurable (hX i)
  have h0 : cdf (P.map (fun ω ↦ ∑ i : Fin n, Real.exp (X i ω))) γ = 0 := by
    rw [Measure.cdf_map P _ hS, show (fun ω ↦ ∑ i : Fin n, Real.exp (X i ω)) ⁻¹' Iic γ = ∅ by
      ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hγ.trans_lt (Finset.sum_pos (fun i _ ↦ Real.exp_pos (X i ω))
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩), measureReal_empty]
  exact ⟨h0, by rw [h0, sub_zero]⟩

/-- Measure-level Farley CDF upper bound on the convolution law
`(Measure.pi fun i ↦ logNormalMeasure (m i) (v i)).map (fun y ↦ ∑ i, y i)`. -/
theorem farley_cdf_upper_bound_measure {n : ℕ} {m : Fin n → ℝ} {v : Fin n → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    cdf ((Measure.pi fun i : Fin n ↦ logNormalMeasure (m i) (v i)).map
      (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i)) γ ≤
      ∏ i : Fin n, (1 - gaussianQ ((Real.log γ - m i) / √(v i : ℝ))) := by
  let Q : Measure (Fin n → ℝ) := Measure.pi fun i ↦ gaussianReal (m i) (v i)
  have hpi : (Measure.pi fun i : Fin n ↦ logNormalMeasure (m i) (v i)) =
      Q.map (fun (x : Fin n → ℝ) i ↦ Real.exp (x i)) := by
    simp_rw [logNormalMeasure_map_exp]
    exact (Measure.pi_map_pi fun _ ↦ measurable_exp.aemeasurable).symm
  have hmap : (Measure.pi fun i : Fin n ↦ logNormalMeasure (m i) (v i)).map
        (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i) =
      Q.map (fun x : Fin n → ℝ ↦ ∑ i : Fin n, Real.exp (x i)) := by
    rw [hpi, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have hsum_m : Measurable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, Real.exp (x i)) :=
    Finset.univ.measurable_sum fun i _ ↦ measurable_exp.comp (measurable_pi_apply i)
  rw [hmap, Measure.cdf_map Q _ hsum_m.aemeasurable]
  refine (measureReal_mono
    (sum_exp_le_subset_iInter n (fun i (x : Fin n → ℝ) ↦ x i) γ)).trans_eq ?_
  have hpi_set : (⋂ i : Fin n, {x : Fin n → ℝ | Real.exp (x i) ≤ γ}) =
      Set.univ.pi (fun _ : Fin n ↦ Real.exp ⁻¹' Iic γ) := by ext x; simp
  rw [measureReal_def, hpi_set, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.map_apply measurable_exp measurableSet_Iic, ← logNormalMeasure_map_exp,
    ← shiftedLogNormalMeasure_zero, ← measureReal_def, ← cdf_eq_real,
    cdf_shiftedLogNormalMeasure_of_gt (hv i) hγ, sub_zero]

/-- Measure-level Farley CCDF lower bound on the convolution law
`(Measure.pi fun i ↦ logNormalMeasure (m i) (v i)).map (fun y ↦ ∑ i, y i)`. -/
theorem farley_ccdf_lower_bound_measure {n : ℕ} {m : Fin n → ℝ} {v : Fin n → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    1 - ∏ i : Fin n, (1 - gaussianQ ((Real.log γ - m i) / √(v i : ℝ))) ≤
      1 - cdf ((Measure.pi fun i : Fin n ↦ logNormalMeasure (m i) (v i)).map
        (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i)) γ :=
  sub_le_sub_left (farley_cdf_upper_bound_measure hv hγ) 1

/-- **Farley's CDF upper bound (independent, non-identically distributed).** For independent
Gaussian random variables `X i ∼ gaussianReal (m i) (v i)` with `v i ≠ 0` and `0 < γ`,
`cdf (P.map (fun ω ↦ ∑ i, exp (X i ω))) γ ≤ ∏ i, (1 - gaussianQ ((log γ - m i) / √(v i)))`. -/
theorem farley_cdf_upper_bound_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {m : Fin n → ℝ} {v : Fin n → ℝ≥0} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P)
    (hv : ∀ i, v i ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    cdf (P.map (fun ω ↦ ∑ i : Fin n, Real.exp (X i ω))) γ ≤
      ∏ i : Fin n, (1 - gaussianQ ((Real.log γ - m i) / √(v i : ℝ))) := by
  have hpi : HasLaw (fun ω i ↦ X i ω) (Measure.pi fun i ↦ gaussianReal (m i) (v i)) P :=
    hindep.hasLaw_pi hX
  have hsum_y : Measurable (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i) :=
    Finset.univ.measurable_sum fun i _ ↦ measurable_pi_apply i
  have hexp_x : Measurable (fun (x : Fin n → ℝ) i ↦ Real.exp (x i)) :=
    Measurable.of_eval fun i ↦ measurable_exp.comp (measurable_pi_apply i)
  have hmap : P.map (fun ω ↦ ∑ i : Fin n, Real.exp (X i ω)) =
      (Measure.pi fun i : Fin n ↦ logNormalMeasure (m i) (v i)).map
        (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i) := by
    have h1 : (fun ω ↦ ∑ i : Fin n, Real.exp (X i ω)) =
        (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i) ∘
          (fun (x : Fin n → ℝ) i ↦ Real.exp (x i)) ∘ (fun ω i ↦ X i ω) := rfl
    rw [h1, ← AEMeasurable.map_map_of_aemeasurable hsum_y.aemeasurable
      (hexp_x.comp_aemeasurable hpi.aemeasurable),
      ← AEMeasurable.map_map_of_aemeasurable hexp_x.aemeasurable hpi.aemeasurable, hpi.map_eq,
      Measure.pi_map_pi fun _ ↦ measurable_exp.aemeasurable]
    simp_rw [← logNormalMeasure_map_exp]
  rw [hmap]; exact farley_cdf_upper_bound_measure hv hγ

/-- **Farley's CCDF lower bound (independent, non-identically distributed).** For independent
Gaussian random variables `X i ∼ gaussianReal (m i) (v i)` with `v i ≠ 0` and `0 < γ`,
`1 - ∏ i, (1 - gaussianQ ((log γ - m i) / √(v i))) ≤
1 - cdf (P.map (fun ω ↦ ∑ i, exp (X i ω))) γ`. -/
theorem farley_ccdf_lower_bound_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {m : Fin n → ℝ} {v : Fin n → ℝ≥0} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P)
    (hv : ∀ i, v i ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    1 - ∏ i : Fin n, (1 - gaussianQ ((Real.log γ - m i) / √(v i : ℝ))) ≤
      1 - cdf (P.map (fun ω ↦ ∑ i : Fin n, Real.exp (X i ω))) γ :=
  sub_le_sub_left (farley_cdf_upper_bound_indep hindep hX hv hγ) 1

/-- **Farley's CCDF lower bound (i.i.d. case).** For independent `X i ∼ gaussianReal μ (σ ^ 2)`
with `0 < σ` and `0 < γ`,
`1 - (1 - gaussianQ ((log γ - μ) / σ)) ^ n ≤ 1 - cdf (P.map (fun ω ↦ ∑ i, exp (X i ω))) γ`. -/
theorem farley_ccdf_lower_bound_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {μ σ : ℝ} (hσ : 0 < σ) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P)
    {γ : ℝ} (hγ : 0 < γ) :
    1 - (1 - gaussianQ ((Real.log γ - μ) / σ)) ^ n ≤
      1 - cdf (P.map (fun ω ↦ ∑ i : Fin n, Real.exp (X i ω))) γ := by
  have hv : ∀ _ : Fin n, NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := fun _ h0 ↦
    hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h0))
  simpa only [NNReal.coe_mk, Real.sqrt_sq hσ.le, Finset.prod_const, Finset.card_fin] using
    farley_ccdf_lower_bound_indep hindep hX hv hγ

/-! ### Fixed-`n`, `δ → ∞` asymptotics and non-convergence to the sum CDF
(Section IV.C, lines 411–412) -/

private lemma log_add_sub_log_eq {a δ : ℝ} (hδ : 0 < δ) (haδ : 0 < a + δ) :
    Real.log (a + δ) - Real.log δ = Real.log (1 + a / δ) := by
  rw [← Real.log_div haδ.ne' hδ.ne']
  congr 1
  field_simp [hδ.ne']
  ring

private lemma tendsto_mul_log_one_add_div_atTop (a : ℝ) :
    Tendsto (fun δ : ℝ ↦ δ * Real.log (1 + a / δ)) atTop (𝓝 a) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + a * t) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_add 1
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + a * t)) a 0 := by
    simpa using hlin.log (by norm_num)
  have hinv : Tendsto (fun δ : ℝ ↦ δ⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
      (eventually_gt_atTop (0 : ℝ)).mono fun _ hδ ↦ inv_ne_zero hδ.ne'⟩
  refine ((hasDerivAt_iff_tendsto_slope_zero.mp hlog).comp hinv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ _
  simp [smul_eq_mul, div_eq_mul_inv]

private lemma mul_log_one_add_div_bounds {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    0 ≤ δ * Real.log (1 + a / δ) ∧ δ * Real.log (1 + a / δ) ≤ a := by
  have hdiv : 0 ≤ a / δ := div_nonneg ha hδ.le
  have hlow : 0 ≤ Real.log (1 + a / δ) := Real.log_nonneg (by linarith)
  have hup : Real.log (1 + a / δ) ≤ a / δ := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + a / δ)]
  refine ⟨mul_nonneg hδ.le hlow, ?_⟩
  calc δ * Real.log (1 + a / δ) ≤ δ * (a / δ) := mul_le_mul_of_nonneg_left hup hδ.le
    _ = a := mul_div_cancel₀ a hδ.ne'

private lemma integrable_exp_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable Real.exp (gaussianReal m v) ∧
      ∫ x : ℝ, Real.exp x ∂gaussianReal m v = Real.exp (m + (v : ℝ) / 2) := by
  have hint_ln : Integrable (fun y : ℝ ↦ y) (logNormalMeasure m v) := by
    simpa only [pow_one] using integrable_pow_logNormalMeasure m v 1
  rw [logNormalMeasure_map_exp] at hint_ln
  have hint : Integrable Real.exp (gaussianReal m v) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable measurable_exp.aemeasurable).mp
      hint_ln
  refine ⟨hint, ?_⟩
  rw [← integral_id_logNormalMeasure m v, logNormalMeasure_map_exp]
  exact (integral_map measurable_exp.aemeasurable measurable_id'.aestronglyMeasurable).symm

private lemma integrable_exp_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ (Real.exp x) ^ 2) (gaussianReal m v) ∧
      ∫ x : ℝ, (Real.exp x) ^ 2 ∂gaussianReal m v = Real.exp (2 * m + 2 * (v : ℝ)) := by
  have hint_ln : Integrable (fun y : ℝ ↦ y ^ 2) (logNormalMeasure m v) :=
    integrable_pow_logNormalMeasure m v 2
  rw [logNormalMeasure_map_exp] at hint_ln
  have hint : Integrable (fun x : ℝ ↦ (Real.exp x) ^ 2) (gaussianReal m v) :=
    (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
      measurable_exp.aemeasurable).mp hint_ln
  refine ⟨hint, ?_⟩
  rw [← integral_sq_logNormalMeasure m v, logNormalMeasure_map_exp]
  exact (integral_map measurable_exp.aemeasurable
    (measurable_id'.pow_const 2).aestronglyMeasurable).symm

/-- First-order large-shift asymptotic `δ * (tildeMu m v δ - log δ) → exp (m + v / 2)` as
`δ → ∞`. -/
theorem tendsto_mul_tildeMu_sub_log_atTop (m : ℝ) (v : ℝ≥0) :
    Tendsto (fun δ : ℝ ↦ δ * (tildeMu m v δ - Real.log δ)) atTop
      (𝓝 (Real.exp (m + (v : ℝ) / 2))) := by
  have hdct : Tendsto
      (fun δ : ℝ ↦ ∫ x : ℝ, δ * Real.log (1 + Real.exp x / δ) ∂gaussianReal m v)
      atTop (𝓝 (∫ x : ℝ, Real.exp x ∂gaussianReal m v)) := by
    refine tendsto_integral_filter_of_dominated_convergence Real.exp ?_ ?_
      (integrable_exp_gaussianReal m v).1 ?_
    · exact .of_forall fun δ ↦ (by fun_prop :
        Measurable fun x : ℝ ↦ δ * Real.log (1 + Real.exp x / δ)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
      refine .of_forall fun x ↦ ?_
      obtain ⟨h0, hle⟩ := mul_log_one_add_div_bounds (Real.exp_pos x).le hδ
      rwa [Real.norm_of_nonneg h0]
    · exact .of_forall fun x ↦ tendsto_mul_log_one_add_div_atTop (Real.exp x)
  rw [(integrable_exp_gaussianReal m v).2] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
  have hint : Integrable (fun x : ℝ ↦ Real.log (δ + Real.exp x)) (gaussianReal m v) :=
    (memLp_two_log_add_exp_gaussianReal m v hδ.le).integrable one_le_two
  have hsub : tildeMu m v δ - Real.log δ =
      ∫ x : ℝ, Real.log (1 + Real.exp x / δ) ∂gaussianReal m v := by
    rw [tildeMu_def,
      show Real.log δ = ∫ _ : ℝ, Real.log δ ∂gaussianReal m v by
        rw [integral_const, probReal_univ, one_smul],
      ← integral_sub hint (integrable_const _)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [add_comm δ (Real.exp x)]
    exact log_add_sub_log_eq hδ (add_pos (Real.exp_pos x) hδ)
  rw [hsub, ← integral_const_mul]

/-- Large-shift variance asymptotic `δ ^ 2 * tildeVarUnit m v δ → (exp v - 1) * exp (2 * m + v)`
as `δ → ∞`. -/
theorem tendsto_sq_mul_tildeVarUnit_atTop (m : ℝ) (v : ℝ≥0) :
    Tendsto (fun δ : ℝ ↦ δ ^ 2 * tildeVarUnit m v δ) atTop
      (𝓝 ((Real.exp (v : ℝ) - 1) * Real.exp (2 * m + (v : ℝ)))) := by
  have hdct : Tendsto
      (fun δ : ℝ ↦ ∫ x : ℝ, (δ * Real.log (1 + Real.exp x / δ)) ^ 2 ∂gaussianReal m v)
      atTop (𝓝 (∫ x : ℝ, (Real.exp x) ^ 2 ∂gaussianReal m v)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ (Real.exp x) ^ 2) ?_ ?_
      (integrable_exp_sq_gaussianReal m v).1 ?_
    · exact .of_forall fun δ ↦ (by fun_prop :
        Measurable fun x : ℝ ↦ (δ * Real.log (1 + Real.exp x / δ)) ^ 2).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
      refine .of_forall fun x ↦ ?_
      obtain ⟨h0, hle⟩ := mul_log_one_add_div_bounds (Real.exp_pos x).le hδ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ h0 hle 2
    · exact .of_forall fun x ↦ (tendsto_mul_log_one_add_div_atTop (Real.exp x)).pow 2
  rw [(integrable_exp_sq_gaussianReal m v).2] at hdct
  have hdiff := hdct.sub ((tendsto_mul_tildeMu_sub_log_atTop m v).pow 2)
  have hlim_eq : Real.exp (2 * m + 2 * (v : ℝ)) - (Real.exp (m + (v : ℝ) / 2)) ^ 2 =
      (Real.exp (v : ℝ) - 1) * Real.exp (2 * m + (v : ℝ)) := by
    have h1 : Real.exp (2 * m + 2 * (v : ℝ)) = Real.exp (v : ℝ) * Real.exp (2 * m + (v : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : (Real.exp (m + (v : ℝ) / 2)) ^ 2 = Real.exp (2 * m + (v : ℝ)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [h1, h2]; ring
  rw [hlim_eq] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
  have hmem_log : MemLp (fun x : ℝ ↦ Real.log (δ + Real.exp x)) 2 (gaussianReal m v) :=
    memLp_two_log_add_exp_gaussianReal m v hδ.le
  let Y : ℝ → ℝ := fun x ↦ δ * Real.log (1 + Real.exp x / δ)
  have hY_eq : Y = fun x : ℝ ↦ δ * (Real.log (δ + Real.exp x) - Real.log δ) := by
    ext x
    dsimp only [Y]
    rw [add_comm δ (Real.exp x), log_add_sub_log_eq hδ (add_pos (Real.exp_pos x) hδ)]
  have hY_mem : MemLp Y 2 (gaussianReal m v) := by
    rw [hY_eq]; exact (hmem_log.sub (memLp_const (Real.log δ))).const_mul δ
  have hY_mean : ∫ x : ℝ, Y x ∂gaussianReal m v = δ * (tildeMu m v δ - Real.log δ) := by
    rw [hY_eq, integral_const_mul, integral_sub (hmem_log.integrable one_le_two)
      (integrable_const _), integral_const, probReal_univ, one_smul, ← tildeMu_def]
  have hvar_sub := variance_eq_sub hY_mem
  simp only [Pi.pow_apply, hY_mean] at hvar_sub
  rw [← hvar_sub, variance_eq_integral hY_mem.aemeasurable, hY_mean,
    tildeVarUnit_eq_variance m v hδ.le, variance_eq_integral hmem_log.aemeasurable,
    ← integral_const_mul, ← tildeMu_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hx : Y x = δ * (Real.log (δ + Real.exp x) - Real.log δ) := congrFun hY_eq x
  dsimp only
  rw [hx]
  ring

/-- Large-shift `n`-sample variance asymptotic
`δ ^ 2 * tildeSigmaSq n m v δ → ((exp v - 1) * exp (2 * m + v)) / n` as `δ → ∞`. -/
theorem tendsto_sq_mul_tildeSigmaSq_atTop (n : ℕ) (m : ℝ) (v : ℝ≥0) :
    Tendsto (fun δ : ℝ ↦ δ ^ 2 * tildeSigmaSq n m v δ) atTop
      (𝓝 (((Real.exp (v : ℝ) - 1) * Real.exp (2 * m + (v : ℝ))) / n)) := by
  refine ((tendsto_sq_mul_tildeVarUnit_atTop m v).div_const (n : ℝ)).congr fun δ ↦ ?_
  rw [tildeSigmaSq_def, mul_div_assoc]

/-- Limiting normal-approximation CDF
`1 - gaussianQ ((γ - n * exp (m + v / 2)) / (√(n * (exp v - 1)) * exp (m + v / 2)))` obtained from
`largeNCdfApprox n m v δ γ` in the fixed-`n`, `δ → ∞` limit. -/
def largeNDeltaLimitCdf (n : ℕ) (m : ℝ) (v : ℝ≥0) (γ : ℝ) : ℝ :=
  1 - gaussianQ ((γ - (n : ℝ) * Real.exp (m + (v : ℝ) / 2)) /
    (√((n : ℝ) * (Real.exp (v : ℝ) - 1)) * Real.exp (m + (v : ℝ) / 2)))

/-- Defining formula for `largeNDeltaLimitCdf`. -/
theorem largeNDeltaLimitCdf_def (n : ℕ) (m : ℝ) (v : ℝ≥0) (γ : ℝ) :
    largeNDeltaLimitCdf n m v γ =
      1 - gaussianQ ((γ - (n : ℝ) * Real.exp (m + (v : ℝ) / 2)) /
        (√((n : ℝ) * (Real.exp (v : ℝ) - 1)) * Real.exp (m + (v : ℝ) / 2))) := by
  rw [largeNDeltaLimitCdf]

/-- For all parameters `(n, m, v, γ)`, `largeNDeltaLimitCdf n m v γ` is strictly positive. -/
theorem largeNDeltaLimitCdf_pos (n : ℕ) (m : ℝ) (v : ℝ≥0) (γ : ℝ) :
    0 < largeNDeltaLimitCdf n m v γ := by
  rw [largeNDeltaLimitCdf_def]
  exact sub_pos.mpr (gaussianQ_lt_one _)

/-- At the exact sum expectation `γ = n * exp (m + v / 2)`, `largeNDeltaLimitCdf` equals `1 / 2`. -/
theorem largeNDeltaLimitCdf_mul_mean (n : ℕ) (m : ℝ) (v : ℝ≥0) :
    largeNDeltaLimitCdf n m v ((n : ℝ) * Real.exp (m + (v : ℝ) / 2)) = 1 / 2 := by
  rw [largeNDeltaLimitCdf_def, sub_self, zero_div, gaussianQ_zero]
  norm_num

/-- **Fixed-`n`, `δ → ∞` limit of `largeNCdfApprox`.** For fixed `0 < n`, `m : ℝ`, `v ≠ 0`, and
`γ : ℝ`, `largeNCdfApprox n m v δ γ` converges as `δ → ∞` to `largeNDeltaLimitCdf n m v γ`. -/
theorem tendsto_largeNCdfApprox_atTop_delta {n : ℕ} (hn : 0 < n) (m : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) :
    Tendsto (fun δ : ℝ ↦ largeNCdfApprox n m v δ γ) atTop
      (𝓝 (largeNDeltaLimitCdf n m v γ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hev_pos : 0 < Real.exp (v : ℝ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hv_pos)
  set μe : ℝ := Real.exp (m + (v : ℝ) / 2)
  have hnum : Tendsto
      (fun δ : ℝ ↦ (n : ℝ) * (δ * Real.log (1 + (γ / n) / δ) -
        δ * (tildeMu m v δ - Real.log δ)))
      atTop (𝓝 (γ - (n : ℝ) * μe)) := by
    have hsub := ((tendsto_mul_log_one_add_div_atTop (γ / n)).sub
      (tendsto_mul_tildeMu_sub_log_atTop m v)).const_mul (n : ℝ)
    have heq : (n : ℝ) * (γ / n - μe) = γ - (n : ℝ) * μe := by
      rw [mul_sub, mul_div_cancel₀ γ hn_pos.ne']
    rwa [heq] at hsub
  have hden : Tendsto
      (fun δ : ℝ ↦ √((n : ℝ) * (δ ^ 2 * tildeVarUnit m v δ)))
      atTop (𝓝 (√((n : ℝ) * (Real.exp (v : ℝ) - 1)) * μe)) := by
    have h1 := ((tendsto_sq_mul_tildeVarUnit_atTop m v).const_mul (n : ℝ)).sqrt
    have hlim_sqrt : √((n : ℝ) * ((Real.exp (v : ℝ) - 1) * Real.exp (2 * m + (v : ℝ)))) =
        √((n : ℝ) * (Real.exp (v : ℝ) - 1)) * μe := by
      have hexp : Real.exp (2 * m + (v : ℝ)) = μe ^ 2 := by
        dsimp only [μe]; rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp, ← mul_assoc, Real.sqrt_mul (mul_nonneg hn_pos.le hev_pos.le),
        Real.sqrt_sq (Real.exp_pos _).le]
    rwa [hlim_sqrt] at h1
  have hden_pos : 0 < √((n : ℝ) * (Real.exp (v : ℝ) - 1)) * μe :=
    mul_pos (Real.sqrt_pos.mpr (mul_pos hn_pos hev_pos)) (Real.exp_pos _)
  have hquot := hnum.div hden hden_pos.ne'
  have hcomp : Tendsto
      (fun δ : ℝ ↦ 1 - gaussianQ
        (((n : ℝ) * (δ * Real.log (1 + (γ / n) / δ) - δ * (tildeMu m v δ - Real.log δ))) /
          √((n : ℝ) * (δ ^ 2 * tildeVarUnit m v δ))))
      atTop (𝓝 (largeNDeltaLimitCdf n m v γ)) := by
    rw [largeNDeltaLimitCdf_def]
    exact tendsto_const_nhds.sub (continuous_gaussianQ.continuousAt.tendsto.comp hquot)
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (max (0 : ℝ) (-(γ / n)))] with δ hδ_max
  have hδ : 0 < δ := (le_max_left _ _).trans_lt hδ_max
  have hγδ : 0 < γ / n + δ := by linarith [(le_max_right (0 : ℝ) (-(γ / n))).trans_lt hδ_max]
  rw [largeNCdfApprox_def]
  congr 2
  have hnum_eq : ((n : ℝ) * δ) * (Real.log (γ / n + δ) - tildeMu m v δ) =
      (n : ℝ) * (δ * Real.log (1 + (γ / n) / δ) - δ * (tildeMu m v δ - Real.log δ)) := by
    have hlog_eq := log_add_sub_log_eq hδ hγδ
    calc ((n : ℝ) * δ) * (Real.log (γ / n + δ) - tildeMu m v δ)
        = (n : ℝ) * (δ * (Real.log (γ / n + δ) - Real.log δ) -
            δ * (tildeMu m v δ - Real.log δ)) := by ring
      _ = (n : ℝ) * (δ * Real.log (1 + (γ / n) / δ) -
            δ * (tildeMu m v δ - Real.log δ)) := by rw [hlog_eq]
  have hden_eq : ((n : ℝ) * δ) * √(tildeSigmaSq n m v δ) =
      √((n : ℝ) * (δ ^ 2 * tildeVarUnit m v δ)) := by
    have hnδ_nn : 0 ≤ (n : ℝ) * δ := mul_nonneg hn_pos.le hδ.le
    rw [tildeSigmaSq_def, ← Real.sqrt_sq hnδ_nn, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp [hn_pos.ne']
  rw [← hnum_eq, ← hden_eq, mul_div_mul_left _ _ (mul_pos hn_pos hδ).ne']

/-- **Fixed-`n`, `δ → ∞` limit of the complementary CDF approximation.** For fixed `0 < n`,
`m : ℝ`, `v ≠ 0`, and `γ : ℝ`, `1 - largeNCdfApprox n m v δ γ` converges as `δ → ∞` to
`1 - largeNDeltaLimitCdf n m v γ`. -/
theorem tendsto_ccdf_largeNCdfApprox_atTop_delta {n : ℕ} (hn : 0 < n) (m : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) :
    Tendsto (fun δ : ℝ ↦ 1 - largeNCdfApprox n m v δ γ) atTop
      (𝓝 (1 - largeNDeltaLimitCdf n m v γ)) :=
  tendsto_const_nhds.sub (tendsto_largeNCdfApprox_atTop_delta hn m hv γ)

/-- At every nonpositive threshold `γ ≤ 0` (`0 < n`, `v ≠ 0`), `largeNDeltaLimitCdf n m v γ`
differs strictly from `cdf (sumLogNormalMeasure n _ _) γ = 0`, and `1 - largeNCdfApprox n m v δ γ`
does not converge to `1 - cdf (sumLogNormalMeasure n _ _) γ` as `δ → ∞`. -/
theorem not_tendsto_largeNCdfApprox_sumCdf_of_nonpos {n : ℕ} (hn : 0 < n) (m : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) {γ : ℝ} (hγ : γ ≤ 0) :
    largeNDeltaLimitCdf n m v γ ≠
        cdf (sumLogNormalMeasure n (fun _ ↦ m) (fun _ ↦ v)) γ ∧
      ¬ Tendsto (fun δ : ℝ ↦ 1 - largeNCdfApprox n m v δ γ) atTop
        (𝓝 (1 - cdf (sumLogNormalMeasure n (fun _ ↦ m) (fun _ ↦ v)) γ)) := by
  have hcdf0 : cdf (sumLogNormalMeasure n (fun _ ↦ m) (fun _ ↦ v)) γ = 0 :=
    cdf_sumLogNormalMeasure_of_le hn _ _ hγ
  have hne : largeNDeltaLimitCdf n m v γ ≠
      cdf (sumLogNormalMeasure n (fun _ ↦ m) (fun _ ↦ v)) γ := by
    rw [hcdf0]; exact (largeNDeltaLimitCdf_pos n m v γ).ne'
  refine ⟨hne, fun ht ↦ hne ?_⟩
  have heq := tendsto_nhds_unique (tendsto_ccdf_largeNCdfApprox_atTop_delta hn m hv γ) ht
  linarith

/-- For every `0 < n`, `m : ℝ`, and `v ≠ 0`, there exists a strictly positive threshold `γ > 0`
at which `cdf (sumLogNormalMeasure n _ _) γ < largeNDeltaLimitCdf n m v γ` and
`1 - largeNCdfApprox n m v δ γ` does not converge to `1 - cdf (sumLogNormalMeasure n _ _) γ` as
`δ → ∞`. -/
theorem exists_pos_gamma_not_tendsto_ccdf_largeNCdfApprox {n : ℕ} (hn : 0 < n) (m : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ γ : ℝ, 0 < γ ∧
      cdf (sumLogNormalMeasure n (fun _ ↦ m) (fun _ ↦ v)) γ <
        largeNDeltaLimitCdf n m v γ ∧
      ¬ Tendsto (fun δ : ℝ ↦ 1 - largeNCdfApprox n m v δ γ) atTop
        (𝓝 (1 - cdf (sumLogNormalMeasure n (fun _ ↦ m) (fun _ ↦ v)) γ)) := by
  have hlim0 := tendsto_cdf_prodShiftedLogNormalMeasure_nhdsGT_zero hn
    (fun _ ↦ m) (fun _ ↦ v) (δ := 0) le_rfl
  have hc_pos : 0 < largeNDeltaLimitCdf n m v 0 := largeNDeltaLimitCdf_pos n m v 0
  have hev : ∀ᶠ γ : ℝ in 𝓝[>] 0, 0 < γ ∧
      cdf (prodShiftedLogNormalMeasure n (fun _ ↦ m) (fun _ ↦ v) 0) ((γ / n + 0) ^ n) <
        largeNDeltaLimitCdf n m v 0 :=
    Filter.Eventually.and self_mem_nhdsWithin ((tendsto_order.mp hlim0).2 _ hc_pos)
  obtain ⟨γ, hγ_pos, hγ_lt⟩ := hev.exists
  have hmono : largeNDeltaLimitCdf n m v 0 ≤ largeNDeltaLimitCdf n m v γ := by
    rw [largeNDeltaLimitCdf_def, largeNDeltaLimitCdf_def]
    have hv_nn : 0 ≤ Real.exp (v : ℝ) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (NNReal.coe_nonneg v))
    have hden_nn : 0 ≤ √((n : ℝ) * (Real.exp (v : ℝ) - 1)) * Real.exp (m + (v : ℝ) / 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    exact sub_le_sub_left (antitone_gaussianQ
      (div_le_div_of_nonneg_right (sub_le_sub_right hγ_pos.le _) hden_nn)) 1
  have hstrict : cdf (sumLogNormalMeasure n (fun _ ↦ m) (fun _ ↦ v)) γ <
      largeNDeltaLimitCdf n m v γ :=
    ((cdf_sumLogNormalMeasure_le_cdf_prodShiftedLogNormalMeasure hn _ _ le_rfl γ).trans_lt
      hγ_lt).trans_le hmono
  refine ⟨γ, hγ_pos, hstrict, fun ht ↦ hstrict.ne ?_⟩
  have heq := tendsto_nhds_unique ht (tendsto_ccdf_largeNCdfApprox_atTop_delta hn m hv γ)
  linarith

/-- Explicit positive-threshold discrepancy for `n = 1` (`v ≠ 0`) at the lognormal mean
`γ = exp (m + v / 2)`: `largeNDeltaLimitCdf 1 m v γ = 1 / 2`, whereas the exact CDF equals
`1 - gaussianQ (√v / 2) > 1 / 2`, so the two values are strictly unequal. -/
theorem largeNDeltaLimitCdf_one_at_mean (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    largeNDeltaLimitCdf 1 m v (Real.exp (m + (v : ℝ) / 2)) = 1 / 2 ∧
      cdf (sumLogNormalMeasure 1 (fun _ ↦ m) (fun _ ↦ v))
        (Real.exp (m + (v : ℝ) / 2)) = 1 - gaussianQ (√(v : ℝ) / 2) ∧
      1 / 2 < cdf (sumLogNormalMeasure 1 (fun _ ↦ m) (fun _ ↦ v))
        (Real.exp (m + (v : ℝ) / 2)) ∧
      largeNDeltaLimitCdf 1 m v (Real.exp (m + (v : ℝ) / 2)) ≠
        cdf (sumLogNormalMeasure 1 (fun _ ↦ m) (fun _ ↦ v))
          (Real.exp (m + (v : ℝ) / 2)) := by
  set γ : ℝ := Real.exp (m + (v : ℝ) / 2)
  have hlim : largeNDeltaLimitCdf 1 m v γ = 1 / 2 := by
    simpa only [Nat.cast_one, one_mul] using largeNDeltaLimitCdf_mul_mean 1 m v
  have hsum1 : sumLogNormalMeasure 1 (fun _ ↦ m) (fun _ ↦ v) = logNormalMeasure m v := by
    rw [sumLogNormalMeasure_def]
    have hf : (fun y : Fin 1 → ℝ ↦ ∑ i : Fin 1, y i) = Function.eval (0 : Fin 1) := by
      ext y; simp
    rw [hf]
    exact (measurePreserving_eval (fun _ : Fin 1 ↦ logNormalMeasure m v) 0).map_eq
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsq_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hv_pos
  have hcdf : cdf (sumLogNormalMeasure 1 (fun _ ↦ m) (fun _ ↦ v)) γ =
      1 - gaussianQ (√(v : ℝ) / 2) := by
    rw [hsum1, ← shiftedLogNormalMeasure_zero,
      cdf_shiftedLogNormalMeasure_of_gt hv (Real.exp_pos _), sub_zero]
    congr 2
    rw [Real.log_exp]
    have harg : (m + (v : ℝ) / 2 - m) / √(v : ℝ) = (√(v : ℝ) ^ 2 / 2) / √(v : ℝ) := by
      rw [Real.sq_sqrt hv_pos.le]; ring
    rw [harg]
    field_simp [hsq_pos.ne']
  have hgt : 1 / 2 < cdf (sumLogNormalMeasure 1 (fun _ ↦ m) (fun _ ↦ v)) γ := by
    rw [hcdf]
    have hq : gaussianQ (√(v : ℝ) / 2) < 1 / 2 := by
      rw [← gaussianQ_zero]
      exact strictAnti_gaussianQ (half_pos hsq_pos)
    linarith
  exact ⟨hlim, hcdf, hgt, fun heq ↦ (hlim ▸ heq ▸ hgt).false⟩

/-- Elementary i.i.d. product lower bound on `cdf (sumLogNormalMeasure n _ _) γ` obtained from the
coordinatewise event `{y | ∀ i, y i ≤ γ / n} ⊆ {y | ∑ i, y i ≤ γ}` (`0 < n`, `v ≠ 0`, `0 < γ`). -/
theorem pow_le_cdf_sumLogNormalMeasure {n : ℕ} (hn : 0 < n) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {γ : ℝ} (hγ : 0 < γ) :
    (1 - gaussianQ ((Real.log (γ / n) - m) / √(v : ℝ))) ^ n ≤
      cdf (sumLogNormalMeasure n (fun _ ↦ m) (fun _ ↦ v)) γ := by
  let μ_pi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ logNormalMeasure m v
  have hsum_m : Measurable (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i) :=
    Finset.univ.measurable_sum fun i _ ↦ measurable_pi_apply i
  rw [sumLogNormalMeasure_def, Measure.cdf_map μ_pi _ hsum_m.aemeasurable]
  have hsub : Set.univ.pi (fun _ : Fin n ↦ Iic (γ / n)) ⊆
      {y : Fin n → ℝ | ∑ i : Fin n, y i ≤ γ} := by
    intro y hy
    simp only [Set.mem_pi, mem_univ, forall_true_left, mem_Iic] at hy
    change ∑ i : Fin n, y i ≤ γ
    calc ∑ i : Fin n, y i ≤ ∑ _ : Fin n, (γ / n) := Finset.sum_le_sum fun i _ ↦ hy i
      _ = (n : ℝ) * (γ / n) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = γ := mul_div_cancel₀ γ (Nat.cast_ne_zero.mpr hn.ne')
  refine le_trans ?_ (measureReal_mono hsub)
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_fin]
  refine le_of_eq ?_
  congr 1
  rw [← measureReal_def, ← cdf_eq_real, ← shiftedLogNormalMeasure_zero,
    cdf_shiftedLogNormalMeasure_of_gt hv (div_pos hγ (Nat.cast_pos.mpr hn)), sub_zero]

/-- For `n = 1` and **every** `m : ℝ` and `v ≠ 0`, at `γ = exp (m + v / 2) > 0` there exists a
strictly positive shift `δ > 0` such that the complementary CDF approximation
`1 - largeNCdfApprox 1 m v δ γ` strictly exceeds the true complementary CDF
`1 - cdf (sumLogNormalMeasure 1 _ _) γ`. -/
theorem exists_pos_delta_ccdf_one_lt_ccdf_largeNCdfApprox (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧
      1 - cdf (sumLogNormalMeasure 1 (fun _ ↦ m) (fun _ ↦ v))
          (Real.exp (m + (v : ℝ) / 2)) <
        1 - largeNCdfApprox 1 m v δ (Real.exp (m + (v : ℝ) / 2)) := by
  set γ : ℝ := Real.exp (m + (v : ℝ) / 2)
  obtain ⟨hlim, -, hgt, -⟩ := largeNDeltaLimitCdf_one_at_mean m hv
  have ht := tendsto_largeNCdfApprox_atTop_delta zero_lt_one m hv γ
  rw [hlim] at ht
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_order.mp ht).2 _ hgt)).exists
  exact ⟨δ, hδ_pos, sub_lt_sub_left hδ_lt 1⟩

/-- **Non-lower-bound property of the large-`N` CCDF approximation.** For every sample size `0 < n`
and log-mean `m : ℝ`, there exist `v ≠ 0`, `δ > 0`, and `γ > 0` such that
`1 - cdf (sumLogNormalMeasure n _ _) γ < 1 - largeNCdfApprox n m v δ γ`, demonstrating that the
normal approximation to the shifted geometric mean is not a universal lower bound on the sum
complementary CDF. -/
theorem exists_pos_ccdf_lt_ccdf_largeNCdfApprox {n : ℕ} (hn : 0 < n) (m : ℝ) :
    ∃ (v : ℝ≥0) (δ γ : ℝ), v ≠ 0 ∧ 0 < δ ∧ 0 < γ ∧
      1 - cdf (sumLogNormalMeasure n (fun _ ↦ m) (fun _ ↦ v)) γ <
        1 - largeNCdfApprox n m v δ γ := by
  have hpow_lim : Tendsto (fun t : ℝ ↦ (1 - gaussianQ t) ^ n) atTop (𝓝 1) := by
    simpa only [sub_zero, one_pow] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_gaussianQ_atTop).pow n
  obtain ⟨t, ht_pos, ht_gt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_order.mp hpow_lim).1 (1 / 2) (by norm_num))).exists
  let v : ℝ≥0 := NNReal.mk ((2 * t) ^ 2) (sq_nonneg (2 * t))
  have hv : v ≠ 0 := fun h0 ↦
    (mul_pos zero_lt_two ht_pos).ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h0))
  set γ : ℝ := (n : ℝ) * Real.exp (m + (v : ℝ) / 2)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hγ_pos : 0 < γ := mul_pos hn_pos (Real.exp_pos _)
  have harg : (Real.log (γ / n) - m) / √(v : ℝ) = t := by
    have hsqrt_v : √(v : ℝ) = 2 * t := Real.sqrt_sq (by positivity)
    dsimp only [γ]
    rw [mul_div_cancel_left₀ _ hn_pos.ne', Real.log_exp, hsqrt_v, NNReal.coe_mk]
    field_simp [ht_pos.ne']
    ring
  have hcdf_gt : 1 / 2 < cdf (sumLogNormalMeasure n (fun _ ↦ m) (fun _ ↦ v)) γ :=
    ht_gt.trans_le (harg ▸ pow_le_cdf_sumLogNormalMeasure hn m hv hγ_pos)
  have ht_delta := tendsto_largeNCdfApprox_atTop_delta hn m hv γ
  rw [largeNDeltaLimitCdf_mul_mean n m v] at ht_delta
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_order.mp ht_delta).2 _ hcdf_gt)).exists
  exact ⟨v, δ, γ, hv, hδ_pos, hγ_pos, sub_lt_sub_left hδ_lt 1⟩

end Papers.arxiv_2405_09283
