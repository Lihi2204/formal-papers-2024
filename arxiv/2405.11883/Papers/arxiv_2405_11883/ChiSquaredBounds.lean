module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianya Li, Yongpeng Wu, Junyuan Gao, Wenjun
   Zhang, Xiang-Gen Xia, Derrick Wing Kwan Ng, Chengshan Xiao, "Asynchronous MIMO-OFDM Massive
   Unsourced Random Access with Codeword Collisions", arXiv:2405.11883 (v1),
   https://arxiv.org/abs/2405.11883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Quantile
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Quantile
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gamma.Quantile
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Chi-Squared Tail Bounds for GB-CR² Path Validation

This module formalizes the chi-squared probability bounds underlying the Graph-Based Collision
Resolution and Channel Reconstruction (GB-CR²) path validation criterion in Section 3.3,
Remark 1, Section 5.2, and Appendix A of
*Asynchronous MIMO-OFDM Massive Unsourced Random Access with Codeword Collisions*.

## Main results

* `Papers.arxiv_2405_11883.hasLaw_sum_norm_sq_properComplexGaussian`:
  If `Z` is a centered isotropic proper complex Gaussian vector with entrywise variance `σSq > 0`,
  then `∑ i, ‖Z i‖ ^ 2` has law `(chiSquaredMeasure (2 * Fintype.card ι)).map ((σSq / 2) * ·)`.
* `Papers.arxiv_2405_11883.hasLaw_frobenius_norm_sq_properComplexGaussian`:
  Specialization to `S × M` complex random matrices under the Frobenius norm.
* `Papers.arxiv_2405_11883.measureReal_frobenius_norm_sq_lt` and
  `Papers.arxiv_2405_11883.measureReal_lt_frobenius_norm_sq`:
  Exact CDF representations of the lower and upper tails of `‖H‖ ^ 2`.
* `Papers.arxiv_2405_11883.prop1_valid_path_false_rejection_lt`:
  Proposition 1 (Appendix A, Eq. (35)–(36)), bounding the probability that a valid path violates
  the pairwise norm criterion Eq. (34) without assuming independence of `H₁` and `H₂`.
* `Papers.arxiv_2405_11883.strictMonoOn_chiSquaredQuantile_ratio_Ioo` and
  `Papers.arxiv_2405_11883.remark1_sigmaSq_lt_max`:
  Remark 1, showing strict monotonicity of the quantile ratio on `(0, 1)` and that `σSq` must be
  strictly smaller than `max σ₁Sq σ₂Sq` whenever `δ ∈ (0, 1]`.
* `Papers.arxiv_2405_11883.equ53_invalid_path_false_alarm_lt`:
  Section 5.2, Eq. (53), bounding the false-alarm probability that two nodes on an invalid path
  satisfy Eq. (34).
* `Papers.arxiv_2405_11883.prop1_nonvacuity` and
  `Papers.arxiv_2405_11883.equ53_nonvacuity`:
  Joint non-vacuity witnesses on explicit probability spaces.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped Matrix ComplexOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2405_11883

/-! ### Complex Gaussian Frobenius Norm-Squared Law -/

private theorem complexGaussianRealCovariance_smul_one
    (ι : Type*) [DecidableEq ι] (σSq : ℝ) :
    complexGaussianRealCovariance ((σSq : ℂ) • (1 : Matrix ι ι ℂ)) =
      (σSq / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
  ext a b
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      by_cases hij : i = j <;>
        simp [complexGaussianRealCovariance_inl_inl, hij]
    | inr j =>
      by_cases hij : i = j <;>
        simp [complexGaussianRealCovariance_inl_inr, hij]
  | inr i =>
    cases b with
    | inl j =>
      by_cases hij : i = j <;>
        simp [complexGaussianRealCovariance_inr_inl, hij]
    | inr j =>
      by_cases hij : i = j <;>
        simp [complexGaussianRealCovariance_inr_inr, hij]

private theorem norm_sq_complexToRealEuclidean {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    ‖complexToRealEuclidean ι z‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_complexToRealEuclidean]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, neg_mul, sub_neg_eq_add, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply]

/-- A centered isotropic proper complex Gaussian vector `Z : Ω → ι → ℂ` with entrywise
variance `σSq > 0` has squared Euclidean norm distributed as `(σSq / 2)` times a
chi-squared law with `2 * Fintype.card ι` degrees of freedom. -/
theorem hasLaw_sum_norm_sq_properComplexGaussian
    {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ι → ℂ} {σSq : ℝ} (hσ : 0 < σSq)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P) :
    HasLaw (fun ω ↦ ∑ i, ‖Z ω i‖ ^ 2)
      ((chiSquaredMeasure (2 * Fintype.card ι)).map ((σSq / 2) * ·)) P := by
  have hreal :
      HasLaw (fun ω ↦ complexToRealEuclidean ι (Z ω))
        (multivariateGaussian 0 ((σSq / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))) P := by
    have h := hZ.complexToRealEuclidean_properComplexGaussianMeasure
    rwa [map_zero, complexGaussianRealCovariance_smul_one] at h
  have hscale :
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))).map (fun x ↦ √(σSq / 2) • x) =
        multivariateGaussian 0 ((σSq / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) := by
    have hm := map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (ι ⊕ ι)) (Matrix.PosSemidef.one (n := ι ⊕ ι) (R := ℝ))
      (0 : EuclideanSpace ℝ (ι ⊕ ι)) √(σSq / 2)
    simp only [zero_add, smul_zero, multivariateGaussian_zero_one,
      Real.sq_sqrt (half_pos hσ).le] at hm
    exact hm
  have hchi :
      (multivariateGaussian 0 ((σSq / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).map
          (fun x ↦ ‖x‖ ^ 2) =
        (chiSquaredMeasure (2 * Fintype.card ι)).map ((σSq / 2) * ·) := by
    rw [← hscale, Measure.map_map (by fun_prop) (by fun_prop)]
    have hfun : ((fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ ‖x‖ ^ 2) ∘
          fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ √(σSq / 2) • x) =
        (fun t : ℝ ↦ (σSq / 2) * t) ∘ (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ ‖x‖ ^ 2) := by
      ext x
      simp only [Function.comp_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (half_pos hσ).le]
    rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop), stdGaussian_map_norm_sq]
    have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (ι ⊕ ι)) : ℝ) = 2 * Fintype.card ι := by
      rw [finrank_euclideanSpace]
      simp [Fintype.card_sum]
      ring
    rw [hdim]
  have hnorm :
      HasLaw (fun ω ↦ ‖complexToRealEuclidean ι (Z ω)‖ ^ 2)
        ((chiSquaredMeasure (2 * Fintype.card ι)).map ((σSq / 2) * ·)) P :=
    (HasLaw.mk (by fun_prop : AEMeasurable (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ ‖x‖ ^ 2) _)
      hchi).fun_comp hreal
  refine hnorm.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact (norm_sq_complexToRealEuclidean (Z ω)).symm

/-- For a centered isotropic proper complex Gaussian random matrix
`H : Ω → Matrix (Fin S) (Fin M) ℂ` with entrywise variance `σSq > 0`, `‖H‖ ^ 2` (Frobenius norm
squared) has law `(chiSquaredMeasure (2 * S * M)).map ((σSq / 2) * ·)`. -/
theorem hasLaw_frobenius_norm_sq_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S M : ℕ}
    {H : Ω → Matrix (Fin S) (Fin M) ℂ} {σSq : ℝ} (hσ : 0 < σSq)
    (hH : HasLaw (fun ω ↦ (H ω).vec) (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P) :
    HasLaw (fun ω ↦ ‖H ω‖ ^ 2)
      ((chiSquaredMeasure (2 * S * M)).map ((σSq / 2) * ·)) P := by
  have hsum := hasLaw_sum_norm_sq_properComplexGaussian hσ hH
  have hcard : (2 * Fintype.card (Fin M × Fin S) : ℝ) = (2 * S * M : ℝ) := by
    simp [Fintype.card_prod]
    ring
  rw [hcard] at hsum
  refine hsum.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Complex.normSq_eq_norm_sq]

private theorem measureReal_chiSquared_scale_Iio
    {k c α : ℝ} (hk : 0 < k) (hc : 0 < c) :
    ((chiSquaredMeasure k).map (c * ·)).real (Iio α) = cdf (chiSquaredMeasure k) (α / c) := by
  have : IsProbabilityMeasure (chiSquaredMeasure k) := isProbabilityMeasure_chiSquaredMeasure hk.le
  have : NullSingletonClass (chiSquaredMeasure k) := nullSingletonClass_chiSquaredMeasure hk
  rw [Measure.real_def, Measure.map_apply (by fun_prop) measurableSet_Iio]
  have hpre : (c * ·) ⁻¹' Iio α = Iio (α / c) := by
    ext x
    simp [lt_div_iff₀' hc]
  rw [hpre, ← Measure.real_def]
  have hIic : Iic (α / c) = Iio (α / c) ∪ {α / c} := Iio_union_right.symm
  have hdisj : Disjoint (Iio (α / c)) {α / c} := by
    simp [Set.disjoint_singleton_right]
  have hsing : (chiSquaredMeasure k).real {α / c} = 0 := by
    simp [Measure.real_def, chiSquaredMeasure_singleton hk]
  have hcdf : (chiSquaredMeasure k).real (Iic (α / c)) = cdf (chiSquaredMeasure k) (α / c) :=
    (cdf_eq_real (chiSquaredMeasure k) (α / c)).symm
  have hunion : (chiSquaredMeasure k).real (Iic (α / c)) =
      (chiSquaredMeasure k).real (Iio (α / c)) + (chiSquaredMeasure k).real {α / c} := by
    rw [hIic, measureReal_union hdisj (measurableSet_singleton _)]
  linarith

private theorem measureReal_chiSquared_scale_Iic
    {k c α : ℝ} (hk : 0 < k) (hc : 0 < c) :
    ((chiSquaredMeasure k).map (c * ·)).real (Iic α) = cdf (chiSquaredMeasure k) (α / c) := by
  have : IsProbabilityMeasure (chiSquaredMeasure k) := isProbabilityMeasure_chiSquaredMeasure hk.le
  rw [Measure.real_def, Measure.map_apply (by fun_prop) measurableSet_Iic]
  have hpre : (c * ·) ⁻¹' Iic α = Iic (α / c) := by
    ext x
    simp [le_div_iff₀' hc]
  rw [hpre, ← Measure.real_def, cdf_eq_real]

private theorem measureReal_chiSquared_scale_Ioi
    {k c α : ℝ} (hk : 0 < k) (hc : 0 < c) :
    ((chiSquaredMeasure k).map (c * ·)).real (Ioi α) =
      1 - cdf (chiSquaredMeasure k) (α / c) := by
  have : IsProbabilityMeasure (chiSquaredMeasure k) := isProbabilityMeasure_chiSquaredMeasure hk.le
  rw [Measure.real_def, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have hpre : (c * ·) ⁻¹' Ioi α = Ioi (α / c) := by
    ext x
    simp [div_lt_iff₀' hc]
  rw [hpre, ← Measure.real_def, Measure.measureReal_Ioi_eq_one_sub_cdf]

/-- Exact CDF formula for the lower tail `P{‖H‖² < α}` of a centered isotropic proper complex
Gaussian matrix. -/
theorem measureReal_frobenius_norm_sq_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    {H : Ω → Matrix (Fin S) (Fin M) ℂ} {σSq : ℝ} (hσ : 0 < σSq)
    (hH : HasLaw (fun ω ↦ (H ω).vec) (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P)
    (α : ℝ) :
    P.real {ω | ‖H ω‖ ^ 2 < α} = cdf (chiSquaredMeasure (2 * S * M)) (2 * α / σSq) := by
  have hlaw := hasLaw_frobenius_norm_sq_properComplexGaussian hσ hH
  have hk : (0 : ℝ) < 2 * S * M := by positivity
  rw [hlaw.measureReal_eq measurableSet_Iio]
  change ((chiSquaredMeasure (2 * S * M)).map ((σSq / 2) * ·)).real (Iio α) = _
  rw [measureReal_chiSquared_scale_Iio hk (half_pos hσ)]
  ring_nf

/-- Exact CDF formula for the closed lower tail `P{‖H‖² ≤ α}`. -/
theorem measureReal_frobenius_norm_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    {H : Ω → Matrix (Fin S) (Fin M) ℂ} {σSq : ℝ} (hσ : 0 < σSq)
    (hH : HasLaw (fun ω ↦ (H ω).vec) (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P)
    (α : ℝ) :
    P.real {ω | ‖H ω‖ ^ 2 ≤ α} = cdf (chiSquaredMeasure (2 * S * M)) (2 * α / σSq) := by
  have hlaw := hasLaw_frobenius_norm_sq_properComplexGaussian hσ hH
  have hk : (0 : ℝ) < 2 * S * M := by positivity
  rw [hlaw.measureReal_eq measurableSet_Iic]
  change ((chiSquaredMeasure (2 * S * M)).map ((σSq / 2) * ·)).real (Iic α) = _
  rw [measureReal_chiSquared_scale_Iic hk (half_pos hσ)]
  ring_nf

/-- Exact survival-function formula for the upper tail `P{α < ‖H‖²}`. -/
theorem measureReal_lt_frobenius_norm_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    {H : Ω → Matrix (Fin S) (Fin M) ℂ} {σSq : ℝ} (hσ : 0 < σSq)
    (hH : HasLaw (fun ω ↦ (H ω).vec) (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P)
    (α : ℝ) :
    P.real {ω | α < ‖H ω‖ ^ 2} =
      1 - cdf (chiSquaredMeasure (2 * S * M)) (2 * α / σSq) := by
  have hlaw := hasLaw_frobenius_norm_sq_properComplexGaussian hσ hH
  have hk : (0 : ℝ) < 2 * S * M := by positivity
  rw [hlaw.measureReal_eq measurableSet_Ioi]
  change ((chiSquaredMeasure (2 * S * M)).map ((σSq / 2) * ·)).real (Ioi α) = _
  rw [measureReal_chiSquared_scale_Ioi hk (half_pos hσ)]
  ring_nf

private theorem chiSquared_cdf_lt_of_lt_quantile
    {k u y : ℝ} (hu : u ∈ Ioo 0 1) (hy : y < (chiSquaredMeasure k).quantile u) :
    cdf (chiSquaredMeasure k) y < u :=
  (Measure.lt_quantile_iff (chiSquaredMeasure k) hu.1 hu.2).1 hy

private theorem chiSquared_one_sub_cdf_lt_of_quantile_lt
    {k u y : ℝ} (hk : 0 < k) (hu : u ∈ Ioo 0 1)
    (hy : (chiSquaredMeasure k).quantile (1 - u) < y) :
    1 - cdf (chiSquaredMeasure k) y < u := by
  have h1u : 1 - u ∈ Ioo 0 1 := ⟨sub_pos.2 hu.2, sub_lt_self 1 hu.1⟩
  rw [quantile_chiSquaredMeasure hk.le h1u] at hy
  have hy' : inverseRegularizedGamma (k / 2) (1 - u) < y / 2 := by linarith
  have hreg := (inverseRegularizedGamma_lt_iff (half_pos hk) h1u).1 hy'
  rw [← cdf_chiSquaredMeasure_eq hk y] at hreg
  linarith

private theorem measureReal_frobenius_norm_sq_lt_of_lt_quantile
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    {H : Ω → Matrix (Fin S) (Fin M) ℂ} {σSq u α : ℝ} (hσ : 0 < σSq)
    (hu : u ∈ Ioo 0 1)
    (hH : HasLaw (fun ω ↦ (H ω).vec) (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P)
    (hα : α < (σSq / 2) * (chiSquaredMeasure (2 * S * M)).quantile u) :
    P.real {ω | ‖H ω‖ ^ 2 < α} < u := by
  rw [measureReal_frobenius_norm_sq_lt hS hM hσ hH α]
  refine chiSquared_cdf_lt_of_lt_quantile hu ?_
  have hα' : 2 * α / σSq < (chiSquaredMeasure (2 * S * M)).quantile u := by
    rw [div_lt_iff₀ hσ]
    linarith
  exact hα'

private theorem measureReal_lt_frobenius_norm_sq_of_quantile_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    {H : Ω → Matrix (Fin S) (Fin M) ℂ} {σSq u α : ℝ} (hσ : 0 < σSq)
    (hu : u ∈ Ioo 0 1)
    (hH : HasLaw (fun ω ↦ (H ω).vec) (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P)
    (hα : (σSq / 2) * (chiSquaredMeasure (2 * S * M)).quantile (1 - u) < α) :
    P.real {ω | α < ‖H ω‖ ^ 2} < u := by
  have hk : (0 : ℝ) < 2 * S * M := by positivity
  rw [measureReal_lt_frobenius_norm_sq hS hM hσ hH α]
  refine chiSquared_one_sub_cdf_lt_of_quantile_lt hk hu ?_
  rw [lt_div_iff₀ hσ]
  linarith

private theorem chiSquared_quantile_pos {k u : ℝ} (hk : 0 < k) (hu : u ∈ Ioo 0 1) :
    0 < (chiSquaredMeasure k).quantile u := by
  rw [quantile_chiSquaredMeasure hk.le hu]
  exact mul_pos two_pos (inverseRegularizedGamma_pos (half_pos hk) hu)

/-! ### Proposition 1, Appendix A, and Remark 1 -/

/-- **Proposition 1 (Appendix A, Eq. (35)–(36)).**
For possibly correlated `S × M` complex Gaussian channel estimates `H₁, H₂` with component
variances `σ₁Sq, σ₂Sq > 0` and difference variance `σSq > 0`, if Eq. (36) holds for `δ ∈ (0, 2)`,
then the probability that a valid path fails the pairwise norm criterion Eq. (34) is strictly
less than `δ`. -/
theorem prop1_valid_path_false_rejection_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    {H₁ H₂ : Ω → Matrix (Fin S) (Fin M) ℂ}
    {σ₁Sq σ₂Sq σSq δ : ℝ}
    (hσ₁ : 0 < σ₁Sq) (hσ₂ : 0 < σ₂Sq) (hσ : 0 < σSq)
    (hδ : δ ∈ Ioo 0 2)
    (hH₁ : HasLaw (fun ω ↦ (H₁ ω).vec) (properComplexGaussianMeasure 0 ((σ₁Sq : ℂ) • 1)) P)
    (hH₂ : HasLaw (fun ω ↦ (H₂ ω).vec) (properComplexGaussianMeasure 0 ((σ₂Sq : ℂ) • 1)) P)
    (hDiff : HasLaw (fun ω ↦ (H₁ ω - H₂ ω).vec)
      (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P)
    (hRatio : σSq / max σ₁Sq σ₂Sq <
      (chiSquaredMeasure (2 * S * M)).quantile (δ / 2) /
        (chiSquaredMeasure (2 * S * M)).quantile (1 - δ / 2)) :
    P.real {ω | max (‖H₁ ω‖ ^ 2) (‖H₂ ω‖ ^ 2) < ‖H₁ ω - H₂ ω‖ ^ 2} < δ := by
  have hk : (0 : ℝ) < 2 * S * M := by positivity
  have hδ2 : δ / 2 ∈ Ioo 0 1 := ⟨half_pos hδ.1, by linarith [hδ.2]⟩
  have h1δ2 : 1 - δ / 2 ∈ Ioo 0 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  have hqhigh : 0 < (chiSquaredMeasure (2 * S * M)).quantile (1 - δ / 2) :=
    chiSquared_quantile_pos hk h1δ2
  have hmax : 0 < max σ₁Sq σ₂Sq := lt_max_of_lt_left hσ₁
  have hsep : (σSq / 2) * (chiSquaredMeasure (2 * S * M)).quantile (1 - δ / 2) <
      (max σ₁Sq σ₂Sq / 2) * (chiSquaredMeasure (2 * S * M)).quantile (δ / 2) := by
    have hmul := (div_lt_div_iff₀ hmax hqhigh).1 hRatio
    linarith
  obtain ⟨α, hα_lo, hα_hi⟩ := exists_between hsep
  have hsub :
      {ω | max (‖H₁ ω‖ ^ 2) (‖H₂ ω‖ ^ 2) < ‖H₁ ω - H₂ ω‖ ^ 2} ⊆
        {ω | α < ‖H₁ ω - H₂ ω‖ ^ 2} ∪
          {ω | max (‖H₁ ω‖ ^ 2) (‖H₂ ω‖ ^ 2) < α} := by
    intro ω hω
    rcases lt_or_ge α (‖H₁ ω - H₂ ω‖ ^ 2) with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr (lt_of_lt_of_le hω hge)
  have htail : P.real {ω | α < ‖H₁ ω - H₂ ω‖ ^ 2} < δ / 2 :=
    measureReal_lt_frobenius_norm_sq_of_quantile_lt hS hM hσ hδ2 hDiff hα_lo
  have hlower : P.real {ω | max (‖H₁ ω‖ ^ 2) (‖H₂ ω‖ ^ 2) < α} < δ / 2 := by
    rcases le_total σ₁Sq σ₂Sq with h12 | h21
    · rw [max_eq_right h12] at hα_hi
      have h2 := measureReal_frobenius_norm_sq_lt_of_lt_quantile hS hM hσ₂ hδ2 hH₂ hα_hi
      have hmono : P.real {ω | max (‖H₁ ω‖ ^ 2) (‖H₂ ω‖ ^ 2) < α} ≤
          P.real {ω | ‖H₂ ω‖ ^ 2 < α} :=
        measureReal_mono fun ω hω ↦ by
          simp only [mem_ofPred_eq, max_lt_iff] at hω ⊢
          exact hω.2
      exact hmono.trans_lt h2
    · rw [max_eq_left h21] at hα_hi
      have h1 := measureReal_frobenius_norm_sq_lt_of_lt_quantile hS hM hσ₁ hδ2 hH₁ hα_hi
      have hmono : P.real {ω | max (‖H₁ ω‖ ^ 2) (‖H₂ ω‖ ^ 2) < α} ≤
          P.real {ω | ‖H₁ ω‖ ^ 2 < α} :=
        measureReal_mono fun ω hω ↦ by
          simp only [mem_ofPred_eq, max_lt_iff] at hω ⊢
          exact hω.1
      exact hmono.trans_lt h1
  calc
    P.real {ω | max (‖H₁ ω‖ ^ 2) (‖H₂ ω‖ ^ 2) < ‖H₁ ω - H₂ ω‖ ^ 2}
      ≤ P.real ({ω | α < ‖H₁ ω - H₂ ω‖ ^ 2} ∪
          {ω | max (‖H₁ ω‖ ^ 2) (‖H₂ ω‖ ^ 2) < α}) := measureReal_mono hsub
    _ ≤ P.real {ω | α < ‖H₁ ω - H₂ ω‖ ^ 2} +
          P.real {ω | max (‖H₁ ω‖ ^ 2) (‖H₂ ω‖ ^ 2) < α} := measureReal_union_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add htail hlower
    _ = δ := add_halves δ

/-- Monotonicity of the quantile ratio on `(0, 2)` for any positive degrees of freedom `k`. -/
theorem strictMonoOn_chiSquaredQuantile_ratio {k : ℝ} (hk : 0 < k) :
    StrictMonoOn
      (fun δ : ℝ ↦ (chiSquaredMeasure k).quantile (δ / 2) /
        (chiSquaredMeasure k).quantile (1 - δ / 2))
      (Ioo 0 2) := by
  have : IsProbabilityMeasure (chiSquaredMeasure k) := isProbabilityMeasure_chiSquaredMeasure hk.le
  have : NullSingletonClass (chiSquaredMeasure k) := nullSingletonClass_chiSquaredMeasure hk
  have hmono : StrictMonoOn (chiSquaredMeasure k).quantile (Ioo 0 1) :=
    Measure.strictMonoOn_quantile_of_noAtoms (chiSquaredMeasure k)
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  have h1_lo : δ₁ / 2 ∈ Ioo 0 1 := ⟨half_pos hδ₁.1, by linarith [hδ₁.2]⟩
  have h2_lo : δ₂ / 2 ∈ Ioo 0 1 := ⟨half_pos hδ₂.1, by linarith [hδ₂.2]⟩
  have h1_hi : 1 - δ₁ / 2 ∈ Ioo 0 1 := ⟨by linarith [hδ₁.2], by linarith [hδ₁.1]⟩
  have h2_hi : 1 - δ₂ / 2 ∈ Ioo 0 1 := ⟨by linarith [hδ₂.2], by linarith [hδ₂.1]⟩
  have hnum : (chiSquaredMeasure k).quantile (δ₁ / 2) <
      (chiSquaredMeasure k).quantile (δ₂ / 2) := hmono h1_lo h2_lo (by linarith)
  have hden : (chiSquaredMeasure k).quantile (1 - δ₂ / 2) <
      (chiSquaredMeasure k).quantile (1 - δ₁ / 2) := hmono h2_hi h1_hi (by linarith)
  exact div_lt_div₀ hnum hden.le (chiSquared_quantile_pos hk h2_lo).le
    (chiSquared_quantile_pos hk h2_hi)

/-- **Remark 1 (Monotonicity on `(0, 1)`).**
The quantile ratio `δ ↦ Γ_k⁻¹(δ / 2) / Γ_k⁻¹(1 - δ / 2)` is strictly increasing on `(0, 1)` for
`k > 0`. -/
theorem strictMonoOn_chiSquaredQuantile_ratio_Ioo {k : ℝ} (hk : 0 < k) :
    StrictMonoOn
      (fun δ : ℝ ↦ (chiSquaredMeasure k).quantile (δ / 2) /
        (chiSquaredMeasure k).quantile (1 - δ / 2))
      (Ioo 0 1) :=
  (strictMonoOn_chiSquaredQuantile_ratio hk).mono fun _ h ↦ ⟨h.1, h.2.trans one_lt_two⟩

/-- **Remark 1 (Variance Ordering).**
For any `δ ∈ (0, 1]` and `k > 0`, Eq. (36) implies `σSq < max σ₁Sq σ₂Sq`. -/
theorem remark1_sigmaSq_lt_max
    {k σ₁Sq σ₂Sq σSq δ : ℝ} (hk : 0 < k) (hmax : 0 < max σ₁Sq σ₂Sq)
    (hδ : δ ∈ Ioc 0 1)
    (hRatio : σSq / max σ₁Sq σ₂Sq <
      (chiSquaredMeasure k).quantile (δ / 2) /
        (chiSquaredMeasure k).quantile (1 - δ / 2)) :
    σSq < max σ₁Sq σ₂Sq := by
  have hle : (chiSquaredMeasure k).quantile (δ / 2) /
      (chiSquaredMeasure k).quantile (1 - δ / 2) ≤ 1 := by
    have hmon := (strictMonoOn_chiSquaredQuantile_ratio hk).monotoneOn
      ⟨hδ.1, hδ.2.trans_lt one_lt_two⟩ ⟨zero_lt_one, one_lt_two⟩ hδ.2
    have hratio1 :
        (chiSquaredMeasure k).quantile ((1 : ℝ) / 2) /
          (chiSquaredMeasure k).quantile (1 - (1 : ℝ) / 2) = 1 := by
      have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
      have hpos := chiSquared_quantile_pos hk hhalf
      have h12 : (1 - (1 : ℝ) / 2) = 1 / 2 := by norm_num
      rw [h12, div_self hpos.ne']
    exact hmon.trans_eq hratio1
  exact (div_lt_one hmax).1 (hRatio.trans_le hle)

/-! ### Section 5.2 False-Alarm Pairwise Bound (`equ-53`) -/

/-- **Section 5.2, Eq. (53) (Invalid-Path Pairwise False-Alarm Bound).**
For two nodes on an invalid path with matrix estimates `H₁, H₂`, component variances
`σ₁Sq, σ₂Sq > 0`, and difference variance `σSq > 0`, if Eq. (53) holds for `δ' ∈ (0, 2)`,
then the probability that the pair satisfies the validity criterion Eq. (34) is strictly less
than `δ'`. -/
theorem equ53_invalid_path_false_alarm_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    {H₁ H₂ : Ω → Matrix (Fin S) (Fin M) ℂ}
    {σ₁Sq σ₂Sq σSq δ' : ℝ}
    (hσ₁ : 0 < σ₁Sq) (hσ₂ : 0 < σ₂Sq) (hσ : 0 < σSq)
    (hδ' : δ' ∈ Ioo 0 2)
    (hH₁ : HasLaw (fun ω ↦ (H₁ ω).vec) (properComplexGaussianMeasure 0 ((σ₁Sq : ℂ) • 1)) P)
    (hH₂ : HasLaw (fun ω ↦ (H₂ ω).vec) (properComplexGaussianMeasure 0 ((σ₂Sq : ℂ) • 1)) P)
    (hDiff : HasLaw (fun ω ↦ (H₁ ω - H₂ ω).vec)
      (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P)
    (hRatio : max σ₁Sq σ₂Sq / σSq <
      (chiSquaredMeasure (2 * S * M)).quantile (δ' / 2) /
        (chiSquaredMeasure (2 * S * M)).quantile (1 - δ' / 4)) :
    P.real {ω | ‖H₁ ω - H₂ ω‖ ^ 2 < max (‖H₁ ω‖ ^ 2) (‖H₂ ω‖ ^ 2)} < δ' := by
  have hk : (0 : ℝ) < 2 * S * M := by positivity
  have hδ'2 : δ' / 2 ∈ Ioo 0 1 := ⟨half_pos hδ'.1, by linarith [hδ'.2]⟩
  have hδ'4 : δ' / 4 ∈ Ioo 0 1 := ⟨by linarith [hδ'.1], by linarith [hδ'.2]⟩
  have h1δ'4 : 1 - δ' / 4 ∈ Ioo 0 1 := ⟨by linarith [hδ'.2], by linarith [hδ'.1]⟩
  have hqhigh : 0 < (chiSquaredMeasure (2 * S * M)).quantile (1 - δ' / 4) :=
    chiSquared_quantile_pos hk h1δ'4
  have hsep : (max σ₁Sq σ₂Sq / 2) * (chiSquaredMeasure (2 * S * M)).quantile (1 - δ' / 4) <
      (σSq / 2) * (chiSquaredMeasure (2 * S * M)).quantile (δ' / 2) := by
    have hmul := (div_lt_div_iff₀ hσ hqhigh).1 hRatio
    linarith
  obtain ⟨α, hα_lo, hα_hi⟩ := exists_between hsep
  have hα_lo1 : (σ₁Sq / 2) * (chiSquaredMeasure (2 * S * M)).quantile (1 - δ' / 4) < α := by
    refine lt_of_le_of_lt ?_ hα_lo
    exact mul_le_mul_of_nonneg_right (by linarith [le_max_left σ₁Sq σ₂Sq]) hqhigh.le
  have hα_lo2 : (σ₂Sq / 2) * (chiSquaredMeasure (2 * S * M)).quantile (1 - δ' / 4) < α := by
    refine lt_of_le_of_lt ?_ hα_lo
    exact mul_le_mul_of_nonneg_right (by linarith [le_max_right σ₁Sq σ₂Sq]) hqhigh.le
  have hsub :
      {ω | ‖H₁ ω - H₂ ω‖ ^ 2 < max (‖H₁ ω‖ ^ 2) (‖H₂ ω‖ ^ 2)} ⊆
        {ω | ‖H₁ ω - H₂ ω‖ ^ 2 < α} ∪
          ({ω | α < ‖H₁ ω‖ ^ 2} ∪ {ω | α < ‖H₂ ω‖ ^ 2}) := by
    intro ω hω
    rcases lt_or_ge (‖H₁ ω - H₂ ω‖ ^ 2) α with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr (lt_max_iff.1 (lt_of_le_of_lt hge hω))
  have hdiff : P.real {ω | ‖H₁ ω - H₂ ω‖ ^ 2 < α} < δ' / 2 :=
    measureReal_frobenius_norm_sq_lt_of_lt_quantile hS hM hσ hδ'2 hDiff hα_hi
  have htail1 : P.real {ω | α < ‖H₁ ω‖ ^ 2} < δ' / 4 :=
    measureReal_lt_frobenius_norm_sq_of_quantile_lt hS hM hσ₁ hδ'4 hH₁ hα_lo1
  have htail2 : P.real {ω | α < ‖H₂ ω‖ ^ 2} < δ' / 4 :=
    measureReal_lt_frobenius_norm_sq_of_quantile_lt hS hM hσ₂ hδ'4 hH₂ hα_lo2
  calc
    P.real {ω | ‖H₁ ω - H₂ ω‖ ^ 2 < max (‖H₁ ω‖ ^ 2) (‖H₂ ω‖ ^ 2)}
      ≤ P.real ({ω | ‖H₁ ω - H₂ ω‖ ^ 2 < α} ∪
          ({ω | α < ‖H₁ ω‖ ^ 2} ∪ {ω | α < ‖H₂ ω‖ ^ 2})) := measureReal_mono hsub
    _ ≤ P.real {ω | ‖H₁ ω - H₂ ω‖ ^ 2 < α} +
          P.real ({ω | α < ‖H₁ ω‖ ^ 2} ∪ {ω | α < ‖H₂ ω‖ ^ 2}) := measureReal_union_le _ _
    _ ≤ P.real {ω | ‖H₁ ω - H₂ ω‖ ^ 2 < α} +
          (P.real {ω | α < ‖H₁ ω‖ ^ 2} + P.real {ω | α < ‖H₂ ω‖ ^ 2}) :=
        add_le_add le_rfl (measureReal_union_le _ _)
    _ < δ' / 2 + (δ' / 4 + δ' / 4) := add_lt_add hdiff (add_lt_add htail1 htail2)
    _ = δ' := by ring

/-! ### Joint Non-Vacuity Witnesses -/

private theorem prop1_witness_ratio :
    (2 : ℝ) / max 16 16 <
      (chiSquaredMeasure (2 * (1 : ℕ) * (1 : ℕ))).quantile ((1 / 2 : ℝ) / 2) /
        (chiSquaredMeasure (2 * (1 : ℕ) * (1 : ℕ))).quantile (1 - (1 / 2 : ℝ) / 2) := by
  have hk : (2 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) = 2 := by norm_num
  have h14 : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
  have h34 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  rw [hk, h14, h34]
  rw [quantile_chiSquaredMeasure (by norm_num) ⟨by norm_num, by norm_num⟩,
    quantile_chiSquaredMeasure (by norm_num) ⟨by norm_num, by norm_num⟩]
  have hdiv : (2 : ℝ) / 2 = 1 := by norm_num
  rw [hdiv, inverseRegularizedGamma_one ⟨by norm_num, by norm_num⟩,
    inverseRegularizedGamma_one ⟨by norm_num, by norm_num⟩]
  have hlog1 : -Real.log (1 - (1 / 4 : ℝ)) = Real.log (4 / 3) := by
    rw [← Real.log_inv]
    congr 1
    norm_num
  have hlog2 : -Real.log (1 - (3 / 4 : ℝ)) = Real.log 4 := by
    rw [← Real.log_inv]
    congr 1
    norm_num
  rw [hlog1, hlog2]
  have hpos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hpow : (4 : ℝ) < (4 / 3 : ℝ) ^ (8 : ℕ) := by norm_num
  have hlog_lt : Real.log 4 < 8 * Real.log (4 / 3) := by
    have h8 : (8 : ℝ) * Real.log (4 / 3) = Real.log ((4 / 3 : ℝ) ^ (8 : ℕ)) := by
      simp [Real.log_pow]
    rw [h8]
    exact Real.log_lt_log (by norm_num) hpow
  have hmax : max (16 : ℝ) 16 = 16 := max_self 16
  rw [hmax]
  have hcancel : (2 * Real.log (4 / 3)) / (2 * Real.log 4) = Real.log (4 / 3) / Real.log 4 := by
    field_simp
  rw [hcancel, div_lt_div_iff₀ (by norm_num) hpos]
  linarith

/-- **Joint non-vacuity witness for Proposition 1.**
Explicit correlated proper complex Gaussian matrices on `Fin 1 × Fin 1` (`S = 1`, `M = 1`,
`σ₁Sq = 16`, `σ₂Sq = 16`, `σSq = 2`, `δ = 1 / 2`) satisfying all hypotheses of
`prop1_valid_path_false_rejection_lt`, including genuine correlation `H₁ = √15 · U + N₁` and
`H₂ = √15 · U + N₂`. -/
theorem prop1_nonvacuity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H₁ H₂ : Ω → Matrix (Fin 1) (Fin 1) ℂ),
      HasLaw (fun ω ↦ (H₁ ω).vec) (properComplexGaussianMeasure 0 ((16 : ℂ) • 1)) P ∧
      HasLaw (fun ω ↦ (H₂ ω).vec) (properComplexGaussianMeasure 0 ((16 : ℂ) • 1)) P ∧
      HasLaw (fun ω ↦ (H₁ ω - H₂ ω).vec) (properComplexGaussianMeasure 0 ((2 : ℂ) • 1)) P ∧
      (2 : ℝ) / max 16 16 <
        (chiSquaredMeasure (2 * (1 : ℕ) * (1 : ℕ))).quantile ((1 / 2 : ℝ) / 2) /
          (chiSquaredMeasure (2 * (1 : ℕ) * (1 : ℕ))).quantile (1 - (1 / 2 : ℝ) / 2) ∧
      P.real {ω | max (‖H₁ ω‖ ^ 2) (‖H₂ ω‖ ^ 2) < ‖H₁ ω - H₂ ω‖ ^ 2} < 1 / 2 := by
  let Ω := Fin 3 → ℂ
  let P : Measure Ω := properComplexGaussianMeasure 0 (1 : Matrix (Fin 3) (Fin 3) ℂ)
  let H₁ : Ω → Matrix (Fin 1) (Fin 1) ℂ :=
    fun ω ↦ Matrix.of (fun _ _ ↦ (√15 : ℂ) * ω 0 + ω 1)
  let H₂ : Ω → Matrix (Fin 1) (Fin 1) ℂ :=
    fun ω ↦ Matrix.of (fun _ _ ↦ (√15 : ℂ) * ω 0 + ω 2)
  let L₁ : Matrix (Fin 1 × Fin 1) (Fin 3) ℂ :=
    Matrix.of (fun _ k ↦ if k = 0 then (√15 : ℂ) else if k = 1 then 1 else 0)
  let L₂ : Matrix (Fin 1 × Fin 1) (Fin 3) ℂ :=
    Matrix.of (fun _ k ↦ if k = 0 then (√15 : ℂ) else if k = 2 then 1 else 0)
  have hC : (1 : Matrix (Fin 3) (Fin 3) ℂ).PosSemidef := Matrix.PosSemidef.one
  have hP_id : HasLaw id P P := HasLaw.id
  have hvec1 : (fun ω ↦ (H₁ ω).vec) = (fun ω ↦ L₁ *ᵥ ω + 0) := by
    ext ω ⟨_, _⟩
    simp [H₁, L₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hvec2 : (fun ω ↦ (H₂ ω).vec) = (fun ω ↦ L₂ *ᵥ ω + 0) := by
    ext ω ⟨_, _⟩
    simp [H₂, L₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hvecD : (fun ω ↦ (H₁ ω - H₂ ω).vec) = (fun ω ↦ (L₁ - L₂) *ᵥ ω + 0) := by
    ext ω ⟨_, _⟩
    simp [H₁, H₂, L₁, L₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hsqrt : (√15 : ℂ) * (√15 : ℂ) + 1 = 16 := by
    norm_cast
    rw [Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hcov1 : L₁ * L₁ᴴ = (16 : ℂ) • 1 := by
    ext a b
    have ha : a = (0, 0) := Subsingleton.elim a (0, 0)
    have hb : b = (0, 0) := Subsingleton.elim b (0, 0)
    subst ha hb
    simpa [L₁, Matrix.mul_apply, Fin.sum_univ_three] using hsqrt
  have hcov2 : L₂ * L₂ᴴ = (16 : ℂ) • 1 := by
    ext a b
    have ha : a = (0, 0) := Subsingleton.elim a (0, 0)
    have hb : b = (0, 0) := Subsingleton.elim b (0, 0)
    subst ha hb
    simpa [L₂, Matrix.mul_apply, Fin.sum_univ_three] using hsqrt
  have hcovD : (L₁ - L₂) * (L₁ - L₂)ᴴ = (2 : ℂ) • 1 := by
    ext a b
    have ha : a = (0, 0) := Subsingleton.elim a (0, 0)
    have hb : b = (0, 0) := Subsingleton.elim b (0, 0)
    subst ha hb
    simp [L₁, L₂, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hH₁ : HasLaw (fun ω ↦ (H₁ ω).vec) (properComplexGaussianMeasure 0 ((16 : ℂ) • 1)) P := by
    rw [hvec1]
    have h := hP_id.affine_properComplexGaussianMeasure hC L₁ 0
    rwa [Matrix.mul_one, hcov1, Matrix.mulVec_zero, add_zero] at h
  have hH₂ : HasLaw (fun ω ↦ (H₂ ω).vec) (properComplexGaussianMeasure 0 ((16 : ℂ) • 1)) P := by
    rw [hvec2]
    have h := hP_id.affine_properComplexGaussianMeasure hC L₂ 0
    rwa [Matrix.mul_one, hcov2, Matrix.mulVec_zero, add_zero] at h
  have hDiff : HasLaw (fun ω ↦ (H₁ ω - H₂ ω).vec)
      (properComplexGaussianMeasure 0 ((2 : ℂ) • 1)) P := by
    rw [hvecD]
    have h := hP_id.affine_properComplexGaussianMeasure hC (L₁ - L₂) 0
    rwa [Matrix.mul_one, hcovD, Matrix.mulVec_zero, add_zero] at h
  have hmain := prop1_valid_path_false_rejection_lt zero_lt_one zero_lt_one
    (by norm_num : (0 : ℝ) < 16) (by norm_num : (0 : ℝ) < 16) (by norm_num : (0 : ℝ) < 2)
    ⟨by norm_num, by norm_num⟩ hH₁ hH₂ hDiff prop1_witness_ratio
  exact ⟨Ω, inferInstance, P, inferInstance, H₁, H₂, hH₁, hH₂, hDiff,
    prop1_witness_ratio, hmain⟩

private theorem equ53_witness_ratio :
    max (1 : ℝ) 1 / 2 <
      (chiSquaredMeasure (2 * (4 : ℕ) * (1 : ℕ))).quantile ((4 / 5 : ℝ) / 2) /
        (chiSquaredMeasure (2 * (4 : ℕ) * (1 : ℕ))).quantile (1 - (4 / 5 : ℝ) / 4) := by
  have hk : (2 * ((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) = 8 := by norm_num
  have h25 : (4 / 5 : ℝ) / 2 = 2 / 5 := by norm_num
  have h45 : (1 : ℝ) - (4 / 5 : ℝ) / 4 = 4 / 5 := by norm_num
  rw [hk, h25, h45]
  rw [quantile_chiSquaredMeasure (by norm_num) ⟨by norm_num, by norm_num⟩,
    quantile_chiSquaredMeasure (by norm_num) ⟨by norm_num, by norm_num⟩]
  have hdiv : (8 : ℝ) / 2 = 4 := by norm_num
  rw [hdiv]
  have hlo : (3 : ℝ) < inverseRegularizedGamma 4 (2 / 5) := by
    rw [lt_inverseRegularizedGamma_iff (by norm_num) ⟨by norm_num, by norm_num⟩]
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, regularizedGamma_natCast (n := 4) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial]
    have hexp_ub : Real.exp 3 < 65 / 3 := by
      have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h3 : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      rw [he3]
      linarith [show (2.7182818286 : ℝ) ^ 3 < 65 / 3 by norm_num]
    have hpos3 : 0 < Real.exp 3 := Real.exp_pos 3
    have hneg3 : Real.exp (-3) = (Real.exp 3)⁻¹ := Real.exp_neg 3
    rw [hneg3]
    have hprod : 3 / 5 * Real.exp 3 < 13 := by linarith
    have hinv : 3 / 5 < 13 * (Real.exp 3)⁻¹ := by
      rw [← div_eq_mul_inv, lt_div_iff₀ hpos3]
      exact hprod
    norm_num at hinv ⊢
    linarith
  have hhi : inverseRegularizedGamma 4 (4 / 5) < 6 := by
    rw [inverseRegularizedGamma_lt_iff (by norm_num) ⟨by norm_num, by norm_num⟩]
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, regularizedGamma_natCast (n := 4) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial]
    have hexp_lb : (305 : ℝ) < Real.exp 6 := by
      have he6 : Real.exp 6 = Real.exp 1 ^ 6 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have h6 : (2.7182818283 : ℝ) ^ 6 < Real.exp 1 ^ 6 :=
        pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [he6]
      linarith [show (305 : ℝ) < (2.7182818283 : ℝ) ^ 6 by norm_num]
    have hpos6 : 0 < Real.exp 6 := Real.exp_pos 6
    have hneg6 : Real.exp (-6) = (Real.exp 6)⁻¹ := Real.exp_neg 6
    rw [hneg6]
    have hinv : 61 * (Real.exp 6)⁻¹ < 1 / 5 := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hpos6]
      linarith
    norm_num at hinv ⊢
    linarith
  have hq_pos : 0 < inverseRegularizedGamma 4 (4 / 5) :=
    inverseRegularizedGamma_pos (by norm_num) ⟨by norm_num, by norm_num⟩
  have hmax : max (1 : ℝ) 1 = 1 := max_self 1
  rw [hmax]
  have hcancel :
      (2 * inverseRegularizedGamma 4 (2 / 5)) / (2 * inverseRegularizedGamma 4 (4 / 5)) =
        inverseRegularizedGamma 4 (2 / 5) / inverseRegularizedGamma 4 (4 / 5) := by
    field_simp
  rw [hcancel, div_lt_div_iff₀ (by norm_num) hq_pos]
  linarith

/-- **Joint non-vacuity witness for Eq. (53).**
Explicit independent proper complex Gaussian matrices on `Fin 4 × Fin 1` (`S = 4`, `M = 1`,
`σ₁Sq = 1`, `σ₂Sq = 1`, `σSq = 2 = σ₁Sq + σ₂Sq`, `δ' = 4 / 5 ∈ (0, 1)`) satisfying all
hypotheses of `equ53_invalid_path_false_alarm_lt`. -/
theorem equ53_nonvacuity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H₁ H₂ : Ω → Matrix (Fin 4) (Fin 1) ℂ),
      HasLaw (fun ω ↦ (H₁ ω).vec) (properComplexGaussianMeasure 0 ((1 : ℂ) • 1)) P ∧
      HasLaw (fun ω ↦ (H₂ ω).vec) (properComplexGaussianMeasure 0 ((1 : ℂ) • 1)) P ∧
      HasLaw (fun ω ↦ (H₁ ω - H₂ ω).vec) (properComplexGaussianMeasure 0 ((2 : ℂ) • 1)) P ∧
      max (1 : ℝ) 1 / 2 <
        (chiSquaredMeasure (2 * (4 : ℕ) * (1 : ℕ))).quantile ((4 / 5 : ℝ) / 2) /
          (chiSquaredMeasure (2 * (4 : ℕ) * (1 : ℕ))).quantile (1 - (4 / 5 : ℝ) / 4) ∧
      P.real {ω | ‖H₁ ω - H₂ ω‖ ^ 2 < max (‖H₁ ω‖ ^ 2) (‖H₂ ω‖ ^ 2)} < 4 / 5 := by
  let ι := Fin 2 × Fin 4 × Fin 1
  let Ω := ι → ℂ
  let P : Measure Ω := properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)
  let H₁ : Ω → Matrix (Fin 4) (Fin 1) ℂ := fun ω ↦ Matrix.of (fun s m ↦ ω (0, s, m))
  let H₂ : Ω → Matrix (Fin 4) (Fin 1) ℂ := fun ω ↦ Matrix.of (fun s m ↦ ω (1, s, m))
  let L₁ : Matrix (Fin 1 × Fin 4) ι ℂ :=
    Matrix.of (fun (m, s) i ↦ if i = (0, s, m) then 1 else 0)
  let L₂ : Matrix (Fin 1 × Fin 4) ι ℂ :=
    Matrix.of (fun (m, s) i ↦ if i = (1, s, m) then 1 else 0)
  have hC : (1 : Matrix ι ι ℂ).PosSemidef := Matrix.PosSemidef.one
  have hP_id : HasLaw id P P := HasLaw.id
  have hvec1 : (fun ω ↦ (H₁ ω).vec) = (fun ω ↦ L₁ *ᵥ ω + 0) := by
    ext ω ⟨m, s⟩
    simp [H₁, L₁, Matrix.mulVec, dotProduct]
  have hvec2 : (fun ω ↦ (H₂ ω).vec) = (fun ω ↦ L₂ *ᵥ ω + 0) := by
    ext ω ⟨m, s⟩
    simp [H₂, L₂, Matrix.mulVec, dotProduct]
  have hvecD : (fun ω ↦ (H₁ ω - H₂ ω).vec) = (fun ω ↦ (L₁ - L₂) *ᵥ ω + 0) := by
    ext ω ⟨m, s⟩
    simp [H₁, H₂, L₁, L₂, Matrix.mulVec, dotProduct, sub_mul]
  have hcov1 : L₁ * L₁ᴴ = (1 : ℂ) • 1 := by
    ext ⟨m₁, s₁⟩ ⟨m₂, s₂⟩
    by_cases h : (m₁, s₁) = (m₂, s₂)
    · cases h; simp [L₁, Matrix.mul_apply]
    · have h0 : ((1 : ℂ) • (1 : Matrix (Fin 1 × Fin 4) (Fin 1 × Fin 4) ℂ))
          (m₁, s₁) (m₂, s₂) = 0 := by simp [h]
      rw [h0, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i = (0, s₁, m₁)
      · subst hi
        have hne : (0, s₁, m₁) ≠ ((0 : Fin 2), s₂, m₂) := fun h' ↦ h (by cases h'; rfl)
        simp [L₁, hne]
      · simp [L₁, hi]
  have hcov2 : L₂ * L₂ᴴ = (1 : ℂ) • 1 := by
    ext ⟨m₁, s₁⟩ ⟨m₂, s₂⟩
    by_cases h : (m₁, s₁) = (m₂, s₂)
    · cases h; simp [L₂, Matrix.mul_apply]
    · have h0 : ((1 : ℂ) • (1 : Matrix (Fin 1 × Fin 4) (Fin 1 × Fin 4) ℂ))
          (m₁, s₁) (m₂, s₂) = 0 := by simp [h]
      rw [h0, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i = (1, s₁, m₁)
      · subst hi
        have hne : (1, s₁, m₁) ≠ ((1 : Fin 2), s₂, m₂) := fun h' ↦ h (by cases h'; rfl)
        simp [L₂, hne]
      · simp [L₂, hi]
  have hcov12 : L₁ * L₂ᴴ = 0 := by
    ext ⟨m₁, s₁⟩ ⟨m₂, s₂⟩
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = (0, s₁, m₁)
    · subst hi
      have hne : (0, s₁, m₁) ≠ ((1 : Fin 2), s₂, m₂) := fun h' ↦ by cases h'
      simp [L₁, L₂, hne]
    · simp [L₁, hi]
  have hcov21 : L₂ * L₁ᴴ = 0 := by
    ext ⟨m₁, s₁⟩ ⟨m₂, s₂⟩
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = (1, s₁, m₁)
    · subst hi
      have hne : (1, s₁, m₁) ≠ ((0 : Fin 2), s₂, m₂) := fun h' ↦ by cases h'
      simp [L₁, L₂, hne]
    · simp [L₂, hi]
  have hcovD : (L₁ - L₂) * (L₁ - L₂)ᴴ = (2 : ℂ) • 1 := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hcov1, hcov2, hcov12, hcov21]
    simp [two_smul]
  have hH₁ : HasLaw (fun ω ↦ (H₁ ω).vec) (properComplexGaussianMeasure 0 ((1 : ℂ) • 1)) P := by
    rw [hvec1]
    have h := hP_id.affine_properComplexGaussianMeasure hC L₁ 0
    rwa [Matrix.mul_one, hcov1, Matrix.mulVec_zero, add_zero] at h
  have hH₂ : HasLaw (fun ω ↦ (H₂ ω).vec) (properComplexGaussianMeasure 0 ((1 : ℂ) • 1)) P := by
    rw [hvec2]
    have h := hP_id.affine_properComplexGaussianMeasure hC L₂ 0
    rwa [Matrix.mul_one, hcov2, Matrix.mulVec_zero, add_zero] at h
  have hDiff : HasLaw (fun ω ↦ (H₁ ω - H₂ ω).vec)
      (properComplexGaussianMeasure 0 ((2 : ℂ) • 1)) P := by
    rw [hvecD]
    have h := hP_id.affine_properComplexGaussianMeasure hC (L₁ - L₂) 0
    rwa [Matrix.mul_one, hcovD, Matrix.mulVec_zero, add_zero] at h
  have hmain := equ53_invalid_path_false_alarm_lt (by norm_num : 0 < 4) zero_lt_one
    zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 2) ⟨by norm_num, by norm_num⟩
    hH₁ hH₂ hDiff equ53_witness_ratio
  exact ⟨Ω, inferInstance, P, inferInstance, H₁, H₂, hH₁, hH₂, hDiff,
    equ53_witness_ratio, hmain⟩

end Papers.arxiv_2405_11883
