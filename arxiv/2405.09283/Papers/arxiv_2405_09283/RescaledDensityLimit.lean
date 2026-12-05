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

public import Mathlib.Analysis.Convolution
public import Papers.arxiv_2405_09283.CdfBound
public import Papers.arxiv_2405_09283.MellinConvolution

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Convolution.Density
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Concrete Sum-of-Lognormals Density and Unconditional Rescaled Density Limit (`arXiv:2405.09283`)

This module formalizes the concrete additive-convolution probability density function $f_{S_N}$ of
the sum $S_N = \sum_{i=1}^N e^{X_i}$ of independent lognormal random variables, its cumulative
distribution function integral and derivative representations, the concrete rescaled-density
integrals and derivative of $F_{Z_N}((\gamma / N + \delta)^N, \delta)$, and the unconditional
compact-uniform and pointwise convergence of the rescaled shifted-product density
$(\frac{x}{N} + \delta)^{N-1} f_{Z_N}((\frac{x}{N} + \delta)^N, \delta)$ to $f_{S_N}(x)$ as
$\delta \to \infty$, from Sections II.A and II.C of Fredrik Berggren, *Bounds and Approximations
for the Distribution of a Sum of Lognormal Random Variables* (`arXiv:2405.09283v1`), under
standard Lean axioms.

## Main declarations and source correspondence

`Bounds_and_approximations_on_the_sum_of_lognormal_RVs.tex`
(`arXiv:2405.09283v1`):

* **Section II.A, line 107 ($F_{S_N}(\gamma) = \int_0^\gamma f_{S_N}(x)\,dx$, after Eq. (2))**:
  `sumLogNormalPDFReal`, `iidSumLogNormalPDFReal`, `sumLogNormalPDFReal_succ_succ_eq_integral`,
  `sumLogNormalPDFReal_succ_succ_eq_integral_Ioo`,
  `sumLogNormalPDFReal_succ_succ_eq_intervalIntegral`, `sumLogNormalMeasure_eq_withDensity`,
  `integrable_sumLogNormalPDFReal`, `continuous_sumLogNormalPDFReal`,
  `cdf_sumLogNormalMeasure_eq_intervalIntegral_pdf`, `cdf_sumLogNormalMeasure_eq_integral_pdf`,
  `cdf_map_sumLogNormal_eq_integral_pdf`, and `hasDerivAt_cdf_sumLogNormalMeasure`.
* **Section II.C, lines 168–177, Eqs. (16)–(17) (`\label{eq:cdf1}`, `\label{eq:cdf2}`)**:
  `cdf_prodShiftedLogNormalMeasure_pow_eq_integral_rescaledProdDensity`,
  `tendsto_integral_prodShiftedLogNormalPDFReal_eq_cdf_sumLogNormalMeasure`,
  `tendsto_integral_rescaledProdDensity_pdf_eq_cdf_sumLogNormalMeasure`, and
  `hasDerivAt_cdf_prodShiftedLogNormalMeasure_comp`.
* **Section II.C, lines 178–181, Eq. (18)**:
  `tendstoUniformlyOn_rescaledProdDensity_prodShiftedLogNormalPDFReal`,
  `tendsto_rescaledProdDensity_prodShiftedLogNormalPDFReal_atTop`,
  `tendstoUniformlyOn_rescaledProdDensity_iidProdShiftedLogNormalPDFReal`, and
  `tendsto_rescaledProdDensity_iidProdShiftedLogNormalPDFReal_atTop`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Convolution ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2405_09283

/-! ### Section II.A, line 107: Concrete additive-convolution density `sumLogNormalPDFReal` -/

/-- Recursive probability density function of the sum of `n` independent lognormal random variables
with log-means `m i` and log-variances `v i`, defined for `n ≥ 2` by iterated additive Lebesgue
convolution. -/
def sumLogNormalPDFReal : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ≥0) → ℝ → ℝ
  | 0, _, _, _ => 0
  | 1, m, v, x => logNormalPDFReal (m 0) (v 0) x
  | n + 2, m, v, x =>
      ((logNormalPDFReal (m (Fin.last (n + 1))) (v (Fin.last (n + 1))))
        ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (sumLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v))) x

/-- At `n = 0`, `sumLogNormalPDFReal` vanishes identically. -/
@[simp] theorem sumLogNormalPDFReal_zero (m : Fin 0 → ℝ) (v : Fin 0 → ℝ≥0) (x : ℝ) :
    sumLogNormalPDFReal 0 m v x = 0 := by rw [sumLogNormalPDFReal]

/-- At `n = 1`, `sumLogNormalPDFReal` coincides with `logNormalPDFReal (m 0) (v 0)`. -/
@[simp] theorem sumLogNormalPDFReal_one (m : Fin 1 → ℝ) (v : Fin 1 → ℝ≥0) (x : ℝ) :
    sumLogNormalPDFReal 1 m v x = logNormalPDFReal (m 0) (v 0) x := by rw [sumLogNormalPDFReal]

/-- Recursive additive Lebesgue convolution formula for `sumLogNormalPDFReal (n + 2)`. -/
@[simp] theorem sumLogNormalPDFReal_succ_succ (n : ℕ) (m : Fin (n + 2) → ℝ) (v : Fin (n + 2) → ℝ≥0)
    (x : ℝ) : sumLogNormalPDFReal (n + 2) m v x =
      ((logNormalPDFReal (m (Fin.last (n + 1))) (v (Fin.last (n + 1))))
        ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (sumLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v))) x := by rw [sumLogNormalPDFReal]

/-- Probability density function of the sum of `n` independent and identically distributed
lognormal random variables with common log-mean `m` and log-variance `v`. -/
def iidSumLogNormalPDFReal (n : ℕ) (m : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  sumLogNormalPDFReal n (fun _ ↦ m) (fun _ ↦ v) x

/-- Defining specialization of `sumLogNormalPDFReal` for `iidSumLogNormalPDFReal`. -/
theorem iidSumLogNormalPDFReal_def (n : ℕ) (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    iidSumLogNormalPDFReal n m v x = sumLogNormalPDFReal n (fun _ ↦ m) (fun _ ↦ v) x := by
  rw [iidSumLogNormalPDFReal]

/-- At `n = 0`, `iidSumLogNormalPDFReal` vanishes identically. -/
@[simp] theorem iidSumLogNormalPDFReal_zero (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    iidSumLogNormalPDFReal 0 m v x = 0 := by
  rw [iidSumLogNormalPDFReal_def, sumLogNormalPDFReal_zero]

/-- At `n = 1`, `iidSumLogNormalPDFReal` equals `logNormalPDFReal m v`. -/
@[simp] theorem iidSumLogNormalPDFReal_one (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    iidSumLogNormalPDFReal 1 m v x = logNormalPDFReal m v x := by
  rw [iidSumLogNormalPDFReal_def, sumLogNormalPDFReal_one]

/-- Recursive additive Lebesgue convolution formula for `iidSumLogNormalPDFReal (n + 2)`. -/
@[simp] theorem iidSumLogNormalPDFReal_succ_succ (n : ℕ) (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    iidSumLogNormalPDFReal (n + 2) m v x =
      (logNormalPDFReal m v ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (iidSumLogNormalPDFReal (n + 1) m v)) x := by
  rw [iidSumLogNormalPDFReal_def, sumLogNormalPDFReal_succ_succ]; rfl

/-- `sumLogNormalPDFReal` is everywhere nonnegative. -/
theorem sumLogNormalPDFReal_nonneg (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0) (x : ℝ) :
    0 ≤ sumLogNormalPDFReal n m v x := by
  induction n generalizing x with
  | zero => rw [sumLogNormalPDFReal_zero]
  | succ k ih =>
    rcases k with _ | n
    · rw [sumLogNormalPDFReal_one]; exact logNormalPDFReal_nonneg (m 0) (v 0) x
    · rw [sumLogNormalPDFReal_succ_succ, convolution_def]
      exact integral_nonneg fun t ↦ mul_nonneg (logNormalPDFReal_nonneg _ _ t)
        (ih (Fin.init m) (Fin.init v) (x - t))

private lemma measurable_convolution_mul {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) := by
  rw [show (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) = fun x : ℝ ↦ ∫ t : ℝ, f t * g (x - t) from
    funext fun _ ↦ by simp [convolution_def]]
  exact (by fun_prop : Measurable fun p : ℝ × ℝ ↦ f p.2 * g (p.1 - p.2))
    |>.stronglyMeasurable.integral_prod_right'.measurable

/-- `sumLogNormalPDFReal n m v` is Borel measurable for every `n : ℕ`. -/
@[fun_prop] theorem measurable_sumLogNormalPDFReal (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0) :
    Measurable (sumLogNormalPDFReal n m v) := by
  induction n with
  | zero => rw [funext (sumLogNormalPDFReal_zero m v)]; exact measurable_const
  | succ k ih =>
    rcases k with _ | n
    · rw [funext (sumLogNormalPDFReal_one m v)]; exact measurable_logNormalPDFReal (m 0) (v 0)
    · rw [funext (sumLogNormalPDFReal_succ_succ n m v)]
      exact measurable_convolution_mul (measurable_logNormalPDFReal _ _)
        (ih (Fin.init m) (Fin.init v))

/-- For `0 < n` and `x ≤ 0`, `sumLogNormalPDFReal n m v x = 0`. -/
theorem sumLogNormalPDFReal_of_nonpos {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ) (v : Fin n → ℝ≥0)
    {x : ℝ} (hx : x ≤ 0) : sumLogNormalPDFReal n m v x = 0 := by
  induction n generalizing x with
  | zero => exact (lt_irrefl 0 hn).elim
  | succ k ih =>
    rcases k with _ | n
    · rw [sumLogNormalPDFReal_one, logNormalPDFReal_of_nonpos hx]
    · rw [sumLogNormalPDFReal_succ_succ, convolution_def]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
      simp only [ContinuousLinearMap.mul_apply', Pi.zero_apply]
      rcases le_or_gt t 0 with ht | ht
      · rw [logNormalPDFReal_of_nonpos ht, zero_mul]
      · rw [ih (Nat.succ_pos n) (Fin.init m) (Fin.init v) (by linarith : x - t ≤ 0), mul_zero]

/-- Integral representation of `sumLogNormalPDFReal (n + 2)` over `ℝ` with translated first
factor. -/
theorem sumLogNormalPDFReal_succ_succ_eq_integral (n : ℕ) (m : Fin (n + 2) → ℝ)
    (v : Fin (n + 2) → ℝ≥0) (x : ℝ) :
    sumLogNormalPDFReal (n + 2) m v x =
      ∫ u : ℝ, logNormalPDFReal (m (Fin.last (n + 1))) (v (Fin.last (n + 1))) (x - u) *
        sumLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) u := by
  rw [sumLogNormalPDFReal_succ_succ, convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  exact (integral_sub_left_eq_self
    (fun t : ℝ ↦ logNormalPDFReal (m (Fin.last (n + 1))) (v (Fin.last (n + 1))) t *
      sumLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) (x - t)) volume x).symm.trans
    (integral_congr_ae (Eventually.of_forall fun u ↦ by simp only [sub_sub_cancel]))

/-- Finite-range integral reduction of `sumLogNormalPDFReal (n + 2)` to `(0, x)`, valid for all
`x : ℝ` since the integrand vanishes outside `(0, x)`. -/
theorem sumLogNormalPDFReal_succ_succ_eq_integral_Ioo (n : ℕ) (m : Fin (n + 2) → ℝ)
    (v : Fin (n + 2) → ℝ≥0) (x : ℝ) :
    sumLogNormalPDFReal (n + 2) m v x =
      ∫ u in Ioo 0 x, logNormalPDFReal (m (Fin.last (n + 1))) (v (Fin.last (n + 1))) (x - u) *
        sumLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) u := by
  rw [sumLogNormalPDFReal_succ_succ_eq_integral, ← integral_indicator measurableSet_Ioo]
  congr 1 with u
  by_cases hu : u ∈ Ioo (0 : ℝ) x
  · rw [indicator_of_mem hu]
  · rw [indicator_of_notMem hu]
    rcases le_or_gt u 0 with hu0 | hu0
    · rw [sumLogNormalPDFReal_of_nonpos (Nat.succ_pos n) _ _ hu0, mul_zero]
    · rw [logNormalPDFReal_of_nonpos (sub_nonpos.mpr (not_lt.mp fun hux ↦ hu ⟨hu0, hux⟩)),
        zero_mul]

/-- Interval-integral representation of `sumLogNormalPDFReal (n + 2)` on `0..x` for `0 ≤ x`. -/
theorem sumLogNormalPDFReal_succ_succ_eq_intervalIntegral (n : ℕ) (m : Fin (n + 2) → ℝ)
    (v : Fin (n + 2) → ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    sumLogNormalPDFReal (n + 2) m v x =
      ∫ u in (0 : ℝ)..x, logNormalPDFReal (m (Fin.last (n + 1))) (v (Fin.last (n + 1))) (x - u) *
        sumLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) u := by
  rw [intervalIntegral.integral_of_le hx, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    sumLogNormalPDFReal_succ_succ_eq_integral_Ioo]

private lemma logNormalPDFReal_eq_shifted_zero (m : ℝ) (v : ℝ≥0) :
    logNormalPDFReal m v = shiftedLogNormalPDFReal m v 0 := by
  ext x; rw [shiftedLogNormalPDFReal_def, sub_zero]

private lemma continuous_logNormalPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Continuous (logNormalPDFReal m v) :=
  logNormalPDFReal_eq_shifted_zero m v ▸ continuous_shiftedLogNormalPDFReal m hv 0

private lemma exists_norm_logNormalPDFReal_le (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ M : ℝ, ∀ y : ℝ, ‖logNormalPDFReal m v y‖ ≤ M := by
  have hlim : Tendsto (logNormalPDFReal m v) atTop (𝓝 0) := by
    rw [logNormalPDFReal_eq_shifted_zero]
    exact (shiftedLogNormalPDFReal_isBigO_rpow_atTop m hv 0 1).trans_tendsto
      (by simpa only [Real.rpow_neg_one] using tendsto_inv_atTop_zero)
  rcases Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hlim 1 zero_lt_one).mono fun _ hy ↦ by simpa using hy) with ⟨R, hR⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max 0 R)).bddAbove_image
    (continuous_norm.comp (continuous_logNormalPDFReal m hv)).continuousOn
  refine ⟨max M₀ 1, fun y ↦ (le_or_gt y 0).elim
    (fun hy0 ↦ by rw [logNormalPDFReal_of_nonpos hy0, norm_zero]; positivity) fun hy0 ↦ ?_⟩
  exact (le_or_gt y (max 0 R)).elim (fun h ↦ (hM₀ ⟨y, ⟨hy0.le, h⟩, rfl⟩).trans (le_max_left _ _))
    fun h ↦ (hR y ((le_max_right 0 R).trans h.le)).le.trans (le_max_right _ _)

private lemma sumLogNormalMeasure_one (m : Fin 1 → ℝ) (v : Fin 1 → ℝ≥0) :
    sumLogNormalMeasure 1 m v = logNormalMeasure (m 0) (v 0) := by
  rw [sumLogNormalMeasure_def, show (fun y : Fin 1 → ℝ ↦ ∑ i, y i) = fun y ↦ y 0 by ext; simp,
    (measurePreserving_eval (fun i : Fin 1 ↦ logNormalMeasure (m i) (v i)) 0).map_eq]

/-- When `0 < n` and every log-variance satisfies `v i ≠ 0`, `sumLogNormalMeasure n m v` has
Lebesgue density `sumLogNormalPDFReal n m v`. -/
theorem sumLogNormalMeasure_eq_withDensity {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ)
    {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) :
    sumLogNormalMeasure n m v =
      volume.withDensity (fun x ↦ ENNReal.ofReal (sumLogNormalPDFReal n m v x)) := by
  induction n with
  | zero => exact (lt_irrefl 0 hn).elim
  | succ k ih =>
    rcases k with _ | n
    · rw [sumLogNormalMeasure_one, logNormalMeasure_eq_withDensity (m 0) (hv 0)]
      congr 1 with x; rw [logNormalPDF_eq_ofReal, sumLogNormalPDFReal_one]
    · let μ : Fin (n + 2) → Measure ℝ := fun i ↦ logNormalMeasure (m i) (v i)
      have hmp := measurePreserving_piFinSuccAbove μ (Fin.last (n + 1))
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) (Fin.last (n + 1))
      have hsum_eq : (fun y : Fin (n + 2) → ℝ ↦ ∑ i : Fin (n + 2), y i) =
          (((fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
            Prod.map id (fun z : Fin (n + 1) → ℝ ↦ ∑ j : Fin (n + 1), z j)) ∘ e) := by
        ext y; simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply,
          Fin.insertNthEquiv_symm_apply, Prod.map_apply, id_eq]
        rw [Fin.sum_univ_castSucc, add_comm]; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.removeNth_apply, Fin.succAbove_last]
      have hsum_meas : Measurable (fun z : Fin (n + 1) → ℝ ↦ ∑ j : Fin (n + 1), z j) := by
        fun_prop
      have hconv_decomp : sumLogNormalMeasure (n + 2) m v =
          (logNormalMeasure (m (Fin.last (n + 1))) (v (Fin.last (n + 1)))) ∗
            (sumLogNormalMeasure (n + 1) (Fin.init m) (Fin.init v)) := by
        rw [Measure.conv, sumLogNormalMeasure_def, hsum_eq,
          ← Measure.map_map (measurable_add.comp (measurable_id.prodMap hsum_meas)) e.measurable,
          hmp.map_eq, ← Measure.map_map measurable_add (measurable_id.prodMap hsum_meas),
          ← Measure.map_prod_map _ _ measurable_id hsum_meas, Measure.map_id,
          sumLogNormalMeasure_def]
        simp only [μ, Fin.succAbove_last]; rfl
      set f := logNormalPDFReal (m (Fin.last (n + 1))) (v (Fin.last (n + 1)))
      set g := sumLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v)
      have h1 : logNormalMeasure (m (Fin.last (n + 1))) (v (Fin.last (n + 1))) =
          volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
        rw [logNormalMeasure_eq_withDensity _ (hv (Fin.last (n + 1)))]
        congr 1 with x; rw [logNormalPDF_eq_ofReal]
      have h2 := ih (Nat.succ_pos n) (Fin.init m) (v := Fin.init v) (fun j ↦ hv j.castSucc)
      have hg_int : Integrable g volume :=
        integrable_of_eq_withDensity h2 (measurable_sumLogNormalPDFReal (n + 1) _ _).aemeasurable
          (Eventually.of_forall (sumLogNormalPDFReal_nonneg (n + 1) _ _))
      obtain ⟨M, hM⟩ := exists_norm_logNormalPDFReal_le _ (hv (Fin.last (n + 1)))
      have hconv_ex : ConvolutionExists f g (ContinuousLinearMap.mul ℝ ℝ) volume :=
        convolutionExists_of_ae_norm_le_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
          (measurable_logNormalPDFReal _ _).aestronglyMeasurable (Eventually.of_forall hM) hg_int
      rw [hconv_decomp, h1, h2, conv_withDensity_ofReal_eq_withDensity_convolution
        (measurable_logNormalPDFReal _ _) (measurable_sumLogNormalPDFReal (n + 1) _ _)
        (logNormalPDFReal_nonneg _ _) (sumLogNormalPDFReal_nonneg (n + 1) _ _)
        (Eventually.of_forall hconv_ex)]
      congr 1

/-- When every log-variance satisfies `v i ≠ 0`, `sumLogNormalPDFReal n m v` is integrable on `ℝ`
with respect to Lebesgue measure. -/
theorem integrable_sumLogNormalPDFReal (n : ℕ) (m : Fin n → ℝ) {v : Fin n → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) : Integrable (sumLogNormalPDFReal n m v) volume := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [funext (sumLogNormalPDFReal_zero m v)]; exact integrable_zero _ _ _
  · exact integrable_of_eq_withDensity (sumLogNormalMeasure_eq_withDensity hn m hv)
      (measurable_sumLogNormalPDFReal n m v).aemeasurable
      (Eventually.of_forall (sumLogNormalPDFReal_nonneg n m v))

/-- For `0 < n` and `∀ i, v i ≠ 0`, `sumLogNormalPDFReal n m v` is continuous on all of `ℝ`. -/
theorem continuous_sumLogNormalPDFReal {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ)
    {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) : Continuous (sumLogNormalPDFReal n m v) := by
  rcases n with _ | _ | n
  · exact (lt_irrefl 0 hn).elim
  · rw [funext (sumLogNormalPDFReal_one m v)]; exact continuous_logNormalPDFReal (m 0) (hv 0)
  · rw [funext (sumLogNormalPDFReal_succ_succ n m v)]
    obtain ⟨M, hM⟩ := exists_norm_logNormalPDFReal_le _ (hv (Fin.last (n + 1)))
    have hbdd : BddAbove (range fun x : ℝ ↦
        ‖logNormalPDFReal (m (Fin.last (n + 1))) (v (Fin.last (n + 1))) x‖) :=
      ⟨M, by rintro _ ⟨x, rfl⟩; exact hM x⟩
    exact hbdd.continuous_convolution_left_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
      (continuous_logNormalPDFReal _ (hv (Fin.last (n + 1))))
      (integrable_sumLogNormalPDFReal (n + 1) (Fin.init m) (fun j ↦ hv j.castSucc))

/-- Interval-integral representation of `cdf (sumLogNormalMeasure n m v) γ` in terms of
`sumLogNormalPDFReal n m v` (`0 < n`, `∀ i, v i ≠ 0`). -/
theorem cdf_sumLogNormalMeasure_eq_intervalIntegral_pdf {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ)
    {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) (γ : ℝ) :
    cdf (sumLogNormalMeasure n m v) γ = ∫ x in (0 : ℝ)..γ, sumLogNormalPDFReal n m v x := by
  have hsub := cdf_sub_cdf_eq_integral_of_eq_withDensity
    (sumLogNormalMeasure_eq_withDensity hn m hv)
    (measurable_sumLogNormalPDFReal n m v).aemeasurable
    (Eventually.of_forall (sumLogNormalPDFReal_nonneg n m v)) 0 γ
  rwa [cdf_sumLogNormalMeasure_of_le hn m v le_rfl, sub_zero] at hsub

/-- Set-integral representation of `cdf (sumLogNormalMeasure n m v) γ` over `Ioc 0 γ` (`0 < n`,
`∀ i, v i ≠ 0`, `0 ≤ γ`). -/
theorem cdf_sumLogNormalMeasure_eq_integral_pdf {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ)
    {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    cdf (sumLogNormalMeasure n m v) γ = ∫ x in Ioc 0 γ, sumLogNormalPDFReal n m v x := by
  rw [cdf_sumLogNormalMeasure_eq_intervalIntegral_pdf hn m hv γ,
    intervalIntegral.integral_of_le hγ]

/-- Unconditional CDF integral formula for the sum `sumLogNormal n X` of independent Gaussian
random variables `X i ∼ N(m i, v i)` (`0 < n`, `∀ i, v i ≠ 0`, `0 ≤ γ`). -/
theorem cdf_map_sumLogNormal_eq_integral_pdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ} {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0)
    {γ : ℝ} (hγ : 0 ≤ γ) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    cdf (P.map (sumLogNormal n X)) γ = ∫ x in Ioc 0 γ, sumLogNormalPDFReal n m v x := by
  rw [(hasLaw_sumLogNormal hindep hX).map_eq, cdf_sumLogNormalMeasure_eq_integral_pdf hn m hv hγ]

/-- Everywhere differentiability of `cdf (sumLogNormalMeasure n m v)` with derivative
`sumLogNormalPDFReal n m v x` (`0 < n`, `∀ i, v i ≠ 0`). -/
theorem hasDerivAt_cdf_sumLogNormalMeasure {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ)
    {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) (x : ℝ) :
    HasDerivAt (cdf (sumLogNormalMeasure n m v)) (sumLogNormalPDFReal n m v x) x :=
  hasDerivAt_cdf_of_eq_withDensity (sumLogNormalMeasure_eq_withDensity hn m hv)
    (measurable_sumLogNormalPDFReal n m v).aemeasurable
    (Eventually.of_forall (sumLogNormalPDFReal_nonneg n m v))
    (continuous_sumLogNormalPDFReal hn m hv).continuousAt

/-! ### Section II.C, Eqs. (16)–(17) and line 177: Concrete rescaled integrals and derivative -/

/-- Rescaled integral representation of `cdf (prodShiftedLogNormalMeasure n m v δ) ((γ / n + δ)^n)`
over `Ioc 0 γ` in terms of `prodShiftedLogNormalPDFReal` (`0 < n`, `∀ i, v i ≠ 0`, `0 ≤ δ`,
`0 ≤ γ`). -/
theorem cdf_prodShiftedLogNormalMeasure_pow_eq_integral_rescaledProdDensity {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) :
    cdf (prodShiftedLogNormalMeasure n m v δ) ((γ / n + δ) ^ n) =
      ∫ x in Ioc 0 γ, rescaledProdDensity n (prodShiftedLogNormalPDFReal n m v δ) δ x := by
  have hpow : δ ^ n ≤ (γ / n + δ) ^ n :=
    pow_le_pow_left₀ hδ (le_add_of_nonneg_left (div_nonneg hγ (Nat.cast_nonneg n))) n
  rw [cdf_prodShiftedLogNormalMeasure_eq_integral_pdf hn m hv hδ hpow,
    integral_prod_density_eq_integral_rescaledProdDensity hn hδ hγ]

/-- As `δ → ∞`, the shifted-product density integral over `(δ ^ n, (γ / n + δ) ^ n]` converges to
`cdf (sumLogNormalMeasure n m v) γ` (`0 < n`, `∀ i, v i ≠ 0`, `0 ≤ γ`). -/
theorem tendsto_integral_prodShiftedLogNormalPDFReal_eq_cdf_sumLogNormalMeasure {n : ℕ}
    (hn : 0 < n) (m : Fin n → ℝ) {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    Tendsto
      (fun δ : ℝ ↦ ∫ x in Ioc (δ ^ n) ((γ / n + δ) ^ n), prodShiftedLogNormalPDFReal n m v δ x)
      atTop (𝓝 (cdf (sumLogNormalMeasure n m v) γ)) := by
  refine (tendsto_cdf_prodShiftedLogNormalMeasure_atTop hn m v hγ).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with δ hδ
  exact cdf_prodShiftedLogNormalMeasure_eq_integral_pdf hn m hv hδ
    (pow_le_pow_left₀ hδ (le_add_of_nonneg_left (div_nonneg hγ (Nat.cast_nonneg n))) n)

/-- As `δ → ∞`, the rescaled shifted-product density integral over `(0, γ]` converges to
`cdf (sumLogNormalMeasure n m v) γ` (`0 < n`, `∀ i, v i ≠ 0`, `0 ≤ γ`). -/
theorem tendsto_integral_rescaledProdDensity_pdf_eq_cdf_sumLogNormalMeasure {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    Tendsto (fun δ : ℝ ↦
        ∫ x in Ioc 0 γ, rescaledProdDensity n (prodShiftedLogNormalPDFReal n m v δ) δ x)
      atTop (𝓝 (cdf (sumLogNormalMeasure n m v) γ)) := by
  refine (tendsto_cdf_prodShiftedLogNormalMeasure_atTop hn m v hγ).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with δ hδ
  exact cdf_prodShiftedLogNormalMeasure_pow_eq_integral_rescaledProdDensity hn m hv hδ hγ

/-- Derivative of `γ ↦ cdf (prodShiftedLogNormalMeasure n m v δ) ((γ / n + δ) ^ n)` at any `x`
with `0 < x / n + δ` (`0 < n`, `∀ i, v i ≠ 0`, `0 ≤ δ`), equal to the concrete rescaled density
`rescaledProdDensity n (prodShiftedLogNormalPDFReal n m v δ) δ x`. -/
theorem hasDerivAt_cdf_prodShiftedLogNormalMeasure_comp {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ)
    {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) {δ x : ℝ} (hδ : 0 ≤ δ) (hx : 0 < x / n + δ) :
    HasDerivAt (fun γ : ℝ ↦ cdf (prodShiftedLogNormalMeasure n m v δ) ((γ / n + δ) ^ n))
      (rescaledProdDensity n (prodShiftedLogNormalPDFReal n m v δ) δ x) x := by
  have hcdf := hasDerivAt_cdf_of_eq_withDensity
    (prodShiftedLogNormalMeasure_eq_withDensity hn m hv hδ)
    (measurable_prodShiftedLogNormalPDFReal n m v δ).aemeasurable
    (Eventually.of_forall (prodShiftedLogNormalPDFReal_nonneg n m v δ))
    ((continuousOn_prodShiftedLogNormalPDFReal_Ioi hn m hv hδ).continuousAt
      (isOpen_Ioi.mem_nhds (pow_pos hx n)))
  exact (hcdf.comp x (hasDerivAt_div_add_pow hn δ x)).congr_deriv
    (by rw [rescaledProdDensity_def, mul_comm])

/-! ### Section II.C, Eq. (18): Unconditional compact-uniform and pointwise density limit -/

private lemma exp_le_one_add_mul_exp {z B : ℝ} (hz0 : 0 ≤ z) (hzB : z ≤ B) :
    Real.exp z ≤ 1 + z * Real.exp B := by
  rcases eq_or_lt_of_le hz0 with rfl | hz_pos
  · simp
  · obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hz_pos
      Real.continuous_exp.continuousOn fun t _ ↦ Real.hasDerivAt_exp t
    rw [Real.exp_zero, sub_zero, eq_div_iff hz_pos.ne'] at hderiv
    nlinarith [Real.exp_le_exp.mpr (hc.2.le.trans hzB)]

private lemma one_add_nat_mul_le_pow {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    1 + (k : ℝ) * t ≤ (1 + t) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast; rw [pow_succ]
    calc 1 + ((k : ℝ) + 1) * t ≤ (1 + (k : ℝ) * t) * (1 + t) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg t]
      _ ≤ (1 + t) ^ k * (1 + t) := mul_le_mul_of_nonneg_right ih (by linarith)

private lemma one_add_pow_sub_one (z : ℝ) (k : ℕ) :
    (1 + z) ^ k - 1 = z * ∑ j ∈ Finset.range k, (1 + z) ^ j := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; linarith [congrArg (· * (1 + z)) ih]

private lemma pow_div_le_upper_cutoff {n : ℕ} {B x δ : ℝ} (hB1 : 1 ≤ B) (hx0 : 0 ≤ x)
    (hxB : x ≤ B) (hδ1 : 1 ≤ δ) :
    (x / (n + 2 : ℝ) + δ) ^ (n + 2) / δ ≤ (B * Real.exp B / (n + 1 : ℝ) + δ) ^ (n + 1) := by
  set U : ℝ := B * Real.exp B
  have hδ_pos : 0 < δ := by positivity
  have hN₁_pos : 0 < (n + 1 : ℝ) := by positivity
  have hN₂_pos : 0 < (n + 2 : ℝ) := by positivity
  have hxδ_le : x / δ ≤ B := by rw [div_le_iff₀ hδ_pos]; nlinarith
  have hstep1 : (1 + x / ((n + 2 : ℝ) * δ)) ^ (n + 2) ≤ Real.exp (x / δ) := by
    have hbase : 1 + x / ((n + 2 : ℝ) * δ) ≤ Real.exp (x / ((n + 2 : ℝ) * δ)) := by
      linarith [Real.add_one_le_exp (x / ((n + 2 : ℝ) * δ))]
    calc (1 + x / ((n + 2 : ℝ) * δ)) ^ (n + 2)
      _ ≤ (Real.exp (x / ((n + 2 : ℝ) * δ))) ^ (n + 2) :=
          pow_le_pow_left₀ (by positivity) hbase (n + 2)
      _ = Real.exp ((n + 2 : ℝ) * (x / ((n + 2 : ℝ) * δ))) := by
          rw [← Real.exp_nat_mul]; push_cast; rfl
      _ = Real.exp (x / δ) := by congr 1; field_simp [hN₂_pos.ne', hδ_pos.ne']
  have hstep2 : Real.exp (x / δ) ≤ 1 + U / δ :=
    (exp_le_one_add_mul_exp (by positivity) hxδ_le).trans
      ((by gcongr : 1 + (x / δ) * Real.exp B ≤ 1 + (B / δ) * Real.exp B).trans_eq
        (by dsimp only [U]; ring))
  have hstep3 : 1 + U / δ ≤ (1 + U / ((n + 1 : ℝ) * δ)) ^ (n + 1) := by
    have hbern := one_add_nat_mul_le_pow (t := U / ((n + 1 : ℝ) * δ)) (by positivity) (n + 1)
    have hmul : ((n + 1 : ℕ) : ℝ) * (U / ((n + 1 : ℝ) * δ)) = U / δ := by
      push_cast; field_simp [hN₁_pos.ne', hδ_pos.ne']
    rwa [hmul] at hbern
  have hprod : (x / (n + 2 : ℝ) + δ) ^ (n + 2) ≤ δ * (U / (n + 1 : ℝ) + δ) ^ (n + 1) := by
    have hL : (x / (n + 2 : ℝ) + δ) ^ (n + 2) =
        δ ^ (n + 2) * (1 + x / ((n + 2 : ℝ) * δ)) ^ (n + 2) := by
      rw [← mul_pow]; congr 1; field_simp [hN₂_pos.ne', hδ_pos.ne']; ring
    have hR : δ * (U / (n + 1 : ℝ) + δ) ^ (n + 1) =
        δ ^ (n + 2) * (1 + U / ((n + 1 : ℝ) * δ)) ^ (n + 1) := by
      rw [show U / (n + 1 : ℝ) + δ = δ * (1 + U / ((n + 1 : ℝ) * δ)) by
        field_simp [hN₁_pos.ne', hδ_pos.ne']; ring, mul_pow]; ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left (hstep1.trans (hstep2.trans hstep3)) (by positivity)
  rwa [div_le_iff₀ hδ_pos, mul_comm]

private def kernelRatio (n : ℕ) (x u t : ℝ) : ℝ :=
  ((1 + t * (x / (n + 2 : ℝ))) / (1 + t * (u / (n + 1 : ℝ)))) ^ (n + 1)

private def kernelShiftArg (n : ℕ) (x u t : ℝ) : ℝ :=
  ((x / (n + 2 : ℝ)) * ∑ j ∈ Finset.range (n + 2), (1 + t * (x / (n + 2 : ℝ))) ^ j -
    (u / (n + 1 : ℝ)) * ∑ j ∈ Finset.range (n + 1), (1 + t * (u / (n + 1 : ℝ))) ^ j) /
    (1 + t * (u / (n + 1 : ℝ))) ^ (n + 1)

private def rescaledConvKernel (n : ℕ) (m : ℝ) (v : ℝ≥0) (x u t : ℝ) : ℝ :=
  kernelRatio n x u t * logNormalPDFReal m v (kernelShiftArg n x u t)

private lemma rescaledConvKernel_zero (n : ℕ) (m : ℝ) (v : ℝ≥0) (x u : ℝ) :
    rescaledConvKernel n m v x u 0 = logNormalPDFReal m v (x - u) := by
  have hN₁ : (n + 1 : ℝ) ≠ 0 := by positivity
  have hN₂ : (n + 2 : ℝ) ≠ 0 := by positivity
  have hs : kernelShiftArg n x u 0 = x - u := by
    simp only [kernelShiftArg, zero_mul, add_zero, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, div_one]
    push_cast; rw [div_mul_cancel₀ x hN₂, div_mul_cancel₀ u hN₁]
  rw [rescaledConvKernel, show kernelRatio n x u 0 = 1 by simp [kernelRatio], hs, one_mul]

private lemma continuousOn_rescaledConvKernel (n : ℕ) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (B U : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ rescaledConvKernel n m v p.1 p.2.1 p.2.2)
      (Icc 0 B ×ˢ (Icc 0 U ×ˢ Icc 0 1)) := by
  have hden : ∀ p ∈ Icc (0 : ℝ) B ×ˢ (Icc (0 : ℝ) U ×ˢ Icc (0 : ℝ) 1),
      1 + p.2.2 * (p.2.1 / (n + 1 : ℝ)) ≠ 0 := fun p hp ↦ by
    have := hp.2.1.1; have := hp.2.2.1
    have : 0 ≤ p.2.2 * (p.2.1 / (n + 1 : ℝ)) := by positivity
    linarith
  have hnum1 : Continuous (fun p : ℝ × ℝ × ℝ ↦ 1 + p.2.2 * (p.1 / (n + 2 : ℝ))) := by fun_prop
  have hnum2 : Continuous (fun p : ℝ × ℝ × ℝ ↦ 1 + p.2.2 * (p.2.1 / (n + 1 : ℝ))) := by fun_prop
  have hshift_num : Continuous (fun p : ℝ × ℝ × ℝ ↦
      (p.1 / (n + 2 : ℝ)) * ∑ j ∈ Finset.range (n + 2), (1 + p.2.2 * (p.1 / (n + 2 : ℝ))) ^ j -
        (p.2.1 / (n + 1 : ℝ)) *
          ∑ j ∈ Finset.range (n + 1), (1 + p.2.2 * (p.2.1 / (n + 1 : ℝ))) ^ j) := by fun_prop
  exact ((hnum1.continuousOn.div hnum2.continuousOn hden).pow (n + 1)).mul
    ((continuous_logNormalPDFReal m hv).comp_continuousOn
      (hshift_num.continuousOn.div (hnum2.pow (n + 1)).continuousOn
        fun p hp ↦ pow_ne_zero (n + 1) (hden p hp)))

private lemma kernelRatio_inv_eq (n : ℕ) {x u δ : ℝ} (hδ : 0 < δ) :
    ((x / (n + 2 : ℝ) + δ) / (u / (n + 1 : ℝ) + δ)) ^ (n + 1) = kernelRatio n x u δ⁻¹ := by
  have hδ_ne : δ ≠ 0 := hδ.ne'
  rw [kernelRatio,
    show x / (n + 2 : ℝ) + δ = δ * (1 + δ⁻¹ * (x / (n + 2 : ℝ))) by field_simp [hδ_ne]; ring,
    show u / (n + 1 : ℝ) + δ = δ * (1 + δ⁻¹ * (u / (n + 1 : ℝ))) by field_simp [hδ_ne]; ring,
    mul_div_mul_left _ _ hδ_ne]

private lemma kernelShiftArg_inv_eq (n : ℕ) {x u δ : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) :
    (x / (n + 2 : ℝ) + δ) ^ (n + 2) / (u / (n + 1 : ℝ) + δ) ^ (n + 1) - δ =
      kernelShiftArg n x u δ⁻¹ := by
  set a : ℝ := x / (n + 2 : ℝ); set c : ℝ := u / (n + 1 : ℝ)
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have hden_pow_ne : (1 + δ⁻¹ * c) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (by positivity)
  have hsum_a : a * ∑ j ∈ Finset.range (n + 2), (1 + δ⁻¹ * a) ^ j =
      δ * ((1 + δ⁻¹ * a) ^ (n + 2) - 1) := by
    have h := congrArg (δ * ·) (one_add_pow_sub_one (δ⁻¹ * a) (n + 2))
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hδ_ne, one_mul] at h; exact h.symm
  have hsum_c : c * ∑ j ∈ Finset.range (n + 1), (1 + δ⁻¹ * c) ^ j =
      δ * ((1 + δ⁻¹ * c) ^ (n + 1) - 1) := by
    have h := congrArg (δ * ·) (one_add_pow_sub_one (δ⁻¹ * c) (n + 1))
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hδ_ne, one_mul] at h; exact h.symm
  rw [kernelShiftArg]
  change (a + δ) ^ (n + 2) / (c + δ) ^ (n + 1) - δ =
    (a * ∑ j ∈ Finset.range (n + 2), (1 + δ⁻¹ * a) ^ j -
      c * ∑ j ∈ Finset.range (n + 1), (1 + δ⁻¹ * c) ^ j) / (1 + δ⁻¹ * c) ^ (n + 1)
  rw [hsum_a, hsum_c, show a + δ = δ * (1 + δ⁻¹ * a) by field_simp [hδ_ne]; ring,
    show c + δ = δ * (1 + δ⁻¹ * c) by field_simp [hδ_ne]; ring, mul_pow, mul_pow,
    show δ ^ (n + 2) * (1 + δ⁻¹ * a) ^ (n + 2) =
      δ ^ (n + 1) * (δ * (1 + δ⁻¹ * a) ^ (n + 2)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero (n + 1) hδ_ne)]
  field_simp [hden_pow_ne]; ring

private lemma rescaledProdDensity_succ_succ_eq_intervalIntegral_cutoff (n : ℕ)
    (m : Fin (n + 2) → ℝ) (v : Fin (n + 2) → ℝ≥0) {B x δ : ℝ} (hB1 : 1 ≤ B)
    (hx : x ∈ Icc 0 B) (hδ1 : 1 ≤ δ) :
    rescaledProdDensity (n + 2) (prodShiftedLogNormalPDFReal (n + 2) m v δ) δ x =
      ∫ u in (0 : ℝ)..(B * Real.exp B),
        rescaledConvKernel n (m (Fin.last (n + 1))) (v (Fin.last (n + 1))) x u δ⁻¹ *
          rescaledProdDensity (n + 1)
            (prodShiftedLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) δ) δ u := by
  set U : ℝ := B * Real.exp B; set z : ℝ := (x / (n + 2 : ℝ) + δ) ^ (n + 2)
  set f := shiftedLogNormalPDFReal (m (Fin.last (n + 1))) (v (Fin.last (n + 1))) δ
  set g := prodShiftedLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) δ
  have hδ_pos : 0 < δ := by positivity
  have hU_nonneg : 0 ≤ U := by dsimp only [U]; positivity
  have hcut : z / δ ≤ (U / (n + 1 : ℝ) + δ) ^ (n + 1) :=
    pow_div_le_upper_cutoff hB1 hx.1 hx.2 hδ1
  have hpow_le : δ ^ (n + 1) ≤ (U / (n + 1 : ℝ) + δ) ^ (n + 1) :=
    pow_le_pow_left₀ hδ_pos.le (le_add_of_nonneg_left (by positivity)) (n + 1)
  have hpdf_eq : prodShiftedLogNormalPDFReal (n + 2) m v δ z =
      ∫ y in (δ ^ (n + 1))..((U / (n + 1 : ℝ) + δ) ^ (n + 1)), f (z / y) * (g y / y) := by
    rw [prodShiftedLogNormalPDFReal_succ_succ_eq_integral_Ioc n m v hδ_pos z,
      intervalIntegral.integral_of_le hpow_le,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1 with y
    by_cases hy1 : y ∈ Ioc (δ ^ (n + 1)) (z / δ)
    · have hy2 : y ∈ Ioc (δ ^ (n + 1)) ((U / (n + 1 : ℝ) + δ) ^ (n + 1)) :=
        ⟨hy1.1, hy1.2.trans hcut⟩
      rw [indicator_of_mem hy1, indicator_of_mem hy2]
    · rw [indicator_of_notMem hy1]
      by_cases hy2 : y ∈ Ioc (δ ^ (n + 1)) ((U / (n + 1 : ℝ) + δ) ^ (n + 1))
      · rw [indicator_of_mem hy2]
        have hy_gt : z / δ < y := not_le.mp fun hle ↦ hy1 ⟨hy2.1, hle⟩
        have hy_pos : 0 < y := lt_trans (pow_pos hδ_pos (n + 1)) hy2.1
        have hzy_le : z / y ≤ δ := by
          rw [div_le_iff₀ hy_pos]; linarith [(div_lt_iff₀ hδ_pos).mp hy_gt]
        dsimp only [f]; rw [shiftedLogNormalPDFReal_of_le hzy_le, zero_mul]
      · exact (indicator_of_notMem hy2 _).symm
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := U) (f := fun u : ℝ ↦ (u / ↑(n + 1) + δ) ^ (n + 1))
    (f' := fun u : ℝ ↦ (u / ↑(n + 1) + δ) ^ n)
    (g := fun y : ℝ ↦ (x / (n + 2 : ℝ) + δ) ^ (n + 1) * (f (z / y) * (g y / y)))
    (by fun_prop) (fun u _ ↦ hasDerivAt_div_add_pow (by positivity : 0 < n + 1) δ u)
    (fun u hu ↦ by rw [min_eq_left hU_nonneg] at hu; have := hu.1.le; positivity)
  rw [show ((0 : ℝ) / ↑(n + 1) + δ) ^ (n + 1) = δ ^ (n + 1) by simp] at hsub
  dsimp only [Function.comp_apply] at hsub
  rw [rescaledProdDensity_def, show n + 2 - 1 = n + 1 from rfl,
    show ((x / ↑(n + 2) + δ) ^ (n + 2)) = z by push_cast; rfl,
    show ((x / ↑(n + 2) + δ) ^ (n + 1)) = (x / (n + 2 : ℝ) + δ) ^ (n + 1) by push_cast; rfl,
    hpdf_eq, ← intervalIntegral.integral_const_mul]
  have hsub' : (∫ y in (δ ^ (n + 1))..((U / (n + 1 : ℝ) + δ) ^ (n + 1)),
      (x / (n + 2 : ℝ) + δ) ^ (n + 1) * (f (z / y) * (g y / y))) =
      ∫ u in (0 : ℝ)..U, ((x / (n + 2 : ℝ) + δ) ^ (n + 1) *
        (f (z / (u / ↑(n + 1) + δ) ^ (n + 1)) *
          (g ((u / ↑(n + 1) + δ) ^ (n + 1)) / (u / ↑(n + 1) + δ) ^ (n + 1)))) *
        (u / ↑(n + 1) + δ) ^ n := by simpa only [Nat.cast_add, Nat.cast_one] using hsub.symm
  rw [hsub']
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le hU_nonneg] at hu
  have hu_pos : 0 < u / (n + 1 : ℝ) + δ := by have := hu.1; positivity
  have hpow_ne : ((u / (n + 1 : ℝ) + δ) ^ (n + 1)) ≠ 0 := (pow_pos hu_pos (n + 1)).ne'
  dsimp only [f, z, rescaledConvKernel]
  rw [rescaledProdDensity_def, Nat.add_sub_cancel, shiftedLogNormalPDFReal_def]; push_cast
  rw [kernelShiftArg_inv_eq n hδ_pos hu.1, ← kernelRatio_inv_eq n hδ_pos, div_pow]
  field_simp [hpow_ne]

private lemma sumLogNormalPDFReal_succ_succ_eq_intervalIntegral_cutoff (n : ℕ)
    (m : Fin (n + 2) → ℝ) (v : Fin (n + 2) → ℝ≥0) {U x : ℝ} (hx0 : 0 ≤ x) (hxU : x ≤ U) :
    sumLogNormalPDFReal (n + 2) m v x = ∫ u in (0 : ℝ)..U,
      logNormalPDFReal (m (Fin.last (n + 1))) (v (Fin.last (n + 1))) (x - u) *
        sumLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) u := by
  rw [sumLogNormalPDFReal_succ_succ_eq_intervalIntegral n m v hx0,
    intervalIntegral.integral_of_le hx0, intervalIntegral.integral_of_le (hx0.trans hxU),
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  congr 1 with u
  by_cases hu1 : u ∈ Ioc (0 : ℝ) x
  · have hu2 : u ∈ Ioc (0 : ℝ) U := ⟨hu1.1, hu1.2.trans hxU⟩
    rw [indicator_of_mem hu1, indicator_of_mem hu2]
  · rw [indicator_of_notMem hu1]
    by_cases hu2 : u ∈ Ioc (0 : ℝ) U
    · rw [indicator_of_mem hu2]
      rw [logNormalPDFReal_of_nonpos (sub_nonpos.mpr (not_le.mp fun h ↦ hu1 ⟨hu2.1, h⟩).le),
        zero_mul]
    · exact (indicator_of_notMem hu2 _).symm

private lemma tendstoUniformlyOn_union {F : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {s₁ s₂ : Set ℝ}
    (h₁ : TendstoUniformlyOn F f atTop s₁) (h₂ : TendstoUniformlyOn F f atTop s₂) :
    TendstoUniformlyOn F f atTop (s₁ ∪ s₂) := by
  rw [Metric.tendstoUniformlyOn_iff] at h₁ h₂ ⊢
  intro ε hε; filter_upwards [h₁ ε hε, h₂ ε hε] with δ hδ₁ hδ₂ x hx; exact hx.elim (hδ₁ x) (hδ₂ x)

/-- Compact-uniform convergence of the rescaled shifted-product density to `sumLogNormalPDFReal`:
for `0 < n`, `∀ i, v i ≠ 0`, and every compact interval `[a, b]`,
`x ↦ rescaledProdDensity n (prodShiftedLogNormalPDFReal n m v δ) δ x` converges uniformly on
`[a, b]` to `sumLogNormalPDFReal n m v` as `δ → ∞`. -/
theorem tendstoUniformlyOn_rescaledProdDensity_prodShiftedLogNormalPDFReal {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) (a b : ℝ) :
    TendstoUniformlyOn
      (fun δ x ↦ rescaledProdDensity n (prodShiftedLogNormalPDFReal n m v δ) δ x)
      (sumLogNormalPDFReal n m v) atTop (Icc a b) := by
  induction n generalizing a b with
  | zero => exact (lt_irrefl 0 hn).elim
  | succ k ih =>
    rcases k with _ | n
    · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ Eventually.of_forall fun δ x _ ↦ ?_
      rw [rescaledProdDensity_def, Nat.sub_self, pow_zero, one_mul, Nat.cast_one, div_one,
        pow_one, prodShiftedLogNormalPDFReal_one, shiftedLogNormalPDFReal_def,
        add_sub_cancel_right, sumLogNormalPDFReal_one, dist_self]; exact hε
    · set B : ℝ := max b 1; have hB1 : 1 ≤ B := le_max_right b 1
      have hsub : Icc a b ⊆ (Icc a B ∩ Iic 0) ∪ Icc 0 B := fun x hx ↦ by
        have hxB : x ∈ Icc a B := ⟨hx.1, hx.2.trans (le_max_left b 1)⟩
        exact (le_or_gt x 0).elim (fun h ↦ Or.inl ⟨hxB, h⟩) (fun h ↦ Or.inr ⟨h.le, hxB.2⟩)
      refine TendstoUniformlyOn.mono (tendstoUniformlyOn_union ?_ ?_) hsub
      · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
        filter_upwards [eventually_ge_atTop (max 0 (-a / (n + 2 : ℝ)))] with δ hδ x hx
        have hδ0 : 0 ≤ δ := le_trans (le_max_left _ _) hδ
        have hδa : -(a / (n + 2 : ℝ)) ≤ δ := by
          simpa only [neg_div] using le_trans (le_max_right _ _) hδ
        have hN₂_pos : 0 < (n + 2 : ℝ) := by positivity
        have hbase_nn : 0 ≤ x / ↑(n + 2) + δ := by
          push_cast; linarith [div_le_div_of_nonneg_right hx.1.1 hN₂_pos.le]
        have hbase_le : x / ↑(n + 2) + δ ≤ δ := by
          linarith [div_nonpos_of_nonpos_of_nonneg hx.2 (Nat.cast_nonneg (n + 2))]
        rw [rescaledProdDensity_def, prodShiftedLogNormalPDFReal_of_le (by positivity) m v hδ0
          (pow_le_pow_left₀ hbase_nn hbase_le (n + 2)), mul_zero,
          sumLogNormalPDFReal_of_nonpos (by positivity) m v hx.2, dist_self]; exact hε
      · set U : ℝ := B * Real.exp B
        have hU_pos : 0 < U := by dsimp only [U]; positivity
        have hBU : B ≤ U := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
        set m_last := m (Fin.last (n + 1)); set v_last := v (Fin.last (n + 1))
        have hv_last : v_last ≠ 0 := hv (Fin.last (n + 1))
        have hv_init : ∀ j : Fin (n + 1), Fin.init v j ≠ 0 := fun j ↦ hv j.castSucc
        set g := sumLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v)
        set g_δ : ℝ → ℝ → ℝ := fun δ u ↦ rescaledProdDensity (n + 1)
          (prodShiftedLogNormalPDFReal (n + 1) (Fin.init m) (Fin.init v) δ) δ u
        set S : Set (ℝ × ℝ × ℝ) := Icc 0 B ×ˢ (Icc 0 U ×ˢ Icc 0 1)
        have hS_compact : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
        have hK_cont := continuousOn_rescaledConvKernel n m_last hv_last B U
        obtain ⟨MK₀, hMK₀⟩ := hS_compact.bddAbove_image hK_cont.norm
        set MK : ℝ := max MK₀ 1
        have hMK_pos : 0 < MK := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hMK_le : ∀ p ∈ S, ‖rescaledConvKernel n m_last v_last p.1 p.2.1 p.2.2‖ ≤ MK :=
          fun p hp ↦ (hMK₀ ⟨p, hp, rfl⟩).trans (le_max_left _ _)
        have hg_cont := continuous_sumLogNormalPDFReal (Nat.succ_pos n) (Fin.init m) hv_init
        obtain ⟨Mg₀, hMg₀⟩ := (isCompact_Icc (a := 0) (b := U)).bddAbove_image
          (continuous_norm.comp hg_cont).continuousOn
        set Mg : ℝ := max Mg₀ 1
        have hMg_pos : 0 < Mg := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hMg_le : ∀ u ∈ Icc (0 : ℝ) U, ‖g u‖ ≤ Mg :=
          fun u hu ↦ (hMg₀ ⟨u, hu, rfl⟩).trans (le_max_left _ _)
        have hK_unif := hS_compact.uniformContinuousOn_of_continuous hK_cont
        refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
        rcases Metric.uniformContinuousOn_iff.mp hK_unif (ε / (3 * Mg * U)) (by positivity) with
          ⟨η, hη_pos, hη⟩
        have hIH_ev := Metric.tendstoUniformlyOn_iff.mp
          (ih (Nat.succ_pos n) (Fin.init m) hv_init 0 U) (ε / (3 * MK * U)) (by positivity)
        filter_upwards [eventually_ge_atTop (max 1 (η⁻¹ + 1)), hIH_ev] with δ hδ_max hδ_IH x hx
        have hδ1 : 1 ≤ δ := le_trans (le_max_left _ _) hδ_max
        have hδ_pos : 0 < δ := by positivity
        have hinv_le1 : δ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hδ1
        have hinv_lt_η : δ⁻¹ < η := (inv_lt_comm₀ hη_pos hδ_pos).mp
          (lt_of_lt_of_le (lt_add_one η⁻¹) (le_trans (le_max_right _ _) hδ_max))
        rw [dist_comm, dist_eq_norm,
          rescaledProdDensity_succ_succ_eq_intervalIntegral_cutoff n m v hB1 hx hδ1,
          sumLogNormalPDFReal_succ_succ_eq_intervalIntegral_cutoff n m v hx.1 (hx.2.trans hBU)]
        change ‖(∫ u in (0 : ℝ)..U, rescaledConvKernel n m_last v_last x u δ⁻¹ * g_δ δ u) -
          ∫ u in (0 : ℝ)..U, logNormalPDFReal m_last v_last (x - u) * g u‖ < ε
        have hint1 : IntervalIntegrable
            (fun u ↦ rescaledConvKernel n m_last v_last x u δ⁻¹ * g_δ δ u) volume 0 U := by
          refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hU_pos.le]
          have hK_u := hK_cont.comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
            fun u (hu : u ∈ Icc 0 U) ↦ ⟨hx, hu, inv_nonneg.mpr hδ_pos.le, hinv_le1⟩
          have hgδ_u : ContinuousOn (g_δ δ) (Icc 0 U) := by
            have hcomp := (continuousOn_prodShiftedLogNormalPDFReal_Ioi (Nat.succ_pos n)
              (Fin.init m) hv_init hδ_pos.le).comp
              (by fun_prop : Continuous fun u : ℝ ↦ (u / ↑(n + 1) + δ) ^ (n + 1)).continuousOn
              fun u (hu : u ∈ Icc 0 U) ↦ pow_pos (by have := hu.1; positivity) (n + 1)
            exact ((by fun_prop : Continuous fun u : ℝ ↦ (u / ↑(n + 1) + δ) ^ n).continuousOn.mul
              hcomp).congr fun u _ ↦ by simp [g_δ, rescaledProdDensity_def]
          exact hK_u.mul hgδ_u
        have hint2 : IntervalIntegrable
            (fun u ↦ logNormalPDFReal m_last v_last (x - u) * g u) volume 0 U :=
          (((continuous_logNormalPDFReal m_last hv_last).comp
            (continuous_const.sub continuous_id)).mul hg_cont).intervalIntegrable 0 U
        rw [← intervalIntegral.integral_sub hint1 hint2]
        have hbound : ‖∫ u in (0 : ℝ)..U,
            (rescaledConvKernel n m_last v_last x u δ⁻¹ * g_δ δ u -
              logNormalPDFReal m_last v_last (x - u) * g u)‖ ≤ (2 * ε / (3 * U)) * |U - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
          rw [uIoc_of_le hU_pos.le] at hu
          have hu_Icc : u ∈ Icc 0 U := ⟨hu.1.le, hu.2⟩
          have hp_mem : (x, u, δ⁻¹) ∈ S := ⟨hx, hu_Icc, inv_nonneg.mpr hδ_pos.le, hinv_le1⟩
          have hdist_pq : dist (x, u, δ⁻¹) (x, u, (0 : ℝ)) < η := by
            simpa only [Prod.dist_eq, dist_self, Real.dist_0_eq_abs,
              abs_of_pos (inv_pos.mpr hδ_pos), max_eq_right (inv_nonneg.mpr hδ_pos.le)]
              using hinv_lt_η
          have hK_diff : ‖rescaledConvKernel n m_last v_last x u δ⁻¹ -
              logNormalPDFReal m_last v_last (x - u)‖ ≤ ε / (3 * Mg * U) := by
            rw [← rescaledConvKernel_zero n m_last v_last x u, ← dist_eq_norm]
            exact (hη (x, u, δ⁻¹) hp_mem (x, u, 0) ⟨hx, hu_Icc, le_rfl, zero_le_one⟩ hdist_pq).le
          have hg_diff : ‖g_δ δ u - g u‖ ≤ ε / (3 * MK * U) := by
            rw [← dist_eq_norm, dist_comm]; exact (hδ_IH u hu_Icc).le
          calc ‖rescaledConvKernel n m_last v_last x u δ⁻¹ * g_δ δ u -
                logNormalPDFReal m_last v_last (x - u) * g u‖
            _ = ‖rescaledConvKernel n m_last v_last x u δ⁻¹ * (g_δ δ u - g u) +
                (rescaledConvKernel n m_last v_last x u δ⁻¹ -
                  logNormalPDFReal m_last v_last (x - u)) * g u‖ := by congr 1; ring
            _ ≤ ‖rescaledConvKernel n m_last v_last x u δ⁻¹‖ * ‖g_δ δ u - g u‖ +
                ‖rescaledConvKernel n m_last v_last x u δ⁻¹ -
                  logNormalPDFReal m_last v_last (x - u)‖ * ‖g u‖ := by
                refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
            _ ≤ MK * (ε / (3 * MK * U)) + (ε / (3 * Mg * U)) * Mg := by
                gcongr
                · exact hMK_le _ hp_mem
                · exact hMg_le u hu_Icc
            _ = 2 * ε / (3 * U) := by field_simp [hMK_pos.ne', hMg_pos.ne', hU_pos.ne']; ring
        have hrhs : (2 * ε / (3 * U)) * |U - 0| = 2 * ε / 3 := by
          rw [sub_zero, abs_of_pos hU_pos]; field_simp [hU_pos.ne']
        linarith [hbound, hrhs]

/-- Pointwise rescaled density limit: for `0 < n`, `∀ i, v i ≠ 0`, and every `x : ℝ`,
`rescaledProdDensity n (prodShiftedLogNormalPDFReal n m v δ) δ x` converges as `δ → ∞` to
`sumLogNormalPDFReal n m v x`. -/
theorem tendsto_rescaledProdDensity_prodShiftedLogNormalPDFReal_atTop {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) (x : ℝ) :
    Tendsto (fun δ : ℝ ↦ rescaledProdDensity n (prodShiftedLogNormalPDFReal n m v δ) δ x)
      atTop (𝓝 (sumLogNormalPDFReal n m v x)) :=
  (tendstoUniformlyOn_rescaledProdDensity_prodShiftedLogNormalPDFReal hn m hv x x).tendsto_at
    (left_mem_Icc.mpr le_rfl)

/-- Compact-uniform convergence of the rescaled shifted-product density in the i.i.d. case
(`0 < n`, `v ≠ 0`) to `iidSumLogNormalPDFReal n m v` on `[a, b]`. -/
theorem tendstoUniformlyOn_rescaledProdDensity_iidProdShiftedLogNormalPDFReal {n : ℕ}
    (hn : 0 < n) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a b : ℝ) :
    TendstoUniformlyOn
      (fun δ x ↦ rescaledProdDensity n (iidProdShiftedLogNormalPDFReal n m v δ) δ x)
      (iidSumLogNormalPDFReal n m v) atTop (Icc a b) := by
  have hfun : (fun δ x ↦ rescaledProdDensity n (iidProdShiftedLogNormalPDFReal n m v δ) δ x) =
      fun δ x ↦ rescaledProdDensity n
        (prodShiftedLogNormalPDFReal n (fun _ ↦ m) (fun _ ↦ v) δ) δ x := by
    ext δ x; rw [funext (iidProdShiftedLogNormalPDFReal_def n m v δ)]
  rw [hfun, funext (iidSumLogNormalPDFReal_def n m v)]
  exact tendstoUniformlyOn_rescaledProdDensity_prodShiftedLogNormalPDFReal hn _ (fun _ ↦ hv) a b

/-- Pointwise rescaled density limit in the i.i.d. case (`0 < n`, `v ≠ 0`): for every `x : ℝ`,
`rescaledProdDensity n (iidProdShiftedLogNormalPDFReal n m v δ) δ x` converges as `δ → ∞` to
`iidSumLogNormalPDFReal n m v x`. -/
theorem tendsto_rescaledProdDensity_iidProdShiftedLogNormalPDFReal_atTop {n : ℕ} (hn : 0 < n)
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    Tendsto (fun δ : ℝ ↦ rescaledProdDensity n (iidProdShiftedLogNormalPDFReal n m v δ) δ x)
      atTop (𝓝 (iidSumLogNormalPDFReal n m v x)) :=
  (tendstoUniformlyOn_rescaledProdDensity_iidProdShiftedLogNormalPDFReal hn m hv x x).tendsto_at
    (left_mem_Icc.mpr le_rfl)

end Papers.arxiv_2405_09283
