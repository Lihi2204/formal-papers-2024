module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stjepan Salatovic, Sebastian Krumscheid,
   Florian Wittemann, Luise Kärger, "Reliable Uncertainty Quantification for Fiber Orientation
   in Composite Molding Processes using Multilevel Polynomial Surrogates", arXiv:2412.08459
   (v3), https://arxiv.org/abs/2412.08459. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Probability.Density.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Papers.arxiv_2412_08459.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Analysis.Approximation.LegendreBernstein
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2412_08459.GlobalBounds
import Papers.arxiv_2412_08459.SurrogateStats
import TauCeti.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Distributions.Uniform.Quantile

/-!
# Counterexamples for Source Statement Discrepancies

Compiling counterexamples on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers for
`README.md#formalization-notes` (`arXiv:2412.08459v3`):

* `errataGlobalQ`–`not_globalQuantile_bound_errata` (`sec:global_surrogates`,
  `apx:error_bounds_ext`, Sec. 3.4, App. C): `densityMax (μ.map Q) ≤ 2` vs. slice `100`.
* `errataHarmonicCoeffs`–`not_l2Norm_partialEval_sq_lt_card_fin_empty` (`apx:partial_eval`,
  `lemma:partial_eval`, `rm:polynomial`, App. D): `ℓ²` divergence and strict-`<` failures.
* `errataSampling_ac_rev`–`errataSampling_weightedDiscreteSeminormSq_biased` (`eq:semi_norm`,
  Sec. 3.1): `ν ≪ μ` without `μ ≪ ν` gives biased `weightedDiscreteSeminormSq`.
-/

public section

namespace Papers.arxiv_2412_08459

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Global Quantile Error Bound Counterexample -/

section GlobalQuantileCounterexample

/-- `[0, 1]`-valued linear map on `[0, 1]^2` with slice density `100` and marginal `≤ 2`. -/
noncomputable def errataGlobalQ (wx : ℝ × ℝ) : ℝ := (1 / 100 : ℝ) * wx.1 + (1 / 2 : ℝ) * wx.2
theorem errataGlobalQ_def :
    errataGlobalQ = fun wx : ℝ × ℝ ↦ (1 / 100 : ℝ) * wx.1 + (1 / 2 : ℝ) * wx.2 := by rfl
@[simp] theorem errataGlobalQ_apply (wx : ℝ × ℝ) :
    errataGlobalQ wx = (1 / 100 : ℝ) * wx.1 + (1 / 2 : ℝ) * wx.2 := by rfl

/-- Degree-1 polynomial surrogate approximating `errataGlobalQ` independently of `ω`. -/
noncomputable def errataGlobalQhat (wx : ℝ × ℝ) : ℝ := (1 / 2 : ℝ) * wx.2 + (1 / 200 : ℝ)
theorem errataGlobalQhat_def :
    errataGlobalQhat = fun wx : ℝ × ℝ ↦ (1 / 2 : ℝ) * wx.2 + (1 / 200 : ℝ) := by rfl
@[simp] theorem errataGlobalQhat_apply (wx : ℝ × ℝ) :
    errataGlobalQhat wx = (1 / 2 : ℝ) * wx.2 + (1 / 200 : ℝ) := by rfl

/-- Monomial coefficients over `tensorProductIndexSet 2 1` realizing `errataGlobalQhat`. -/
noncomputable def errataGlobalPolyCoeffs (lam : Fin 2 → ℕ) : ℝ :=
  if lam = ![0, 0] then 1 / 200 else if lam = ![0, 1] then 1 / 2 else 0
theorem errataGlobalPolyCoeffs_def : errataGlobalPolyCoeffs = fun lam : Fin 2 → ℕ ↦
    if lam = ![0, 0] then 1 / 200 else if lam = ![0, 1] then 1 / 2 else 0 := by rfl
@[simp] theorem errataGlobalPolyCoeffs_apply (lam : Fin 2 → ℕ) : errataGlobalPolyCoeffs lam =
    if lam = ![0, 0] then 1 / 200 else if lam = ![0, 1] then 1 / 2 else 0 := by rfl

/-- Both coordinates in `[0, 1]` yield `errataGlobalQ (w, x) ∈ [0, 1]`. -/
theorem errataGlobalQ_mem_Icc {w x : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    errataGlobalQ (w, x) ∈ Icc (0 : ℝ) 1 := by
  rw [errataGlobalQ_apply]; exact ⟨by nlinarith [hw.1, hx.1], by nlinarith [hw.2, hx.2]⟩

/-- Second coordinate in `[0, 1]` yields `errataGlobalQhat (w, x) ∈ [0, 1]`. -/
theorem errataGlobalQhat_mem_Icc (w : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    errataGlobalQhat (w, x) ∈ Icc (0 : ℝ) 1 := by
  rw [errataGlobalQhat_apply]; exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

/-- `errataGlobalQhat` is a genuine bivariate degree-1 polynomial surrogate. -/
theorem errataGlobalQhat_eq_polySurrogateEval (w x : ℝ) : errataGlobalQhat (w, x) =
    polySurrogateEval (tensorProductIndexSet 2 1) errataGlobalPolyCoeffs ![w, x] := by
  have h00 : (![0, 0] : Fin 2 → ℕ) ∈ tensorProductIndexSet 2 1 :=
    mem_tensorProductIndexSet_iff.mpr fun i ↦ by fin_cases i <;> decide
  have h01 : (![0, 1] : Fin 2 → ℕ) ∈ tensorProductIndexSet 2 1 :=
    mem_tensorProductIndexSet_iff.mpr fun i ↦ by fin_cases i <;> decide
  have hne : (![0, 1] : Fin 2 → ℕ) ≠ ![0, 0] := fun h ↦ by simpa using congr_fun h 1
  have hzero : ∑ lam ∈ ((tensorProductIndexSet 2 1).erase ![0, 0]).erase ![0, 1],
      errataGlobalPolyCoeffs lam * monomialEval lam ![w, x] = 0 := Finset.sum_eq_zero fun l hl ↦
    by simp [(Finset.mem_erase.mp (Finset.mem_of_mem_erase hl)).1, (Finset.mem_erase.mp hl).1]
  rw [polySurrogateEval_apply, ← Finset.add_sum_erase _ _ h00,
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, h01⟩), hzero, add_zero]
  simp [monomialEval_apply, Fin.prod_univ_two]; ring

/-- Measurability of `errataGlobalQ`. -/
theorem measurable_errataGlobalQ : Measurable errataGlobalQ := by rw [errataGlobalQ_def]; fun_prop

/-- Measurability of `errataGlobalQhat`. -/
theorem measurable_errataGlobalQhat : Measurable errataGlobalQhat := by
  rw [errataGlobalQhat_def]; fun_prop

private lemma ae_mem_prod_unit_Ioc : ∀ᵐ p : ℝ × ℝ ∂((TauCeti.Probability.uniformMeasure 0 1).prod
    (TauCeti.Probability.uniformMeasure 0 1)), p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2 ∈ Ioc (0 : ℝ) 1 :=
  (TauCeti.ae_of_ae_fst TauCeti.Probability.ae_mem_Ioc_uniformMeasure).and
    (TauCeti.ae_of_ae_snd TauCeti.Probability.ae_mem_Ioc_uniformMeasure)

/-- `errataGlobalQ` belongs to `L²` under the product uniform probability measure. -/
theorem memLp_errataGlobalQ : MemLp errataGlobalQ 2
    ((TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)) := by
  refine MemLp.of_bound measurable_errataGlobalQ.aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_prod_unit_Ioc] with p ⟨hp1, hp2⟩
  have hm := errataGlobalQ_mem_Icc (Ioc_subset_Icc_self hp1) (Ioc_subset_Icc_self hp2)
  rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2

/-- `errataGlobalQhat` belongs to `L²` under the product uniform probability measure. -/
theorem memLp_errataGlobalQhat : MemLp errataGlobalQhat 2
    ((TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)) := by
  refine MemLp.of_bound measurable_errataGlobalQhat.aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_prod_unit_Ioc] with p ⟨_, hp2⟩
  have hm := errataGlobalQhat_mem_Icc p.1 (Ioc_subset_Icc_self hp2)
  rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2

/-- Conditional distribution of `errataGlobalQ (·, x)` under `uniformMeasure 0 1`. -/
theorem errataGlobalQ_slice_map (x : ℝ) :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun w ↦ errataGlobalQ (w, x)) =
      TauCeti.Probability.uniformMeasure ((1 / 2 : ℝ) * x) ((1 / 2 : ℝ) * x + 1 / 100) := by
  have hfn : (fun w : ℝ ↦ errataGlobalQ (w, x)) =
      fun w ↦ (1 / 2 : ℝ) * x + (((1 / 2 : ℝ) * x + 1 / 100) - (1 / 2 : ℝ) * x) * w := by
    ext w; simp; ring
  rw [hfn]; exact TauCeti.Probability.map_uniformMeasure_affine (by linarith)

/-- Presentation of the conditional law of `errataGlobalQ (·, x)` via `uniformPDFReal`. -/
theorem errataGlobalQ_slice_eq_withDensity (x : ℝ) :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun w ↦ errataGlobalQ (w, x)) =
      volume.withDensity fun t ↦ ENNReal.ofReal
        (TauCeti.Probability.uniformPDFReal ((1 / 2 : ℝ) * x) ((1 / 2 : ℝ) * x + 1 / 100) t) := by
  rw [errataGlobalQ_slice_map, TauCeti.Probability.uniformMeasure_eq_withDensity]
  simp_rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]

/-- The conditional uniform density of `errataGlobalQ (·, x)` is Lebesgue integrable. -/
theorem errataGlobalQ_slice_pdf_integrable (x : ℝ) : Integrable
    (TauCeti.Probability.uniformPDFReal ((1 / 2 : ℝ) * x) ((1 / 2 : ℝ) * x + 1 / 100))
    volume := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure ((1 / 2 : ℝ) * x)
      ((1 / 2 : ℝ) * x + 1 / 100)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  refine TauCeti.Probability.integrable_of_eq_withDensity
    ((errataGlobalQ_slice_map x).symm.trans (errataGlobalQ_slice_eq_withDensity x))
    TauCeti.Probability.measurable_uniformPDFReal.aemeasurable (Eventually.of_forall fun t ↦ ?_)
  change 0 ≤ TauCeti.Probability.uniformPDFReal _ _ t
  by_cases ht : t ∈ Ioc ((1 / 2 : ℝ) * x) ((1 / 2 : ℝ) * x + 1 / 100)
  · rw [TauCeti.Probability.uniformPDFReal_of_mem ht, add_sub_cancel_left]; norm_num
  · rw [TauCeti.Probability.uniformPDFReal_of_notMem ht]

/-- The conditional density of `errataGlobalQ (·, x)` has essential supremum `100`. -/
theorem errataGlobalQ_slice_densityMax (x : ℝ) : densityMax
    ((TauCeti.Probability.uniformMeasure 0 1).map fun w ↦ errataGlobalQ (w, x)) = 100 := by
  rw [errataGlobalQ_slice_map, densityMax_uniformMeasure (by linarith)]; norm_num

/-- Exact fiberwise `99 / 100`-quantile of `errataGlobalQ` at parameter `x`. -/
theorem errataGlobalQ_paramQuantile (x : ℝ) :
    paramQuantile errataGlobalQ (TauCeti.Probability.uniformMeasure 0 1) (99 / 100) x =
      (1 / 2 : ℝ) * x + 99 / 10000 := by
  rw [paramQuantile_apply, rvQuantile_apply, errataGlobalQ_slice_map,
    TauCeti.Probability.quantile_uniformMeasure (by linarith) (by norm_num)]; ring

/-- Exact fiberwise `99 / 100`-quantile of the surrogate `errataGlobalQhat` at parameter `x`. -/
theorem errataGlobalQhat_paramQuantile (x : ℝ) :
    paramQuantile errataGlobalQhat (TauCeti.Probability.uniformMeasure 0 1) (99 / 100) x =
      (1 / 2 : ℝ) * x + 1 / 200 := by
  have hfn : (fun w : ℝ ↦ errataGlobalQhat (w, x)) = fun _ ↦ (1 / 2 : ℝ) * x + 1 / 200 := by
    ext w; simp
  rw [paramQuantile_apply, rvQuantile_apply, hfn, Measure.map_const, measure_univ, one_smul,
    Measure.quantile_dirac _ (by norm_num) (by norm_num)]

/-- Conditional density of `errataGlobalQ (·, x)` is at least `c = 100` on the quantile gap. -/
theorem errataGlobalQ_slice_pdf_ge (x : ℝ) : ∀ q ∈ uIcc
    (paramQuantile errataGlobalQ (TauCeti.Probability.uniformMeasure 0 1) (99 / 100) x)
    (paramQuantile errataGlobalQhat (TauCeti.Probability.uniformMeasure 0 1) (99 / 100) x),
    (100 : ℝ) ≤
      TauCeti.Probability.uniformPDFReal ((1 / 2 : ℝ) * x) ((1 / 2 : ℝ) * x + 1 / 100) q := by
  intro q hq
  rw [errataGlobalQ_paramQuantile, errataGlobalQhat_paramQuantile, uIcc_of_ge (by linarith)] at hq
  rw [TauCeti.Probability.uniformPDFReal_of_mem ⟨by linarith [hq.1], by linarith [hq.2]⟩]
  norm_num

/-- Marginal law of `errataGlobalQ` under the product uniform measure is `≤ 2 • volume`. -/
theorem errataGlobalQ_map_le_smul : ((TauCeti.Probability.uniformMeasure 0 1).prod
    (TauCeti.Probability.uniformMeasure 0 1)).map errataGlobalQ ≤ ENNReal.ofReal 2 • volume := by
  rw [Measure.le_iff]; intro s hs
  rw [Measure.map_apply measurable_errataGlobalQ hs,
    Measure.prod_apply (measurable_errataGlobalQ hs), smul_apply, smul_eq_mul]
  refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal 2 * volume s) fun w ↦ ?_).trans_eq
    (by simp)
  have hm : Measurable (fun x : ℝ ↦ errataGlobalQ (w, x)) :=
    measurable_errataGlobalQ.comp (measurable_const.prodMk measurable_id)
  have hfn : (fun x : ℝ ↦ errataGlobalQ (w, x)) = fun x ↦
      (1 / 100 : ℝ) * w + (((1 / 100 : ℝ) * w + 1 / 2) - (1 / 100 : ℝ) * w) * x := by
    ext x; simp
  have hmap := hfn ▸ TauCeti.Probability.map_uniformMeasure_affine (a := (1 / 100 : ℝ) * w)
    (b := (1 / 100 : ℝ) * w + 1 / 2) (by linarith)
  change TauCeti.Probability.uniformMeasure 0 1 ((fun x ↦ errataGlobalQ (w, x)) ⁻¹' s) ≤ _
  rw [← Measure.map_apply hm hs, hmap, TauCeti.Probability.uniformMeasure_apply,
    show ((1 / 100 : ℝ) * w + 1 / 2) - (1 / 100 : ℝ) * w = 1 / 2 by ring,
    ← ENNReal.ofReal_inv_of_pos (by norm_num), show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
  exact mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) zero_le

/-- Marginal law of `errataGlobalQ` is absolutely continuous with respect to Lebesgue measure. -/
theorem errataGlobalQ_map_absolutelyContinuous : ((TauCeti.Probability.uniformMeasure 0 1).prod
    (TauCeti.Probability.uniformMeasure 0 1)).map errataGlobalQ ≪ volume :=
  Measure.AbsolutelyContinuous.mk fun s _ hvol ↦
    le_antisymm ((errataGlobalQ_map_le_smul s).trans (by simp [hvol])) zero_le

/-- Marginal density of `errataGlobalQ` has finite essential supremum. -/
theorem errataGlobalQ_densityEssSup_ne_top : densityEssSup (((TauCeti.Probability.uniformMeasure 0
    1).prod (TauCeti.Probability.uniformMeasure 0 1)).map errataGlobalQ) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (densityEssSup_le_of_le_smul errataGlobalQ_map_le_smul)

/-- Marginal density essential supremum of `errataGlobalQ` is at most `2`. -/
theorem errataGlobalQ_densityMax_le : densityMax (((TauCeti.Probability.uniformMeasure 0 1).prod
    (TauCeti.Probability.uniformMeasure 0 1)).map errataGlobalQ) ≤ 2 :=
  densityMax_le_of_le_smul (by norm_num) errataGlobalQ_map_le_smul

/-- Refutation of the intermediate inequality `‖f_{Q(·, x)}‖_∞ ≤ ‖f_Q‖_∞` at every `x`. -/
theorem not_densityMax_slice_le_marginal (x : ℝ) :
    ¬ (densityMax ((TauCeti.Probability.uniformMeasure 0 1).map fun w ↦ errataGlobalQ (w, x)) ≤
      densityMax (((TauCeti.Probability.uniformMeasure 0 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)).map errataGlobalQ)) := by
  rw [errataGlobalQ_slice_densityMax]; linarith [errataGlobalQ_densityMax_le]

/-- Exact global `L²(μ_x)` error between the true and surrogate `99 / 100`-quantiles. -/
theorem errataGlobalQ_quantile_diff_l2Norm :
    l2Norm (paramQuantile errataGlobalQ (TauCeti.Probability.uniformMeasure 0 1) (99 / 100) -
      paramQuantile errataGlobalQhat (TauCeti.Probability.uniformMeasure 0 1) (99 / 100))
      (TauCeti.Probability.uniformMeasure 0 1) = 49 / 10000 := by
  have hfn : paramQuantile errataGlobalQ (TauCeti.Probability.uniformMeasure 0 1) (99 / 100) -
      paramQuantile errataGlobalQhat (TauCeti.Probability.uniformMeasure 0 1) (99 / 100) =
      fun _ ↦ (49 / 10000 : ℝ) := by
    ext x; rw [Pi.sub_apply, errataGlobalQ_paramQuantile, errataGlobalQhat_paramQuantile]; ring
  rw [hfn, l2Norm_eq_sqrt_integral_sq (memLp_const _)]
  simp only [abs_of_pos (by norm_num : (0 : ℝ) < 49 / 10000), integral_const, probReal_univ,
    smul_eq_mul, one_mul, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 49 / 10000)]

/-- Exact product-space `L²(μ)` error between `errataGlobalQ` and `errataGlobalQhat`. -/
theorem errataGlobalQ_diff_l2Norm : l2Norm (errataGlobalQ - errataGlobalQhat)
    ((TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)) =
      (1 / 100 : ℝ) / Real.sqrt 12 := by
  let μ_ω := TauCeti.Probability.uniformMeasure 0 1
  have hdiff : MemLp (errataGlobalQ - errataGlobalQhat) 2 (μ_ω.prod μ_ω) :=
    memLp_errataGlobalQ.sub memLp_errataGlobalQhat
  have hfn : (fun p : ℝ × ℝ ↦ ((errataGlobalQ - errataGlobalQhat) p) ^ 2) =
      fun p ↦ (1 / 100 : ℝ) ^ 2 * (p.1 - 1 / 2) ^ 2 := by ext p; simp; ring
  have hvar : ∫ w : ℝ, (w - 1 / 2 : ℝ) ^ 2 ∂μ_ω = 1 / 12 := by
    have hv := TauCeti.Probability.variance_id_uniformMeasure zero_lt_one
    rw [variance_eq_integral measurable_id.aemeasurable] at hv; simp only [id_eq] at hv
    rw [TauCeti.Probability.integral_id_uniformMeasure zero_lt_one] at hv
    simpa [show ((0 : ℝ) + 1) / 2 = 1 / 2 by ring] using hv
  have hsq : (l2Norm (errataGlobalQ - errataGlobalQhat) (μ_ω.prod μ_ω)) ^ 2 =
      ((1 / 100 : ℝ) / Real.sqrt 12) ^ 2 := by
    rw [l2Norm_sq_eq_integral_sq hdiff, hfn,
      integral_prod _ (by simpa only [hfn] using hdiff.integrable_sq)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hvar]
    rw [eq_comm, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [l2Norm_nonneg (errataGlobalQ - errataGlobalQhat) (μ_ω.prod μ_ω),
    show (0 : ℝ) ≤ (1 / 100 : ℝ) / Real.sqrt 12 by positivity]

/-- Refutation of the global `p`-quantile surrogate bound using `densityMax (μ.map Q)`. -/
theorem not_globalQuantile_bound_errata :
    let μ_ω := TauCeti.Probability.uniformMeasure 0 1
    let μ := μ_ω.prod μ_ω
    3 * (100 : ℝ)⁻¹ * (densityMax (μ.map errataGlobalQ) *
        l2Norm (errataGlobalQ - errataGlobalQhat) μ) ^ (2 / 3 : ℝ) <
      l2Norm (paramQuantile errataGlobalQ μ_ω (99 / 100) -
        paramQuantile errataGlobalQhat μ_ω (99 / 100)) μ_ω := by
  intro μ_ω μ
  have hLHS_le : 3 * (100 : ℝ)⁻¹ * (densityMax (μ.map errataGlobalQ) *
      l2Norm (errataGlobalQ - errataGlobalQhat) μ) ^ (2 / 3 : ℝ) ≤
      3 * (100 : ℝ)⁻¹ * (2 * ((1 / 100 : ℝ) / Real.sqrt 12)) ^ (2 / 3 : ℝ) := by
    rw [errataGlobalQ_diff_l2Norm]; gcongr
    exacts [mul_nonneg (densityMax_nonneg _) (by positivity), errataGlobalQ_densityMax_le]
  set a : ℝ := 2 * ((1 / 100 : ℝ) / Real.sqrt 12)
  have ha23 : (a ^ (2 / 3 : ℝ)) ^ 3 = 1 / 30000 := by
    rw [← Real.rpow_natCast (a ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul (by positivity),
      show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    dsimp only [a]; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [errataGlobalQ_quantile_diff_l2Norm]
  exact hLHS_le.trans_lt (lt_of_pow_lt_pow_left₀ 3 (by positivity)
    (by rw [mul_pow, ha23]; norm_num : (3 * (100 : ℝ)⁻¹ * a ^ (2 / 3 : ℝ)) ^ 3 <
      (49 / 10000 : ℝ) ^ 3))

end GlobalQuantileCounterexample

/-! ### Partial Evaluation Bounds Counterexamples -/

section PartialEvalCounterexamples

/-- Harmonic-like Legendre coefficient family on `Fin 2 → ℕ` in `ℓ²` failing fiberwise `ℓ¹`
summability along `λ = (0, k)`. -/
noncomputable def errataHarmonicCoeffs (lam : Fin 2 → ℕ) : ℝ :=
  if lam 0 = 0 ∧ 1 ≤ lam 1 then 1 / (lam 1 : ℝ) else 0
theorem errataHarmonicCoeffs_def : errataHarmonicCoeffs = fun lam : Fin 2 → ℕ ↦
    if lam 0 = 0 ∧ 1 ≤ lam 1 then 1 / (lam 1 : ℝ) else 0 := by rfl
@[simp] theorem errataHarmonicCoeffs_apply (lam : Fin 2 → ℕ) : errataHarmonicCoeffs lam =
    if lam 0 = 0 ∧ 1 ≤ lam 1 then 1 / (lam 1 : ℝ) else 0 := by rfl

private lemma summable_comp_axis1 {g : (Fin 2 → ℕ) → ℝ}
    (hsupp : ∀ lam : Fin 2 → ℕ, lam 0 ≠ 0 → g lam = 0)
    (haxis : Summable fun k : ℕ ↦ g ![0, k]) : Summable g := by
  let e : ℕ → Fin 2 → ℕ := fun k ↦ ![0, k]
  have he_inj : Function.Injective e := fun _ _ h ↦ by simpa [e] using congr_fun h 1
  refine (he_inj.summable_iff fun lam hlam ↦ hsupp lam fun h0 ↦ hlam ⟨lam 1, ?_⟩).mp haxis
  ext i; fin_cases i <;> simp [e, h0]

/-- `errataHarmonicCoeffs` is square-summable (`∈ ℓ²(ℕ₀²)`). -/
theorem summable_sq_errataHarmonicCoeffs :
    Summable fun lam : Fin 2 → ℕ ↦ (errataHarmonicCoeffs lam) ^ 2 :=
  summable_comp_axis1 (fun lam h0 ↦ by simp [h0]) <| .of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ by by_cases hk : 1 ≤ k <;> simp [hk])
    (Real.summable_one_div_nat_pow.mpr (by norm_num) : Summable fun k : ℕ ↦ 1 / (k : ℝ) ^ 2)

/-- Every tensorized shifted Legendre basis function belongs to `L²(unitCubeMeasure d)`. -/
theorem errata_memLp_tensorLegendreBasis {d : ℕ} (lam : Fin d → ℕ) :
    MemLp (tensorLegendreBasis lam) 2 (unitCubeMeasure d) := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hcont : Continuous (tensorLegendreBasis lam) := by
    rw [tensorLegendreBasis_def]; exact continuous_finsetProd Finset.univ fun i _ ↦
      (Polynomial.continuous_shiftedLegendreOrthonormal (lam i)).comp (continuous_apply i)
  have hae : ∀ᵐ w : Fin d → ℝ ∂unitCubeMeasure d, ∀ i : Fin d, w i ∈ Icc (0 : ℝ) 1 := by
    rw [unitCubeMeasure_def, eventually_all]
    exact fun _ ↦ Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Icc)
  refine MemLp.of_bound hcont.aestronglyMeasurable
    (∏ i : Fin d, Real.sqrt (2 * (lam i : ℝ) + 1)) ?_
  filter_upwards [hae] with w hw
  rw [Real.norm_eq_abs, tensorLegendreBasis_apply, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
    Polynomial.abs_shiftedLegendreOrthonormal_le (lam i) (hw i)

private lemma summable_lp_tensorLegendre {c : (Fin 2 → ℕ) → ℝ}
    (hc : Summable fun lam : Fin 2 → ℕ ↦ (c lam) ^ 2) :
    Summable fun lam : Fin 2 → ℕ ↦
      c lam • (errata_memLp_tensorLegendreBasis lam).toLp (tensorLegendreBasis lam) := by
  have horth : Orthonormal ℝ (fun lam : Fin 2 → ℕ ↦
      (errata_memLp_tensorLegendreBasis lam).toLp (tensorLegendreBasis lam)) := by
    classical
    rw [orthonormal_iff_ite]; intro lam nu; rw [MeasureTheory.L2.inner_def]
    have hae : (fun w : Fin 2 → ℝ ↦
        inner ℝ (((errata_memLp_tensorLegendreBasis lam).toLp (tensorLegendreBasis lam)) w)
          (((errata_memLp_tensorLegendreBasis nu).toLp (tensorLegendreBasis nu)) w)) =ᵐ[
        unitCubeMeasure 2] fun w ↦ tensorLegendreBasis lam w * tensorLegendreBasis nu w := by
      filter_upwards [(errata_memLp_tensorLegendreBasis lam).coeFn_toLp,
        (errata_memLp_tensorLegendreBasis nu).coeFn_toLp] with w hw1 hw2
      rw [hw1, hw2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae, integral_tensorLegendreBasis_mul]
  simpa only [LinearIsometry.toSpanSingleton_apply] using
    (horth.orthogonalFamily.summable_iff_norm_sq_summable c).mpr
      (by simpa only [Real.norm_eq_abs, sq_abs] using hc)

/-- By Riesz-Fischer, `errataHarmonicCoeffs` defines a convergent `L²([0, 1]²)` expansion. -/
theorem summable_lp_errataHarmonicCoeffs :
    Summable fun lam : Fin 2 → ℕ ↦ errataHarmonicCoeffs lam •
      (errata_memLp_tensorLegendreBasis lam).toLp (tensorLegendreBasis lam) :=
  summable_lp_tensorLegendre summable_sq_errataHarmonicCoeffs

private lemma errata_mem_indexFiberInf_axis1 (k : ℕ) :
    ![0, k] ∈ indexFiberInf ({1} : Finset (Fin 2)) Set.univ (fun _ ↦ 0) := by
  refine mem_indexFiberInf_iff.mpr ⟨Set.mem_univ _, ?_⟩
  ext ⟨i, hi⟩; have hi0 : i = 0 := by fin_cases i <;> simp_all
  subst hi0; simp

/-- Off-diagonal fiber series in `partialEvalC2` diverges at `λ₀ = (0, 1)`. -/
theorem not_summable_fiber_offdiag_errataHarmonicCoeffs :
    let I : Finset (Fin 2) := {1}
    let Λ : Set (Fin 2 → ℕ) := Set.univ
    let mu : {i : Fin 2 // i ∉ I} → ℕ := fun _ ↦ 0
    let lam₀ : Fin 2 → ℕ := ![0, 1]
    lam₀ ∈ indexFiberInf I Λ mu ∧
      ¬ Summable fun nu : {nu : Fin 2 → ℕ // nu ∈ indexFiberInf I Λ mu ∧ nu ≠ lam₀} ↦
        |errataHarmonicCoeffs lam₀| * |errataHarmonicCoeffs nu.1| := by
  intro I Λ mu lam₀
  refine ⟨errata_mem_indexFiberInf_axis1 1, fun hsum ↦ ?_⟩
  let ι : ℕ → {nu : Fin 2 → ℕ // nu ∈ indexFiberInf I Λ mu ∧ nu ≠ lam₀} := fun k ↦
    ⟨![0, k + 2], errata_mem_indexFiberInf_axis1 (k + 2),
      fun h ↦ by have := congr_fun h 1; simp [lam₀] at this⟩
  have hinj : Function.Injective ι := fun _ _ h ↦ by
    simpa [ι] using congr_fun (congr_arg Subtype.val h) 1
  have hcomp : Summable fun k : ℕ ↦ (k + 2 : ℝ)⁻¹ := by
    refine (hsum.comp_injective hinj).congr fun k ↦ ?_
    dsimp [ι]
    rw [show errataHarmonicCoeffs lam₀ = 1 by simp [lam₀],
      show errataHarmonicCoeffs ![0, k + 2] = 1 / ((k + 2 : ℕ) : ℝ) by simp]
    rw [abs_one, one_mul, abs_of_nonneg (by positivity), one_div]; norm_cast
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ)⁻¹) 2).mp (by simpa using hcomp))

/-- Sign-aligned `ℓ²` Legendre family with divergent partial evaluation at `x₁ = 1 / 2`. -/
noncomputable def errataSignedMidpointCoeffs (lam : Fin 2 → ℕ) : ℝ :=
  if lam 0 = 0 ∧ 2 ≤ lam 1 ∧ Even (lam 1) then
    (if 0 ≤ Polynomial.shiftedLegendreOrthonormal (lam 1) (1 / 2 : ℝ) then 1 else -1) /
      ((lam 1 / 2 : ℕ) : ℝ)
  else 0
theorem errataSignedMidpointCoeffs_def : errataSignedMidpointCoeffs = fun lam : Fin 2 → ℕ ↦
    if lam 0 = 0 ∧ 2 ≤ lam 1 ∧ Even (lam 1) then
      (if 0 ≤ Polynomial.shiftedLegendreOrthonormal (lam 1) (1 / 2 : ℝ) then 1 else -1) /
        ((lam 1 / 2 : ℕ) : ℝ)
    else 0 := by rfl
@[simp] theorem errataSignedMidpointCoeffs_apply (lam : Fin 2 → ℕ) :
    errataSignedMidpointCoeffs lam = if lam 0 = 0 ∧ 2 ≤ lam 1 ∧ Even (lam 1) then
      (if 0 ≤ Polynomial.shiftedLegendreOrthonormal (lam 1) (1 / 2 : ℝ) then 1 else -1) /
        ((lam 1 / 2 : ℕ) : ℝ)
    else 0 := by rfl

/-- `errataSignedMidpointCoeffs` is square-summable (`∈ ℓ²(ℕ₀²)`). -/
theorem summable_sq_errataSignedMidpointCoeffs :
    Summable fun lam : Fin 2 → ℕ ↦ (errataSignedMidpointCoeffs lam) ^ 2 := by
  refine summable_comp_axis1 (fun lam h0 ↦ by simp [h0]) ?_
  refine .of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
    ((Real.summable_one_div_nat_pow.mpr (by norm_num) :
      Summable fun m : ℕ ↦ 1 / (m : ℝ) ^ 2).mul_left 4)
  by_cases hm : 2 ≤ m ∧ Even m
  · obtain ⟨k, rfl⟩ := hm.2
    have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    rw [errataSignedMidpointCoeffs_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hm.1, show Even (k + k) from ⟨k, rfl⟩,
      and_self, ↓reduceIte, show (k + k) / 2 = k by omega, div_pow]
    split_ifs <;> · push_cast; field_simp; norm_num
  · simp [hm]

/-- `errataSignedMidpointCoeffs` defines a convergent `L²([0, 1]²)` expansion. -/
theorem summable_lp_errataSignedMidpointCoeffs :
    Summable fun lam : Fin 2 → ℕ ↦ errataSignedMidpointCoeffs lam •
      (errata_memLp_tensorLegendreBasis lam).toLp (tensorLegendreBasis lam) :=
  summable_lp_tensorLegendre summable_sq_errataSignedMidpointCoeffs

/-- Partial-evaluation series of `errataSignedMidpointCoeffs` along `μ = 0` diverges at `1 / 2`.
-/
theorem not_summable_partialEvalCoeff_errataSignedMidpointCoeffs :
    let I : Finset (Fin 2) := {1}
    let Λ : Set (Fin 2 → ℕ) := Set.univ
    let mu : {i : Fin 2 // i ∉ I} → ℕ := fun _ ↦ 0
    let x : {i : Fin 2 // i ∈ I} → ℝ := fun _ ↦ 1 / 2
    (∀ i, x i ∈ Ioo (0 : ℝ) 1) ∧
      ¬ Summable fun lam : indexFiberInf I Λ mu ↦ errataSignedMidpointCoeffs lam.1 *
        ∏ i : {i : Fin 2 // i ∈ I},
          Polynomial.shiftedLegendreOrthonormal (lam.1 i.1) (x i) := by
  intro I Λ mu x
  refine ⟨fun _ ↦ by norm_num, fun hsum ↦ ?_⟩
  let ι : ℕ → indexFiberInf I Λ mu := fun k ↦
    ⟨![0, 2 * (k + 1)], errata_mem_indexFiberInf_axis1 (2 * (k + 1))⟩
  have hinj : Function.Injective ι := fun _ _ h ↦ by
    have := congr_fun (congr_arg Subtype.val h) 1; simp [ι] at this; omega
  have : Subsingleton {i : Fin 2 // i ∈ I} := ⟨fun a b ↦
    Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
  let i1 : {i : Fin 2 // i ∈ I} := ⟨1, Finset.mem_singleton_self 1⟩
  have hcomp : Summable fun k : ℕ ↦
      |Polynomial.shiftedLegendreOrthonormal (2 * (k + 1)) (1 / 2 : ℝ)| / ((k + 1 : ℕ) : ℝ) := by
    refine (hsum.comp_injective hinj).congr fun k ↦ ?_
    change errataSignedMidpointCoeffs (ι k).1 * (∏ i : {i : Fin 2 // i ∈ I},
        Polynomial.shiftedLegendreOrthonormal ((ι k).1 i.1) (x i)) = _
    have hval : errataSignedMidpointCoeffs (ι k).1 =
        (if 0 ≤ Polynomial.shiftedLegendreOrthonormal (2 * (k + 1)) (1 / 2 : ℝ) then 1 else -1) /
          ((k + 1 : ℕ) : ℝ) := by
      rw [errataSignedMidpointCoeffs_apply]
      simp [ι, show 2 ≤ 2 * (k + 1) by omega, show Even (2 * (k + 1)) from ⟨k + 1, by omega⟩,
        show (2 * (k + 1)) / 2 = k + 1 by omega]
    rw [Fintype.prod_subsingleton _ i1, hval, div_mul_eq_mul_div]; congr 1
    simp only [ι, i1, x, Matrix.cons_val_one, Matrix.cons_val_zero]
    split_ifs with hp
    · rw [one_mul, abs_of_nonneg hp]
    · rw [neg_one_mul, abs_of_neg (not_le.mp hp)]
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (Polynomial.tendsto_shiftedLegendreOrthonormal_even_one_half_sq.eventually
      (eventually_ge_nhds (by gcongr; norm_num : (2 : ℝ) / Real.pi < 4 / Real.pi)))
  set c := Real.sqrt (2 / Real.pi)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)
  have hshift : Summable fun k : ℕ ↦
      |Polynomial.shiftedLegendreOrthonormal (2 * (k + K + 1)) (1 / 2 : ℝ)| /
        ((k + K + 1 : ℕ) : ℝ) := by
    simpa [Nat.add_assoc, Nat.add_comm] using (summable_nat_add_iff (f := fun k : ℕ ↦
      |Polynomial.shiftedLegendreOrthonormal (2 * (k + 1)) (1 / 2 : ℝ)| /
        ((k + 1 : ℕ) : ℝ)) K).mpr hcomp
  have hharm : Summable fun k : ℕ ↦ c / ((k + K + 1 : ℕ) : ℝ) := .of_nonneg_of_le
    (fun _ ↦ by positivity) (fun k ↦ div_le_div_of_nonneg_right
      (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hK (k + K + 1) (by omega)))
      (by positivity)) hshift
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ)⁻¹)
    (K + 1)).mp ((hharm.mul_left c⁻¹).congr fun k ↦ by field_simp [hc_pos.ne']; push_cast; ring))

private lemma l2Norm_partialEval_zero_sq {d : ℕ} (I : Finset (Fin d))
    (Λ : Finset (Fin d → ℕ)) (x : {i : Fin d // i ∈ I} → ℝ) :
    (l2Norm (partialEval I (orthoSurrogateEval Λ tensorLegendreBasis (fun _ ↦ 0)) x)
      (complCubeMeasure d I)) ^ 2 = 0 := by
  have hfn : partialEval I (orthoSurrogateEval Λ tensorLegendreBasis (fun _ ↦ 0)) x = 0 := by
    ext y; rw [partialEval_apply, orthoSurrogateEval_apply]; simp
  rw [hfn, l2Norm_apply, eLpNorm_zero, ENNReal.toReal_zero, sq, mul_zero]

/-- Strict inequality fails in the finite-`Λ` partial evaluation bound at `c = 0` (`f = 0`). -/
theorem not_l2Norm_partialEval_sq_lt_fin_zero {d : ℕ} (I : Finset (Fin d))
    (Λ : Finset (Fin d → ℕ)) (x : {i : Fin d // i ∈ I} → ℝ) :
    ¬ ((l2Norm (partialEval I (orthoSurrogateEval Λ tensorLegendreBasis (fun _ ↦ 0)) x)
        (complCubeMeasure d I)) ^ 2 <
      partialEvalC1 I x * (partialEvalC2Fin I Λ (fun _ ↦ 0) +
        (l2Norm (orthoSurrogateEval Λ tensorLegendreBasis (fun _ ↦ 0))
          (unitCubeMeasure d)) ^ 2)) := by
  have hC2 : partialEvalC2Fin I Λ (fun _ ↦ 0) = 0 := by rw [partialEvalC2Fin_def]; simp
  rw [l2Norm_partialEval_zero_sq, l2Norm_orthoSurrogateEval_tensorLegendreBasis_sq, hC2]; simp

/-- Strict inequality fails in the Cauchy-Schwarz refinement at `c = 0` (`f = 0`). -/
theorem not_l2Norm_partialEval_sq_lt_card_fin_zero {d : ℕ} (I : Finset (Fin d))
    (Λ : Finset (Fin d → ℕ)) (x : {i : Fin d // i ∈ I} → ℝ) :
    ¬ ((l2Norm (partialEval I (orthoSurrogateEval Λ tensorLegendreBasis (fun _ ↦ 0)) x)
        (complCubeMeasure d I)) ^ 2 <
      partialEvalC1 I x * ((reducedIndexSet I Λ).sup fun mu ↦ (indexFiber I Λ mu).card : ℕ) *
        (l2Norm (orthoSurrogateEval Λ tensorLegendreBasis (fun _ ↦ 0))
          (unitCubeMeasure d)) ^ 2) := by
  rw [l2Norm_partialEval_zero_sq, l2Norm_orthoSurrogateEval_tensorLegendreBasis_sq]; simp

/-- For `I = ∅` and `Λ = {0}`, `partialEvalC2Fin` vanishes even when `c = 1` (`f = 1 ≠ 0`). -/
theorem partialEvalC2Fin_empty_singleton_one (d : ℕ) :
    partialEvalC2Fin (∅ : Finset (Fin d)) {0} (fun _ ↦ 1) = 0 := by
  rw [partialEvalC2Fin_def]
  refine Finset.sum_eq_zero fun mu _ ↦ Finset.sum_eq_zero fun lam hlam ↦
    Finset.sum_eq_zero fun nu hnu ↦ False.elim ((Finset.mem_erase.mp hnu).1 ?_)
  exact (Finset.mem_singleton.mp (mem_indexFiber_iff.mp (Finset.mem_of_mem_erase hnu)).1).trans
    (Finset.mem_singleton.mp (mem_indexFiber_iff.mp hlam).1).symm

/-- For `I = ∅` and `Λ = {0}`, `partialEvalC2` vanishes even when `c = 1` (`f = 1 ≠ 0`). -/
theorem partialEvalC2_empty_singleton_one (d : ℕ) :
    partialEvalC2 (∅ : Finset (Fin d)) {0} (fun _ ↦ 1) = 0 := by
  rw [partialEvalC2_def]
  have hemp (mu : reducedIndexSetInf (∅ : Finset (Fin d)) {0})
      (lam : indexFiberInf (∅ : Finset (Fin d)) {0} mu.1) :
      IsEmpty {nu : Fin d → ℕ // nu ∈ indexFiberInf (∅ : Finset (Fin d)) {0} mu.1 ∧ nu ≠ lam.1} :=
    ⟨fun nu ↦ nu.2.2 ((mem_indexFiberInf_iff.mp nu.2.1).1.trans
      (mem_indexFiberInf_iff.mp lam.2).1.symm)⟩
  simp

private lemma errata_empty_singleton_one_vals (d : ℕ)
    (x : {i : Fin d // i ∈ (∅ : Finset (Fin d))} → ℝ) :
    (l2Norm (partialEval (∅ : Finset (Fin d))
      (orthoSurrogateEval {0} tensorLegendreBasis (fun _ ↦ 1)) x)
      (complCubeMeasure d ∅)) ^ 2 = 1 ∧
      partialEvalC1 (∅ : Finset (Fin d)) x = 1 ∧
      (l2Norm (orthoSurrogateEval ({0} : Finset (Fin d → ℕ))
        tensorLegendreBasis (fun _ ↦ 1)) (unitCubeMeasure d)) ^ 2 = 1 := by
  have hfn : partialEval (∅ : Finset (Fin d))
      (orthoSurrogateEval ({0} : Finset (Fin d → ℕ)) tensorLegendreBasis (fun _ ↦ 1)) x =
      fun _ ↦ 1 := by
    ext y; rw [partialEval_apply, orthoSurrogateEval_apply, Finset.sum_singleton, one_mul,
      tensorLegendreBasis_apply]; simp [Polynomial.shiftedLegendreOrthonormal_zero]
  exact ⟨by rw [hfn, l2Norm_sq_eq_integral_sq (memLp_const _)]; simp [probReal_univ],
    by rw [partialEvalC1_apply]; simp,
    by rw [l2Norm_orthoSurrogateEval_tensorLegendreBasis_sq]; simp⟩

/-- Strict inequality fails in the finite-`Λ` partial evaluation bound at `I = ∅` (`P₀ = 1`). -/
theorem not_l2Norm_partialEval_sq_lt_fin_empty (d : ℕ)
    (x : {i : Fin d // i ∈ (∅ : Finset (Fin d))} → ℝ) :
    ¬ ((l2Norm (partialEval (∅ : Finset (Fin d))
          (orthoSurrogateEval {0} tensorLegendreBasis (fun _ ↦ 1)) x)
        (complCubeMeasure d ∅)) ^ 2 <
      partialEvalC1 (∅ : Finset (Fin d)) x *
        (partialEvalC2Fin (∅ : Finset (Fin d)) {0} (fun _ ↦ 1) +
          (l2Norm (orthoSurrogateEval {0} tensorLegendreBasis (fun _ ↦ 1))
            (unitCubeMeasure d)) ^ 2)) := by
  obtain ⟨hpe, hC1, hnorm⟩ := errata_empty_singleton_one_vals d x
  rw [hpe, hC1, partialEvalC2Fin_empty_singleton_one, hnorm]; norm_num

/-- Strict inequality fails in the Cauchy-Schwarz refinement at `I = ∅` (`P₀ = 1`). -/
theorem not_l2Norm_partialEval_sq_lt_card_fin_empty (d : ℕ)
    (x : {i : Fin d // i ∈ (∅ : Finset (Fin d))} → ℝ) :
    ¬ ((l2Norm (partialEval (∅ : Finset (Fin d))
          (orthoSurrogateEval {0} tensorLegendreBasis (fun _ ↦ 1)) x)
        (complCubeMeasure d ∅)) ^ 2 <
      partialEvalC1 (∅ : Finset (Fin d)) x *
        ((reducedIndexSet (∅ : Finset (Fin d)) {0}).sup fun mu ↦
          (indexFiber (∅ : Finset (Fin d)) {0} mu).card : ℕ) *
        (l2Norm (orthoSurrogateEval {0} tensorLegendreBasis (fun _ ↦ 1))
          (unitCubeMeasure d)) ^ 2) := by
  obtain ⟨hpe, hC1, hnorm⟩ := errata_empty_singleton_one_vals d x
  have hfib : indexFiber (∅ : Finset (Fin d)) {0} (restrictCompl ∅ 0) = {0} := by
    ext lam; simp only [mem_indexFiber_iff, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl; rfl
  rw [hpe, hC1, reducedIndexSet_def, Finset.image_singleton, Finset.sup_singleton, hfib,
    Finset.card_singleton, hnorm]; norm_num

end PartialEvalCounterexamples

/-! ### Importance-Sampling Absolute Continuity Counterexample -/

section ImportanceSamplingCounterexample

/-- Under `μ = Uniform(0, 1)` and `ν = Uniform(0, 1 / 2)`, `ν ≪ μ` holds. -/
theorem errataSampling_ac_rev :
    TauCeti.Probability.uniformMeasure 0 (1 / 2) ≪ TauCeti.Probability.uniformMeasure 0 1 := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
    at hs
  rw [TauCeti.Probability.uniformMeasure_apply, show volume (s ∩ Ioc (0 : ℝ) (1 / 2)) = 0 from
    le_antisymm ((measure_mono (inter_subset_inter_right s
      (Ioc_subset_Ioc_right (by norm_num)))).trans hs.le) zero_le, mul_zero]

/-- Under `μ = Uniform(0, 1)` and `ν = Uniform(0, 1 / 2)`, `μ ≪ ν` fails. -/
theorem errataSampling_not_ac :
    ¬ (TauCeti.Probability.uniformMeasure 0 1 ≪
      TauCeti.Probability.uniformMeasure 0 (1 / 2)) := by
  intro hac
  have hinter0 : Ioc (1 / 2 : ℝ) 1 ∩ Ioc 0 (1 / 2) = ∅ :=
    Set.ext fun _ ↦ iff_false_intro fun hx ↦ by linarith [hx.1.1, hx.2.2]
  have hμ := hac (by
    rw [TauCeti.Probability.uniformMeasure_apply, hinter0, measure_empty, mul_zero])
  rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
    inter_eq_left.mpr (Ioc_subset_Ioc_left (by norm_num)), Real.volume_Ioc,
    ENNReal.ofReal_eq_zero] at hμ; linarith

/-- The indicator of `(1 / 2, 1]` is square-integrable under `Uniform(0, 1)`. -/
theorem errataSampling_memLp : MemLp ((Ioc (1 / 2 : ℝ) 1).indicator (1 : ℝ → ℝ)) 2
    (TauCeti.Probability.uniformMeasure 0 1) := by
  refine MemLp.of_bound (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable 1
    (Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs]; by_cases hw : w ∈ Ioc (1 / 2 : ℝ) 1
  · rw [Set.indicator_of_mem hw]; norm_num
  · rw [Set.indicator_of_notMem hw]; norm_num

/-- The squared `L²(Uniform(0, 1))` norm of the indicator of `(1 / 2, 1]` equals `1 / 2`. -/
theorem errataSampling_l2Norm_sq : (l2Norm ((Ioc (1 / 2 : ℝ) 1).indicator (1 : ℝ → ℝ))
    (TauCeti.Probability.uniformMeasure 0 1)) ^ 2 = 1 / 2 := by
  let f : ℝ → ℝ := (Ioc (1 / 2 : ℝ) 1).indicator (1 : ℝ → ℝ)
  have hsq : (fun w ↦ (f w) ^ 2) = f := by
    ext w; dsimp only [f]; by_cases hw : w ∈ Ioc (1 / 2 : ℝ) 1
    · rw [Set.indicator_of_mem hw]; norm_num
    · rw [Set.indicator_of_notMem hw]; norm_num
  rw [l2Norm_sq_eq_integral_sq errataSampling_memLp, hsq, integral_indicator measurableSet_Ioc]
  change ∫ w in Ioc (1 / 2 : ℝ) 1, (1 : ℝ) ∂TauCeti.Probability.uniformMeasure 0 1 = 1 / 2
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    TauCeti.Probability.uniformMeasure_apply,
    inter_eq_left.mpr (Ioc_subset_Ioc_left (by norm_num)), Real.volume_Ioc]; norm_num

/-- Under `ν ≪ μ`, the expected `N`-sample weighted discrete seminorm of `1_{(1/2, 1]}` is `0`. -/
theorem errataSampling_integral_weightedDiscreteSeminormSq_eq_zero (N : ℕ) :
    let μ := TauCeti.Probability.uniformMeasure 0 1
    let ν := TauCeti.Probability.uniformMeasure 0 (1 / 2)
    let f : ℝ → ℝ := (Ioc (1 / 2 : ℝ) 1).indicator (1 : ℝ → ℝ)
    ∫ sample, weightedDiscreteSeminormSq μ ν sample f ∂(Measure.pi fun _ : Fin N ↦ ν) = 0 := by
  intro μ ν f
  have : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hae_coord : ∀ᵐ sample : Fin N → ℝ ∂(Measure.pi fun _ : Fin N ↦ ν),
      ∀ i : Fin N, sample i ∈ Ioc (0 : ℝ) (1 / 2) :=
    eventually_all.mpr fun _ ↦
      Measure.tendsto_eval_ae_ae.eventually TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have hae_zero : (fun sample : Fin N → ℝ ↦ weightedDiscreteSeminormSq μ ν sample f)
      =ᵐ[Measure.pi fun _ : Fin N ↦ ν] fun _ ↦ 0 := by
    filter_upwards [hae_coord] with sample hsample
    rw [weightedDiscreteSeminormSq_apply, Finset.sum_eq_zero fun i _ ↦ by
      have hnot : sample i ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ by linarith [(hsample i).2, h.1]
      dsimp only [f]; rw [Set.indicator_of_notMem hnot]; norm_num, mul_zero]
  rw [integral_congr_ae hae_zero, integral_zero]

/-- Under `ν ≪ μ` without `μ ≪ ν`, `weightedDiscreteSeminormSq` is biased for every `N`. -/
theorem errataSampling_weightedDiscreteSeminormSq_biased (N : ℕ) :
    let μ := TauCeti.Probability.uniformMeasure 0 1
    let ν := TauCeti.Probability.uniformMeasure 0 (1 / 2)
    let f : ℝ → ℝ := (Ioc (1 / 2 : ℝ) 1).indicator (1 : ℝ → ℝ)
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ ν ≪ μ ∧ ¬ (μ ≪ ν) ∧
      ∫ sample, weightedDiscreteSeminormSq μ ν sample f ∂(Measure.pi fun _ : Fin N ↦ ν) ≠
        (l2Norm f μ) ^ 2 := by
  intro μ ν f
  refine ⟨TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one,
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num),
    errataSampling_ac_rev, errataSampling_not_ac, ?_⟩
  rw [errataSampling_integral_weightedDiscreteSeminormSq_eq_zero N, errataSampling_l2Norm_sq]
  norm_num

end ImportanceSamplingCounterexample

end Papers.arxiv_2412_08459
