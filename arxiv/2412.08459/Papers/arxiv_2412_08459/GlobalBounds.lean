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

public import PaperLib.Analysis.Approximation.LegendreBernstein
public import PaperLib.Probability.Density.Avikainen
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Papers.arxiv_2412_08459.Defs
public import Papers.arxiv_2412_08459.SurrogateStats

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Algebra.Monoid
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Global Parameter-Augmented Statistical Error Bounds and Partial Evaluation Estimates

Global $L^2(\mu_x)$ error bounds for parameter-augmented expectation, standard deviation,
cumulative distribution function, and $p$-quantile functionals over product probability spaces,
together with orthonormality and Parseval identities for tensorized shifted Legendre polynomials
on `[0, 1]^d` and Antonov-Kholshevnikov partial evaluation bounds formalized from
`arXiv:2412.08459v3` under standard Lean axioms.

## Main declarations

* `l2Norm_paramMean_sub_sq_le`, `l2Norm_paramMean_sub_le`, `l2Norm_paramStdDev_sub_sq_le`,
  `l2Norm_paramStdDev_sub_le`: global $L^2(\mu_x)$ expectation and standard-deviation bounds.
* `l2Norm_paramCdf_sub_sq_le_indicator`, `sSup_l2Norm_paramCdf_sub_sq_le`,
  `sSup_l2Norm_paramCdf_sub_sq_le_twentyseven`: global $L^2(\mu_x)$ CDF error bounds with exponent
  `2 / 3` in both sharp (`3 * ...`) and source-constant (`27 * ...`) forms.
* `abs_paramQuantile_sub_le_of_pdf_ge`, `integral_rpow_two_thirds_le`,
  `l2Norm_paramQuantile_sub_le_of_pdf_ge`: repaired fiberwise and global $L^2(\mu_x)$
  $p$-quantile error bounds using the uniform conditional density bound `M`.
* `isProbabilityMeasure_unitCubeMeasure`, `isProbabilityMeasure_complCubeMeasure`,
  `integral_tensorLegendreBasis_mul`, `l2Norm_orthoSurrogateEval_tensorLegendreBasis_sq`:
  probability measure instances, orthonormality, and Parseval identity for tensorized shifted
  Legendre expansions on `[0, 1]^d`.
* `partialEvalCoeffFin`, `partialEval_orthoSurrogateEval_eq`,
  `l2Norm_partialEval_orthoSurrogateEval_sq`, `partialEvalC1_pos`,
  `abs_prod_shiftedLegendreOrthonormal_le`, `abs_prod_shiftedLegendreOrthonormal_lt`:
  coordinate-fiber decomposition, complementary-cube Parseval identity, and product
  Antonov-Kholshevnikov bounds.
* `partialEvalC2_nonneg`, `l2Norm_partialEval_sq_le_fin`, `l2Norm_partialEval_sq_lt_fin`,
  `l2Norm_partialEval_sq_le_inf`, `l2Norm_partialEval_sq_lt_inf`,
  `exists_partialEval_norm_sq_lt`, `l2Norm_partialEval_sq_le_card_fin`,
  `l2Norm_partialEval_sq_lt_card_fin`, `partialEvalRatio_nonneg`, `partialEvalRatio_lt_one`:
  nonnegativity of `partialEvalC2`, finite and $\ell^1$-repaired partial-evaluation bounds,
  Cauchy-Schwarz polynomial refinements, and unit ratio corollaries.

## Source correspondence

* `sec:global_surrogates`, `apx:error_bounds_ext` (`arXiv:2412.08459v3` Sec. 3.4, App. C):
  `l2Norm_paramMean_sub_sq_le` through `l2Norm_paramQuantile_sub_le_of_pdf_ge` (with the global
  $p$-quantile bound repaired by replacing `‖f_Q‖_∞` with the uniform conditional density bound
  `M` satisfying `f_{Q(·, x)} ≤ M`).
* `apx:partial_eval`, `lemma:partial_eval`, `eq:partial_eval_norm_bound`, `rm:polynomial`,
  `eq:ratios` (`arXiv:2412.08459v3` App. D): `isProbabilityMeasure_unitCubeMeasure` through
  `partialEvalRatio_lt_one` (with the infinite-`Λ` bound requiring $\ell^1$ summability and
  strict inequality requiring `I.Nonempty` and a nonzero mode).

See `README.md#formalization-notes` for counterexamples showing why the original `‖f_Q‖_∞`
global quantile hypothesis, unguarded infinite-`Λ` series, and strict inequality at `f = 0` or
`I = ∅` fail without the repairs incorporated here.
-/

public section

namespace Papers.arxiv_2412_08459

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Global Parameter-Augmented Statistical Error Bounds -/

section GlobalStatBounds

variable {Ω Χ : Type*} [MeasurableSpace Ω]
variable {μ_ω : Measure Ω} [IsProbabilityMeasure μ_ω]

section MeasurableX

variable [MeasurableSpace Χ] {μ_x : Measure Χ} [IsProbabilityMeasure μ_x]

private lemma memLp_prod_slice_ae {f : Ω × Χ → ℝ} (hf : MemLp f 2 (μ_ω.prod μ_x)) :
    ∀ᵐ x ∂μ_x, MemLp (fun w ↦ f (w, x)) 2 μ_ω := by
  have hsq : Integrable (fun p : Ω × Χ ↦ (f p) ^ 2) (μ_ω.prod μ_x) := hf.integrable_sq
  have hslice_int : ∀ᵐ x ∂μ_x, Integrable (fun w ↦ (f (w, x)) ^ 2) μ_ω := hsq.prod_left_ae
  have hslice_m : ∀ᵐ x ∂μ_x, AEStronglyMeasurable (fun w ↦ f (w, x)) μ_ω :=
    hf.aestronglyMeasurable.prodMk_right
  filter_upwards [hslice_int, hslice_m] with x hxi hxm
  exact (memLp_two_iff_integrable_sq hxm).mpr hxi

private lemma l2Norm_sq_integral_prod_symm {f : Ω × Χ → ℝ} (hf : MemLp f 2 (μ_ω.prod μ_x)) :
    ∫ x, (l2Norm (fun w ↦ f (w, x)) μ_ω) ^ 2 ∂μ_x = (l2Norm f (μ_ω.prod μ_x)) ^ 2 := by
  have hsq_int : Integrable (fun p : Ω × Χ ↦ (f p) ^ 2) (μ_ω.prod μ_x) := hf.integrable_sq
  have hae : (fun x ↦ (l2Norm (fun w ↦ f (w, x)) μ_ω) ^ 2) =ᵐ[μ_x]
      fun x ↦ ∫ w, (f (w, x)) ^ 2 ∂μ_ω := by
    filter_upwards [memLp_prod_slice_ae hf] with x hx
    exact l2Norm_sq_eq_integral_sq hx
  rw [integral_congr_ae hae, ← integral_prod_symm _ hsq_int, l2Norm_sq_eq_integral_sq hf]

private lemma memLp_two_of_ae_sq_le_integral_prod {g : Χ → ℝ} {f : Ω × Χ → ℝ}
    (hg : AEStronglyMeasurable g μ_x) (hf : MemLp f 2 (μ_ω.prod μ_x))
    (hle : ∀ᵐ x ∂μ_x, (g x) ^ 2 ≤ ∫ w, (f (w, x)) ^ 2 ∂μ_ω) :
    MemLp g 2 μ_x ∧ (l2Norm g μ_x) ^ 2 ≤ (l2Norm f (μ_ω.prod μ_x)) ^ 2 := by
  have hsq_int : Integrable (fun p : Ω × Χ ↦ (f p) ^ 2) (μ_ω.prod μ_x) := hf.integrable_sq
  have hint_right : Integrable (fun x ↦ ∫ w, (f (w, x)) ^ 2 ∂μ_ω) μ_x :=
    hsq_int.integral_prod_right
  have hg_sq_int : Integrable (fun x ↦ (g x) ^ 2) μ_x := by
    refine hint_right.mono' ((hg.aemeasurable.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [hle] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx
  have hg_mem : MemLp g 2 μ_x := (memLp_two_iff_integrable_sq hg).mpr hg_sq_int
  refine ⟨hg_mem, ?_⟩
  rw [l2Norm_sq_eq_integral_sq hg_mem, l2Norm_sq_eq_integral_sq hf, integral_prod_symm _ hsq_int]
  exact integral_mono_ae hg_sq_int hint_right hle

private lemma aestronglyMeasurable_integral_prod_left {f : Ω × Χ → ℝ}
    (hf : AEStronglyMeasurable f (μ_ω.prod μ_x)) :
    AEStronglyMeasurable (fun x ↦ ∫ w, f (w, x) ∂μ_ω) μ_x :=
  hf.prod_swap.integral_prod_right'

/-- Squared global $L^2(\mu_x)$ expectation error bound via product-space $L^2$ error. -/
theorem l2Norm_paramMean_sub_sq_le {Q Qhat : Ω × Χ → ℝ}
    (hQ : MemLp Q 2 (μ_ω.prod μ_x)) (hQhat : MemLp Qhat 2 (μ_ω.prod μ_x)) :
    (l2Norm (paramMean Q μ_ω - paramMean Qhat μ_ω) μ_x) ^ 2 ≤
      (l2Norm (Q - Qhat) (μ_ω.prod μ_x)) ^ 2 := by
  have hdiff_mem : MemLp (Q - Qhat) 2 (μ_ω.prod μ_x) := hQ.sub hQhat
  have hm_Q : AEStronglyMeasurable (paramMean Q μ_ω) μ_x := by
    simpa only [paramMean_def] using
      aestronglyMeasurable_integral_prod_left hQ.aestronglyMeasurable
  have hm_Qhat : AEStronglyMeasurable (paramMean Qhat μ_ω) μ_x := by
    simpa only [paramMean_def] using
      aestronglyMeasurable_integral_prod_left hQhat.aestronglyMeasurable
  have hle : ∀ᵐ x ∂μ_x, ((paramMean Q μ_ω - paramMean Qhat μ_ω) x) ^ 2 ≤
      ∫ w, ((Q - Qhat) (w, x)) ^ 2 ∂μ_ω := by
    filter_upwards [memLp_prod_slice_ae hQ, memLp_prod_slice_ae hQhat] with x hxQ hxQh
    rw [Pi.sub_apply, paramMean_apply, paramMean_apply, ← sq_abs]
    have hsq := sq_abs_integral_sub_le hxQ hxQh
    simpa only [Pi.sub_apply, sq_abs] using hsq
  exact (memLp_two_of_ae_sq_le_integral_prod (hm_Q.sub hm_Qhat) hdiff_mem hle).2

/-- Global $L^2(\mu_x)$ expectation error bound `l2Norm (m - mhat) μ_x ≤ l2Norm (Q - Qhat) μ`. -/
theorem l2Norm_paramMean_sub_le {Q Qhat : Ω × Χ → ℝ}
    (hQ : MemLp Q 2 (μ_ω.prod μ_x)) (hQhat : MemLp Qhat 2 (μ_ω.prod μ_x)) :
    l2Norm (paramMean Q μ_ω - paramMean Qhat μ_ω) μ_x ≤ l2Norm (Q - Qhat) (μ_ω.prod μ_x) := by
  have hsq := l2Norm_paramMean_sub_sq_le hQ hQhat
  nlinarith [l2Norm_nonneg (paramMean Q μ_ω - paramMean Qhat μ_ω) μ_x,
    l2Norm_nonneg (Q - Qhat) (μ_ω.prod μ_x)]

private lemma aestronglyMeasurable_paramStdDev {Q : Ω × Χ → ℝ}
    (hQ : MemLp Q 2 (μ_ω.prod μ_x)) : AEStronglyMeasurable (paramStdDev Q μ_ω) μ_x := by
  have hm_Q : AEStronglyMeasurable (paramMean Q μ_ω) μ_x := by
    simpa only [paramMean_def] using
      aestronglyMeasurable_integral_prod_left hQ.aestronglyMeasurable
  have hm_Q_sq : AEStronglyMeasurable (fun x ↦ ∫ w, (Q (w, x)) ^ 2 ∂μ_ω) μ_x :=
    aestronglyMeasurable_integral_prod_left (hQ.aestronglyMeasurable.pow 2)
  have hae : (fun x ↦ Real.sqrt (∫ w, (Q (w, x)) ^ 2 ∂μ_ω - (paramMean Q μ_ω x) ^ 2)) =ᵐ[μ_x]
      paramStdDev Q μ_ω := by
    filter_upwards [memLp_prod_slice_ae hQ] with x hx
    rw [paramStdDev_apply, stdDev_apply, variance_eq_sub hx]
    simp only [Pi.pow_apply, paramMean_apply]
  refine AEStronglyMeasurable.congr ?_ hae
  exact Real.continuous_sqrt.comp_aestronglyMeasurable (hm_Q_sq.sub (hm_Q.pow 2))

/-- Squared global $L^2(\mu_x)$ standard-deviation error bound via product-space $L^2$ error. -/
theorem l2Norm_paramStdDev_sub_sq_le {Q Qhat : Ω × Χ → ℝ}
    (hQ : MemLp Q 2 (μ_ω.prod μ_x)) (hQhat : MemLp Qhat 2 (μ_ω.prod μ_x)) :
    (l2Norm (paramStdDev Q μ_ω - paramStdDev Qhat μ_ω) μ_x) ^ 2 ≤
      (l2Norm (Q - Qhat) (μ_ω.prod μ_x)) ^ 2 := by
  have hdiff_mem : MemLp (Q - Qhat) 2 (μ_ω.prod μ_x) := hQ.sub hQhat
  have hs_m : AEStronglyMeasurable (paramStdDev Q μ_ω - paramStdDev Qhat μ_ω) μ_x :=
    (aestronglyMeasurable_paramStdDev hQ).sub (aestronglyMeasurable_paramStdDev hQhat)
  have hle : ∀ᵐ x ∂μ_x, ((paramStdDev Q μ_ω - paramStdDev Qhat μ_ω) x) ^ 2 ≤
      ∫ w, ((Q - Qhat) (w, x)) ^ 2 ∂μ_ω := by
    filter_upwards [memLp_prod_slice_ae hQ, memLp_prod_slice_ae hQhat] with x hxQ hxQh
    rw [Pi.sub_apply, paramStdDev_apply, paramStdDev_apply, ← sq_abs]
    have hstd := (sq_abs_stdDev_sub_le hxQ hxQh).trans (sub_le_self _ (sq_nonneg _))
    have hdiff_slice : MemLp (fun w ↦ Q (w, x) - Qhat (w, x)) 2 μ_ω := hxQ.sub hxQh
    have hfn_sub : (fun w ↦ Q (w, x)) - (fun w ↦ Qhat (w, x)) = fun w ↦ Q (w, x) - Qhat (w, x) :=
      rfl
    rwa [hfn_sub, l2Norm_sq_eq_integral_sq hdiff_slice] at hstd
  exact (memLp_two_of_ae_sq_le_integral_prod hs_m hdiff_mem hle).2

/-- Global $L^2(\mu_x)$ standard-deviation error bound
`l2Norm (s - shat) μ_x ≤ l2Norm (Q - Qhat) μ`. -/
theorem l2Norm_paramStdDev_sub_le {Q Qhat : Ω × Χ → ℝ}
    (hQ : MemLp Q 2 (μ_ω.prod μ_x)) (hQhat : MemLp Qhat 2 (μ_ω.prod μ_x)) :
    l2Norm (paramStdDev Q μ_ω - paramStdDev Qhat μ_ω) μ_x ≤ l2Norm (Q - Qhat) (μ_ω.prod μ_x) := by
  have hsq := l2Norm_paramStdDev_sub_sq_le hQ hQhat
  nlinarith [l2Norm_nonneg (paramStdDev Q μ_ω - paramStdDev Qhat μ_ω) μ_x,
    l2Norm_nonneg (Q - Qhat) (μ_ω.prod μ_x)]

private lemma memLp_indicator_Iic_comp {Z : Ω × Χ → ℝ} (hZ : AEMeasurable Z (μ_ω.prod μ_x))
    (z : ℝ) : MemLp (fun wx ↦ (Iic z).indicator (1 : ℝ → ℝ) (Z wx)) 2 (μ_ω.prod μ_x) := by
  have hm : Measurable ((Iic z).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  refine MemLp.of_bound (hm.comp_aemeasurable hZ).aestronglyMeasurable 1
    (Eventually.of_forall fun wx ↦ ?_)
  by_cases h : Z wx ∈ Iic z <;> simp [h]

private lemma aestronglyMeasurable_paramCdf {Q : Ω × Χ → ℝ}
    (hQ : AEMeasurable Q (μ_ω.prod μ_x)) (z : ℝ) :
    AEStronglyMeasurable (paramCdf Q μ_ω z) μ_x := by
  have hmem := memLp_indicator_Iic_comp (μ_ω := μ_ω) (μ_x := μ_x) hQ z
  have hQ_slice : ∀ᵐ x ∂μ_x, AEMeasurable (fun w ↦ Q (w, x)) μ_ω := by
    filter_upwards [hQ.aestronglyMeasurable.prodMk_right] with x hx
    exact hx.aemeasurable
  have hae : (fun x ↦ ∫ w, (Iic z).indicator (1 : ℝ → ℝ) (Q (w, x)) ∂μ_ω) =ᵐ[μ_x]
      paramCdf Q μ_ω z := by
    filter_upwards [hQ_slice] with x hx
    rw [paramCdf_apply, rvCdf_eq_integral_indicator hx z]
  exact AEStronglyMeasurable.congr
    (aestronglyMeasurable_integral_prod_left hmem.aestronglyMeasurable) hae

/-- Jensen reduction bounding the squared $L^2(\mu_x)$ CDF error at threshold `z` by the
product-space $L^2(\mu)$ indicator discrepancy. -/
theorem l2Norm_paramCdf_sub_sq_le_indicator {Q Qhat : Ω × Χ → ℝ}
    (hQ : AEMeasurable Q (μ_ω.prod μ_x)) (hQhat : AEMeasurable Qhat (μ_ω.prod μ_x)) (z : ℝ) :
    (l2Norm (paramCdf Q μ_ω z - paramCdf Qhat μ_ω z) μ_x) ^ 2 ≤
      (l2Norm (fun wx ↦ (Iic z).indicator (1 : ℝ → ℝ) (Q wx) -
        (Iic z).indicator (1 : ℝ → ℝ) (Qhat wx)) (μ_ω.prod μ_x)) ^ 2 := by
  let indQ : Ω × Χ → ℝ := fun wx ↦ (Iic z).indicator (1 : ℝ → ℝ) (Q wx)
  let indQh : Ω × Χ → ℝ := fun wx ↦ (Iic z).indicator (1 : ℝ → ℝ) (Qhat wx)
  have h1 : MemLp indQ 2 (μ_ω.prod μ_x) := memLp_indicator_Iic_comp hQ z
  have h2 : MemLp indQh 2 (μ_ω.prod μ_x) := memLp_indicator_Iic_comp hQhat z
  have haeQ : ∀ᵐ x ∂μ_x, AEMeasurable (fun w ↦ Q (w, x)) μ_ω := by
    filter_upwards [hQ.aestronglyMeasurable.prodMk_right] with x hx; exact hx.aemeasurable
  have haeQh : ∀ᵐ x ∂μ_x, AEMeasurable (fun w ↦ Qhat (w, x)) μ_ω := by
    filter_upwards [hQhat.aestronglyMeasurable.prodMk_right] with x hx; exact hx.aemeasurable
  have hle : ∀ᵐ x ∂μ_x, ((paramCdf Q μ_ω z - paramCdf Qhat μ_ω z) x) ^ 2 ≤
      ∫ w, ((indQ - indQh) (w, x)) ^ 2 ∂μ_ω := by
    filter_upwards [haeQ, haeQh, memLp_prod_slice_ae h1, memLp_prod_slice_ae h2] with
      x hxQ hxQh hs1 hs2
    rw [Pi.sub_apply, paramCdf_apply, paramCdf_apply, rvCdf_eq_integral_indicator hxQ z,
      rvCdf_eq_integral_indicator hxQh z, ← sq_abs]
    have hsq := sq_abs_integral_sub_le hs1 hs2
    simpa only [indQ, indQh, Pi.sub_apply, sq_abs] using hsq
  exact (memLp_two_of_ae_sq_le_integral_prod
    ((aestronglyMeasurable_paramCdf hQ z).sub (aestronglyMeasurable_paramCdf hQhat z))
    (h1.sub h2) hle).2

/-- Sharp uniform global $L^2(\mu_x)$ CDF surrogate error bound with leading constant `3`. -/
theorem sSup_l2Norm_paramCdf_sub_sq_le {Q Qhat : Ω × Χ → ℝ}
    (hQ : AEMeasurable Q (μ_ω.prod μ_x)) (hac : (μ_ω.prod μ_x).map Q ≪ volume)
    (hfin : densityEssSup ((μ_ω.prod μ_x).map Q) ≠ ⊤)
    (hQQhat : MemLp (Q - Qhat) 2 (μ_ω.prod μ_x)) :
    sSup (range fun z : ℝ ↦ (l2Norm (paramCdf Q μ_ω z - paramCdf Qhat μ_ω z) μ_x) ^ 2) ≤
      3 * (densityMax ((μ_ω.prod μ_x).map Q) *
        l2Norm (Q - Qhat) (μ_ω.prod μ_x)) ^ (2 / 3 : ℝ) := by
  have hQhat : AEMeasurable Qhat (μ_ω.prod μ_x) :=
    (hQ.sub hQQhat.aemeasurable).congr
      (Eventually.of_forall fun p ↦ sub_sub_cancel (Q p) (Qhat p))
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨z, rfl⟩
  have hind := l2Norm_paramCdf_sub_sq_le_indicator (μ_ω := μ_ω) (μ_x := μ_x) hQ hQhat z
  have hav := eLpNorm_sq_indicator_Iic_sub_le_avikainen_l2 hQ hac hfin hQQhat z
  rw [← l2Norm_apply, ← l2Norm_apply] at hav
  exact hind.trans hav

/-- Source-constant global $L^2(\mu_x)$ CDF surrogate error bound over all thresholds. -/
theorem sSup_l2Norm_paramCdf_sub_sq_le_twentyseven {Q Qhat : Ω × Χ → ℝ}
    (hQ : AEMeasurable Q (μ_ω.prod μ_x)) (hac : (μ_ω.prod μ_x).map Q ≪ volume)
    (hfin : densityEssSup ((μ_ω.prod μ_x).map Q) ≠ ⊤)
    (hQQhat : MemLp (Q - Qhat) 2 (μ_ω.prod μ_x)) :
    sSup (range fun z : ℝ ↦ (l2Norm (paramCdf Q μ_ω z - paramCdf Qhat μ_ω z) μ_x) ^ 2) ≤
      27 * (densityMax ((μ_ω.prod μ_x).map Q) *
        l2Norm (Q - Qhat) (μ_ω.prod μ_x)) ^ (2 / 3 : ℝ) := by
  have hM : 0 ≤ densityMax ((μ_ω.prod μ_x).map Q) := densityMax_nonneg _
  have hnonneg : 0 ≤ (densityMax ((μ_ω.prod μ_x).map Q) *
      l2Norm (Q - Qhat) (μ_ω.prod μ_x)) ^ (2 / 3 : ℝ) :=
    Real.rpow_nonneg (mul_nonneg hM (l2Norm_nonneg _ _)) _
  exact (sSup_l2Norm_paramCdf_sub_sq_le hQ hac hfin hQQhat).trans (by nlinarith)

end MeasurableX

/-- Fiberwise repaired `p`-quantile surrogate error bound at parameter `x` using a uniform
upper bound `M` on the conditional density `fQx x`. -/
theorem abs_paramQuantile_sub_le_of_pdf_ge {Q Qhat : Ω × Χ → ℝ} {p c M : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) (hM : 0 ≤ M) {x : Χ}
    (hQx : AEMeasurable (fun w ↦ Q (w, x)) μ_ω)
    (hQhatx : AEMeasurable (fun w ↦ Qhat (w, x)) μ_ω)
    (hdiff : MemLp (fun w ↦ Q (w, x) - Qhat (w, x)) 2 μ_ω)
    {fQx : ℝ → ℝ}
    (hmap : μ_ω.map (fun w ↦ Q (w, x)) = volume.withDensity fun t ↦ ENNReal.ofReal (fQx t))
    (hfQx_int : Integrable fQx volume) (hfQx_nn : ∀ t, 0 ≤ fQx t) (hfQx_le : ∀ t, fQx t ≤ M)
    (hfQx_ge : ∀ q ∈ uIcc (paramQuantile Q μ_ω p x) (paramQuantile Qhat μ_ω p x), c ≤ fQx q) :
    |paramQuantile Q μ_ω p x - paramQuantile Qhat μ_ω p x| ≤
      3 * c⁻¹ * (M * l2Norm (fun w ↦ Q (w, x) - Qhat (w, x)) μ_ω) ^ (2 / 3 : ℝ) := by
  have hfin : densityEssSup (μ_ω.map fun w ↦ Q (w, x)) ≠ ⊤ := by
    rw [hmap]
    exact (lt_of_le_of_lt (densityEssSup_withDensity_ofReal_le (Eventually.of_forall hfQx_le))
      ENNReal.ofReal_lt_top).ne
  have hdens_le : densityMax (μ_ω.map fun w ↦ Q (w, x)) ≤ M := by
    rw [hmap]; exact densityMax_withDensity_ofReal_le (Eventually.of_forall hfQx_le) hM
  have hfib := abs_rvQuantile_sub_le_l2Norm_of_pdf_ge hQx hQhatx hp hc hmap hfQx_int hfQx_nn hfin
    hdiff (by simpa only [paramQuantile_apply] using hfQx_ge)
  rw [← paramQuantile_apply Q μ_ω p x, ← paramQuantile_apply Qhat μ_ω p x] at hfib
  have hfn_sub : (fun w ↦ Q (w, x)) - (fun w ↦ Qhat (w, x)) = fun w ↦ Q (w, x) - Qhat (w, x) :=
    rfl
  rw [hfn_sub] at hfib
  refine hfib.trans ?_
  have hnorm_nn : 0 ≤ l2Norm (fun w ↦ Q (w, x) - Qhat (w, x)) μ_ω := l2Norm_nonneg _ _
  have hc_nn : 0 ≤ 3 * c⁻¹ := by positivity
  gcongr
  exact mul_nonneg (densityMax_nonneg _) hnorm_nn

section MeasurableX2

variable [MeasurableSpace Χ] {μ_x : Measure Χ} [IsProbabilityMeasure μ_x]

private lemma integrable_rpow_two_thirds_of_integrable_nonneg {g : Χ → ℝ}
    (hg_int : Integrable g μ_x) (hg_nn : ∀ x, 0 ≤ g x) :
    Integrable (fun x ↦ (g x) ^ (2 / 3 : ℝ)) μ_x := by
  have hm : AEStronglyMeasurable (fun x ↦ (g x) ^ (2 / 3 : ℝ)) μ_x :=
    (hg_int.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable
  refine (hg_int.add (integrable_const 1)).mono' hm (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hg_nn x) _)]
  change (g x) ^ (2 / 3 : ℝ) ≤ g x + 1
  rcases le_or_gt (g x) 1 with hle1 | hgt1
  · exact (Real.rpow_le_one (hg_nn x) hle1 (by positivity)).trans (by linarith [hg_nn x])
  · exact (Real.rpow_le_rpow_of_exponent_le hgt1.le (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans
      (by rw [Real.rpow_one]; linarith)

/-- Concave Jensen / Hölder inequality for `(·) ^ (2 / 3)` applied to slice squared
$L^2(\mu_\omega)$ errors across the parameter space `(Χ, μ_x)`. -/
theorem integral_rpow_two_thirds_le {Q Qhat : Ω × Χ → ℝ}
    (hdiff : MemLp (Q - Qhat) 2 (μ_ω.prod μ_x)) :
    ∫ x, ((l2Norm (fun w ↦ Q (w, x) - Qhat (w, x)) μ_ω) ^ 2) ^ (2 / 3 : ℝ) ∂μ_x ≤
      ((l2Norm (Q - Qhat) (μ_ω.prod μ_x)) ^ 2) ^ (2 / 3 : ℝ) := by
  let g : Χ → ℝ := fun x ↦ (l2Norm (fun w ↦ Q (w, x) - Qhat (w, x)) μ_ω) ^ 2
  have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦ sq_nonneg _
  have hg_int : Integrable g μ_x := by
    have hint_r : Integrable (fun x ↦ ∫ w, ((Q - Qhat) (w, x)) ^ 2 ∂μ_ω) μ_x :=
      hdiff.integrable_sq.integral_prod_right
    refine hint_r.congr ?_
    filter_upwards [memLp_prod_slice_ae hdiff] with x hx
    exact (l2Norm_sq_eq_integral_sq hx).symm
  have hrpow_int : Integrable (fun x ↦ (g x) ^ (2 / 3 : ℝ)) μ_x :=
    integrable_rpow_two_thirds_of_integrable_nonneg hg_int hg_nn
  have hj := (Real.concaveOn_rpow (p := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).le_map_integral
    (continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 2 / 3))).continuousOn
    isClosed_Ici (Eventually.of_forall fun x ↦ Set.mem_Ici.mpr (hg_nn x)) hg_int hrpow_int
  have hsum_int : ∫ x, g x ∂μ_x = (l2Norm (Q - Qhat) (μ_ω.prod μ_x)) ^ 2 := by
    simpa only [g, Pi.sub_apply] using l2Norm_sq_integral_prod_symm hdiff
  simpa only [Function.comp_def, hsum_int] using hj

private lemma measurable_paramQuantile_of_measurable {Q : Ω × Χ → ℝ} (hQ : Measurable Q)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : Measurable (paramQuantile Q μ_ω p) := by
  have hunc : Measurable (Function.uncurry fun x w ↦ Q (w, x)) :=
    hQ.comp (measurable_snd.prodMk measurable_fst)
  have hmap : Measurable fun x : Χ ↦ μ_ω.map (fun w ↦ Q (w, x)) :=
    TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry hunc
  have hprob : ∀ x : Χ, IsProbabilityMeasure (μ_ω.map fun w ↦ Q (w, x)) := fun x ↦
    (Measure.isProbabilityMeasure_map_iff
      (hQ.comp (measurable_id.prodMk measurable_const)).aemeasurable).mpr ‹_›
  have hfam := Measure.measurable_quantile_cdf_family (fun x : Χ ↦ μ_ω.map (fun w ↦ Q (w, x)))
    hmap hprob
  have hp_meas : Measurable fun x : Χ ↦ (x, (⟨p, hp⟩ : Ioo (0 : ℝ) 1)) :=
    measurable_id.prodMk measurable_const
  simpa only [paramQuantile_def, rvQuantile_apply, Function.comp_def] using hfam.comp hp_meas

private lemma sq_three_inv_mul_rpow (c a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (3 * c⁻¹ * (a * b) ^ (2 / 3 : ℝ)) ^ 2 =
      9 * c⁻¹ ^ 2 * a ^ (4 / 3 : ℝ) * (b ^ 2) ^ (2 / 3 : ℝ) := by
  rw [mul_pow, mul_pow, Real.mul_rpow ha hb, mul_pow,
    ← Real.rpow_natCast (a ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul ha,
    ← Real.rpow_natCast (b ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hb,
    ← Real.rpow_natCast b 2, ← Real.rpow_mul hb]
  norm_num; ring

/-- Repaired global $L^2(\mu_x)$ `p`-quantile surrogate error bound replacing `‖f_Q‖_∞` with
a uniform conditional density upper bound `M` (`f_{Q(·, x)} ≤ M` for all `x`). -/
theorem l2Norm_paramQuantile_sub_le_of_pdf_ge {Q Qhat : Ω × Χ → ℝ} {p c M : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) (hM : 0 ≤ M)
    (hQ : Measurable Q) (hQhat : Measurable Qhat)
    (hdiff : MemLp (Q - Qhat) 2 (μ_ω.prod μ_x))
    (fQx : Χ → ℝ → ℝ)
    (hmap : ∀ x : Χ,
      μ_ω.map (fun w ↦ Q (w, x)) = volume.withDensity fun t ↦ ENNReal.ofReal (fQx x t))
    (hfQx_int : ∀ x : Χ, Integrable (fQx x) volume) (hfQx_nn : ∀ x t, 0 ≤ fQx x t)
    (hfQx_le : ∀ x t, fQx x t ≤ M)
    (hfQx_ge : ∀ x : Χ, ∀ q ∈ uIcc (paramQuantile Q μ_ω p x) (paramQuantile Qhat μ_ω p x),
      c ≤ fQx x q) :
    l2Norm (paramQuantile Q μ_ω p - paramQuantile Qhat μ_ω p) μ_x ≤
      3 * c⁻¹ * (M * l2Norm (Q - Qhat) (μ_ω.prod μ_x)) ^ (2 / 3 : ℝ) := by
  let qDiff : Χ → ℝ := paramQuantile Q μ_ω p - paramQuantile Qhat μ_ω p
  have hqm : AEStronglyMeasurable qDiff μ_x :=
    ((measurable_paramQuantile_of_measurable hQ hp).sub
      (measurable_paramQuantile_of_measurable hQhat hp)).aestronglyMeasurable
  have hq_ae : ∀ᵐ x ∂μ_x, (qDiff x) ^ 2 ≤
      9 * c⁻¹ ^ 2 * M ^ (4 / 3 : ℝ) *
        ((l2Norm (fun w ↦ Q (w, x) - Qhat (w, x)) μ_ω) ^ 2) ^ (2 / 3 : ℝ) := by
    filter_upwards [memLp_prod_slice_ae hdiff] with x hdiffx
    have hQx : AEMeasurable (fun w ↦ Q (w, x)) μ_ω :=
      (hQ.comp (measurable_id.prodMk measurable_const)).aemeasurable
    have hQhatx : AEMeasurable (fun w ↦ Qhat (w, x)) μ_ω :=
      (hQhat.comp (measurable_id.prodMk measurable_const)).aemeasurable
    have hpt := abs_paramQuantile_sub_le_of_pdf_ge hp hc hM hQx hQhatx hdiffx (hmap x)
      (hfQx_int x) (hfQx_nn x) (hfQx_le x) (hfQx_ge x)
    have hsq : (qDiff x) ^ 2 ≤
        (3 * c⁻¹ * (M * l2Norm (fun w ↦ Q (w, x) - Qhat (w, x)) μ_ω) ^ (2 / 3 : ℝ)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hpt 2
    exact hsq.trans_eq (sq_three_inv_mul_rpow c M _ hM (l2Norm_nonneg _ _))
  have hint_g : Integrable (fun x ↦ (l2Norm (fun w ↦ Q (w, x) - Qhat (w, x)) μ_ω) ^ 2) μ_x := by
    refine hdiff.integrable_sq.integral_prod_right.congr ?_
    filter_upwards [memLp_prod_slice_ae hdiff] with x hx
    exact (l2Norm_sq_eq_integral_sq hx).symm
  have hpow_int : Integrable (fun x ↦ ((l2Norm (fun w ↦ Q (w, x) - Qhat (w, x)) μ_ω) ^ 2) ^
      (2 / 3 : ℝ)) μ_x :=
    integrable_rpow_two_thirds_of_integrable_nonneg hint_g (fun _ ↦ sq_nonneg _)
  have hrhs_int := hpow_int.const_mul (9 * c⁻¹ ^ 2 * M ^ (4 / 3 : ℝ))
  have hq_sq_int : Integrable (fun x ↦ (qDiff x) ^ 2) μ_x := by
    refine hrhs_int.mono' (hqm.aemeasurable.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hq_ae] with x hx
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hq_mem : MemLp qDiff 2 μ_x := (memLp_two_iff_integrable_sq hqm).mpr hq_sq_int
  have hconst_nn : 0 ≤ 9 * c⁻¹ ^ 2 * M ^ (4 / 3 : ℝ) :=
    mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (Real.rpow_nonneg hM _)
  have hsq_le : (l2Norm qDiff μ_x) ^ 2 ≤
      (3 * c⁻¹ * (M * l2Norm (Q - Qhat) (μ_ω.prod μ_x)) ^ (2 / 3 : ℝ)) ^ 2 := by
    rw [l2Norm_sq_eq_integral_sq hq_mem]
    calc
      ∫ x, (qDiff x) ^ 2 ∂μ_x ≤ ∫ x, (9 * c⁻¹ ^ 2 * M ^ (4 / 3 : ℝ)) *
          ((l2Norm (fun w ↦ Q (w, x) - Qhat (w, x)) μ_ω) ^ 2) ^ (2 / 3 : ℝ) ∂μ_x :=
        integral_mono_ae hq_sq_int hrhs_int hq_ae
      _ = (9 * c⁻¹ ^ 2 * M ^ (4 / 3 : ℝ)) *
          ∫ x, ((l2Norm (fun w ↦ Q (w, x) - Qhat (w, x)) μ_ω) ^ 2) ^ (2 / 3 : ℝ) ∂μ_x :=
        integral_const_mul _ _
      _ ≤ (9 * c⁻¹ ^ 2 * M ^ (4 / 3 : ℝ)) *
          ((l2Norm (Q - Qhat) (μ_ω.prod μ_x)) ^ 2) ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (integral_rpow_two_thirds_le hdiff) hconst_nn
      _ = (3 * c⁻¹ * (M * l2Norm (Q - Qhat) (μ_ω.prod μ_x)) ^ (2 / 3 : ℝ)) ^ 2 :=
        (sq_three_inv_mul_rpow c M _ hM (l2Norm_nonneg _ _)).symm
  have hrhs_nn : 0 ≤ 3 * c⁻¹ * (M * l2Norm (Q - Qhat) (μ_ω.prod μ_x)) ^ (2 / 3 : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hc.le))
      (Real.rpow_nonneg (mul_nonneg hM (l2Norm_nonneg _ _)) _)
  nlinarith [l2Norm_nonneg qDiff μ_x]

end MeasurableX2

end GlobalStatBounds

/-! ### Tensorized Shifted Legendre Orthonormality and Partial Evaluation Bounds -/

section PartialEvalBounds

private lemma isProbabilityMeasure_unitInterval :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private lemma integral_unitInterval (f : ℝ → ℝ) :
    ∫ x, f x ∂((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- `unitCubeMeasure d` is a probability measure on `Fin d → ℝ`. -/
instance isProbabilityMeasure_unitCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure d) := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_unitInterval
  rw [unitCubeMeasure_def]
  exact Measure.pi.instIsProbabilityMeasure _

/-- `complCubeMeasure d I` is a probability measure on `{i : Fin d // i ∉ I} → ℝ`. -/
instance isProbabilityMeasure_complCubeMeasure (d : ℕ) (I : Finset (Fin d)) :
    IsProbabilityMeasure (complCubeMeasure d I) := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_unitInterval
  rw [complCubeMeasure_def]
  exact Measure.pi.instIsProbabilityMeasure _

private lemma memLp_shiftedLegendreOrthonormal (m : ℕ) :
    MemLp (Polynomial.shiftedLegendreOrthonormal m) 2
      ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_unitInterval
  refine MemLp.of_bound (Polynomial.continuous_shiftedLegendreOrthonormal m).aestronglyMeasurable
    (Real.sqrt (2 * (m : ℝ) + 1)) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall fun x hx ↦ by
    simpa only [Real.norm_eq_abs] using Polynomial.abs_shiftedLegendreOrthonormal_le m hx

private lemma memLp_tensorLegendreBasis {d : ℕ} (lam : Fin d → ℕ) :
    MemLp (tensorLegendreBasis lam) 2 (unitCubeMeasure d) := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_unitInterval
  have hm : AEStronglyMeasurable (tensorLegendreBasis lam) (unitCubeMeasure d) := by
    have hcont : Continuous (tensorLegendreBasis lam) := by
      rw [tensorLegendreBasis_def]
      exact continuous_finsetProd Finset.univ fun i _ ↦
        (Polynomial.continuous_shiftedLegendreOrthonormal (lam i)).comp (continuous_apply i)
    exact hcont.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm, unitCubeMeasure_def]
  have hsq : (fun w : Fin d → ℝ ↦ (tensorLegendreBasis lam w) ^ 2) =
      fun w ↦ ∏ i : Fin d, (Polynomial.shiftedLegendreOrthonormal (lam i) (w i)) ^ 2 := by
    ext w; rw [tensorLegendreBasis_apply, Finset.prod_pow]
  rw [hsq]
  exact Integrable.fintype_prod fun i ↦ (memLp_shiftedLegendreOrthonormal (lam i)).integrable_sq

/-- Orthonormality of the tensorized shifted Legendre basis on `([0, 1]^d, unitCubeMeasure d)`. -/
theorem integral_tensorLegendreBasis_mul {d : ℕ} (lam nu : Fin d → ℕ) :
    ∫ w, tensorLegendreBasis lam w * tensorLegendreBasis nu w ∂unitCubeMeasure d =
      if lam = nu then 1 else 0 := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_unitInterval
  have hprod_fn : (fun w : Fin d → ℝ ↦ tensorLegendreBasis lam w * tensorLegendreBasis nu w) =
      fun w ↦ ∏ i : Fin d, (Polynomial.shiftedLegendreOrthonormal (lam i) (w i) *
        Polynomial.shiftedLegendreOrthonormal (nu i) (w i)) := by
    ext w; rw [tensorLegendreBasis_apply, tensorLegendreBasis_apply, Finset.prod_mul_distrib]
  rw [hprod_fn, unitCubeMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ ↦ ℝ)
    (fun i x ↦ Polynomial.shiftedLegendreOrthonormal (lam i) x *
      Polynomial.shiftedLegendreOrthonormal (nu i) x)]
  have hcoord (i : Fin d) :
      ∫ x, Polynomial.shiftedLegendreOrthonormal (lam i) x *
        Polynomial.shiftedLegendreOrthonormal (nu i) x
        ∂((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) =
      if lam i = nu i then 1 else 0 := by
    rw [integral_unitInterval, Polynomial.integral_shiftedLegendreOrthonormal_mul]
  simp_rw [hcoord]
  by_cases h : lam = nu
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma norm_toLp_tensorLegendreBasis {d : ℕ} (lam : Fin d → ℕ) :
    ‖(memLp_tensorLegendreBasis lam).toLp (tensorLegendreBasis lam)‖ = 1 := by
  have hsq : l2Norm (tensorLegendreBasis lam) (unitCubeMeasure d) ^ 2 = 1 := by
    rw [l2Norm_sq_eq_integral_sq (memLp_tensorLegendreBasis lam)]
    simp_rw [sq]
    rw [integral_tensorLegendreBasis_mul lam lam]
    simp
  rw [norm_toLp_eq_l2Norm]
  nlinarith [l2Norm_nonneg (tensorLegendreBasis lam) (unitCubeMeasure d)]

/-- Parseval identity for finite tensorized shifted Legendre expansions on `unitCubeMeasure d`. -/
theorem l2Norm_orthoSurrogateEval_tensorLegendreBasis_sq {d : ℕ}
    (Λ : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ) :
    (l2Norm (orthoSurrogateEval Λ tensorLegendreBasis c) (unitCubeMeasure d)) ^ 2 =
      ∑ lam ∈ Λ, (c lam) ^ 2 :=
  l2Norm_orthoSurrogateEval_sq (fun lam _ ↦ memLp_tensorLegendreBasis lam)
    (fun lam _ nu _ ↦ integral_tensorLegendreBasis_mul lam nu) c

/-- Coefficient of the complementary-cube basis mode `mu` after partial evaluation of a finite
Legendre expansion at coordinates `x` on `I`. -/
noncomputable def partialEvalCoeffFin {d : ℕ} (I : Finset (Fin d)) (Λ : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) (x : {i : Fin d // i ∈ I} → ℝ)
    (mu : {i : Fin d // i ∉ I} → ℕ) : ℝ :=
  ∑ lam ∈ indexFiber I Λ mu,
    c lam * ∏ i : {i : Fin d // i ∈ I}, Polynomial.shiftedLegendreOrthonormal (lam i.1) (x i)

private noncomputable def complTensorBasis {d : ℕ} (I : Finset (Fin d))
    (mu : {i : Fin d // i ∉ I} → ℕ) (y : {i : Fin d // i ∉ I} → ℝ) : ℝ :=
  ∏ j : {j : Fin d // j ∉ I}, Polynomial.shiftedLegendreOrthonormal (mu j) (y j)

private lemma tensorLegendreBasis_spliceCoords {d : ℕ} (I : Finset (Fin d)) (lam : Fin d → ℕ)
    (x : {i : Fin d // i ∈ I} → ℝ) (y : {i : Fin d // i ∉ I} → ℝ) :
    tensorLegendreBasis lam (spliceCoords I x y) =
      (∏ i : {i : Fin d // i ∈ I}, Polynomial.shiftedLegendreOrthonormal (lam i.1) (x i)) *
        (∏ j : {j : Fin d // j ∉ I}, Polynomial.shiftedLegendreOrthonormal (lam j.1) (y j)) := by
  rw [tensorLegendreBasis_apply,
    ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin d ↦ i ∈ I)
      (fun i ↦ Polynomial.shiftedLegendreOrthonormal (lam i) (spliceCoords I x y i))]
  refine congr_arg₂ (· * ·) ?_ ?_
  · convert Fintype.prod_congr
      (fun i : {i : Fin d // i ∈ I} ↦
        Polynomial.shiftedLegendreOrthonormal (lam i.1) (spliceCoords I x y i.1))
      (fun i : {i : Fin d // i ∈ I} ↦ Polynomial.shiftedLegendreOrthonormal (lam i.1) (x i))
      (fun i ↦ by rw [spliceCoords_apply_of_mem I x y i.2])
  · convert Fintype.prod_congr
      (fun j : {j : Fin d // j ∉ I} ↦
        Polynomial.shiftedLegendreOrthonormal (lam j.1) (spliceCoords I x y j.1))
      (fun j : {j : Fin d // j ∉ I} ↦ Polynomial.shiftedLegendreOrthonormal (lam j.1) (y j))
      (fun j ↦ by rw [spliceCoords_apply_of_notMem I x y j.2])

/-- Fiber decomposition of the partial evaluation of a finite shifted Legendre expansion. -/
theorem partialEval_orthoSurrogateEval_eq {d : ℕ} (I : Finset (Fin d))
    (Λ : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ)
    (x : {i : Fin d // i ∈ I} → ℝ) (y : {i : Fin d // i ∉ I} → ℝ) :
    partialEval I (orthoSurrogateEval Λ tensorLegendreBasis c) x y =
      ∑ mu ∈ reducedIndexSet I Λ, partialEvalCoeffFin I Λ c x mu *
        ∏ j : {j : Fin d // j ∉ I}, Polynomial.shiftedLegendreOrthonormal (mu j) (y j) := by
  rw [partialEval_apply, orthoSurrogateEval_apply]
  have hmaps : ∀ lam ∈ Λ, restrictCompl I lam ∈ reducedIndexSet I Λ := fun lam hlam ↦
    mem_reducedIndexSet_iff.mpr ⟨lam, hlam, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun lam ↦ c lam * tensorLegendreBasis lam (spliceCoords I x y))]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  rw [← indexFiber_def, partialEvalCoeffFin, Finset.sum_mul]
  refine Finset.sum_congr rfl fun lam hlam ↦ ?_
  have hmu : restrictCompl I lam = mu := (mem_indexFiber_iff.mp hlam).2
  rw [tensorLegendreBasis_spliceCoords, mul_assoc]
  have hprod :
      (∏ j : {j : Fin d // j ∉ I}, Polynomial.shiftedLegendreOrthonormal (lam j.1) (y j)) =
      ∏ j : {j : Fin d // j ∉ I}, Polynomial.shiftedLegendreOrthonormal (mu j) (y j) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [← hmu, restrictCompl_apply]
  rw [hprod]

private lemma memLp_complTensorLegendreBasis {d : ℕ} (I : Finset (Fin d))
    (mu : {i : Fin d // i ∉ I} → ℕ) :
    MemLp (complTensorBasis I mu) 2 (complCubeMeasure d I) := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_unitInterval
  have hm : AEStronglyMeasurable (complTensorBasis I mu) (complCubeMeasure d I) := by
    have hcont : Continuous (complTensorBasis I mu) :=
      continuous_finsetProd Finset.univ fun j _ ↦
        (Polynomial.continuous_shiftedLegendreOrthonormal (mu j)).comp (continuous_apply j)
    exact hcont.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm, complCubeMeasure_def]
  have hsq : (fun y : {i : Fin d // i ∉ I} → ℝ ↦ (complTensorBasis I mu y) ^ 2) =
      fun y ↦ ∏ j : {j : Fin d // j ∉ I},
        (Polynomial.shiftedLegendreOrthonormal (mu j) (y j)) ^ 2 := by
    ext y; simp only [complTensorBasis, Finset.prod_pow]
  rw [hsq]
  exact Integrable.fintype_prod fun j ↦ (memLp_shiftedLegendreOrthonormal (mu j)).integrable_sq

private lemma integral_complTensorLegendreBasis_mul {d : ℕ} (I : Finset (Fin d))
    (mu nu : {i : Fin d // i ∉ I} → ℕ) :
    ∫ y : {i : Fin d // i ∉ I} → ℝ,
        complTensorBasis I mu y * complTensorBasis I nu y ∂complCubeMeasure d I =
      if mu = nu then 1 else 0 := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_unitInterval
  have hprod_fn : (fun y : {i : Fin d // i ∉ I} → ℝ ↦
      complTensorBasis I mu y * complTensorBasis I nu y) =
      fun y ↦ ∏ j : {j : Fin d // j ∉ I},
        (Polynomial.shiftedLegendreOrthonormal (mu j) (y j) *
          Polynomial.shiftedLegendreOrthonormal (nu j) (y j)) := by
    ext y; simp only [complTensorBasis, Finset.prod_mul_distrib]
  rw [hprod_fn, complCubeMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ ↦ ℝ)
    (fun j t ↦ Polynomial.shiftedLegendreOrthonormal (mu j) t *
      Polynomial.shiftedLegendreOrthonormal (nu j) t)]
  have hcoord (j : {j : Fin d // j ∉ I}) :
      ∫ t, Polynomial.shiftedLegendreOrthonormal (mu j) t *
        Polynomial.shiftedLegendreOrthonormal (nu j) t
        ∂((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) =
      if mu j = nu j then 1 else 0 := by
    rw [integral_unitInterval, Polynomial.integral_shiftedLegendreOrthonormal_mul]
  simp_rw [hcoord]
  by_cases h : mu = nu
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma norm_toLp_complTensorLegendreBasis {d : ℕ} (I : Finset (Fin d))
    (mu : {i : Fin d // i ∉ I} → ℕ) :
    ‖(memLp_complTensorLegendreBasis I mu).toLp (complTensorBasis I mu)‖ = 1 := by
  have hmem := memLp_complTensorLegendreBasis I mu
  have hsq : l2Norm (complTensorBasis I mu) (complCubeMeasure d I) ^ 2 = 1 := by
    rw [l2Norm_sq_eq_integral_sq hmem]
    simp_rw [sq]
    rw [integral_complTensorLegendreBasis_mul I mu mu]
    simp
  rw [norm_toLp_eq_l2Norm hmem]
  nlinarith [l2Norm_nonneg (complTensorBasis I mu) (complCubeMeasure d I)]

/-- Parseval identity for partial evaluations of finite tensorized shifted Legendre expansions. -/
theorem l2Norm_partialEval_orthoSurrogateEval_sq {d : ℕ} (I : Finset (Fin d))
    (Λ : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ) (x : {i : Fin d // i ∈ I} → ℝ) :
    (l2Norm (partialEval I (orthoSurrogateEval Λ tensorLegendreBasis c) x)
      (complCubeMeasure d I)) ^ 2 =
      ∑ mu ∈ reducedIndexSet I Λ, (partialEvalCoeffFin I Λ c x mu) ^ 2 := by
  have hfn : partialEval I (orthoSurrogateEval Λ tensorLegendreBasis c) x =
      orthoSurrogateEval (reducedIndexSet I Λ) (complTensorBasis I)
        (partialEvalCoeffFin I Λ c x) := by
    ext y
    rw [partialEval_orthoSurrogateEval_eq I Λ c x y, orthoSurrogateEval_apply]
    rfl
  rw [hfn]
  exact l2Norm_orthoSurrogateEval_sq (fun mu _ ↦ memLp_complTensorLegendreBasis I mu)
    (fun mu _ nu _ ↦ integral_complTensorLegendreBasis_mul I mu nu) _

/-- Positivity of the Bernstein factor `partialEvalC1 I x` on `(0, 1)^{|I|}`. -/
theorem partialEvalC1_pos {d : ℕ} (I : Finset (Fin d)) {x : {i : Fin d // i ∈ I} → ℝ}
    (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) : 0 < partialEvalC1 I x := by
  rw [partialEvalC1_apply]
  refine mul_pos (pow_pos (div_pos two_pos Real.pi_pos) _) ?_
  refine Finset.prod_pos fun i _ ↦ ?_
  have hxi := hx i
  exact div_pos one_pos (Real.sqrt_pos.mpr (mul_pos hxi.1 (sub_pos.mpr hxi.2)))

private lemma partialEvalC1_eq_prod {d : ℕ} (I : Finset (Fin d))
    (x : {i : Fin d // i ∈ I} → ℝ) :
    partialEvalC1 I x =
      ∏ i : {i : Fin d // i ∈ I}, (2 / Real.pi) * (1 / Real.sqrt (x i * (1 - x i))) := by
  rw [partialEvalC1_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe I]

private lemma abs_mul_shiftedLegendreOrthonormal_lt (n m : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    |Polynomial.shiftedLegendreOrthonormal n t * Polynomial.shiftedLegendreOrthonormal m t| <
      2 / Real.pi * (1 / Real.sqrt (t * (1 - t))) := by
  have h1 := Polynomial.abs_shiftedLegendreOrthonormal_lt n ht
  have h2 := Polynomial.abs_shiftedLegendreOrthonormal_lt m ht
  have hB : 0 ≤ 2 / Real.pi * (1 / Real.sqrt (t * (1 - t))) := by positivity
  rw [abs_mul]
  calc
    |Polynomial.shiftedLegendreOrthonormal n t| * |Polynomial.shiftedLegendreOrthonormal m t|
      < (2 / Real.pi * (1 / Real.sqrt (t * (1 - t)))) ^ (1 / 2 : ℝ) *
          (2 / Real.pi * (1 / Real.sqrt (t * (1 - t)))) ^ (1 / 2 : ℝ) :=
      mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _)
    _ = 2 / Real.pi * (1 / Real.sqrt (t * (1 - t))) := by
      rw [← Real.rpow_add' hB (by norm_num),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]

/-- Antonov-Kholshevnikov product bound for paired partial evaluations on `(0, 1)^{|I|}`. -/
theorem abs_prod_shiftedLegendreOrthonormal_le {d : ℕ} (I : Finset (Fin d))
    {x : {i : Fin d // i ∈ I} → ℝ} (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (lam nu : Fin d → ℕ) :
    |∏ i : {i : Fin d // i ∈ I}, Polynomial.shiftedLegendreOrthonormal (lam i.1) (x i) *
        Polynomial.shiftedLegendreOrthonormal (nu i.1) (x i)| ≤ partialEvalC1 I x := by
  rw [Finset.abs_prod, partialEvalC1_eq_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
    (abs_mul_shiftedLegendreOrthonormal_lt (lam i.1) (nu i.1) (hx i)).le

/-- Strict Antonov-Kholshevnikov product bound on `(0, 1)^{|I|}` when `I.Nonempty`. -/
theorem abs_prod_shiftedLegendreOrthonormal_lt {d : ℕ} {I : Finset (Fin d)} (hI : I.Nonempty)
    {x : {i : Fin d // i ∈ I} → ℝ} (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (lam nu : Fin d → ℕ) :
    |∏ i : {i : Fin d // i ∈ I}, Polynomial.shiftedLegendreOrthonormal (lam i.1) (x i) *
        Polynomial.shiftedLegendreOrthonormal (nu i.1) (x i)| < partialEvalC1 I x := by
  by_cases hzero : ∃ i : {i : Fin d // i ∈ I},
      Polynomial.shiftedLegendreOrthonormal (lam i.1) (x i) *
        Polynomial.shiftedLegendreOrthonormal (nu i.1) (x i) = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀, abs_zero]
    exact partialEvalC1_pos I hx
  · push Not at hzero
    rw [Finset.abs_prod, partialEvalC1_eq_prod]
    obtain ⟨i₀, hi₀⟩ := hI
    exact Finset.prod_lt_prod₀ (fun i _ ↦ abs_pos.mpr (hzero i))
      (fun i _ ↦ (abs_mul_shiftedLegendreOrthonormal_lt (lam i.1) (nu i.1) (hx i)).le)
      ⟨⟨i₀, hi₀⟩, Finset.mem_univ _,
        abs_mul_shiftedLegendreOrthonormal_lt (lam i₀) (nu i₀) (hx ⟨i₀, hi₀⟩)⟩

private lemma partialEvalCoeffFin_sq_add_gap_le {d : ℕ} (I : Finset (Fin d))
    (Λ : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ) {x : {i : Fin d // i ∈ I} → ℝ}
    (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (mu : {i : Fin d // i ∉ I} → ℕ)
    {lam₀ : Fin d → ℕ} (hlam₀ : lam₀ ∈ indexFiber I Λ mu) :
    (partialEvalCoeffFin I Λ c x mu) ^ 2 +
        (c lam₀) ^ 2 * (partialEvalC1 I x -
          (∏ i : {i : Fin d // i ∈ I},
            Polynomial.shiftedLegendreOrthonormal (lam₀ i.1) (x i)) ^ 2) ≤
      partialEvalC1 I x *
        ∑ lam ∈ indexFiber I Λ mu, ∑ nu ∈ indexFiber I Λ mu, |c lam| * |c nu| := by
  let Pprod : (Fin d → ℕ) → ℝ := fun lam ↦
    ∏ i : {i : Fin d // i ∈ I}, Polynomial.shiftedLegendreOrthonormal (lam i.1) (x i)
  have hsq : (partialEvalCoeffFin I Λ c x mu) ^ 2 =
      ∑ lam ∈ indexFiber I Λ mu, ∑ nu ∈ indexFiber I Λ mu,
        (c lam * c nu) * (Pprod lam * Pprod nu) := by
    rw [partialEvalCoeffFin, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun nu _ ↦ ?_
    dsimp only [Pprod]; ring
  have hprod_eq (lam nu : Fin d → ℕ) : Pprod lam * Pprod nu = ∏ i : {i : Fin d // i ∈ I},
      Polynomial.shiftedLegendreOrthonormal (lam i.1) (x i) *
        Polynomial.shiftedLegendreOrthonormal (nu i.1) (x i) := by
    dsimp only [Pprod]; rw [← Finset.prod_mul_distrib]
  have hterm : ∀ lam ∈ indexFiber I Λ mu, ∀ nu ∈ indexFiber I Λ mu,
      (c lam * c nu) * (Pprod lam * Pprod nu) ≤ partialEvalC1 I x * (|c lam| * |c nu|) := by
    intro lam _ nu _
    have hP : |Pprod lam * Pprod nu| ≤ partialEvalC1 I x := by
      rw [hprod_eq]; exact abs_prod_shiftedLegendreOrthonormal_le I hx lam nu
    calc
      (c lam * c nu) * (Pprod lam * Pprod nu)
        ≤ |(c lam * c nu) * (Pprod lam * Pprod nu)| := le_abs_self _
      _ = (|c lam| * |c nu|) * |Pprod lam * Pprod nu| := by rw [abs_mul, abs_mul]
      _ ≤ (|c lam| * |c nu|) * partialEvalC1 I x :=
        mul_le_mul_of_nonneg_left hP (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = partialEvalC1 I x * (|c lam| * |c nu|) := mul_comm _ _
  let gap : ℝ := (c lam₀) ^ 2 * (partialEvalC1 I x - (Pprod lam₀) ^ 2)
  have hdiag : (c lam₀ * c lam₀) * (Pprod lam₀ * Pprod lam₀) + gap =
      partialEvalC1 I x * (|c lam₀| * |c lam₀|) := by
    dsimp only [gap]
    have hc1 : c lam₀ * c lam₀ = (c lam₀) ^ 2 := (sq _).symm
    have hc2 : |c lam₀| * |c lam₀| = (c lam₀) ^ 2 := by rw [← sq, sq_abs]
    rw [hc1, hc2]; ring
  have hinner : (∑ nu ∈ indexFiber I Λ mu, (c lam₀ * c nu) * (Pprod lam₀ * Pprod nu)) + gap ≤
      ∑ nu ∈ indexFiber I Λ mu, partialEvalC1 I x * (|c lam₀| * |c nu|) := by
    calc
      (∑ nu ∈ indexFiber I Λ mu, (c lam₀ * c nu) * (Pprod lam₀ * Pprod nu)) + gap
        = ((c lam₀ * c lam₀) * (Pprod lam₀ * Pprod lam₀) + gap) +
            ∑ nu ∈ (indexFiber I Λ mu).erase lam₀, (c lam₀ * c nu) * (Pprod lam₀ * Pprod nu) := by
          rw [← Finset.add_sum_erase _ _ hlam₀]; ring
      _ ≤ partialEvalC1 I x * (|c lam₀| * |c lam₀|) +
            ∑ nu ∈ (indexFiber I Λ mu).erase lam₀, partialEvalC1 I x * (|c lam₀| * |c nu|) :=
          add_le_add hdiag.le (Finset.sum_le_sum fun nu hnu ↦
            hterm lam₀ hlam₀ nu (Finset.mem_of_mem_erase hnu))
      _ = ∑ nu ∈ indexFiber I Λ mu, partialEvalC1 I x * (|c lam₀| * |c nu|) :=
          Finset.add_sum_erase (indexFiber I Λ mu)
            (fun nu ↦ partialEvalC1 I x * (|c lam₀| * |c nu|)) hlam₀
  have houter : (∑ lam ∈ indexFiber I Λ mu, ∑ nu ∈ indexFiber I Λ mu,
      (c lam * c nu) * (Pprod lam * Pprod nu)) + gap ≤
      ∑ lam ∈ indexFiber I Λ mu, ∑ nu ∈ indexFiber I Λ mu,
        partialEvalC1 I x * (|c lam| * |c nu|) := by
    calc
      (∑ lam ∈ indexFiber I Λ mu, ∑ nu ∈ indexFiber I Λ mu,
            (c lam * c nu) * (Pprod lam * Pprod nu)) + gap
        = ((∑ nu ∈ indexFiber I Λ mu, (c lam₀ * c nu) * (Pprod lam₀ * Pprod nu)) + gap) +
            ∑ lam ∈ (indexFiber I Λ mu).erase lam₀, ∑ nu ∈ indexFiber I Λ mu,
              (c lam * c nu) * (Pprod lam * Pprod nu) := by
          rw [← Finset.add_sum_erase _ _ hlam₀]; ring
      _ ≤ (∑ nu ∈ indexFiber I Λ mu, partialEvalC1 I x * (|c lam₀| * |c nu|)) +
            ∑ lam ∈ (indexFiber I Λ mu).erase lam₀, ∑ nu ∈ indexFiber I Λ mu,
              partialEvalC1 I x * (|c lam| * |c nu|) :=
          add_le_add hinner (Finset.sum_le_sum fun lam hlam ↦
            Finset.sum_le_sum fun nu hnu ↦ hterm lam (Finset.mem_of_mem_erase hlam) nu hnu)
      _ = ∑ lam ∈ indexFiber I Λ mu, ∑ nu ∈ indexFiber I Λ mu,
            partialEvalC1 I x * (|c lam| * |c nu|) :=
          Finset.add_sum_erase (indexFiber I Λ mu)
            (fun lam ↦ ∑ nu ∈ indexFiber I Λ mu, partialEvalC1 I x * (|c lam| * |c nu|)) hlam₀
  rw [hsq]
  simpa only [← Finset.mul_sum] using houter

private lemma partialEvalCoeffFin_sq_le {d : ℕ} (I : Finset (Fin d)) (Λ : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) {x : {i : Fin d // i ∈ I} → ℝ} (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1)
    (mu : {i : Fin d // i ∉ I} → ℕ) :
    (partialEvalCoeffFin I Λ c x mu) ^ 2 ≤
      partialEvalC1 I x *
        ∑ lam ∈ indexFiber I Λ mu, ∑ nu ∈ indexFiber I Λ mu, |c lam| * |c nu| := by
  by_cases hne : (indexFiber I Λ mu).Nonempty
  · obtain ⟨lam₀, hlam₀⟩ := hne
    have hP_le : (∏ i : {i : Fin d // i ∈ I},
        Polynomial.shiftedLegendreOrthonormal (lam₀ i.1) (x i)) ^ 2 ≤ partialEvalC1 I x := by
      have hprod := abs_prod_shiftedLegendreOrthonormal_le I hx lam₀ lam₀
      rw [sq, ← Finset.prod_mul_distrib]
      exact (le_abs_self _).trans hprod
    have hgap_nn : 0 ≤ (c lam₀) ^ 2 * (partialEvalC1 I x - (∏ i : {i : Fin d // i ∈ I},
        Polynomial.shiftedLegendreOrthonormal (lam₀ i.1) (x i)) ^ 2) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hP_le)
    exact (le_add_of_nonneg_right hgap_nn).trans
      (partialEvalCoeffFin_sq_add_gap_le I Λ c hx mu hlam₀)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [partialEvalCoeffFin, hne]

private lemma fiberwise_diag_offdiag_fin {d : ℕ} (I : Finset (Fin d)) (Λ : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) :
    (∑ mu ∈ reducedIndexSet I Λ, ∑ lam ∈ indexFiber I Λ mu, ∑ nu ∈ indexFiber I Λ mu,
        |c lam| * |c nu|) =
      partialEvalC2Fin I Λ c + ∑ lam ∈ Λ, (c lam) ^ 2 := by
  have hmaps : ∀ lam ∈ Λ, restrictCompl I lam ∈ reducedIndexSet I Λ := fun lam hlam ↦
    mem_reducedIndexSet_iff.mpr ⟨lam, hlam, rfl⟩
  have hsplit : ∀ mu ∈ reducedIndexSet I Λ,
      ∑ lam ∈ indexFiber I Λ mu, ∑ nu ∈ indexFiber I Λ mu, |c lam| * |c nu| =
        (∑ lam ∈ indexFiber I Λ mu, (c lam) ^ 2) +
          ∑ lam ∈ indexFiber I Λ mu, ∑ nu ∈ (indexFiber I Λ mu).erase lam, |c lam| * |c nu| := by
    intro mu _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun lam hlam ↦ ?_
    rw [← Finset.add_sum_erase (indexFiber I Λ mu) (fun nu ↦ |c lam| * |c nu|) hlam,
      ← sq_abs (c lam), sq]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← partialEvalC2Fin_def]
  have hdiag : ∑ mu ∈ reducedIndexSet I Λ, ∑ lam ∈ indexFiber I Λ mu, (c lam) ^ 2 =
      ∑ lam ∈ Λ, (c lam) ^ 2 := by
    simp_rw [indexFiber_def]
    exact Finset.sum_fiberwise_of_maps_to hmaps (fun lam ↦ (c lam) ^ 2)
  rw [hdiag, add_comm]

private lemma partialEval_sq_add_gap_le_fin {d : ℕ} (I : Finset (Fin d))
    (Λ : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ) {x : {i : Fin d // i ∈ I} → ℝ}
    (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) {lam₀ : Fin d → ℕ} (hlam₀ : lam₀ ∈ Λ) :
    (l2Norm (partialEval I (orthoSurrogateEval Λ tensorLegendreBasis c) x)
        (complCubeMeasure d I)) ^ 2 +
        (c lam₀) ^ 2 * (partialEvalC1 I x -
          (∏ i : {i : Fin d // i ∈ I},
            Polynomial.shiftedLegendreOrthonormal (lam₀ i.1) (x i)) ^ 2) ≤
      partialEvalC1 I x * (partialEvalC2Fin I Λ c +
        (l2Norm (orthoSurrogateEval Λ tensorLegendreBasis c) (unitCubeMeasure d)) ^ 2) := by
  have hmu₀ : restrictCompl I lam₀ ∈ reducedIndexSet I Λ :=
    mem_reducedIndexSet_iff.mpr ⟨lam₀, hlam₀, rfl⟩
  have hlam₀_fib : lam₀ ∈ indexFiber I Λ (restrictCompl I lam₀) :=
    mem_indexFiber_iff.mpr ⟨hlam₀, rfl⟩
  rw [l2Norm_partialEval_orthoSurrogateEval_sq, l2Norm_orthoSurrogateEval_tensorLegendreBasis_sq,
    ← fiberwise_diag_offdiag_fin, Finset.mul_sum]
  calc
    (∑ mu ∈ reducedIndexSet I Λ, (partialEvalCoeffFin I Λ c x mu) ^ 2) +
        (c lam₀) ^ 2 * (partialEvalC1 I x -
          (∏ i : {i : Fin d // i ∈ I},
            Polynomial.shiftedLegendreOrthonormal (lam₀ i.1) (x i)) ^ 2)
      = ((partialEvalCoeffFin I Λ c x (restrictCompl I lam₀)) ^ 2 +
          (c lam₀) ^ 2 * (partialEvalC1 I x -
            (∏ i : {i : Fin d // i ∈ I},
              Polynomial.shiftedLegendreOrthonormal (lam₀ i.1) (x i)) ^ 2)) +
          ∑ mu ∈ (reducedIndexSet I Λ).erase (restrictCompl I lam₀),
            (partialEvalCoeffFin I Λ c x mu) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ hmu₀]; ring
    _ ≤ (partialEvalC1 I x * ∑ lam ∈ indexFiber I Λ (restrictCompl I lam₀),
            ∑ nu ∈ indexFiber I Λ (restrictCompl I lam₀), |c lam| * |c nu|) +
          ∑ mu ∈ (reducedIndexSet I Λ).erase (restrictCompl I lam₀),
            partialEvalC1 I x * ∑ lam ∈ indexFiber I Λ mu,
              ∑ nu ∈ indexFiber I Λ mu, |c lam| * |c nu| :=
        add_le_add (partialEvalCoeffFin_sq_add_gap_le I Λ c hx _ hlam₀_fib)
          (Finset.sum_le_sum fun mu _ ↦ partialEvalCoeffFin_sq_le I Λ c hx mu)
    _ = ∑ mu ∈ reducedIndexSet I Λ, partialEvalC1 I x *
          ∑ lam ∈ indexFiber I Λ mu, ∑ nu ∈ indexFiber I Λ mu, |c lam| * |c nu| :=
        Finset.add_sum_erase (reducedIndexSet I Λ)
          (fun mu ↦ partialEvalC1 I x *
            ∑ lam ∈ indexFiber I Λ mu, ∑ nu ∈ indexFiber I Λ mu, |c lam| * |c nu|) hmu₀

/-- Finite-`Λ` partial evaluation bound (`≤` for all `I`, `x ∈ (0, 1)^{|I|}`, and `c`). -/
theorem l2Norm_partialEval_sq_le_fin {d : ℕ} (I : Finset (Fin d)) (Λ : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) {x : {i : Fin d // i ∈ I} → ℝ} (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) :
    (l2Norm (partialEval I (orthoSurrogateEval Λ tensorLegendreBasis c) x)
      (complCubeMeasure d I)) ^ 2 ≤
      partialEvalC1 I x * (partialEvalC2Fin I Λ c +
        (l2Norm (orthoSurrogateEval Λ tensorLegendreBasis c) (unitCubeMeasure d)) ^ 2) := by
  rw [l2Norm_partialEval_orthoSurrogateEval_sq, l2Norm_orthoSurrogateEval_tensorLegendreBasis_sq,
    ← fiberwise_diag_offdiag_fin, Finset.mul_sum]
  exact Finset.sum_le_sum fun mu _ ↦ partialEvalCoeffFin_sq_le I Λ c hx mu

/-- Strict finite-`Λ` partial evaluation bound when `I.Nonempty` and some `lam ∈ Λ` has
`c lam ≠ 0`. -/
theorem l2Norm_partialEval_sq_lt_fin {d : ℕ} {I : Finset (Fin d)} (hI : I.Nonempty)
    (Λ : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ) {x : {i : Fin d // i ∈ I} → ℝ}
    (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (hnonzero : ∃ lam ∈ Λ, c lam ≠ 0) :
    (l2Norm (partialEval I (orthoSurrogateEval Λ tensorLegendreBasis c) x)
      (complCubeMeasure d I)) ^ 2 <
      partialEvalC1 I x * (partialEvalC2Fin I Λ c +
        (l2Norm (orthoSurrogateEval Λ tensorLegendreBasis c) (unitCubeMeasure d)) ^ 2) := by
  obtain ⟨lam₀, hlam₀, hc₀⟩ := hnonzero
  have hle := partialEval_sq_add_gap_le_fin I Λ c hx hlam₀
  have hP_lt : (∏ i : {i : Fin d // i ∈ I},
      Polynomial.shiftedLegendreOrthonormal (lam₀ i.1) (x i)) ^ 2 < partialEvalC1 I x := by
    have hprod := abs_prod_shiftedLegendreOrthonormal_lt hI hx lam₀ lam₀
    rw [sq, ← Finset.prod_mul_distrib]
    exact (le_abs_self _).trans_lt hprod
  have hgap_pos : 0 < (c lam₀) ^ 2 * (partialEvalC1 I x - (∏ i : {i : Fin d // i ∈ I},
      Polynomial.shiftedLegendreOrthonormal (lam₀ i.1) (x i)) ^ 2) :=
    mul_pos (sq_pos_of_ne_zero hc₀) (sub_pos.mpr hP_lt)
  linarith

private lemma fiberwise_abs_sq_le_sup_card {d : ℕ} (I : Finset (Fin d)) (Λ : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) :
    partialEvalC2Fin I Λ c + (l2Norm (orthoSurrogateEval Λ tensorLegendreBasis c)
        (unitCubeMeasure d)) ^ 2 ≤
      ((reducedIndexSet I Λ).sup fun mu ↦ (indexFiber I Λ mu).card : ℕ) *
        (l2Norm (orthoSurrogateEval Λ tensorLegendreBasis c) (unitCubeMeasure d)) ^ 2 := by
  have hmaps : ∀ lam ∈ Λ, restrictCompl I lam ∈ reducedIndexSet I Λ := fun lam hlam ↦
    mem_reducedIndexSet_iff.mpr ⟨lam, hlam, rfl⟩
  have hcs (mu : {i : Fin d // i ∉ I} → ℕ) (hmu : mu ∈ reducedIndexSet I Λ) :
      (∑ lam ∈ indexFiber I Λ mu, |c lam|) ^ 2 ≤
        (((reducedIndexSet I Λ).sup fun nu ↦ (indexFiber I Λ nu).card : ℕ) : ℝ) *
          ∑ lam ∈ indexFiber I Λ mu, (c lam) ^ 2 := by
    have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq (indexFiber I Λ mu) (fun _ ↦ (1 : ℝ))
      (fun lam ↦ |c lam|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs_raw
    have hcard : ((indexFiber I Λ mu).card : ℝ) ≤
        (((reducedIndexSet I Λ).sup fun nu ↦ (indexFiber I Λ nu).card : ℕ) : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun nu ↦ (indexFiber I Λ nu).card) hmu
    exact hcs_raw.trans
      (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hfib_sum : ∑ mu ∈ reducedIndexSet I Λ,
      ∑ lam ∈ indexFiber I Λ mu, ∑ nu ∈ indexFiber I Λ mu, |c lam| * |c nu| =
      ∑ mu ∈ reducedIndexSet I Λ, (∑ lam ∈ indexFiber I Λ mu, |c lam|) ^ 2 := by
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [Finset.mul_sum]
  rw [l2Norm_orthoSurrogateEval_tensorLegendreBasis_sq, ← fiberwise_diag_offdiag_fin, hfib_sum]
  calc
    ∑ mu ∈ reducedIndexSet I Λ, (∑ lam ∈ indexFiber I Λ mu, |c lam|) ^ 2
      ≤ ∑ mu ∈ reducedIndexSet I Λ,
          (((reducedIndexSet I Λ).sup fun nu ↦ (indexFiber I Λ nu).card : ℕ) : ℝ) *
            ∑ lam ∈ indexFiber I Λ mu, (c lam) ^ 2 :=
      Finset.sum_le_sum fun mu hmu ↦ hcs mu hmu
    _ = (((reducedIndexSet I Λ).sup fun nu ↦ (indexFiber I Λ nu).card : ℕ) : ℝ) *
          ∑ mu ∈ reducedIndexSet I Λ, ∑ lam ∈ indexFiber I Λ mu, (c lam) ^ 2 := by
      rw [Finset.mul_sum]
    _ = (((reducedIndexSet I Λ).sup fun nu ↦ (indexFiber I Λ nu).card : ℕ) : ℝ) *
          ∑ lam ∈ Λ, (c lam) ^ 2 := by
      congr 1; simp_rw [indexFiber_def]
      exact Finset.sum_fiberwise_of_maps_to hmaps (fun lam ↦ (c lam) ^ 2)

/-- Cauchy-Schwarz polynomial refinement of the partial evaluation bound removing `C_2` (`≤`). -/
theorem l2Norm_partialEval_sq_le_card_fin {d : ℕ} (I : Finset (Fin d)) (Λ : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) {x : {i : Fin d // i ∈ I} → ℝ} (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) :
    (l2Norm (partialEval I (orthoSurrogateEval Λ tensorLegendreBasis c) x)
      (complCubeMeasure d I)) ^ 2 ≤
      partialEvalC1 I x * ((reducedIndexSet I Λ).sup fun mu ↦ (indexFiber I Λ mu).card : ℕ) *
        (l2Norm (orthoSurrogateEval Λ tensorLegendreBasis c) (unitCubeMeasure d)) ^ 2 := by
  have hmain := l2Norm_partialEval_sq_le_fin I Λ c hx
  have hbound := mul_le_mul_of_nonneg_left (fiberwise_abs_sq_le_sup_card I Λ c)
    (partialEvalC1_pos I hx).le
  exact (hmain.trans hbound).trans_eq (by ring)

/-- Strict Cauchy-Schwarz polynomial refinement when `I.Nonempty` and `∃ lam ∈ Λ, c lam ≠ 0`. -/
theorem l2Norm_partialEval_sq_lt_card_fin {d : ℕ} {I : Finset (Fin d)} (hI : I.Nonempty)
    (Λ : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ) {x : {i : Fin d // i ∈ I} → ℝ}
    (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (hnonzero : ∃ lam ∈ Λ, c lam ≠ 0) :
    (l2Norm (partialEval I (orthoSurrogateEval Λ tensorLegendreBasis c) x)
      (complCubeMeasure d I)) ^ 2 <
      partialEvalC1 I x * ((reducedIndexSet I Λ).sup fun mu ↦ (indexFiber I Λ mu).card : ℕ) *
        (l2Norm (orthoSurrogateEval Λ tensorLegendreBasis c) (unitCubeMeasure d)) ^ 2 := by
  have hmain := l2Norm_partialEval_sq_lt_fin hI Λ c hx hnonzero
  have hbound := mul_le_mul_of_nonneg_left (fiberwise_abs_sq_le_sup_card I Λ c)
    (partialEvalC1_pos I hx).le
  exact (hmain.trans_le hbound).trans_eq (by ring)

/-! ### Infinite-Series Partial Evaluation Bounds (`ℓ¹`-Repaired) -/

private lemma partialEvalC2_summable {d : ℕ} (I : Finset (Fin d)) (Λ : Set (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) (hc : Summable fun lam : Λ ↦ |c lam.1|) :
    (∀ mu : reducedIndexSetInf I Λ, ∀ lam : indexFiberInf I Λ mu.1,
      Summable fun nu : {nu : Fin d → ℕ // nu ∈ indexFiberInf I Λ mu.1 ∧ nu ≠ lam.1} ↦
        |c lam.1| * |c nu.1|) ∧
      (∀ mu : reducedIndexSetInf I Λ,
        Summable fun lam : indexFiberInf I Λ mu.1 ↦
          ∑' nu : {nu : Fin d → ℕ // nu ∈ indexFiberInf I Λ mu.1 ∧ nu ≠ lam.1},
            |c lam.1| * |c nu.1|) ∧
      Summable fun mu : reducedIndexSetInf I Λ ↦
        ∑' lam : indexFiberInf I Λ mu.1,
          ∑' nu : {nu : Fin d → ℕ // nu ∈ indexFiberInf I Λ mu.1 ∧ nu ≠ lam.1},
            |c lam.1| * |c nu.1| := by
  let g : Λ → reducedIndexSetInf I Λ := fun lam ↦
    ⟨restrictCompl I lam.1, mem_reducedIndexSetInf_iff.mpr ⟨lam.1, lam.2, rfl⟩⟩
  have hpart := (summable_partition (f := fun lam : Λ ↦ |c lam.1|) (fun _ ↦ abs_nonneg _)
    (s := fun mu : reducedIndexSetInf I Λ ↦ {lam : Λ | g lam = mu})
    fun lam ↦ ⟨g lam, rfl, fun _ h ↦ h.symm⟩).mp hc
  let hfib_equiv (mu : reducedIndexSetInf I Λ) :
      {lam : Λ | g lam = mu} ≃ indexFiberInf I Λ mu.1 :=
    { toFun := fun lam ↦ ⟨lam.1.1, mem_indexFiberInf_iff.mpr
        ⟨lam.1.2, congr_arg Subtype.val lam.2⟩⟩
      invFun := fun lam ↦ ⟨⟨lam.1, (mem_indexFiberInf_iff.mp lam.2).1⟩,
        Subtype.ext (mem_indexFiberInf_iff.mp lam.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfib_sum (mu : reducedIndexSetInf I Λ) :
      Summable fun lam : indexFiberInf I Λ mu.1 ↦ |c lam.1| := by
    have h1 : Summable ((fun lam : indexFiberInf I Λ mu.1 ↦ |c lam.1|) ∘ hfib_equiv mu) :=
      hpart.1 mu
    exact (hfib_equiv mu).summable_iff.mp h1
  have houter_sum : Summable fun mu : reducedIndexSetInf I Λ ↦
      ∑' lam : indexFiberInf I Λ mu.1, |c lam.1| := by
    have hfn : (fun mu : reducedIndexSetInf I Λ ↦ ∑' lam : indexFiberInf I Λ mu.1, |c lam.1|) =
        fun mu ↦ ∑' lam : {lam : Λ | g lam = mu}, |c lam.1.1| := by
      ext mu
      exact ((hfib_equiv mu).tsum_eq fun lam : indexFiberInf I Λ mu.1 ↦ |c lam.1|).symm
    rw [hfn]; exact hpart.2
  have hnu_sum (mu : reducedIndexSetInf I Λ) (lam : indexFiberInf I Λ mu.1) :
      Summable fun nu : {nu : Fin d → ℕ // nu ∈ indexFiberInf I Λ mu.1 ∧ nu ≠ lam.1} ↦
        |c lam.1| * |c nu.1| := by
    have hinj : Function.Injective
        (fun nu : {nu : Fin d → ℕ // nu ∈ indexFiberInf I Λ mu.1 ∧ nu ≠ lam.1} ↦
          (⟨nu.1, (mem_indexFiberInf_iff.mp nu.2.1).1⟩ : Λ)) :=
      fun _ _ hab ↦ Subtype.ext (by simpa using congr_arg Subtype.val hab)
    exact (hc.comp_injective hinj).mul_left |c lam.1|
  have hlam_bound (mu : reducedIndexSetInf I Λ) (lam : indexFiberInf I Λ mu.1) :
      ∑' nu : {nu : Fin d → ℕ // nu ∈ indexFiberInf I Λ mu.1 ∧ nu ≠ lam.1},
          |c lam.1| * |c nu.1| ≤
        |c lam.1| * ∑' nu : Λ, |c nu.1| := by
    have hinj : Function.Injective
        (fun nu : {nu : Fin d → ℕ // nu ∈ indexFiberInf I Λ mu.1 ∧ nu ≠ lam.1} ↦
          (⟨nu.1, (mem_indexFiberInf_iff.mp nu.2.1).1⟩ : Λ)) :=
      fun _ _ hab ↦ Subtype.ext (by simpa using congr_arg Subtype.val hab)
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (hc.comp_injective hinj).tsum_le_tsum_of_inj _ hinj (fun _ _ ↦ abs_nonneg _)
      (fun _ ↦ le_rfl) hc
  have hlam_sum (mu : reducedIndexSetInf I Λ) :
      Summable fun lam : indexFiberInf I Λ mu.1 ↦
        ∑' nu : {nu : Fin d → ℕ // nu ∈ indexFiberInf I Λ mu.1 ∧ nu ≠ lam.1},
          |c lam.1| * |c nu.1| :=
    .of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (hlam_bound mu) ((hfib_sum mu).mul_right _)
  have hmu_bound (mu : reducedIndexSetInf I Λ) :
      (∑' lam : indexFiberInf I Λ mu.1,
          ∑' nu : {nu : Fin d → ℕ // nu ∈ indexFiberInf I Λ mu.1 ∧ nu ≠ lam.1},
            |c lam.1| * |c nu.1|) ≤
        (∑' lam : indexFiberInf I Λ mu.1, |c lam.1|) * ∑' nu : Λ, |c nu.1| := by
    rw [← tsum_mul_right]
    exact (hlam_sum mu).tsum_le_tsum (hlam_bound mu) ((hfib_sum mu).mul_right _)
  refine ⟨hnu_sum, hlam_sum, .of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    hmu_bound (houter_sum.mul_right _)⟩

private lemma partialEvalC2Fin_le_partialEvalC2 {d : ℕ} (I : Finset (Fin d))
    (Λ : Set (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ) (hc : Summable fun lam : Λ ↦ |c lam.1|)
    (F : Finset Λ) :
    partialEvalC2Fin I (F.image Subtype.val) c ≤ partialEvalC2 I Λ c := by
  classical
  have hsum := partialEvalC2_summable I Λ c hc
  set SF : Finset (Fin d → ℕ) := F.image Subtype.val
  have hSF_sub : ∀ lam ∈ SF, lam ∈ Λ := by
    intro lam hlam; rcases Finset.mem_image.mp hlam with ⟨u, _, rfl⟩; exact u.2
  rw [partialEvalC2Fin_def, partialEvalC2_def]
  let fM (mu : reducedIndexSet I SF) : reducedIndexSetInf I Λ :=
    ⟨mu.1, by
      rcases mem_reducedIndexSet_iff.mp mu.2 with ⟨lam, hlam, hmu⟩
      exact hmu ▸ mem_reducedIndexSetInf_iff.mpr ⟨lam, hSF_sub lam hlam, rfl⟩⟩
  let embM : reducedIndexSet I SF ↪ reducedIndexSetInf I Λ :=
    ⟨fM, fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : reducedIndexSetInf I Λ → _) h)⟩
  let M_fin : Finset (reducedIndexSetInf I Λ) := (reducedIndexSet I SF).attach.map embM
  have houter_eq : ∑ mu ∈ reducedIndexSet I SF, ∑ lam ∈ indexFiber I SF mu,
        ∑ nu ∈ (indexFiber I SF mu).erase lam, |c lam| * |c nu| =
      ∑ mu ∈ M_fin, ∑ lam ∈ indexFiber I SF mu.1,
        ∑ nu ∈ (indexFiber I SF mu.1).erase lam, |c lam| * |c nu| := by
    rw [Finset.sum_map]
    simp only [embM, fM]
    exact (Finset.sum_attach (reducedIndexSet I SF) fun mu ↦
      ∑ lam ∈ indexFiber I SF mu, ∑ nu ∈ (indexFiber I SF mu).erase lam, |c lam| * |c nu|).symm
  rw [houter_eq]
  refine (Finset.sum_le_sum fun mu _ ↦ ?_).trans
    (hsum.2.2.sum_le_tsum M_fin fun _ _ ↦
      tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
  let fL (lam : indexFiber I SF mu.1) : indexFiberInf I Λ mu.1 :=
    ⟨lam.1, mem_indexFiberInf_iff.mpr
      ⟨hSF_sub lam.1 (mem_indexFiber_iff.mp lam.2).1, (mem_indexFiber_iff.mp lam.2).2⟩⟩
  let embL : indexFiber I SF mu.1 ↪ indexFiberInf I Λ mu.1 :=
    ⟨fL, fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : indexFiberInf I Λ mu.1 → _) h)⟩
  let L_fin : Finset (indexFiberInf I Λ mu.1) := (indexFiber I SF mu.1).attach.map embL
  have hmid_eq : ∑ lam ∈ indexFiber I SF mu.1,
        ∑ nu ∈ (indexFiber I SF mu.1).erase lam, |c lam| * |c nu| =
      ∑ lam ∈ L_fin, ∑ nu ∈ (indexFiber I SF mu.1).erase lam.1, |c lam.1| * |c nu| := by
    rw [Finset.sum_map]
    simp only [embL, fL]
    exact (Finset.sum_attach (indexFiber I SF mu.1) fun lam ↦
      ∑ nu ∈ (indexFiber I SF mu.1).erase lam, |c lam| * |c nu|).symm
  rw [hmid_eq]
  refine (Finset.sum_le_sum fun lam _ ↦ ?_).trans
    ((hsum.2.1 mu).sum_le_tsum L_fin fun _ _ ↦
      tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
  let fN (nu : (indexFiber I SF mu.1).erase lam.1) :
      {nu : Fin d → ℕ // nu ∈ indexFiberInf I Λ mu.1 ∧ nu ≠ lam.1} :=
    ⟨nu.1, mem_indexFiberInf_iff.mpr ⟨hSF_sub nu.1 (mem_indexFiber_iff.mp
        (Finset.mem_of_mem_erase nu.2)).1,
        (mem_indexFiber_iff.mp (Finset.mem_of_mem_erase nu.2)).2⟩,
      Finset.ne_of_mem_erase nu.2⟩
  let embN : ((indexFiber I SF mu.1).erase lam.1) ↪
      {nu : Fin d → ℕ // nu ∈ indexFiberInf I Λ mu.1 ∧ nu ≠ lam.1} :=
    ⟨fN, fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val :
      {nu : Fin d → ℕ // nu ∈ indexFiberInf I Λ mu.1 ∧ nu ≠ lam.1} → _) h)⟩
  let N_fin : Finset {nu : Fin d → ℕ // nu ∈ indexFiberInf I Λ mu.1 ∧ nu ≠ lam.1} :=
    ((indexFiber I SF mu.1).erase lam.1).attach.map embN
  have hinn_eq : ∑ nu ∈ (indexFiber I SF mu.1).erase lam.1, |c lam.1| * |c nu| =
      ∑ nu ∈ N_fin, |c lam.1| * |c nu.1| := by
    rw [Finset.sum_map]
    simp only [embN, fN]
    exact (Finset.sum_attach ((indexFiber I SF mu.1).erase lam.1) fun nu ↦
      |c lam.1| * |c nu|).symm
  rw [hinn_eq]
  exact (hsum.1 mu lam).sum_le_tsum N_fin fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)

private lemma ae_mem_Ioo_unitInterval :
    ∀ᵐ t : ℝ ∂((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 := by
  have hnull (a : ℝ) : ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) {a} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le
  have hIcc : ∀ᵐ t : ℝ ∂((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)), t ∈ Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hne0 : ∀ᵐ t : ℝ ∂((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)), t ≠ 0 := by
    rw [ae_iff]; simp [hnull 0]
  have hne1 : ∀ᵐ t : ℝ ∂((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)), t ≠ 1 := by
    rw [ae_iff]; simp [hnull 1]
  filter_upwards [hIcc, hne0, hne1] with t ht h0 h1
  exact ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩

private lemma ae_mem_Ioo_unitCube {d : ℕ} :
    ∀ᵐ w : Fin d → ℝ ∂unitCubeMeasure d, ∀ i : Fin d, w i ∈ Ioo (0 : ℝ) 1 := by
  rw [unitCubeMeasure_def, eventually_all]
  exact fun _ ↦ Measure.tendsto_eval_ae_ae.eventually ae_mem_Ioo_unitInterval

private lemma ae_mem_Ioo_complCube {d : ℕ} (I : Finset (Fin d)) :
    ∀ᵐ y : {i : Fin d // i ∉ I} → ℝ ∂complCubeMeasure d I, ∀ j, y j ∈ Ioo (0 : ℝ) 1 := by
  rw [complCubeMeasure_def, eventually_all]
  exact fun _ ↦ Measure.tendsto_eval_ae_ae.eventually ae_mem_Ioo_unitInterval

private lemma abs_tensorLegendreBasis_le {d : ℕ} {w : Fin d → ℝ}
    (hw : ∀ i, w i ∈ Ioo (0 : ℝ) 1) (lam : Fin d → ℕ) :
    |tensorLegendreBasis lam w| ≤
      ∏ i : Fin d, (2 / Real.pi * (1 / Real.sqrt (w i * (1 - w i)))) ^ (1 / 2 : ℝ) := by
  rw [tensorLegendreBasis_apply, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
    (Polynomial.abs_shiftedLegendreOrthonormal_lt (lam i) (hw i)).le

private lemma partialEvalC1_sqrt_bound {d : ℕ} (I : Finset (Fin d))
    {x : {i : Fin d // i ∈ I} → ℝ} (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (lam : Fin d → ℕ) :
    |∏ i : {i : Fin d // i ∈ I}, Polynomial.shiftedLegendreOrthonormal (lam i.1) (x i)| ≤
      Real.sqrt (partialEvalC1 I x) := by
  have heq : (∏ i : {i : Fin d // i ∈ I},
      Polynomial.shiftedLegendreOrthonormal (lam i.1) (x i)) ^ 2 =
      ∏ i : {i : Fin d // i ∈ I},
        Polynomial.shiftedLegendreOrthonormal (lam i.1) (x i) *
          Polynomial.shiftedLegendreOrthonormal (lam i.1) (x i) := by
    rw [sq, ← Finset.prod_mul_distrib]
  have hsq :
      |∏ i : {i : Fin d // i ∈ I}, Polynomial.shiftedLegendreOrthonormal (lam i.1) (x i)| ^ 2 ≤
        partialEvalC1 I x := by
    rw [sq_abs, heq]
    exact (le_abs_self _).trans (abs_prod_shiftedLegendreOrthonormal_le I hx lam lam)
  rw [← Real.sqrt_sq (abs_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

private lemma coeFn_sum_smul_toLp {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (c : ι → ℝ) (φ : ι → α → ℝ) (hφ : ∀ i, MemLp (φ i) 2 μ) :
    ⇑(∑ i ∈ s, c i • (hφ i).toLp (φ i)) =ᵐ[μ] fun w ↦ ∑ i ∈ s, c i * φ i w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Lp.coeFn_zero ℝ 2 μ).trans (Eventually.of_forall fun _ ↦ rfl)
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    refine (Lp.coeFn_add _ _).trans ?_
    have hsm : ⇑(c a • (hφ a).toLp (φ a)) =ᵐ[μ] fun w ↦ c a * φ a w := by
      refine (Lp.coeFn_smul (c a) _).trans ?_
      filter_upwards [(hφ a).coeFn_toLp] with w hw
      simp only [Pi.smul_apply, smul_eq_mul, hw]
    filter_upwards [hsm, ih] with w h1 h2
    simp only [Pi.add_apply, h1, h2, Finset.sum_insert hat]

private lemma tendsto_l2Norm_sq_of_exhaustion {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : ℕ → Finset ι) (hs_cov : Tendsto s atTop atTop)
    (coeff : ι → ℝ) (φ : ι → α → ℝ) (hφ : ∀ i, MemLp (φ i) 2 μ)
    (hsum_norm : Summable fun i ↦ ‖coeff i • (hφ i).toLp (φ i)‖)
    {g : α → ℝ}
    (hpt_ae : ∀ᵐ w ∂μ, Tendsto (fun n ↦ ∑ i ∈ s n, coeff i * φ i w) atTop (𝓝 (g w))) :
    Tendsto (fun n ↦ (l2Norm (fun w ↦ ∑ i ∈ s n, coeff i * φ i w) μ) ^ 2) atTop
      (𝓝 ((l2Norm g μ) ^ 2)) := by
  let T : ι → Lp ℝ 2 μ := fun i ↦ coeff i • (hφ i).toLp (φ i)
  have hT_sum : Summable T := Summable.of_norm hsum_norm
  let F : Lp ℝ 2 μ := ∑' i : ι, T i
  have hT_lim : Tendsto (fun n ↦ ∑ i ∈ s n, T i) atTop (𝓝 F) :=
    hT_sum.hasSum.comp hs_cov
  have hmeas : TendstoInMeasure μ (fun n w ↦ ∑ i ∈ s n, coeff i * φ i w) atTop ⇑F :=
    (tendstoInMeasure_of_tendsto_Lp hT_lim).congr_left fun n ↦
      coeFn_sum_smul_toLp (s n) coeff φ hφ
  obtain ⟨ns, hns, hae_F⟩ := hmeas.exists_seq_tendsto_ae
  have hFg_ae : (⇑F : α → ℝ) =ᵐ[μ] g := by
    filter_upwards [hae_F, hpt_ae] with w hwF hwg
    exact tendsto_nhds_unique hwF (hwg.comp hns.tendsto_atTop)
  have hg_mem : MemLp g 2 μ := (Lp.memLp F).ae_eq hFg_ae
  have hF_eq : F = hg_mem.toLp g := Lp.ext (hFg_ae.trans hg_mem.coeFn_toLp.symm)
  have hnorm_lim : Tendsto (fun n ↦ ‖∑ i ∈ s n, T i‖ ^ 2) atTop (𝓝 (‖F‖ ^ 2)) :=
    (hT_lim.norm).pow 2
  have hlhs (n : ℕ) : ‖∑ i ∈ s n, T i‖ = l2Norm (fun w ↦ ∑ i ∈ s n, coeff i * φ i w) μ := by
    have hn_mem : MemLp (fun w ↦ ∑ i ∈ s n, coeff i * φ i w) 2 μ :=
      (Lp.memLp (∑ i ∈ s n, T i)).ae_eq (coeFn_sum_smul_toLp (s n) coeff φ hφ)
    rw [Lp.ext (coeFn_sum_smul_toLp (s n) coeff φ hφ |>.trans hn_mem.coeFn_toLp.symm),
      norm_toLp_eq_l2Norm]
  have hrhs : ‖F‖ = l2Norm g μ := by rw [hF_eq, norm_toLp_eq_l2Norm]
  simpa only [hlhs, hrhs] using hnorm_lim

private lemma exists_finset_exhaustion {ι : Type*} [Countable ι] :
    ∃ s : ℕ → Finset ι, Monotone s ∧ Tendsto s atTop atTop ∧ ∀ a : ι, ∃ n, a ∈ s n := by
  classical
  let e : Encodable ι := Encodable.ofCountable ι
  let s : ℕ → Finset ι := fun n ↦
    (Finset.range n).biUnion fun k ↦ (@Encodable.decode₂ ι e k).toFinset
  have hmono : Monotone s := fun _ _ hmn ↦
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono hmn)
  have hcov : ∀ a : ι, ∃ n, a ∈ s n := fun a ↦
    ⟨@Encodable.encode ι e a + 1, Finset.mem_biUnion.mpr ⟨@Encodable.encode ι e a,
      Finset.mem_range.mpr (Nat.lt_succ_self _), by
        simp [@Encodable.decode₂_encode ι e a]⟩⟩
  exact ⟨s, hmono, Filter.tendsto_atTop_finset_of_monotone hmono hcov, hcov⟩

private lemma partialEval_inf_sq_add_gap_le {d : ℕ} (I : Finset (Fin d)) (Λ : Set (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) (hc : Summable fun lam : Λ ↦ |c lam.1|)
    {x : {i : Fin d // i ∈ I} → ℝ} (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1)
    {gap : ℝ} (hgap : ∀ᶠ F : Finset Λ in atTop,
      (l2Norm (partialEval I (orthoSurrogateEval (F.image Subtype.val) tensorLegendreBasis c) x)
        (complCubeMeasure d I)) ^ 2 + gap ≤
        partialEvalC1 I x * (partialEvalC2Fin I (F.image Subtype.val) c +
          (l2Norm (orthoSurrogateEval (F.image Subtype.val) tensorLegendreBasis c)
            (unitCubeMeasure d)) ^ 2)) :
    (l2Norm (partialEval I (fun w ↦ ∑' lam : Λ, c lam.1 * tensorLegendreBasis lam.1 w) x)
        (complCubeMeasure d I)) ^ 2 + gap ≤
      partialEvalC1 I x * (partialEvalC2 I Λ c +
        (l2Norm (fun w ↦ ∑' lam : Λ, c lam.1 * tensorLegendreBasis lam.1 w)
          (unitCubeMeasure d)) ^ 2) := by
  classical
  obtain ⟨s, _, hs_top, _⟩ := exists_finset_exhaustion (ι := Λ)
  let f : (Fin d → ℝ) → ℝ := fun w ↦ ∑' lam : Λ, c lam.1 * tensorLegendreBasis lam.1 w
  have hf_sum_w : ∀ w : Fin d → ℝ, (∀ i, w i ∈ Ioo (0 : ℝ) 1) →
      Summable fun lam : Λ ↦ c lam.1 * tensorLegendreBasis lam.1 w := by
    intro w hw
    let B : ℝ := ∏ i : Fin d, (2 / Real.pi * (1 / Real.sqrt (w i * (1 - w i)))) ^ (1 / 2 : ℝ)
    refine Summable.of_norm_bounded (hc.mul_right B) fun lam ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_tensorLegendreBasis_le hw lam.1) (abs_nonneg _)
  have hf_lim : Tendsto (fun n ↦ (l2Norm (fun w ↦ ∑ lam ∈ s n,
        c lam.1 * tensorLegendreBasis lam.1 w) (unitCubeMeasure d)) ^ 2) atTop
      (𝓝 ((l2Norm f (unitCubeMeasure d)) ^ 2)) := by
    refine tendsto_l2Norm_sq_of_exhaustion s hs_top (fun lam : Λ ↦ c lam.1)
      (fun lam : Λ ↦ tensorLegendreBasis lam.1) (fun lam ↦ memLp_tensorLegendreBasis lam.1) ?_ ?_
    · simp_rw [norm_smul, Real.norm_eq_abs, norm_toLp_tensorLegendreBasis, mul_one]
      exact hc
    · filter_upwards [ae_mem_Ioo_unitCube] with w hw
      exact (hf_sum_w w hw).hasSum.comp hs_top
  let coeffI (lam : Λ) : ℝ :=
    c lam.1 * ∏ i : {i : Fin d // i ∈ I}, Polynomial.shiftedLegendreOrthonormal (lam.1 i.1) (x i)
  let φI (lam : Λ) : ({i : Fin d // i ∉ I} → ℝ) → ℝ :=
    complTensorBasis I (restrictCompl I lam.1)
  have hmemI (lam : Λ) : MemLp (φI lam) 2 (complCubeMeasure d I) :=
    memLp_complTensorLegendreBasis I (restrictCompl I lam.1)
  have hφI_norm (lam : Λ) : ‖(hmemI lam).toLp (φI lam)‖ = 1 :=
    norm_toLp_complTensorLegendreBasis I (restrictCompl I lam.1)
  have hpe_sum_norm : Summable fun lam : Λ ↦ ‖coeffI lam • (hmemI lam).toLp (φI lam)‖ := by
    refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun lam ↦ ?_)
      (hc.mul_right (Real.sqrt (partialEvalC1 I x)))
    rw [norm_smul, Real.norm_eq_abs, hφI_norm, mul_one]
    dsimp only [coeffI]; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (partialEvalC1_sqrt_bound I hx lam.1) (abs_nonneg _)
  have hpe_term_eq (lam : Λ) (y : {i : Fin d // i ∉ I} → ℝ) :
      coeffI lam * φI lam y = c lam.1 * tensorLegendreBasis lam.1 (spliceCoords I x y) := by
    dsimp only [coeffI, φI, complTensorBasis]
    rw [tensorLegendreBasis_spliceCoords, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun j _ ↦ by rw [restrictCompl_apply]
  have hpe_pt : ∀ᵐ y ∂complCubeMeasure d I,
      Tendsto (fun n ↦ ∑ lam ∈ s n, coeffI lam * φI lam y) atTop (𝓝 (partialEval I f x y)) := by
    filter_upwards [ae_mem_Ioo_complCube I] with y hy
    have hw_splice : ∀ i : Fin d, spliceCoords I x y i ∈ Ioo (0 : ℝ) 1 := by
      intro i; by_cases hi : i ∈ I
      · rw [spliceCoords_apply_of_mem I x y hi]; exact hx ⟨i, hi⟩
      · rw [spliceCoords_apply_of_notMem I x y hi]; exact hy ⟨i, hi⟩
    have hsum_y : Tendsto (fun n ↦ ∑ lam ∈ s n,
        c lam.1 * tensorLegendreBasis lam.1 (spliceCoords I x y)) atTop
        (𝓝 (f (spliceCoords I x y))) :=
      (hf_sum_w (spliceCoords I x y) hw_splice).hasSum.comp hs_top
    rw [partialEval_apply]
    simp_rw [hpe_term_eq]
    exact hsum_y
  have hpe_lim : Tendsto (fun n ↦ (l2Norm (fun y ↦ ∑ lam ∈ s n, coeffI lam * φI lam y)
        (complCubeMeasure d I)) ^ 2) atTop (𝓝 ((l2Norm (partialEval I f x)
        (complCubeMeasure d I)) ^ 2)) :=
    tendsto_l2Norm_sq_of_exhaustion s hs_top coeffI φI hmemI hpe_sum_norm hpe_pt
  have hfn_cube (n : ℕ) :
      orthoSurrogateEval ((s n).image Subtype.val) tensorLegendreBasis c =
        fun w ↦ ∑ lam ∈ s n, c lam.1 * tensorLegendreBasis lam.1 w := by
    ext w
    rw [orthoSurrogateEval_apply, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
  have hfn_pe (n : ℕ) :
      partialEval I (orthoSurrogateEval ((s n).image Subtype.val) tensorLegendreBasis c) x =
        fun y ↦ ∑ lam ∈ s n, coeffI lam * φI lam y := by
    ext y; rw [partialEval_apply, hfn_cube n]
    exact Finset.sum_congr rfl fun lam _ ↦ (hpe_term_eq lam y).symm
  have hev_le : ∀ᶠ n : ℕ in atTop,
      (l2Norm (fun y ↦ ∑ lam ∈ s n, coeffI lam * φI lam y) (complCubeMeasure d I)) ^ 2 + gap ≤
        partialEvalC1 I x * (partialEvalC2 I Λ c + (l2Norm (fun w ↦ ∑ lam ∈ s n,
          c lam.1 * tensorLegendreBasis lam.1 w) (unitCubeMeasure d)) ^ 2) := by
    filter_upwards [hs_top.eventually hgap] with n hn
    rw [hfn_pe n, hfn_cube n] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left
      (add_le_add (partialEvalC2Fin_le_partialEvalC2 I Λ c hc (s n)) le_rfl)
      (partialEvalC1_pos I hx).le)
  exact le_of_tendsto_of_tendsto (hpe_lim.add_const gap)
    (((hf_lim.const_add _).const_mul _)) hev_le

/-- Nonnegativity of the off-diagonal cross-series constant `partialEvalC2 I Λ c`. -/
theorem partialEvalC2_nonneg {d : ℕ} (I : Finset (Fin d)) (Λ : Set (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) : 0 ≤ partialEvalC2 I Λ c := by
  rw [partialEvalC2_def]
  exact tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦
    mul_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Repaired infinite-`Λ` partial evaluation bound (`≤`) under $\ell^1$ summability. -/
theorem l2Norm_partialEval_sq_le_inf {d : ℕ} (I : Finset (Fin d)) (Λ : Set (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) (hc : Summable fun lam : Λ ↦ |c lam.1|)
    {x : {i : Fin d // i ∈ I} → ℝ} (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) :
    (l2Norm (partialEval I (fun w ↦ ∑' lam : Λ, c lam.1 * tensorLegendreBasis lam.1 w) x)
        (complCubeMeasure d I)) ^ 2 ≤
      partialEvalC1 I x * (partialEvalC2 I Λ c +
        (l2Norm (fun w ↦ ∑' lam : Λ, c lam.1 * tensorLegendreBasis lam.1 w)
          (unitCubeMeasure d)) ^ 2) := by
  have hev : ∀ᶠ F : Finset Λ in atTop,
      (l2Norm (partialEval I (orthoSurrogateEval (F.image Subtype.val) tensorLegendreBasis c) x)
        (complCubeMeasure d I)) ^ 2 + 0 ≤
        partialEvalC1 I x * (partialEvalC2Fin I (F.image Subtype.val) c +
          (l2Norm (orthoSurrogateEval (F.image Subtype.val) tensorLegendreBasis c)
            (unitCubeMeasure d)) ^ 2) :=
    Eventually.of_forall fun F ↦ by
      rw [add_zero]; exact l2Norm_partialEval_sq_le_fin I _ c hx
  simpa only [add_zero] using partialEval_inf_sq_add_gap_le I Λ c hc hx hev

/-- Strict repaired infinite-`Λ` partial evaluation bound when `I.Nonempty` and some `lam ∈ Λ`
has `c lam ≠ 0`. -/
theorem l2Norm_partialEval_sq_lt_inf {d : ℕ} {I : Finset (Fin d)} (hI : I.Nonempty)
    (Λ : Set (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ) (hc : Summable fun lam : Λ ↦ |c lam.1|)
    {x : {i : Fin d // i ∈ I} → ℝ} (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1)
    (hnonzero : ∃ lam ∈ Λ, c lam ≠ 0) :
    (l2Norm (partialEval I (fun w ↦ ∑' lam : Λ, c lam.1 * tensorLegendreBasis lam.1 w) x)
        (complCubeMeasure d I)) ^ 2 <
      partialEvalC1 I x * (partialEvalC2 I Λ c +
        (l2Norm (fun w ↦ ∑' lam : Λ, c lam.1 * tensorLegendreBasis lam.1 w)
          (unitCubeMeasure d)) ^ 2) := by
  classical
  obtain ⟨lam₀, hlam₀, hc₀⟩ := hnonzero
  let gap : ℝ := (c lam₀) ^ 2 * (partialEvalC1 I x -
    (∏ i : {i : Fin d // i ∈ I}, Polynomial.shiftedLegendreOrthonormal (lam₀ i.1) (x i)) ^ 2)
  have hP_lt : (∏ i : {i : Fin d // i ∈ I},
      Polynomial.shiftedLegendreOrthonormal (lam₀ i.1) (x i)) ^ 2 < partialEvalC1 I x := by
    have hprod := abs_prod_shiftedLegendreOrthonormal_lt hI hx lam₀ lam₀
    rw [sq, ← Finset.prod_mul_distrib]
    exact (le_abs_self _).trans_lt hprod
  have hgap_pos : 0 < gap := mul_pos (sq_pos_of_ne_zero hc₀) (sub_pos.mpr hP_lt)
  have hev : ∀ᶠ F : Finset Λ in atTop,
      (l2Norm (partialEval I (orthoSurrogateEval (F.image Subtype.val) tensorLegendreBasis c) x)
        (complCubeMeasure d I)) ^ 2 + gap ≤
        partialEvalC1 I x * (partialEvalC2Fin I (F.image Subtype.val) c +
          (l2Norm (orthoSurrogateEval (F.image Subtype.val) tensorLegendreBasis c)
            (unitCubeMeasure d)) ^ 2) := by
    filter_upwards [Filter.eventually_finset_mem_atTop (⟨lam₀, hlam₀⟩ : Λ)] with F hF
    exact partialEval_sq_add_gap_le_fin I _ c hx
      (Finset.mem_image_of_mem Subtype.val hF)
  have hlim := partialEval_inf_sq_add_gap_le I Λ c hc hx hev
  linarith

/-- Existential partial-evaluation bound producing positive constants `C₁, C₂ > 0` for any
$\ell^1$-summable shifted Legendre series with `I.Nonempty` and a nonzero coefficient. -/
theorem exists_partialEval_norm_sq_lt {d : ℕ} {I : Finset (Fin d)} (hI : I.Nonempty)
    (Λ : Set (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ) (hc : Summable fun lam : Λ ↦ |c lam.1|)
    {x : {i : Fin d // i ∈ I} → ℝ} (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1)
    (hnonzero : ∃ lam ∈ Λ, c lam ≠ 0) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      (l2Norm (partialEval I (fun w ↦ ∑' lam : Λ, c lam.1 * tensorLegendreBasis lam.1 w) x)
          (complCubeMeasure d I)) ^ 2 <
        C₁ * (C₂ + (l2Norm (fun w ↦ ∑' lam : Λ, c lam.1 * tensorLegendreBasis lam.1 w)
          (unitCubeMeasure d)) ^ 2) := by
  have hC1 : 0 < partialEvalC1 I x := partialEvalC1_pos I hx
  have hC2_nn : 0 ≤ partialEvalC2 I Λ c := partialEvalC2_nonneg I Λ c
  have hlt := l2Norm_partialEval_sq_lt_inf hI Λ c hc hx hnonzero
  refine ⟨partialEvalC1 I x, hC1, partialEvalC2 I Λ c + 1, by linarith, ?_⟩
  refine hlt.trans (mul_lt_mul_of_pos_left (by linarith) hC1)

end PartialEvalBounds

/-! ### Partial-Evaluation Ratio Corollaries -/

section PartialEvalRatioBounds

/-- Nonnegativity of the partial-evaluation verification ratio `partialEvalRatio`. -/
theorem partialEvalRatio_nonneg {Ω Χ : Type*} [MeasurableSpace Ω] [MeasurableSpace Χ]
    (Q Qhat : Ω × Χ → ℝ) (μ_ω : Measure Ω) (μ_x : Measure Χ)
    (C1 : Χ → ℝ) (C2 : ℝ) (x : Χ) :
    0 ≤ partialEvalRatio Q Qhat μ_ω μ_x C1 C2 x := by
  rw [partialEvalRatio_apply]; exact Real.sqrt_nonneg _

/-- Whenever the slice squared $L^2(\mu_\omega)$ error is strictly bounded by
`C1 x * (C2 + ‖Q - Qhat‖_{L^2(μ)}^2)`, the ratio `partialEvalRatio Q Qhat μ_ω μ_x C1 C2 x` is
strictly less than `1`. -/
theorem partialEvalRatio_lt_one {Ω Χ : Type*} [MeasurableSpace Ω] [MeasurableSpace Χ]
    {Q Qhat : Ω × Χ → ℝ} {μ_ω : Measure Ω} {μ_x : Measure Χ} {C1 : Χ → ℝ} {C2 : ℝ} {x : Χ}
    (hlt : (l2Norm (fun w ↦ Q (w, x) - Qhat (w, x)) μ_ω) ^ 2 <
      C1 x * (C2 + (l2Norm (Q - Qhat) (μ_ω.prod μ_x)) ^ 2)) :
    partialEvalRatio Q Qhat μ_ω μ_x C1 C2 x < 1 := by
  have hfn_sub : Q - Qhat = fun p ↦ Q p - Qhat p := rfl
  rw [hfn_sub] at hlt
  have hden_pos : 0 < C1 x * (C2 + (l2Norm (fun p ↦ Q p - Qhat p) (μ_ω.prod μ_x)) ^ 2) :=
    lt_of_le_of_lt (sq_nonneg _) hlt
  rw [partialEvalRatio_apply, Real.sqrt_lt' one_pos, one_pow, div_lt_one hden_pos]
  exact hlt

end PartialEvalRatioBounds

end Papers.arxiv_2412_08459
