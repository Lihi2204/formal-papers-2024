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

public import Papers.arxiv_2405_09283.CdfBound

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Closed-Form and Recursive CDF Approximations (`arXiv:2405.09283`)

This module formalizes the $N = 2$ closed-form cumulative distribution function (CDF)
approximation, its truncated Gaussian expectation derivation, Mills'-ratio domain bounds,
first and second derivatives, unique inflection point $x_0 < \ln \gamma$, concavity and
non-concavity regimes, conditional Jensen bound, inflection gap monotonicity, and the $N > 2$
recursive approximation and Farley comparison from Sections III.A, III.B, and IV.C of Fredrik
Berggren, *Bounds and Approximations for the Distribution of a Sum of Lognormal Random Variables*
(`arXiv:2405.09283v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.09283».cdf_prodShiftedLogNormalMeasure_two_eq_integral`,
  `Papers.«arxiv-2405.09283».cdf_prodShiftedLogNormalMeasure_two_pow_eq_integral_gaussianQ`,
  `Papers.«arxiv-2405.09283».tendsto_shiftedProdQuotient_atTop`,
  `Papers.«arxiv-2405.09283».convKernelG`,
  `Papers.«arxiv-2405.09283».tendsto_cdf_prodShiftedLogNormal_two_eq_integral_convKernelG`:
  exact $N = 2$ product and sum convolution integrals and $\delta \to \infty$ reduction.
* `Papers.«arxiv-2405.09283».truncNormConst`, `Papers.«arxiv-2405.09283».truncGaussianPDFReal`,
  `Papers.«arxiv-2405.09283».truncGaussianMeasure`, `Papers.«arxiv-2405.09283».truncGaussianMean`,
  `Papers.«arxiv-2405.09283».truncGaussianMean_lt_log`,
  `Papers.«arxiv-2405.09283».exp_truncGaussianMean_lt`,
  `Papers.«arxiv-2405.09283».approxCdfTwo`, `Papers.«arxiv-2405.09283».approxCdfTwo_eq_mul_cdf`:
  truncated Gaussian normalization $C_2(\gamma)$, density $h_2(x)$, mean $\mu_2(\gamma)$ with
  unconditional domain bound $e^{\mu_2(\gamma)} < \gamma$, and closed-form $N = 2$ approximation.
* `Papers.«arxiv-2405.09283».hasDerivAt_convKernelG`,
  `Papers.«arxiv-2405.09283».deriv_deriv_convKernelG`,
  `Papers.«arxiv-2405.09283».inflectionPoint`,
  `Papers.«arxiv-2405.09283».existsUnique_inflectionPoint`,
  `Papers.«arxiv-2405.09283».concaveOn_convKernelG_Iic_inflectionPoint`,
  `Papers.«arxiv-2405.09283».not_concaveOn_convKernelG_Ioc_inflectionPoint_log`,
  `Papers.«arxiv-2405.09283».integral_convKernelG_le_of_ae_le_inflectionPoint`,
  `Papers.«arxiv-2405.09283».inflectionGap`: derivatives of $g(x)$, unique inflection point $x_0$,
  concavity on $(-\infty, x_0]$, non-concavity on $(x_0, \ln \gamma]$, conditional Jensen bound,
  and strict decrease of $\epsilon = \ln \gamma - x_0$ in $\gamma$ and $\sigma$.
* `Papers.«arxiv-2405.09283».recursiveThreshold`, `Papers.«arxiv-2405.09283».gammaTwo`,
  `Papers.«arxiv-2405.09283».cThree`, `Papers.«arxiv-2405.09283».muThree`,
  `Papers.«arxiv-2405.09283».approxCdfThreeIntegral`, `Papers.«arxiv-2405.09283».approxCdfThree`,
  `Papers.«arxiv-2405.09283».recursiveApproxCdf`,
  `Papers.«arxiv-2405.09283».recursiveApproxCdf_lt_farley`: explicit $N = 3$ and general-$N$
  recursive CDF approximations and strict dominance over Farley's CCDF lower bound for $N \ge 2$.

## Source correspondence

* Section III.A, lines 270–319 (`\label{eq:cdfint}`, `\label{eq:cdfint2}`, `\label{eq:bnd}`).
* Section III.B, lines 320–338 (`\label{eq:app2a}`, `\label{eq:app2}`).
* Section IV.C, lines 408–410 ($\epsilon = \ln \gamma - x_0$ and Farley comparison).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_09283

/-! ### Exact `N = 2` convolution identities and `δ → ∞` limit (Section III.A, lines 270–289) -/

private lemma nnrealSq_ne_zero {σ : ℝ} (hσ : 0 < σ) :
    NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 :=
  fun h ↦ pow_ne_zero 2 hσ.ne' (congrArg NNReal.toReal h)

private lemma gaussianPDFReal_sq {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianPDFReal_def, NNReal.coe_mk, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]

private lemma prodShiftedLogNormalMeasure_two_eq_map_mul (μ : ℝ) (v : ℝ≥0) (δ : ℝ) :
    prodShiftedLogNormalMeasure 2 (fun _ ↦ μ) (fun _ ↦ v) δ =
      ((shiftedLogNormalMeasure μ v δ).prod (shiftedLogNormalMeasure μ v δ)).map
        (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  set ν := shiftedLogNormalMeasure μ v δ
  rw [prodShiftedLogNormalMeasure_def]
  have hcomp : (fun y : Fin 2 → ℝ ↦ ∏ i : Fin 2, y i) =
      (fun p : ℝ × ℝ ↦ p.1 * p.2) ∘ MeasurableEquiv.finTwoArrow :=
    funext Fin.prod_univ_two
  rw [hcomp, ← Measure.map_map (by fun_prop) MeasurableEquiv.finTwoArrow.measurable,
    (measurePreserving_finTwoArrow ν).map_eq]

/-- Exact CDF set-integral representation for the product `Z_2 = Y_1 * Y_2` of two i.i.d. shifted
lognormal random variables when `0 < δ` and `v ≠ 0`. -/
theorem cdf_prodShiftedLogNormalMeasure_two_eq_integral {μ δ : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hδ : 0 < δ) (x : ℝ) :
    cdf (prodShiftedLogNormalMeasure 2 (fun _ ↦ μ) (fun _ ↦ v) δ) x =
      ∫ y in Ioc δ (x / δ),
        cdf (shiftedLogNormalMeasure μ v δ) (x / y) * shiftedLogNormalPDFReal μ v δ y := by
  set ν := shiftedLogNormalMeasure μ v δ
  rw [prodShiftedLogNormalMeasure_two_eq_map_mul, cdf_eq_real, measureReal_def,
    Measure.map_apply measurable_mul measurableSet_Iic,
    Measure.prod_apply_symm (measurable_mul measurableSet_Iic)]
  have hae : (fun y : ℝ ↦ ν ((fun y₁ : ℝ ↦ (y₁, y)) ⁻¹'
      ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Iic x))) =ᵐ[ν]
      fun y : ℝ ↦ ENNReal.ofReal (cdf ν (x / y)) := by
    filter_upwards [ae_gt_shiftedLogNormalMeasure μ v δ] with y hy
    have hpre : (fun y₁ : ℝ ↦ (y₁, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Iic x) =
        Iic (x / y) := by
      ext y₁; simp [le_div_iff₀ (hδ.trans hy)]
    rw [hpre, cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
  have hm_cdf : Measurable (fun y : ℝ ↦ cdf ν (x / y)) :=
    (cdf ν).mono.measurable.comp (measurable_const.div measurable_id)
  rw [lintegral_congr_ae hae, ← integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun y ↦ cdf_nonneg ν (x / y)) hm_cdf.aestronglyMeasurable]
  have hdens : ν =
      volume.withDensity (fun y ↦ ENNReal.ofReal (shiftedLogNormalPDFReal μ v δ y)) := by
    dsimp only [ν]
    rw [shiftedLogNormalMeasure_eq_withDensity μ hv δ]
    exact withDensity_congr_ae
      (Filter.Eventually.of_forall fun y ↦ shiftedLogNormalPDF_def μ v δ y)
  have hint_eq : (∫ y, cdf ν (x / y) ∂ν) =
      ∫ y, cdf ν (x / y) ∂volume.withDensity
        (fun y ↦ ENNReal.ofReal (shiftedLogNormalPDFReal μ v δ y)) := by
    congr 1
  rw [hint_eq, integral_withDensity_ofReal (measurable_shiftedLogNormalPDFReal μ v δ).aemeasurable
    (Filter.Eventually.of_forall (shiftedLogNormalPDFReal_nonneg μ v δ))]
  have hcomm : (fun y : ℝ ↦ shiftedLogNormalPDFReal μ v δ y • cdf ν (x / y)) =
      fun y : ℝ ↦ cdf ν (x / y) * shiftedLogNormalPDFReal μ v δ y :=
    funext fun _ ↦ mul_comm _ _
  rw [hcomm]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
  rcases le_or_gt y δ with hyδ | hyδ
  · rw [shiftedLogNormalPDFReal_of_le hyδ, mul_zero]
  · have hy_gt : x / δ < y := not_le.mp fun hle ↦ hy ⟨hyδ, hle⟩
    have hx_lt : x < δ * y := by linarith [(div_lt_iff₀ hδ).mp hy_gt]
    rw [cdf_shiftedLogNormalMeasure_of_le v (((div_lt_iff₀ (hδ.trans hyδ)).mpr hx_lt).le),
      zero_mul]

/-- Directed interval-integral form of `cdf_prodShiftedLogNormalMeasure_two_eq_integral` for
`0 < δ`, `v ≠ 0`, and `δ ^ 2 ≤ x`. -/
theorem cdf_prodShiftedLogNormalMeasure_two_eq_intervalIntegral {μ δ x : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hδ : 0 < δ) (hx : δ ^ 2 ≤ x) :
    cdf (prodShiftedLogNormalMeasure 2 (fun _ ↦ μ) (fun _ ↦ v) δ) x =
      ∫ y in δ..(x / δ),
        cdf (shiftedLogNormalMeasure μ v δ) (x / y) * shiftedLogNormalPDFReal μ v δ y := by
  rw [intervalIntegral.integral_of_le ((le_div_iff₀ hδ).mpr (by nlinarith)),
    cdf_prodShiftedLogNormalMeasure_two_eq_integral hv hδ x]

/-- Standard-deviation specialization of `cdf_prodShiftedLogNormalMeasure_two_eq_integral` at
`x = (γ / 2 + δ) ^ 2` for `0 < δ` and `0 < σ`. -/
theorem cdf_prodShiftedLogNormalMeasure_two_pow_eq_integral {μ σ δ : ℝ}
    (hσ : 0 < σ) (hδ : 0 < δ) (γ : ℝ) :
    cdf (prodShiftedLogNormalMeasure 2 (fun _ ↦ μ)
      (fun _ ↦ NNReal.mk (σ ^ 2) (sq_nonneg σ)) δ) ((γ / 2 + δ) ^ 2) =
      ∫ y in Ioc δ (((γ / 2 + δ) ^ 2) / δ),
        cdf (shiftedLogNormalMeasure μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) δ)
          (((γ / 2 + δ) ^ 2) / y) *
          shiftedLogNormalPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) δ y :=
  cdf_prodShiftedLogNormalMeasure_two_eq_integral (nnrealSq_ne_zero hσ) hδ ((γ / 2 + δ) ^ 2)

/-- Translation-reduced Gaussian-tail integral representation of
`cdf (prodShiftedLogNormalMeasure 2 ...) ((γ / 2 + δ) ^ 2)` for `0 < δ` and `0 < σ`. -/
theorem cdf_prodShiftedLogNormalMeasure_two_pow_eq_integral_gaussianQ {μ σ δ : ℝ}
    (hσ : 0 < σ) (hδ : 0 < δ) (γ : ℝ) :
    cdf (prodShiftedLogNormalMeasure 2 (fun _ ↦ μ)
      (fun _ ↦ NNReal.mk (σ ^ 2) (sq_nonneg σ)) δ) ((γ / 2 + δ) ^ 2) =
      ∫ y in Ioo 0 (((γ / 2 + δ) ^ 2) / δ - δ),
        (1 - gaussianQ ((Real.log (((γ / 2 + δ) ^ 2) / (δ + y) - δ) - μ) / σ)) *
          shiftedLogNormalPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) 0 y := by
  rw [cdf_prodShiftedLogNormalMeasure_two_pow_eq_integral hσ hδ γ]
  set v := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  set c := (γ / 2 + δ) ^ 2
  rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_indicator measurableSet_Ioo,
    ← integral_add_left_eq_self _ δ, ← integral_indicator measurableSet_Ioo]
  congr 1; ext y
  by_cases hy : y ∈ Ioo 0 (c / δ - δ)
  · have hy' : δ + y ∈ Ioo δ (c / δ) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hgt : δ < c / (δ + y) :=
      (lt_div_iff₀ (by linarith [hy.1] : 0 < δ + y)).mpr (by linarith [(lt_div_iff₀ hδ).mp hy'.2])
    rw [indicator_of_mem hy', indicator_of_mem hy, cdf_shiftedLogNormalMeasure_of_gt_sq hσ hgt,
      shiftedLogNormalPDFReal_def μ v δ (δ + y), shiftedLogNormalPDFReal_def μ v 0 y,
      add_sub_cancel_left, sub_zero]
  · have hy' : δ + y ∉ Ioo δ (c / δ) :=
      fun hmem ↦ hy ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    rw [indicator_of_notMem hy', indicator_of_notMem hy]

/-- Pointwise algebraic limit `((γ / 2 + δ) ^ 2) / (y + δ) - δ → γ - y` as `δ → ∞`. -/
theorem tendsto_shiftedProdQuotient_atTop (γ y : ℝ) :
    Tendsto (fun δ : ℝ ↦ ((γ / 2 + δ) ^ 2) / (y + δ) - δ) atTop (𝓝 (γ - y)) := by
  have hrem : Tendsto (fun δ : ℝ ↦ (y * (y - γ) + γ ^ 2 / 4) / (y + δ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_id)
  have hsum : Tendsto (fun δ : ℝ ↦ (γ - y) + (y * (y - γ) + γ ^ 2 / 4) / (y + δ))
      atTop (𝓝 (γ - y)) := by simpa only [add_zero] using tendsto_const_nhds.add hrem
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (-y)] with δ hδ
  have : y + δ ≠ 0 := by linarith
  field_simp; ring

/-- Gaussian-lognormal convolution kernel
`g(x) = 1 - gaussianQ ((Real.log (γ - Real.exp x) - μ) / σ)`. -/
def convKernelG (μ σ γ x : ℝ) : ℝ :=
  1 - gaussianQ ((Real.log (γ - Real.exp x) - μ) / σ)

/-- Defining formula for `convKernelG`. -/
theorem convKernelG_def (μ σ γ x : ℝ) :
    convKernelG μ σ γ x = 1 - gaussianQ ((Real.log (γ - Real.exp x) - μ) / σ) := by
  rw [convKernelG]

private lemma sumLogNormalMeasure_one_eq (μ : ℝ) (v : ℝ≥0) :
    sumLogNormalMeasure 1 (fun _ ↦ μ) (fun _ ↦ v) = logNormalMeasure μ v := by
  rw [sumLogNormalMeasure_def, show (fun y : Fin 1 → ℝ ↦ ∑ i, y i) = fun y ↦ y 0 from
    funext Fin.sum_univ_one]
  exact (measurePreserving_eval (fun _ : Fin 1 ↦ logNormalMeasure μ v) 0).map_eq

private lemma sumLogNormalMeasure_succ_eq_map_add (n : ℕ) (μ : ℝ) (v : ℝ≥0) :
    sumLogNormalMeasure (n + 1) (fun _ ↦ μ) (fun _ ↦ v) =
      ((logNormalMeasure μ v).prod
        (sumLogNormalMeasure n (fun _ ↦ μ) (fun _ ↦ v))).map (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
  set ν := logNormalMeasure μ v
  rw [sumLogNormalMeasure_def]
  have hsum : (fun y : Fin (n + 1) → ℝ ↦ ∑ i : Fin (n + 1), y i) =
      (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
        (Prod.map id (fun z : Fin n → ℝ ↦ ∑ j : Fin n, z j)) ∘
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0 := by
    ext y
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply, Prod.map_apply, id_eq, Fin.sum_univ_succ]
    rfl
  have hm1 : Measurable (Prod.map (id : ℝ → ℝ) (fun z : Fin n → ℝ ↦ ∑ j : Fin n, z j)) :=
    measurable_id.prodMap (by fun_prop)
  rw [hsum, ← Measure.map_map measurable_add
    (hm1.comp (MeasurableEquiv.piFinSuccAbove _ 0).measurable),
    ← Measure.map_map hm1 (MeasurableEquiv.piFinSuccAbove _ 0).measurable,
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0).map_eq,
    ← Measure.map_prod_map ν (Measure.pi fun _ : Fin n ↦ ν) measurable_id (by fun_prop),
    Measure.map_id, ← sumLogNormalMeasure_def]

private lemma cdf_sumLogNormalMeasure_succ_eq_expectation (n : ℕ) (μ : ℝ) (v : ℝ≥0) (γ : ℝ) :
    cdf (sumLogNormalMeasure (n + 1) (fun _ ↦ μ) (fun _ ↦ v)) γ =
      ∫ y, cdf (sumLogNormalMeasure n (fun _ ↦ μ) (fun _ ↦ v)) (γ - y) ∂logNormalMeasure μ v := by
  set ν := logNormalMeasure μ v
  set μn := sumLogNormalMeasure n (fun _ ↦ μ) (fun _ ↦ v)
  rw [sumLogNormalMeasure_succ_eq_map_add, cdf_eq_real, measureReal_def,
    Measure.map_apply measurable_add measurableSet_Iic,
    Measure.prod_apply (measurable_add measurableSet_Iic)]
  have hslice : ∀ y : ℝ, μn (Prod.mk y ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Iic γ)) =
      ENNReal.ofReal (cdf μn (γ - y)) := fun y ↦ by
    have hpre : Prod.mk y ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Iic γ) = Iic (γ - y) := by
      ext s; simp [le_sub_iff_add_le']
    rw [hpre, cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μn _)]
  have hm : Measurable (fun y : ℝ ↦ cdf μn (γ - y)) :=
    (cdf μn).mono.measurable.comp (measurable_const.sub measurable_id)
  rw [lintegral_congr hslice, ← integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun y ↦ cdf_nonneg μn (γ - y)) hm.aestronglyMeasurable]

/-- Exact lognormal convolution recurrence for `sumLogNormalMeasure (n + 1)` over `(0, γ)` when
`0 < n` and `v ≠ 0`. -/
theorem cdf_sumLogNormalMeasure_succ_eq_integral_Ioo {n : ℕ} (hn : 0 < n) (μ : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) :
    cdf (sumLogNormalMeasure (n + 1) (fun _ ↦ μ) (fun _ ↦ v)) γ =
      ∫ y in Ioo 0 γ,
        cdf (sumLogNormalMeasure n (fun _ ↦ μ) (fun _ ↦ v)) (γ - y) *
          shiftedLogNormalPDFReal μ v 0 y := by
  set μn := sumLogNormalMeasure n (fun _ ↦ μ) (fun _ ↦ v)
  rw [cdf_sumLogNormalMeasure_succ_eq_expectation, logNormalMeasure_eq_withDensity μ hv]
  have hdens : logNormalPDF μ v = fun y ↦ ENNReal.ofReal (shiftedLogNormalPDFReal μ v 0 y) :=
    funext fun y ↦ by rw [logNormalPDF_eq_ofReal, shiftedLogNormalPDFReal_def, sub_zero]
  rw [hdens, integral_withDensity_ofReal (measurable_shiftedLogNormalPDFReal μ v 0).aemeasurable
    (Filter.Eventually.of_forall (shiftedLogNormalPDFReal_nonneg μ v 0)),
    show (fun y : ℝ ↦ shiftedLogNormalPDFReal μ v 0 y • cdf μn (γ - y)) =
      fun y ↦ cdf μn (γ - y) * shiftedLogNormalPDFReal μ v 0 y from funext fun _ ↦ mul_comm _ _]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
  rcases le_or_gt y 0 with hy0 | hy0
  · rw [shiftedLogNormalPDFReal_of_le hy0, mul_zero]
  · have hyγ : γ ≤ y := not_lt.mp fun hlt ↦ hy ⟨hy0, hlt⟩
    rw [cdf_sumLogNormalMeasure_of_le hn _ _ (sub_nonpos.mpr hyγ), zero_mul]

/-- Exact Gaussian-scale convolution recurrence for `sumLogNormalMeasure (n + 1)` over
`(-∞, Real.log γ)` when `0 < n`, `v ≠ 0`, and `0 < γ`. -/
theorem cdf_sumLogNormalMeasure_succ_eq_integral_Iio {n : ℕ} (hn : 0 < n) (μ : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    cdf (sumLogNormalMeasure (n + 1) (fun _ ↦ μ) (fun _ ↦ v)) γ =
      ∫ x in Iio (Real.log γ),
        cdf (sumLogNormalMeasure n (fun _ ↦ μ) (fun _ ↦ v)) (γ - Real.exp x) *
          gaussianPDFReal μ v x := by
  set μn := sumLogNormalMeasure n (fun _ ↦ μ) (fun _ ↦ v)
  have hm : Measurable (fun y : ℝ ↦ cdf μn (γ - y)) :=
    (cdf μn).mono.measurable.comp (measurable_const.sub measurable_id)
  rw [cdf_sumLogNormalMeasure_succ_eq_expectation, logNormalMeasure_map_exp,
    integral_map measurable_exp.aemeasurable hm.aestronglyMeasurable,
    gaussianReal_of_var_ne_zero μ hv, gaussianPDF_def,
    integral_withDensity_ofReal (by fun_prop)
      (Filter.Eventually.of_forall (gaussianPDFReal_nonneg μ v)),
    show (fun x : ℝ ↦ gaussianPDFReal μ v x • cdf μn (γ - Real.exp x)) =
      fun x ↦ cdf μn (γ - Real.exp x) * gaussianPDFReal μ v x from funext fun _ ↦ mul_comm _ _]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  have hexp_ge : γ ≤ Real.exp x := by
    rw [← Real.exp_log hγ]; exact Real.exp_le_exp.mpr (not_lt.mp hx)
  rw [cdf_sumLogNormalMeasure_of_le hn _ _ (sub_nonpos.mpr hexp_ge), zero_mul]

/-- Exact lognormal convolution representation of `cdf (sumLogNormalMeasure 2 ...) γ` over
`(0, γ)` for `v ≠ 0`. -/
theorem cdf_sumLogNormalMeasure_two_eq_integral_Ioo (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) :
    cdf (sumLogNormalMeasure 2 (fun _ ↦ μ) (fun _ ↦ v)) γ =
      ∫ y in Ioo 0 γ,
        cdf (shiftedLogNormalMeasure μ v 0) (γ - y) * shiftedLogNormalPDFReal μ v 0 y := by
  rw [cdf_sumLogNormalMeasure_succ_eq_integral_Ioo zero_lt_one μ hv γ,
    sumLogNormalMeasure_one_eq, shiftedLogNormalMeasure_zero]

/-- Exact Gaussian-scale integral representation of `cdf (sumLogNormalMeasure 2 ...) γ` via
`convKernelG` for `0 < σ` and `0 < γ`. -/
theorem cdf_sumLogNormalMeasure_two_eq_integral_convKernelG {μ σ γ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) :
    cdf (sumLogNormalMeasure 2 (fun _ ↦ μ) (fun _ ↦ NNReal.mk (σ ^ 2) (sq_nonneg σ))) γ =
      ∫ x in Iio (Real.log γ),
        convKernelG μ σ γ x * gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x := by
  rw [cdf_sumLogNormalMeasure_succ_eq_integral_Iio zero_lt_one μ (nnrealSq_ne_zero hσ) hγ]
  refine setIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_
  have hpos : 0 < γ - Real.exp x :=
    sub_pos.mpr (by rw [← Real.exp_log hγ]; exact Real.exp_lt_exp.mpr hx)
  rw [sumLogNormalMeasure_one_eq, ← shiftedLogNormalMeasure_zero,
    cdf_shiftedLogNormalMeasure_of_gt_sq hσ hpos, sub_zero, convKernelG_def]

/-- Asymptotic reduction of the `N = 2` shifted-product CDF upper bound as `δ → ∞` to the
Gaussian-scale integral of `convKernelG` (`0 < σ`, `0 < γ`). -/
theorem tendsto_cdf_prodShiftedLogNormal_two_eq_integral_convKernelG {μ σ γ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) :
    Tendsto (fun δ : ℝ ↦
      cdf (prodShiftedLogNormalMeasure 2 (fun _ ↦ μ)
        (fun _ ↦ NNReal.mk (σ ^ 2) (sq_nonneg σ)) δ) ((γ / 2 + δ) ^ 2))
      atTop
      (𝓝 (∫ x in Iio (Real.log γ),
        convKernelG μ σ γ x * gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x)) := by
  rw [← cdf_sumLogNormalMeasure_two_eq_integral_convKernelG hσ hγ]
  exact tendsto_cdf_prodShiftedLogNormalMeasure_atTop (by decide : 0 < 2) _ _ hγ.le

/-! ### Truncated Gaussian normalization, mean, and `N = 2` approximation (lines 290–307) -/

/-- Normalization factor `C_2(γ) = 1 - gaussianQ ((Real.log γ - μ) / σ)` for the Gaussian PDF
truncated to `(-∞, Real.log γ]`. -/
def truncNormConst (μ σ γ : ℝ) : ℝ :=
  1 - gaussianQ ((Real.log γ - μ) / σ)

/-- Defining formula for `truncNormConst`. -/
theorem truncNormConst_def (μ σ γ : ℝ) :
    truncNormConst μ σ γ = 1 - gaussianQ ((Real.log γ - μ) / σ) := by rw [truncNormConst]

/-- Symmetry identity `truncNormConst μ σ γ = gaussianQ (-((Real.log γ - μ) / σ))`. -/
theorem truncNormConst_eq_gaussianQ_neg (μ σ γ : ℝ) :
    truncNormConst μ σ γ = gaussianQ (-((Real.log γ - μ) / σ)) := by
  rw [truncNormConst_def, gaussianQ_neg]

/-- `truncNormConst μ σ γ` is strictly positive for all `μ σ γ : ℝ`. -/
theorem truncNormConst_pos (μ σ γ : ℝ) : 0 < truncNormConst μ σ γ := by
  rw [truncNormConst_def]; linarith [gaussianQ_lt_one ((Real.log γ - μ) / σ)]

/-- `truncNormConst μ σ γ` is strictly less than `1` for all `μ σ γ : ℝ`. -/
theorem truncNormConst_lt_one (μ σ γ : ℝ) : truncNormConst μ σ γ < 1 := by
  rw [truncNormConst_def]; linarith [gaussianQ_pos ((Real.log γ - μ) / σ)]

private lemma integral_Iic_gaussianPDFReal_eq_one_sub_gaussianQ {μ σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ x in Iic a, gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x =
      1 - gaussianQ ((a - μ) / σ) := by
  set v := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := nnrealSq_ne_zero hσ
  rw [integral_Iic_gaussianPDFReal μ hv a, ← cdf_gaussianReal_eq μ hv a,
    cdf_gaussianReal_eq_cdf_zero_one μ hv a, NNReal.coe_mk, Real.sqrt_sq hσ.le,
    gaussianQ_eq_one_sub_cdf, sub_sub_cancel]

/-- Integral representation `C_2(γ) = ∫ x in Iic (Real.log γ), gaussianPDFReal μ (σ ^ 2) x`
(`0 < σ`). -/
theorem truncNormConst_eq_integral_Iic {μ σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    ∫ x in Iic (Real.log γ), gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x =
      truncNormConst μ σ γ := by
  rw [integral_Iic_gaussianPDFReal_eq_one_sub_gaussianQ hσ, truncNormConst_def]

/-- Open-ray integral representation
`C_2(γ) = ∫ x in Iio (Real.log γ), gaussianPDFReal μ (σ ^ 2) x` (`0 < σ`). -/
theorem truncNormConst_eq_integral_Iio {μ σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    ∫ x in Iio (Real.log γ), gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x =
      truncNormConst μ σ γ := by
  rw [setIntegral_congr_set Iio_ae_eq_Iic, truncNormConst_eq_integral_Iic hσ]

/-- Truncated Gaussian density `h_2(x) = gaussianPDFReal μ (σ ^ 2) x / truncNormConst μ σ γ` on
`(-∞, Real.log γ]` and `0` on `(Real.log γ, ∞)`. -/
def truncGaussianPDFReal (μ σ γ x : ℝ) : ℝ :=
  if x ≤ Real.log γ then
    gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x / truncNormConst μ σ γ
  else 0

/-- Defining piecewise formula for `truncGaussianPDFReal`. -/
theorem truncGaussianPDFReal_def (μ σ γ x : ℝ) :
    truncGaussianPDFReal μ σ γ x =
      if x ≤ Real.log γ then
        gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x / truncNormConst μ σ γ
      else 0 := by rw [truncGaussianPDFReal]

/-- On `(-∞, Real.log γ]`, `truncGaussianPDFReal` equals `f_X(x) / C_2(γ)`. -/
@[simp]
theorem truncGaussianPDFReal_of_le {μ σ γ x : ℝ} (hx : x ≤ Real.log γ) :
    truncGaussianPDFReal μ σ γ x =
      gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x / truncNormConst μ σ γ := by
  rw [truncGaussianPDFReal_def, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]

/-- On `(Real.log γ, ∞)`, `truncGaussianPDFReal` vanishes. -/
@[simp]
theorem truncGaussianPDFReal_of_gt {μ σ γ x : ℝ} (hx : Real.log γ < x) :
    truncGaussianPDFReal μ σ γ x = 0 := by
  rw [truncGaussianPDFReal_def, ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hx h).elim]

/-- `truncGaussianPDFReal` is nonnegative everywhere. -/
theorem truncGaussianPDFReal_nonneg (μ σ γ x : ℝ) :
    0 ≤ truncGaussianPDFReal μ σ γ x := by
  rw [truncGaussianPDFReal_def]
  split_ifs
  · exact div_nonneg (gaussianPDFReal_nonneg _ _ _) (truncNormConst_pos μ σ γ).le
  · exact le_rfl

private lemma measurable_truncGaussianPDFReal (μ σ γ : ℝ) :
    Measurable (truncGaussianPDFReal μ σ γ) := by
  have heq : truncGaussianPDFReal μ σ γ =
      (Iic (Real.log γ)).indicator
        (fun x ↦ gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x /
          truncNormConst μ σ γ) := by
    ext x
    by_cases hx : x ≤ Real.log γ
    · rw [truncGaussianPDFReal_of_le hx, indicator_of_mem hx]
    · rw [truncGaussianPDFReal_of_gt (not_le.mp hx), indicator_of_notMem hx]
  rw [heq]
  exact ((by fun_prop : Measurable _).div_const _).indicator measurableSet_Iic

/-- For `0 < σ`, `truncGaussianPDFReal μ σ γ` integrates to `1` over `ℝ`. -/
theorem integral_truncGaussianPDFReal_eq_one {μ σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    ∫ x : ℝ, truncGaussianPDFReal μ σ γ x = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Iic (Real.log γ)) fun x hx ↦
    truncGaussianPDFReal_of_gt (not_le.mp hx)]
  have hcongr : ∫ x in Iic (Real.log γ), truncGaussianPDFReal μ σ γ x =
      ∫ x in Iic (Real.log γ),
        gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x / truncNormConst μ σ γ :=
    setIntegral_congr_fun measurableSet_Iic fun x hx ↦ truncGaussianPDFReal_of_le hx
  rw [hcongr, MeasureTheory.integral_div, truncNormConst_eq_integral_Iic hσ,
    div_self (truncNormConst_pos μ σ γ).ne']

/-- Probability measure on `ℝ` with density `truncGaussianPDFReal μ σ γ` against Lebesgue
measure. -/
def truncGaussianMeasure (μ σ γ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (truncGaussianPDFReal μ σ γ x))

/-- Defining `withDensity` formula for `truncGaussianMeasure`. -/
theorem truncGaussianMeasure_def (μ σ γ : ℝ) :
    truncGaussianMeasure μ σ γ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (truncGaussianPDFReal μ σ γ x)) := by
  rw [truncGaussianMeasure]

/-- For `0 < σ`, `truncGaussianMeasure μ σ γ` is a probability measure. -/
theorem isProbabilityMeasure_truncGaussianMeasure {μ σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    IsProbabilityMeasure (truncGaussianMeasure μ σ γ) := by
  constructor
  rw [truncGaussianMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hdom : Integrable (fun x : ℝ ↦
      gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x / truncNormConst μ σ γ) :=
    (integrable_gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).div_const
      (truncNormConst μ σ γ)
  have hint : Integrable (truncGaussianPDFReal μ σ γ) := by
    refine hdom.mono' (measurable_truncGaussianPDFReal μ σ γ).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (truncGaussianPDFReal_nonneg μ σ γ x)]
    by_cases hx : x ≤ Real.log γ
    · rw [truncGaussianPDFReal_of_le hx]
    · rw [truncGaussianPDFReal_of_gt (not_le.mp hx)]
      exact div_nonneg (gaussianPDFReal_nonneg _ _ _) (truncNormConst_pos μ σ γ).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (truncGaussianPDFReal_nonneg μ σ γ)),
    integral_truncGaussianPDFReal_eq_one hσ, ENNReal.ofReal_one]

/-- Exact representation of `cdf (sumLogNormalMeasure 2 ...) γ` as `C_2(γ)` times the expectation
of `convKernelG` under `truncGaussianMeasure μ σ γ` (`0 < σ`, `0 < γ`). -/
theorem cdf_sumLogNormalMeasure_two_eq_mul_expectation {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    cdf (sumLogNormalMeasure 2 (fun _ ↦ μ) (fun _ ↦ NNReal.mk (σ ^ 2) (sq_nonneg σ))) γ =
      truncNormConst μ σ γ * ∫ x, convKernelG μ σ γ x ∂truncGaussianMeasure μ σ γ := by
  set v := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  set c := truncNormConst μ σ γ
  rw [truncGaussianMeasure_def,
    integral_withDensity_ofReal (measurable_truncGaussianPDFReal μ σ γ).aemeasurable
      (Filter.Eventually.of_forall (truncGaussianPDFReal_nonneg μ σ γ))]
  simp_rw [smul_eq_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Iic (Real.log γ)) fun x hx ↦ by
    rw [truncGaussianPDFReal_of_gt (not_le.mp hx), zero_mul],
    ← setIntegral_congr_set Iio_ae_eq_Iic]
  have hcongr : ∫ x in Iio (Real.log γ), truncGaussianPDFReal μ σ γ x * convKernelG μ σ γ x =
      (1 / c) * ∫ x in Iio (Real.log γ), convKernelG μ σ γ x * gaussianPDFReal μ v x := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_
    rw [truncGaussianPDFReal_of_le hx.le]; ring
  rw [hcongr, ← mul_assoc, mul_one_div_cancel (truncNormConst_pos μ σ γ).ne', one_mul,
    cdf_sumLogNormalMeasure_two_eq_integral_convKernelG hσ hγ]

/-- Closed-form mean `μ_2(γ)` of `N(μ, σ ^ 2)` truncated to `(-∞, Real.log γ]`. -/
def truncGaussianMean (μ σ γ : ℝ) : ℝ :=
  μ - σ / (Real.sqrt (2 * Real.pi) * truncNormConst μ σ γ) *
    Real.exp (-(Real.log γ - μ) ^ 2 / (2 * σ ^ 2))

/-- Defining formula for `truncGaussianMean`. -/
theorem truncGaussianMean_def (μ σ γ : ℝ) :
    truncGaussianMean μ σ γ =
      μ - σ / (Real.sqrt (2 * Real.pi) * truncNormConst μ σ γ) *
        Real.exp (-(Real.log γ - μ) ^ 2 / (2 * σ ^ 2)) := by rw [truncGaussianMean]

private lemma tendsto_gaussianPDFReal_atBot (μ : ℝ) (v : ℝ≥0) :
    Tendsto (gaussianPDFReal μ v) atBot (𝓝 0) := by
  by_cases hv : v = 0
  · subst hv; rw [gaussianPDFReal_zero_var]; exact tendsto_const_nhds
  · have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hneg : Tendsto (fun x : ℝ ↦ -(x - μ)) atBot atTop :=
      tendsto_neg_atBot_atTop.comp (tendsto_atBot_add_const_right atBot (-μ) tendsto_id)
    have hpow : Tendsto (fun x : ℝ ↦ (x - μ) ^ 2) atBot atTop :=
      ((Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hneg).congr fun x ↦ by
        dsimp only [Function.comp_apply]; ring
    have harg : Tendsto (fun x : ℝ ↦ -(x - μ) ^ 2 / (2 * (v : ℝ))) atBot atBot :=
      (tendsto_neg_atTop_atBot.comp
        (hpow.atTop_div_const (by positivity : 0 < 2 * (v : ℝ)))).congr fun x ↦ by
        dsimp only [Function.comp_apply]; ring
    have h0 : Tendsto ((fun x : ℝ ↦ (√(2 * π * (v : ℝ)))⁻¹ * Real.exp x) ∘
        fun x : ℝ ↦ -(x - μ) ^ 2 / (2 * (v : ℝ))) atBot (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds.mul Real.tendsto_exp_atBot).comp harg
    exact h0.congr fun x ↦ (congrFun (gaussianPDFReal_def μ v) x).symm

private lemma integral_Iic_sub_mul_gaussianPDFReal {μ σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ x in Iic a, (x - μ) * gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x =
      -(σ / Real.sqrt (2 * Real.pi)) * Real.exp (-(a - μ) ^ 2 / (2 * σ ^ 2)) := by
  set v := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := nnrealSq_ne_zero hσ
  set F : ℝ → ℝ := fun x ↦ -(v : ℝ) * gaussianPDFReal μ v x
  have hderiv : ∀ x ∈ Iic a, HasDerivAt F ((x - μ) * gaussianPDFReal μ v x) x := fun x _ ↦ by
    have hd := (TauCeti.Probability.hasDerivAt_gaussianPDFReal μ v x).const_mul (-(v : ℝ))
    refine hd.congr_deriv ?_
    have : (v : ℝ) ≠ 0 := pow_ne_zero 2 hσ.ne'
    field_simp
  have hid : Integrable (fun x : ℝ ↦ x - μ) (gaussianReal μ v) :=
    ((memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable le_rfl).sub (integrable_const μ)
  have hint_all : Integrable (fun x : ℝ ↦ (x - μ) * gaussianPDFReal μ v x) :=
    ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      hv (g := fun x ↦ x - μ)).mp hid).congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hlim : Tendsto F atBot (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_gaussianPDFReal_atBot μ v)
  rw [integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint_all.integrableOn hlim, sub_zero]
  dsimp only [F, v]
  rw [NNReal.coe_mk, gaussianPDFReal_sq hσ a]
  have : σ ≠ 0 := hσ.ne'
  have : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

private lemma integrable_mul_gaussianPDFReal {μ σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun x : ℝ ↦ x * gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x) := by
  set v := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal μ v) :=
    (memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable le_rfl
  exact ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (nnrealSq_ne_zero hσ) (g := fun x ↦ x)).mp hid).congr
    (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Intermediate unsimplified formula for the truncated Gaussian mean `∫ x, x * h_2(x)` (`0 < σ`).
-/
theorem integral_mul_truncGaussianPDFReal_eq_div {μ σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    ∫ x in Iic (Real.log γ), x * truncGaussianPDFReal μ σ γ x =
      (1 / truncNormConst μ σ γ) *
        (μ * (1 - gaussianQ ((Real.log γ - μ) / σ)) -
          (σ / Real.sqrt (2 * Real.pi)) * Real.exp (-(Real.log γ - μ) ^ 2 / (2 * σ ^ 2))) := by
  set v := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  set a := Real.log γ
  have hcongr : ∫ x in Iic a, x * truncGaussianPDFReal μ σ γ x =
      (1 / truncNormConst μ σ γ) * ∫ x in Iic a, x * gaussianPDFReal μ v x := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
    rw [truncGaussianPDFReal_of_le hx]; ring
  rw [hcongr]; congr 1
  have hsplit : (fun x : ℝ ↦ x * gaussianPDFReal μ v x) =
      fun x : ℝ ↦ μ * gaussianPDFReal μ v x + (x - μ) * gaussianPDFReal μ v x :=
    funext fun _ ↦ by ring
  have hint1 : IntegrableOn (fun x : ℝ ↦ μ * gaussianPDFReal μ v x) (Iic a) :=
    ((integrable_gaussianPDFReal μ v).const_mul μ).integrableOn
  have hint2 : IntegrableOn (fun x : ℝ ↦ (x - μ) * gaussianPDFReal μ v x) (Iic a) := by
    refine (((integrable_mul_gaussianPDFReal (μ := μ) hσ).sub
      ((integrable_gaussianPDFReal μ v).const_mul μ)).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)).integrableOn
    dsimp only [Pi.sub_apply]; ring
  rw [hsplit, integral_add hint1 hint2, MeasureTheory.integral_const_mul,
    integral_Iic_gaussianPDFReal_eq_one_sub_gaussianQ hσ a,
    integral_Iic_sub_mul_gaussianPDFReal hσ a]
  ring

/-- The mean `∫ x, x * truncGaussianPDFReal μ σ γ x` equals `truncGaussianMean μ σ γ`
(`0 < σ`). -/
theorem integral_mul_truncGaussianPDFReal_eq_truncGaussianMean {μ σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    ∫ x : ℝ, x * truncGaussianPDFReal μ σ γ x = truncGaussianMean μ σ γ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Iic (Real.log γ)) fun x hx ↦ by
    rw [truncGaussianPDFReal_of_gt (not_le.mp hx), mul_zero],
    integral_mul_truncGaussianPDFReal_eq_div hσ γ, truncGaussianMean_def, ← truncNormConst_def]
  have : truncNormConst μ σ γ ≠ 0 := (truncNormConst_pos μ σ γ).ne'
  field_simp

/-- Expectation of the identity under `truncGaussianMeasure μ σ γ` (`0 < σ`). -/
theorem integral_id_truncGaussianMeasure {μ σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    ∫ x, x ∂truncGaussianMeasure μ σ γ = truncGaussianMean μ σ γ := by
  rw [truncGaussianMeasure_def,
    integral_withDensity_ofReal (measurable_truncGaussianPDFReal μ σ γ).aemeasurable
      (Filter.Eventually.of_forall (truncGaussianPDFReal_nonneg μ σ γ)),
    show (fun x : ℝ ↦ truncGaussianPDFReal μ σ γ x • x) =
      fun x ↦ x * truncGaussianPDFReal μ σ γ x from funext fun _ ↦ mul_comm _ _]
  exact integral_mul_truncGaussianPDFReal_eq_truncGaussianMean hσ γ

/-- For every `μ : ℝ` and `0 < σ`, `truncGaussianMean μ σ γ < Real.log γ` (proved unconditionally
for all `γ : ℝ` via Mills' ratio `mul_gaussianQ_lt_gaussianPDFReal`). -/
theorem truncGaussianMean_lt_log {μ σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    truncGaussianMean μ σ γ < Real.log γ := by
  set z := (Real.log γ - μ) / σ
  have hmills := mul_gaussianQ_lt_gaussianPDFReal (-z)
  rw [← truncNormConst_eq_gaussianQ_neg, gaussianPDFReal_zero_one,
    show -((-z) ^ 2 / 2) = -(Real.log γ - μ) ^ 2 / (2 * σ ^ 2) by dsimp only [z]; ring] at hmills
  have hdiv : -z < ((Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(Real.log γ - μ) ^ 2 / (2 * σ ^ 2))) / truncNormConst μ σ γ :=
    (lt_div_iff₀ (truncNormConst_pos μ σ γ)).mpr hmills
  have hmul := mul_lt_mul_of_pos_left hdiv hσ
  have hlhs : σ * (-z) = μ - Real.log γ := by dsimp only [z]; field_simp; ring
  rw [hlhs, show σ * (((Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(Real.log γ - μ) ^ 2 / (2 * σ ^ 2))) / truncNormConst μ σ γ) =
      σ / (Real.sqrt (2 * Real.pi) * truncNormConst μ σ γ) *
        Real.exp (-(Real.log γ - μ) ^ 2 / (2 * σ ^ 2)) by ring] at hmul
  rw [truncGaussianMean_def]; linarith

/-- Domain well-definedness of `Real.log (γ - Real.exp (truncGaussianMean μ σ γ))`: for all
`μ : ℝ`, `0 < σ`, and `0 < γ`, `Real.exp (truncGaussianMean μ σ γ) < γ`. -/
theorem exp_truncGaussianMean_lt {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    Real.exp (truncGaussianMean μ σ γ) < γ := by
  simpa only [Real.exp_log hγ] using Real.exp_lt_exp.mpr (truncGaussianMean_lt_log hσ γ)

/-- Positivity of the shifted threshold `γ - Real.exp (truncGaussianMean μ σ γ)` (`0 < σ`,
`0 < γ`). -/
theorem sub_exp_truncGaussianMean_pos {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    0 < γ - Real.exp (truncGaussianMean μ σ γ) :=
  sub_pos.mpr (exp_truncGaussianMean_lt hσ hγ)

/-- Closed-form `N = 2` CDF approximation
`C_2(γ) * (1 - gaussianQ ((Real.log (γ - Real.exp (truncGaussianMean μ σ γ)) - μ) / σ))`. -/
def approxCdfTwo (μ σ γ : ℝ) : ℝ :=
  truncNormConst μ σ γ *
    (1 - gaussianQ ((Real.log (γ - Real.exp (truncGaussianMean μ σ γ)) - μ) / σ))

/-- Defining formula for `approxCdfTwo`. -/
theorem approxCdfTwo_def (μ σ γ : ℝ) :
    approxCdfTwo μ σ γ =
      truncNormConst μ σ γ *
        (1 - gaussianQ ((Real.log (γ - Real.exp (truncGaussianMean μ σ γ)) - μ) / σ)) := by
  rw [approxCdfTwo]

/-- `approxCdfTwo` equals `truncNormConst μ σ γ * convKernelG μ σ γ (truncGaussianMean μ σ γ)`. -/
theorem approxCdfTwo_eq_mul_convKernelG (μ σ γ : ℝ) :
    approxCdfTwo μ σ γ =
      truncNormConst μ σ γ * convKernelG μ σ γ (truncGaussianMean μ σ γ) := by
  rw [approxCdfTwo_def, convKernelG_def]

/-- Product-of-CDFs interpretation of `approxCdfTwo`: for `0 < σ` and `0 < γ`, `approxCdfTwo`
equals the product of the unshifted lognormal CDF at `γ` and the shifted lognormal CDF at `γ` with
threshold-dependent shift `Real.exp (truncGaussianMean μ σ γ)`. -/
theorem approxCdfTwo_eq_mul_cdf {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    approxCdfTwo μ σ γ =
      cdf (logNormalMeasure μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) γ *
        cdf (shiftedLogNormalMeasure μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))
          (Real.exp (truncGaussianMean μ σ γ))) γ := by
  rw [← shiftedLogNormalMeasure_zero, cdf_shiftedLogNormalMeasure_of_gt_sq hσ hγ, sub_zero,
    ← truncNormConst_def,
    cdf_shiftedLogNormalMeasure_of_gt_sq hσ (exp_truncGaussianMean_lt hσ hγ), approxCdfTwo_def]

/-! ### Derivatives, inflection point `x_0`, concavity, and Jensen bound (lines 308–319, 409) -/

/-- First derivative of `convKernelG μ σ γ` at any `x < Real.log γ` (`0 < σ`, `0 < γ`). -/
theorem hasDerivAt_convKernelG {μ σ γ x : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hx : x < Real.log γ) :
    HasDerivAt (convKernelG μ σ γ)
      (-(Real.exp (x - (Real.log (γ - Real.exp x) - μ) ^ 2 / (2 * σ ^ 2)) /
        (Real.sqrt (2 * Real.pi) * σ * (γ - Real.exp x)))) x := by
  have hsub_pos : 0 < γ - Real.exp x :=
    sub_pos.mpr (by rw [← Real.exp_log hγ]; exact Real.exp_lt_exp.mpr hx)
  have hd_sub : HasDerivAt (fun t : ℝ ↦ γ - Real.exp t) (-Real.exp x) x :=
    ((hasDerivAt_const x γ).sub (Real.hasDerivAt_exp x)).congr_deriv (zero_sub _)
  have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (γ - Real.exp t))
      (-Real.exp x / (γ - Real.exp x)) x := hd_sub.log hsub_pos.ne'
  have hd_arg : HasDerivAt (fun t : ℝ ↦ (Real.log (γ - Real.exp t) - μ) / σ)
      ((-Real.exp x / (γ - Real.exp x)) / σ) x := (hd_log.sub_const μ).div_const σ
  have hd_q : HasDerivAt (fun t : ℝ ↦ 1 - gaussianQ ((Real.log (γ - Real.exp t) - μ) / σ))
      (0 - (-gaussianPDFReal 0 1 ((Real.log (γ - Real.exp x) - μ) / σ)) *
        ((-Real.exp x / (γ - Real.exp x)) / σ)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (HasDerivAt.comp x (hasDerivAt_gaussianQ _) hd_arg)
  rw [funext (convKernelG_def μ σ γ)]
  refine hd_q.congr_deriv ?_
  rw [gaussianPDFReal_zero_one,
    show -(((Real.log (γ - Real.exp x) - μ) / σ) ^ 2 / 2) =
      -(Real.log (γ - Real.exp x) - μ) ^ 2 / (2 * σ ^ 2) by ring,
    show Real.exp (x - (Real.log (γ - Real.exp x) - μ) ^ 2 / (2 * σ ^ 2)) =
      Real.exp x * Real.exp (-(Real.log (γ - Real.exp x) - μ) ^ 2 / (2 * σ ^ 2)) by
      rw [sub_eq_add_neg, Real.exp_add]; congr 2; ring]
  have : σ ≠ 0 := hσ.ne'
  have : γ - Real.exp x ≠ 0 := hsub_pos.ne'
  have : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp; ring

/-- Explicit formula for `deriv (convKernelG μ σ γ) x` on `(-∞, Real.log γ)`. -/
theorem deriv_convKernelG {μ σ γ x : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hx : x < Real.log γ) :
    deriv (convKernelG μ σ γ) x =
      -(Real.exp (x - (Real.log (γ - Real.exp x) - μ) ^ 2 / (2 * σ ^ 2)) /
        (Real.sqrt (2 * Real.pi) * σ * (γ - Real.exp x))) :=
  (hasDerivAt_convKernelG hσ hγ hx).deriv

/-- `deriv (convKernelG μ σ γ) x < 0` at every `x < Real.log γ` (`0 < σ`, `0 < γ`). -/
theorem deriv_convKernelG_neg {μ σ γ x : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hx : x < Real.log γ) :
    deriv (convKernelG μ σ γ) x < 0 := by
  have hsub_pos : 0 < γ - Real.exp x :=
    sub_pos.mpr (by rw [← Real.exp_log hγ]; exact Real.exp_lt_exp.mpr hx)
  rw [deriv_convKernelG hσ hγ hx]
  exact neg_neg_of_pos (div_pos (Real.exp_pos _) (by positivity))

/-- `convKernelG μ σ γ` is continuous on `(-∞, Real.log γ)` (`0 < σ`, `0 < γ`). -/
theorem continuousOn_convKernelG {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    ContinuousOn (convKernelG μ σ γ) (Iio (Real.log γ)) :=
  fun _ hx ↦ (hasDerivAt_convKernelG hσ hγ hx).continuousAt.continuousWithinAt

/-- `convKernelG μ σ γ` is strictly decreasing on `(-∞, Real.log γ)` (`0 < σ`, `0 < γ`). -/
theorem strictAntiOn_convKernelG {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    StrictAntiOn (convKernelG μ σ γ) (Iio (Real.log γ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iio _) (continuousOn_convKernelG hσ hγ) ?_
  rw [isOpen_Iio.interior_eq]
  exact fun _ hx ↦ deriv_convKernelG_neg hσ hγ hx

/-- Second derivative of `convKernelG μ σ γ` at any `x < Real.log γ` (`0 < σ`, `0 < γ`). -/
theorem hasDerivAt_deriv_convKernelG {μ σ γ x : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hx : x < Real.log γ) :
    HasDerivAt (deriv (convKernelG μ σ γ))
      (-(Real.exp (x - (Real.log (γ - Real.exp x) - μ) ^ 2 / (2 * σ ^ 2)) *
        (γ * σ ^ 2 + Real.exp x * Real.log (γ - Real.exp x) - μ * Real.exp x)) /
        (Real.sqrt (2 * Real.pi) * σ ^ 3 * (γ - Real.exp x) ^ 2)) x := by
  have hsub_pos : 0 < γ - Real.exp x :=
    sub_pos.mpr (by rw [← Real.exp_log hγ]; exact Real.exp_lt_exp.mpr hx)
  have hd_sub : HasDerivAt (fun t : ℝ ↦ γ - Real.exp t) (-Real.exp x) x :=
    ((hasDerivAt_const x γ).sub (Real.hasDerivAt_exp x)).congr_deriv (zero_sub _)
  have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (γ - Real.exp t))
      (-Real.exp x / (γ - Real.exp x)) x := hd_sub.log hsub_pos.ne'
  have hd_sq : HasDerivAt (fun t : ℝ ↦ (Real.log (γ - Real.exp t) - μ) ^ 2)
      (2 * (Real.log (γ - Real.exp x) - μ) * (-Real.exp x / (γ - Real.exp x))) x :=
    ((hd_log.sub_const μ).pow 2).congr_deriv (by ring)
  have hd_num : HasDerivAt
      (fun t : ℝ ↦ Real.exp (t - (Real.log (γ - Real.exp t) - μ) ^ 2 / (2 * σ ^ 2)))
      (Real.exp (x - (Real.log (γ - Real.exp x) - μ) ^ 2 / (2 * σ ^ 2)) *
        (1 - (2 * (Real.log (γ - Real.exp x) - μ) * (-Real.exp x / (γ - Real.exp x))) /
          (2 * σ ^ 2))) x :=
    ((hasDerivAt_id x).sub (hd_sq.div_const (2 * σ ^ 2))).exp
  have hd_den : HasDerivAt (fun t : ℝ ↦ Real.sqrt (2 * Real.pi) * σ * (γ - Real.exp t))
      (Real.sqrt (2 * Real.pi) * σ * (-Real.exp x)) x :=
    hd_sub.const_mul (Real.sqrt (2 * Real.pi) * σ)
  have hd_quot := (hd_num.div hd_den (by positivity)).neg
  have hev : (fun t : ℝ ↦ -(Real.exp (t - (Real.log (γ - Real.exp t) - μ) ^ 2 / (2 * σ ^ 2)) /
      (Real.sqrt (2 * Real.pi) * σ * (γ - Real.exp t)))) =ᶠ[𝓝 x]
      deriv (convKernelG μ σ γ) := by
    filter_upwards [Iio_mem_nhds hx] with t ht using (deriv_convKernelG hσ hγ ht).symm
  refine (hd_quot.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have : σ ≠ 0 := hσ.ne'
  have : γ - Real.exp x ≠ 0 := hsub_pos.ne'
  have : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp; ring

/-- Explicit formula for `deriv (deriv (convKernelG μ σ γ)) x` on `(-∞, Real.log γ)`. -/
theorem deriv_deriv_convKernelG {μ σ γ x : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hx : x < Real.log γ) :
    deriv (deriv (convKernelG μ σ γ)) x =
      -(Real.exp (x - (Real.log (γ - Real.exp x) - μ) ^ 2 / (2 * σ ^ 2)) *
        (γ * σ ^ 2 + Real.exp x * Real.log (γ - Real.exp x) - μ * Real.exp x)) /
        (Real.sqrt (2 * Real.pi) * σ ^ 3 * (γ - Real.exp x) ^ 2) :=
  (hasDerivAt_deriv_convKernelG hσ hγ hx).deriv

private def scaledInflectionFn (μ σ γ x : ℝ) : ℝ :=
  γ * σ ^ 2 * Real.exp (-x) + Real.log (γ - Real.exp x) - μ

private lemma mul_exp_scaledInflectionFn (μ σ γ x : ℝ) :
    Real.exp x * scaledInflectionFn μ σ γ x =
      γ * σ ^ 2 + Real.exp x * Real.log (γ - Real.exp x) - μ * Real.exp x := by
  have hexp : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  dsimp only [scaledInflectionFn]
  linear_combination γ * σ ^ 2 * hexp

private lemma strictAntiOn_scaledInflectionFn {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    StrictAntiOn (scaledInflectionFn μ σ γ) (Iio (Real.log γ)) := by
  intro x₁ _ x₂ hx₂ hlt
  have hexp₂ : Real.exp x₂ < γ := by rw [← Real.exp_log hγ]; exact Real.exp_lt_exp.mpr hx₂
  have h1 : γ * σ ^ 2 * Real.exp (-x₂) < γ * σ ^ 2 * Real.exp (-x₁) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hlt)) (by positivity)
  have h2 : Real.log (γ - Real.exp x₂) < Real.log (γ - Real.exp x₁) :=
    Real.log_lt_log (sub_pos.mpr hexp₂) (sub_lt_sub_left (Real.exp_lt_exp.mpr hlt) γ)
  dsimp only [scaledInflectionFn]; linarith

private lemma continuousOn_scaledInflectionFn {μ σ γ : ℝ} (hγ : 0 < γ) :
    ContinuousOn (scaledInflectionFn μ σ γ) (Iio (Real.log γ)) := by
  refine ((continuous_const.mul
    (Real.continuous_exp.comp continuous_neg)).continuousOn.add ?_).sub continuousOn_const
  refine ContinuousOn.log (continuousOn_const.sub Real.continuous_exp.continuousOn) fun x hx ↦ ?_
  have : Real.exp x < γ := by rw [← Real.exp_log hγ]; exact Real.exp_lt_exp.mpr hx
  linarith

private lemma exists_scaledInflectionFn_eq_zero (μ : ℝ) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    ∃ x₀ < Real.log γ, scaledInflectionFn μ σ γ x₀ = 0 := by
  have hbot : Tendsto (scaledInflectionFn μ σ γ) atBot atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ γ * σ ^ 2 * Real.exp (-x)) atBot atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
    have hsub : Tendsto (fun x : ℝ ↦ γ - Real.exp x) atBot (𝓝 γ) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub Real.tendsto_exp_atBot
    exact (h1.atTop_add ((hsub.log hγ.ne').sub (tendsto_const_nhds (x := μ)))).congr fun x ↦ by
      dsimp only [scaledInflectionFn]; ring
  obtain ⟨a, ha_lt, ha_pos⟩ :=
    ((eventually_lt_atBot (Real.log γ)).and (hbot.eventually_gt_atTop 0)).exists
  have htop : Tendsto (scaledInflectionFn μ σ γ) (𝓝[<] (Real.log γ)) atBot := by
    have h1 : Tendsto (fun x : ℝ ↦ γ * σ ^ 2 * Real.exp (-x) - μ) (𝓝[<] (Real.log γ))
        (𝓝 (γ * σ ^ 2 * Real.exp (-Real.log γ) - μ)) :=
      (((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).sub
        continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    have hsub : Tendsto (fun x : ℝ ↦ γ - Real.exp x) (𝓝[<] (Real.log γ)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc := (tendsto_const_nhds (x := γ)).sub (Real.continuous_exp.tendsto (Real.log γ))
        rw [Real.exp_log hγ, sub_self] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_pos.mpr (by rw [← Real.exp_log hγ]; exact Real.exp_lt_exp.mpr hx)
    exact (h1.add_atBot (Real.tendsto_log_nhdsGT_zero.comp hsub)).congr fun x ↦ by
      dsimp only [scaledInflectionFn, Function.comp_apply]; ring
  have : (𝓝[<] (Real.log γ)).NeBot := nhdsLT_neBot (Real.log γ)
  obtain ⟨b, hb_mem, hb_neg⟩ :=
    ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT ha_lt)).and
      (htop.eventually_lt_atBot 0)).exists
  have hcont : ContinuousOn (scaledInflectionFn μ σ γ) (Icc a b) :=
    (continuousOn_scaledInflectionFn hγ).mono fun _ hx ↦ hx.2.trans_lt hb_mem.2
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ :=
    intermediate_value_Icc' hb_mem.1.le hcont ⟨hb_neg.le, ha_pos.le⟩
  exact ⟨x₀, hx₀_mem.2.trans_lt hb_mem.2, hx₀_eq⟩

/-- Unique inflection point `x_0 < Real.log γ` of `convKernelG μ σ γ` solving
`γ * σ ^ 2 + Real.exp x_0 * Real.log (γ - Real.exp x_0) - μ * Real.exp x_0 = 0` for `0 < σ` and
`0 < γ` (defaulting to `0` outside `0 < σ ∧ 0 < γ`). -/
def inflectionPoint (μ σ γ : ℝ) : ℝ :=
  if h : 0 < σ ∧ 0 < γ then Classical.choose (exists_scaledInflectionFn_eq_zero μ h.1 h.2) else 0

private lemma scaledInflectionFn_inflectionPoint_eq_zero (μ : ℝ) {σ γ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) :
    scaledInflectionFn μ σ γ (inflectionPoint μ σ γ) = 0 := by
  rw [inflectionPoint]
  split_ifs with h
  · exact (Classical.choose_spec (exists_scaledInflectionFn_eq_zero μ h.1 h.2)).2
  · exact (h ⟨hσ, hγ⟩).elim

/-- For `0 < σ` and `0 < γ`, `inflectionPoint μ σ γ < Real.log γ`. -/
theorem inflectionPoint_lt_log {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    inflectionPoint μ σ γ < Real.log γ := by
  rw [inflectionPoint]
  split_ifs with h
  · exact (Classical.choose_spec (exists_scaledInflectionFn_eq_zero μ h.1 h.2)).1
  · exact (h ⟨hσ, hγ⟩).elim

/-- `inflectionPoint μ σ γ` satisfies the defining inflection-point equation
`γ * σ ^ 2 + Real.exp x_0 * Real.log (γ - Real.exp x_0) - μ * Real.exp x_0 = 0` (`0 < σ`,
`0 < γ`). -/
theorem inflectionPoint_eq_zero_root {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    γ * σ ^ 2 + Real.exp (inflectionPoint μ σ γ) *
      Real.log (γ - Real.exp (inflectionPoint μ σ γ)) -
      μ * Real.exp (inflectionPoint μ σ γ) = 0 := by
  rw [← mul_exp_scaledInflectionFn, scaledInflectionFn_inflectionPoint_eq_zero μ hσ hγ, mul_zero]

/-- Uniqueness of `inflectionPoint`: any `x < Real.log γ` solving the inflection-point equation
equals `inflectionPoint μ σ γ` (`0 < σ`, `0 < γ`). -/
theorem eq_inflectionPoint_of_eq_zero {μ σ γ x : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hx : x < Real.log γ)
    (hroot : γ * σ ^ 2 + Real.exp x * Real.log (γ - Real.exp x) - μ * Real.exp x = 0) :
    x = inflectionPoint μ σ γ := by
  rw [← mul_exp_scaledInflectionFn] at hroot
  have hscaled : scaledInflectionFn μ σ γ x = 0 :=
    (mul_eq_zero.mp hroot).resolve_left (Real.exp_ne_zero x)
  have hx₀ : inflectionPoint μ σ γ < Real.log γ := inflectionPoint_lt_log hσ hγ
  have hx₀_eq := scaledInflectionFn_inflectionPoint_eq_zero μ hσ hγ
  rcases lt_trichotomy x (inflectionPoint μ σ γ) with hlt | rfl | hgt
  · linarith [strictAntiOn_scaledInflectionFn (μ := μ) hσ hγ hx hx₀ hlt]
  · rfl
  · linarith [strictAntiOn_scaledInflectionFn (μ := μ) hσ hγ hx₀ hx hgt]

/-- Existence and uniqueness of the root `x_0 ∈ (-∞, Real.log γ)` of the inflection-point
equation (`0 < σ`, `0 < γ`). -/
theorem existsUnique_inflectionPoint {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    ∃! x : ℝ, x < Real.log γ ∧
      γ * σ ^ 2 + Real.exp x * Real.log (γ - Real.exp x) - μ * Real.exp x = 0 :=
  ⟨inflectionPoint μ σ γ, ⟨inflectionPoint_lt_log hσ hγ, inflectionPoint_eq_zero_root hσ hγ⟩,
    fun _ hx ↦ eq_inflectionPoint_of_eq_zero hσ hγ hx.1 hx.2⟩

private lemma deriv_deriv_convKernelG_neg_of_lt {μ σ γ x : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hx : x < inflectionPoint μ σ γ) :
    deriv (deriv (convKernelG μ σ γ)) x < 0 := by
  have hx₀ : inflectionPoint μ σ γ < Real.log γ := inflectionPoint_lt_log hσ hγ
  have hx_lt : x < Real.log γ := hx.trans hx₀
  have hscaled_pos : 0 < scaledInflectionFn μ σ γ x := by
    rw [← scaledInflectionFn_inflectionPoint_eq_zero μ hσ hγ]
    exact strictAntiOn_scaledInflectionFn hσ hγ hx_lt hx₀ hx
  have hnum_pos : 0 < γ * σ ^ 2 + Real.exp x * Real.log (γ - Real.exp x) - μ * Real.exp x := by
    rw [← mul_exp_scaledInflectionFn]; exact mul_pos (Real.exp_pos x) hscaled_pos
  have hsub_pos : 0 < γ - Real.exp x :=
    sub_pos.mpr (by rw [← Real.exp_log hγ]; exact Real.exp_lt_exp.mpr hx_lt)
  rw [deriv_deriv_convKernelG hσ hγ hx_lt, neg_div]
  exact neg_neg_of_pos (div_pos (mul_pos (Real.exp_pos _) hnum_pos) (by positivity))

private lemma deriv_deriv_convKernelG_pos_of_gt {μ σ γ x : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hx₁ : inflectionPoint μ σ γ < x) (hx₂ : x < Real.log γ) :
    0 < deriv (deriv (convKernelG μ σ γ)) x := by
  have hx₀ : inflectionPoint μ σ γ < Real.log γ := inflectionPoint_lt_log hσ hγ
  have hscaled_neg : scaledInflectionFn μ σ γ x < 0 := by
    rw [← scaledInflectionFn_inflectionPoint_eq_zero μ hσ hγ]
    exact strictAntiOn_scaledInflectionFn hσ hγ hx₀ hx₂ hx₁
  have hnum_neg : γ * σ ^ 2 + Real.exp x * Real.log (γ - Real.exp x) - μ * Real.exp x < 0 := by
    rw [← mul_exp_scaledInflectionFn]; exact mul_neg_of_pos_of_neg (Real.exp_pos x) hscaled_neg
  have hsub_pos : 0 < γ - Real.exp x :=
    sub_pos.mpr (by rw [← Real.exp_log hγ]; exact Real.exp_lt_exp.mpr hx₂)
  rw [deriv_deriv_convKernelG hσ hγ hx₂]
  exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _) hnum_neg)) (by positivity)

/-- At `x = inflectionPoint μ σ γ`, the second derivative of `convKernelG μ σ γ` vanishes. -/
theorem deriv_deriv_convKernelG_inflectionPoint {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    deriv (deriv (convKernelG μ σ γ)) (inflectionPoint μ σ γ) = 0 := by
  rw [deriv_deriv_convKernelG hσ hγ (inflectionPoint_lt_log hσ hγ),
    inflectionPoint_eq_zero_root hσ hγ, mul_zero, neg_zero, zero_div]

/-- `deriv (convKernelG μ σ γ)` is strictly decreasing on `(-∞, inflectionPoint μ σ γ]`
(`0 < σ`, `0 < γ`). -/
theorem strictAntiOn_deriv_convKernelG_Iic_inflectionPoint {μ σ γ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) :
    StrictAntiOn (deriv (convKernelG μ σ γ)) (Iic (inflectionPoint μ σ γ)) := by
  have hx₀ : inflectionPoint μ σ γ < Real.log γ := inflectionPoint_lt_log hσ hγ
  have hcont : ContinuousOn (deriv (convKernelG μ σ γ)) (Iic (inflectionPoint μ σ γ)) :=
    fun _ hx ↦ (hasDerivAt_deriv_convKernelG hσ hγ
      (hx.trans_lt hx₀)).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Iic _) hcont ?_
  rw [interior_Iic]
  exact fun _ hx ↦ deriv_deriv_convKernelG_neg_of_lt hσ hγ hx

/-- `deriv (convKernelG μ σ γ)` is monotonically non-increasing (`AntitoneOn`) on
`(-∞, inflectionPoint μ σ γ]` (`0 < σ`, `0 < γ`). -/
theorem antitoneOn_deriv_convKernelG_Iic_inflectionPoint {μ σ γ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) :
    AntitoneOn (deriv (convKernelG μ σ γ)) (Iic (inflectionPoint μ σ γ)) :=
  (strictAntiOn_deriv_convKernelG_Iic_inflectionPoint hσ hγ).antitoneOn

/-- `convKernelG μ σ γ` is strictly concave on `(-∞, inflectionPoint μ σ γ]` (`0 < σ`,
`0 < γ`). -/
theorem strictConcaveOn_convKernelG_Iic_inflectionPoint {μ σ γ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) :
    StrictConcaveOn ℝ (Iic (inflectionPoint μ σ γ)) (convKernelG μ σ γ) := by
  have hx₀ : inflectionPoint μ σ γ < Real.log γ := inflectionPoint_lt_log hσ hγ
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Iic _)
    ((continuousOn_convKernelG hσ hγ).mono fun _ hx ↦ hx.trans_lt hx₀) ?_
  rw [interior_Iic]
  exact (strictAntiOn_deriv_convKernelG_Iic_inflectionPoint hσ hγ).mono Iio_subset_Iic_self

/-- `convKernelG μ σ γ` is concave on `(-∞, inflectionPoint μ σ γ]` (`0 < σ`, `0 < γ`). -/
theorem concaveOn_convKernelG_Iic_inflectionPoint {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    ConcaveOn ℝ (Iic (inflectionPoint μ σ γ)) (convKernelG μ σ γ) :=
  (strictConcaveOn_convKernelG_Iic_inflectionPoint hσ hγ).concaveOn

/-- `convKernelG μ σ γ` is strictly convex on `(inflectionPoint μ σ γ, Real.log γ)` (`0 < σ`,
`0 < γ`). -/
theorem strictConvexOn_convKernelG_Ioo_inflectionPoint_log {μ σ γ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) :
    StrictConvexOn ℝ (Ioo (inflectionPoint μ σ γ) (Real.log γ)) (convKernelG μ σ γ) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioo _ _)
    ((continuousOn_convKernelG hσ hγ).mono Ioo_subset_Iio_self) fun x hx ↦ ?_
  simpa only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply] using
    deriv_deriv_convKernelG_pos_of_gt hσ hγ hx.1 hx.2

/-- `convKernelG μ σ γ` is not concave on `(inflectionPoint μ σ γ, Real.log γ)` (`0 < σ`,
`0 < γ`). -/
theorem not_concaveOn_convKernelG_Ioo_inflectionPoint_log {μ σ γ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) :
    ¬ ConcaveOn ℝ (Ioo (inflectionPoint μ σ γ) (Real.log γ)) (convKernelG μ σ γ) := by
  intro hconc
  set x₀ := inflectionPoint μ σ γ
  have hx₀ : x₀ < Real.log γ := inflectionPoint_lt_log hσ hγ
  let u := (2 * x₀ + Real.log γ) / 3
  let v := (x₀ + 2 * Real.log γ) / 3
  have hu : u ∈ Ioo x₀ (Real.log γ) := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hv : v ∈ Ioo x₀ (Real.log γ) := ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
  have huv : u ≠ v := by dsimp [u, v]; linarith
  have h1 := (strictConvexOn_convKernelG_Ioo_inflectionPoint_log (μ := μ) hσ hγ).2 hu hv huv
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h2 := hconc.2 hu hv
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  linarith

/-- `convKernelG μ σ γ` is not concave on `(inflectionPoint μ σ γ, Real.log γ]` (`0 < σ`,
`0 < γ`). -/
theorem not_concaveOn_convKernelG_Ioc_inflectionPoint_log {μ σ γ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) :
    ¬ ConcaveOn ℝ (Ioc (inflectionPoint μ σ γ) (Real.log γ)) (convKernelG μ σ γ) :=
  fun hconc ↦ not_concaveOn_convKernelG_Ioo_inflectionPoint_log hσ hγ
    (hconc.subset Ioo_subset_Ioc_self (convex_Ioo _ _))

/-- Conditional Jensen inequality on `(-∞, inflectionPoint μ σ γ]`: for any probability measure
`ν` on `ℝ` supported almost surely on `(-∞, inflectionPoint μ σ γ]` with integrable identity and
integrable `convKernelG μ σ γ` (`0 < σ`, `0 < γ`),
`∫ x, convKernelG μ σ γ x ∂ν ≤ convKernelG μ σ γ (∫ x, x ∂ν)`. -/
theorem integral_convKernelG_le_of_ae_le_inflectionPoint {μ σ γ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmem : ∀ᵐ x ∂ν, x ≤ inflectionPoint μ σ γ)
    (hid : Integrable (fun x : ℝ ↦ x) ν)
    (hg : Integrable (convKernelG μ σ γ) ν) :
    ∫ x, convKernelG μ σ γ x ∂ν ≤ convKernelG μ σ γ (∫ x, x ∂ν) := by
  apply (concaveOn_convKernelG_Iic_inflectionPoint hσ hγ).le_map_integral
  all_goals first
    | exact (continuousOn_convKernelG hσ hγ).mono fun _ hx ↦
        hx.trans_lt (inflectionPoint_lt_log hσ hγ)
    | exact isClosed_Iic
    | exact hmem
    | exact hid
    | exact hg

/-- Inflection gap `ε = Real.log γ - inflectionPoint μ σ γ` measuring the width of the
non-concave region `(x_0, Real.log γ]`. -/
def inflectionGap (μ σ γ : ℝ) : ℝ :=
  Real.log γ - inflectionPoint μ σ γ

/-- Defining formula for `inflectionGap`. -/
theorem inflectionGap_def (μ σ γ : ℝ) :
    inflectionGap μ σ γ = Real.log γ - inflectionPoint μ σ γ := by rw [inflectionGap]

/-- For `0 < σ` and `0 < γ`, `0 < inflectionGap μ σ γ`. -/
theorem inflectionGap_pos {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    0 < inflectionGap μ σ γ :=
  by rw [inflectionGap_def]; exact sub_pos.mpr (inflectionPoint_lt_log hσ hγ)

private lemma inflectionGap_spec_eq {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    σ ^ 2 * Real.exp (inflectionGap μ σ γ) + Real.log (1 - Real.exp (-inflectionGap μ σ γ)) =
      μ - Real.log γ := by
  set ε := inflectionGap μ σ γ
  have hε : 0 < ε := inflectionGap_pos hσ hγ
  have hx₀ : inflectionPoint μ σ γ = Real.log γ - ε := by
    dsimp only [ε]; rw [inflectionGap_def]; ring
  have h0 := scaledInflectionFn_inflectionPoint_eq_zero μ hσ hγ
  dsimp only [scaledInflectionFn] at h0
  rw [hx₀] at h0
  have hexp1 : γ * σ ^ 2 * Real.exp (-(Real.log γ - ε)) = σ ^ 2 * Real.exp ε := by
    rw [show -(Real.log γ - ε) = ε - Real.log γ by ring, Real.exp_sub, Real.exp_log hγ]
    field_simp
  have hexp2 : γ - Real.exp (Real.log γ - ε) = γ * (1 - Real.exp (-ε)) := by
    rw [show Real.log γ - ε = Real.log γ + (-ε) by ring, Real.exp_add, Real.exp_log hγ]; ring
  have h1m_pos : 0 < 1 - Real.exp (-ε) :=
    sub_pos.mpr (by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (neg_neg_of_pos hε))
  rw [hexp1, hexp2, Real.log_mul hγ.ne' h1m_pos.ne'] at h0
  linarith

private lemma strictMono_gapAux {σ : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (fun ε : ℝ ↦ σ ^ 2 * Real.exp ε + Real.log (1 - Real.exp (-ε))) (Ioi 0) := by
  intro ε₁ hε₁ ε₂ _ hlt
  have h1 : σ ^ 2 * Real.exp ε₁ < σ ^ 2 * Real.exp ε₂ :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlt) (sq_pos_of_pos hσ)
  have hpos₁ : 0 < 1 - Real.exp (-ε₁) :=
    sub_pos.mpr (by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (neg_neg_of_pos hε₁))
  have h2 : Real.log (1 - Real.exp (-ε₁)) < Real.log (1 - Real.exp (-ε₂)) :=
    Real.log_lt_log hpos₁ (sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg hlt)) 1)
  linarith

/-- `inflectionGap μ σ γ` strictly decreases as `γ > 0` increases (`0 < σ`). -/
theorem inflectionGap_strictAnti_gamma {μ σ γ₁ γ₂ : ℝ} (hσ : 0 < σ) (hγ₁ : 0 < γ₁)
    (hlt : γ₁ < γ₂) :
    inflectionGap μ σ γ₂ < inflectionGap μ σ γ₁ := by
  have hγ₂ : 0 < γ₂ := hγ₁.trans hlt
  have heq₁ := inflectionGap_spec_eq (μ := μ) hσ hγ₁
  have heq₂ := inflectionGap_spec_eq (μ := μ) hσ hγ₂
  have hrhs : μ - Real.log γ₂ < μ - Real.log γ₁ := sub_lt_sub_left (Real.log_lt_log hγ₁ hlt) μ
  by_contra hge
  linarith [(strictMono_gapAux hσ).monotoneOn (inflectionGap_pos hσ hγ₁)
    (inflectionGap_pos hσ hγ₂) (not_lt.mp hge)]

/-- `inflectionGap μ σ γ` strictly decreases as `σ > 0` increases (`0 < γ`). -/
theorem inflectionGap_strictAnti_sigma {μ σ₁ σ₂ γ : ℝ} (hγ : 0 < γ) (hσ₁ : 0 < σ₁)
    (hlt : σ₁ < σ₂) :
    inflectionGap μ σ₂ γ < inflectionGap μ σ₁ γ := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hlt
  have heq₁ := inflectionGap_spec_eq (μ := μ) hσ₁ hγ
  have heq₂ := inflectionGap_spec_eq (μ := μ) hσ₂ hγ
  have hsq : σ₁ ^ 2 * Real.exp (inflectionGap μ σ₂ γ) <
      σ₂ ^ 2 * Real.exp (inflectionGap μ σ₂ γ) :=
    mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt hσ₁.le (by decide : 2 ≠ 0)) (Real.exp_pos _)
  by_contra hge
  linarith [(strictMono_gapAux hσ₁).monotoneOn (inflectionGap_pos hσ₁ hγ)
    (inflectionGap_pos hσ₂ hγ) (not_lt.mp hge)]

/-! ### Recursive approximation for `N > 2` and Farley comparison (Section III.B) -/

/-- Recursive threshold sequence `γ_{k+1}` starting at `γ_1 = γ` (`k = 0`) and updating by
`γ_{k+2} = γ_{k+1} - Real.exp (truncGaussianMean μ σ γ_{k+1})`. -/
def recursiveThreshold (μ σ γ : ℝ) : ℕ → ℝ
  | 0 => γ
  | k + 1 => recursiveThreshold μ σ γ k -
      Real.exp (truncGaussianMean μ σ (recursiveThreshold μ σ γ k))

/-- Initial recursive threshold `recursiveThreshold μ σ γ 0 = γ`. -/
@[simp]
theorem recursiveThreshold_zero (μ σ γ : ℝ) :
    recursiveThreshold μ σ γ 0 = γ := by rw [recursiveThreshold]

/-- One-step recurrence for `recursiveThreshold`. -/
@[simp]
theorem recursiveThreshold_succ (μ σ γ : ℝ) (k : ℕ) :
    recursiveThreshold μ σ γ (k + 1) =
      recursiveThreshold μ σ γ k -
        Real.exp (truncGaussianMean μ σ (recursiveThreshold μ σ γ k)) := by
  rw [recursiveThreshold]

/-- Every step of `recursiveThreshold μ σ γ` strictly decreases (`StrictAnti`). -/
theorem recursiveThreshold_strictAnti (μ σ γ : ℝ) :
    StrictAnti (recursiveThreshold μ σ γ) :=
  strictAnti_nat_of_succ_lt fun k ↦ by
    rw [recursiveThreshold_succ]
    linarith [Real.exp_pos (truncGaussianMean μ σ (recursiveThreshold μ σ γ k))]

/-- For all `μ : ℝ`, `0 < σ`, `0 < γ`, and `k : ℕ`, `0 < recursiveThreshold μ σ γ k`. -/
theorem recursiveThreshold_pos {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (k : ℕ) :
    0 < recursiveThreshold μ σ γ k := by
  induction k with
  | zero => exact hγ
  | succ k ih => rw [recursiveThreshold_succ]; exact sub_exp_truncGaussianMean_pos hσ ih

/-- Second-stage threshold `γ_2 = γ - Real.exp (truncGaussianMean μ σ γ)`. -/
def gammaTwo (μ σ γ : ℝ) : ℝ :=
  γ - Real.exp (truncGaussianMean μ σ γ)

/-- Defining formula for `gammaTwo`. -/
theorem gammaTwo_def (μ σ γ : ℝ) :
    gammaTwo μ σ γ = γ - Real.exp (truncGaussianMean μ σ γ) := by rw [gammaTwo]

/-- `gammaTwo μ σ γ` coincides with `recursiveThreshold μ σ γ 1`. -/
theorem gammaTwo_eq_recursiveThreshold_one (μ σ γ : ℝ) :
    gammaTwo μ σ γ = recursiveThreshold μ σ γ 1 := by
  rw [gammaTwo_def, recursiveThreshold_succ, recursiveThreshold_zero]

/-- Positivity `0 < gammaTwo μ σ γ` for all `μ : ℝ`, `0 < σ`, and `0 < γ`. -/
theorem gammaTwo_pos {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) : 0 < gammaTwo μ σ γ := by
  rw [gammaTwo_def]; exact sub_exp_truncGaussianMean_pos hσ hγ

/-- Third-stage normalization constant
`C_3(γ) = 1 - gaussianQ ((Real.log (gammaTwo μ σ γ) - μ) / σ)`. -/
def cThree (μ σ γ : ℝ) : ℝ :=
  truncNormConst μ σ (gammaTwo μ σ γ)

/-- Defining formula for `cThree`. -/
theorem cThree_def (μ σ γ : ℝ) :
    cThree μ σ γ = truncNormConst μ σ (gammaTwo μ σ γ) := by rw [cThree]

/-- Closed-form `gaussianQ` expression for `cThree`. -/
theorem cThree_eq_one_sub_gaussianQ (μ σ γ : ℝ) :
    cThree μ σ γ = 1 - gaussianQ ((Real.log (gammaTwo μ σ γ) - μ) / σ) := by
  rw [cThree_def, truncNormConst_def]

/-- Integral representation `C_3(γ) = ∫ x in Iic (Real.log (gammaTwo μ σ γ)), f_X(x)`
(`0 < σ`). -/
theorem cThree_eq_integral_Iic {μ σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    ∫ x in Iic (Real.log (gammaTwo μ σ γ)),
      gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x = cThree μ σ γ := by
  rw [cThree_def, truncNormConst_eq_integral_Iic hσ]

/-- Third-stage truncated Gaussian density `h_3(x) = f_X(x) / C_3(γ)` on
`(-∞, Real.log (gammaTwo μ σ γ)]`. -/
def truncGaussianPDFThree (μ σ γ x : ℝ) : ℝ :=
  truncGaussianPDFReal μ σ (gammaTwo μ σ γ) x

/-- Defining formula for `truncGaussianPDFThree`. -/
theorem truncGaussianPDFThree_def (μ σ γ x : ℝ) :
    truncGaussianPDFThree μ σ γ x = truncGaussianPDFReal μ σ (gammaTwo μ σ γ) x := by
  rw [truncGaussianPDFThree]

/-- For `0 < σ`, `truncGaussianPDFThree μ σ γ` integrates to `1` over `ℝ`. -/
theorem integral_truncGaussianPDFThree_eq_one {μ σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    ∫ x : ℝ, truncGaussianPDFThree μ σ γ x = 1 := by
  simp_rw [truncGaussianPDFThree_def]; exact integral_truncGaussianPDFReal_eq_one hσ _

/-- Third-stage truncated Gaussian mean `μ_3(γ) = truncGaussianMean μ σ (gammaTwo μ σ γ)`. -/
def muThree (μ σ γ : ℝ) : ℝ :=
  truncGaussianMean μ σ (gammaTwo μ σ γ)

/-- Defining formula for `muThree`. -/
theorem muThree_def (μ σ γ : ℝ) :
    muThree μ σ γ = truncGaussianMean μ σ (gammaTwo μ σ γ) := by rw [muThree]

/-- Unsimplified integral quotient formula for `muThree` (`0 < σ`). -/
theorem integral_mul_truncGaussianPDFThree_eq_div {μ σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    ∫ x in Iic (Real.log (gammaTwo μ σ γ)), x * truncGaussianPDFThree μ σ γ x =
      (1 / cThree μ σ γ) *
        (μ * (1 - gaussianQ ((Real.log (gammaTwo μ σ γ) - μ) / σ)) -
          (σ / Real.sqrt (2 * Real.pi)) *
            Real.exp (-(Real.log (gammaTwo μ σ γ) - μ) ^ 2 / (2 * σ ^ 2))) := by
  simp_rw [truncGaussianPDFThree_def, cThree_def]
  exact integral_mul_truncGaussianPDFReal_eq_div hσ (gammaTwo μ σ γ)

/-- Simplified integral formula `∫ x, x * h_3(x) = muThree μ σ γ` (`0 < σ`). -/
theorem integral_mul_truncGaussianPDFThree_eq_muThree {μ σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    ∫ x : ℝ, x * truncGaussianPDFThree μ σ γ x = muThree μ σ γ := by
  simp_rw [truncGaussianPDFThree_def, muThree_def]
  exact integral_mul_truncGaussianPDFReal_eq_truncGaussianMean hσ (gammaTwo μ σ γ)

/-- Explicit closed-form difference expression for `muThree`. -/
theorem muThree_eq_sub (μ σ γ : ℝ) :
    muThree μ σ γ =
      μ - σ / (Real.sqrt (2 * Real.pi) * cThree μ σ γ) *
        Real.exp (-(Real.log (gammaTwo μ σ γ) - μ) ^ 2 / (2 * σ ^ 2)) := by
  rw [muThree_def, cThree_def, truncGaussianMean_def]

/-- Positivity of `gammaTwo μ σ γ - Real.exp (muThree μ σ γ)` (`0 < σ`, `0 < γ`). -/
theorem sub_exp_muThree_pos {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    0 < gammaTwo μ σ γ - Real.exp (muThree μ σ γ) := by
  rw [muThree_def]; exact sub_exp_truncGaussianMean_pos hσ (gammaTwo_pos hσ hγ)

/-- First-stage `N = 3` integral approximation obtained by substituting `approxCdfTwo` into the
`S_3 = S_2 + e^{X_3}` convolution. -/
def approxCdfThreeIntegral (μ σ γ : ℝ) : ℝ :=
  truncNormConst μ σ γ *
    ∫ x in Iio (Real.log (gammaTwo μ σ γ)),
      (1 - gaussianQ ((Real.log (gammaTwo μ σ γ - Real.exp x) - μ) / σ)) *
        gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x

/-- Defining formula for `approxCdfThreeIntegral`. -/
theorem approxCdfThreeIntegral_def (μ σ γ : ℝ) :
    approxCdfThreeIntegral μ σ γ =
      truncNormConst μ σ γ *
        ∫ x in Iio (Real.log (gammaTwo μ σ γ)),
          (1 - gaussianQ ((Real.log (gammaTwo μ σ γ - Real.exp x) - μ) / σ)) *
            gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x := by
  rw [approxCdfThreeIntegral]

/-- `approxCdfThreeIntegral` equals `C_2(γ)` times the exact `N = 2` sum CDF at `gammaTwo μ σ γ`
(`0 < σ`, `0 < γ`). -/
theorem approxCdfThreeIntegral_eq_mul_cdf_two {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    approxCdfThreeIntegral μ σ γ =
      truncNormConst μ σ γ *
        cdf (sumLogNormalMeasure 2 (fun _ ↦ μ)
          (fun _ ↦ NNReal.mk (σ ^ 2) (sq_nonneg σ))) (gammaTwo μ σ γ) := by
  rw [approxCdfThreeIntegral_def,
    cdf_sumLogNormalMeasure_two_eq_integral_convKernelG hσ (gammaTwo_pos hσ hγ)]
  simp_rw [convKernelG_def]

/-- Expectation representation of `approxCdfThreeIntegral` under `truncGaussianMeasure` at
`gammaTwo μ σ γ` (`0 < σ`, `0 < γ`). -/
theorem approxCdfThreeIntegral_eq_mul_expectation {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    approxCdfThreeIntegral μ σ γ =
      cThree μ σ γ * truncNormConst μ σ γ *
        ∫ x, convKernelG μ σ (gammaTwo μ σ γ) x ∂truncGaussianMeasure μ σ (gammaTwo μ σ γ) := by
  rw [approxCdfThreeIntegral_eq_mul_cdf_two hσ hγ,
    cdf_sumLogNormalMeasure_two_eq_mul_expectation hσ (gammaTwo_pos hσ hγ), cThree_def]; ring

/-- Closed-form `N = 3` CDF approximation
`C_3(γ) * C_2(γ) * (1 - gaussianQ ((Real.log (gammaTwo - exp muThree) - μ) / σ))`. -/
def approxCdfThree (μ σ γ : ℝ) : ℝ :=
  cThree μ σ γ * truncNormConst μ σ γ *
    (1 - gaussianQ ((Real.log (gammaTwo μ σ γ - Real.exp (muThree μ σ γ)) - μ) / σ))

/-- Defining formula for `approxCdfThree`. -/
theorem approxCdfThree_def (μ σ γ : ℝ) :
    approxCdfThree μ σ γ =
      cThree μ σ γ * truncNormConst μ σ γ *
        (1 - gaussianQ ((Real.log (gammaTwo μ σ γ - Real.exp (muThree μ σ γ)) - μ) / σ)) := by
  rw [approxCdfThree]

/-- `approxCdfThree` equals
`C_3(γ) * C_2(γ) * convKernelG μ σ (gammaTwo μ σ γ) (muThree μ σ γ)`. -/
theorem approxCdfThree_eq_mul_convKernelG (μ σ γ : ℝ) :
    approxCdfThree μ σ γ =
      cThree μ σ γ * truncNormConst μ σ γ *
        convKernelG μ σ (gammaTwo μ σ γ) (muThree μ σ γ) := by
  rw [approxCdfThree_def, convKernelG_def]

/-- General `N`-summand recursive closed-form CDF approximation
`∏ k ∈ Finset.range N, truncNormConst μ σ (recursiveThreshold μ σ γ k)`. -/
def recursiveApproxCdf (N : ℕ) (μ σ γ : ℝ) : ℝ :=
  ∏ k ∈ Finset.range N, truncNormConst μ σ (recursiveThreshold μ σ γ k)

/-- Defining product formula for `recursiveApproxCdf`. -/
theorem recursiveApproxCdf_def (N : ℕ) (μ σ γ : ℝ) :
    recursiveApproxCdf N μ σ γ =
      ∏ k ∈ Finset.range N, truncNormConst μ σ (recursiveThreshold μ σ γ k) := by
  rw [recursiveApproxCdf]

/-- At `N = 0`, `recursiveApproxCdf 0 μ σ γ = 1`. -/
@[simp]
theorem recursiveApproxCdf_zero (μ σ γ : ℝ) : recursiveApproxCdf 0 μ σ γ = 1 := by
  rw [recursiveApproxCdf_def, Finset.prod_range_zero]

/-- Multiplicative step recurrence for `recursiveApproxCdf`. -/
theorem recursiveApproxCdf_succ (N : ℕ) (μ σ γ : ℝ) :
    recursiveApproxCdf (N + 1) μ σ γ =
      recursiveApproxCdf N μ σ γ * truncNormConst μ σ (recursiveThreshold μ σ γ N) := by
  rw [recursiveApproxCdf_def, recursiveApproxCdf_def, Finset.prod_range_succ]

/-- At `N = 1`, `recursiveApproxCdf 1 μ σ γ` equals the exact single-lognormal CDF (`0 < σ`,
`0 < γ`). -/
theorem recursiveApproxCdf_one_eq_cdf {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    recursiveApproxCdf 1 μ σ γ =
      cdf (sumLogNormalMeasure 1 (fun _ ↦ μ) (fun _ ↦ NNReal.mk (σ ^ 2) (sq_nonneg σ))) γ := by
  rw [recursiveApproxCdf_succ, recursiveApproxCdf_zero, one_mul, recursiveThreshold_zero,
    sumLogNormalMeasure_one_eq, ← shiftedLogNormalMeasure_zero,
    cdf_shiftedLogNormalMeasure_of_gt_sq hσ hγ, sub_zero, truncNormConst_def]

/-- At `N = 2`, `recursiveApproxCdf 2 μ σ γ` coincides with `approxCdfTwo μ σ γ`. -/
theorem recursiveApproxCdf_two (μ σ γ : ℝ) :
    recursiveApproxCdf 2 μ σ γ = approxCdfTwo μ σ γ := by
  rw [recursiveApproxCdf_succ, recursiveApproxCdf_succ, recursiveApproxCdf_zero, one_mul,
    recursiveThreshold_succ, recursiveThreshold_zero, approxCdfTwo_def, truncNormConst_def,
    truncNormConst_def]

/-- At `N = 3`, `recursiveApproxCdf 3 μ σ γ` coincides with `approxCdfThree μ σ γ`. -/
theorem recursiveApproxCdf_three (μ σ γ : ℝ) :
    recursiveApproxCdf 3 μ σ γ = approxCdfThree μ σ γ := by
  rw [recursiveApproxCdf_succ, recursiveApproxCdf_two, approxCdfTwo_def, approxCdfThree_def,
    recursiveThreshold_succ, ← gammaTwo_eq_recursiveThreshold_one, ← gammaTwo_def, ← muThree_def,
    cThree_def]
  simp only [truncNormConst_def]
  ring

/-- `recursiveApproxCdf N μ σ γ` is strictly positive for all `N`, `μ`, `σ`, and `γ`. -/
theorem recursiveApproxCdf_pos (N : ℕ) (μ σ γ : ℝ) : 0 < recursiveApproxCdf N μ σ γ := by
  rw [recursiveApproxCdf_def]
  exact Finset.prod_pos fun k _ ↦ truncNormConst_pos μ σ (recursiveThreshold μ σ γ k)

/-- For `1 ≤ N`, `recursiveApproxCdf N μ σ γ < 1`. -/
theorem recursiveApproxCdf_lt_one {N : ℕ} (hN : 1 ≤ N) (μ σ γ : ℝ) :
    recursiveApproxCdf N μ σ γ < 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  induction m with
  | zero =>
    rw [recursiveApproxCdf_succ, recursiveApproxCdf_zero, one_mul]
    exact truncNormConst_lt_one μ σ _
  | succ m ih =>
    rw [recursiveApproxCdf_succ]
    simpa only [one_mul] using mul_lt_mul'' (ih (Nat.succ_le_succ (Nat.zero_le m)))
      (truncNormConst_lt_one μ σ _)
      (recursiveApproxCdf_pos (m + 1) μ σ γ).le (truncNormConst_pos μ σ _).le

private lemma truncNormConst_recursiveThreshold_lt {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    {k : ℕ} (hk : 1 ≤ k) :
    truncNormConst μ σ (recursiveThreshold μ σ γ k) < truncNormConst μ σ γ := by
  have hk_pos : 0 < recursiveThreshold μ σ γ k := recursiveThreshold_pos hσ hγ k
  have hk_lt : recursiveThreshold μ σ γ k < γ := by
    simpa only [recursiveThreshold_zero] using
      recursiveThreshold_strictAnti μ σ γ (by omega : 0 < k)
  have harg : (Real.log (recursiveThreshold μ σ γ k) - μ) / σ < (Real.log γ - μ) / σ :=
    div_lt_div_of_pos_right (sub_lt_sub_right (Real.log_lt_log hk_pos hk_lt) μ) hσ
  rw [truncNormConst_def, truncNormConst_def]
  linarith [strictAnti_gaussianQ harg]

/-- For all `2 ≤ N`, `μ : ℝ`, `0 < σ`, and `0 < γ`, the recursive CDF approximation is strictly
smaller than Farley's product `(1 - gaussianQ ((Real.log γ - μ) / σ)) ^ N`. -/
theorem recursiveApproxCdf_lt_farley {N : ℕ} (hN : 2 ≤ N) {μ σ γ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) :
    recursiveApproxCdf N μ σ γ < (1 - gaussianQ ((Real.log γ - μ) / σ)) ^ N := by
  rw [← truncNormConst_def]
  refine Nat.le_induction ?_ ?_ N hN
  · rw [show (2 : ℕ) = 1 + 1 from rfl, recursiveApproxCdf_succ, recursiveApproxCdf_succ,
      recursiveApproxCdf_zero, one_mul, recursiveThreshold_zero, sq]
    exact mul_lt_mul_of_pos_left (truncNormConst_recursiveThreshold_lt hσ hγ le_rfl)
      (truncNormConst_pos μ σ γ)
  · intro m hm ih
    rw [recursiveApproxCdf_succ, pow_succ]
    exact mul_lt_mul'' ih (truncNormConst_recursiveThreshold_lt hσ hγ (by omega))
      (recursiveApproxCdf_pos m μ σ γ).le (truncNormConst_pos μ σ _).le

/-- Complementary CDF form of `recursiveApproxCdf_lt_farley`: for all `2 ≤ N`, `μ : ℝ`, `0 < σ`,
and `0 < γ`, the recursive CCDF approximation `1 - recursiveApproxCdf N μ σ γ` lies strictly above
Farley's CCDF lower bound curve `1 - (1 - gaussianQ ((Real.log γ - μ) / σ)) ^ N`. -/
theorem one_sub_farley_lt_one_sub_recursiveApproxCdf {N : ℕ} (hN : 2 ≤ N) {μ σ γ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) :
    1 - (1 - gaussianQ ((Real.log γ - μ) / σ)) ^ N < 1 - recursiveApproxCdf N μ σ γ :=
  sub_lt_sub_left (recursiveApproxCdf_lt_farley hN hσ hγ) 1

end Papers.arxiv_2405_09283
