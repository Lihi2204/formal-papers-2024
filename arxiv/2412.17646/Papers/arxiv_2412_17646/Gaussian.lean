module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananda Theertha Suresh, Andrew Thangaraj,
   Aditya Nanda Kishore Khandavally, "Rate of Model Collapse in Recursive Training",
   arXiv:2412.17646 (v1), https://arxiv.org/abs/2412.17646. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2412_17646.RecursiveTraining
public import TauCeti.Probability.Distributions.ChiSquared.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Gaussian Recursive Training Process and Model Collapse

This module formalizes the Gaussian recursive training process `{(M_k, Σ_k)}` from
`arXiv:2412.17646v1`, Cochran's one-step transition law, the martingale property of `Σ_k^2`,
fractional moments of `χ²_m / m`, Gurland's Gamma ratio bound, the Gamma-function tail bound,
the exponential collapse-rate bound, the biased maximum-likelihood variance estimator remark, the
tail union bound, almost sure collapse `Σ_k → 0`, the sample complexity threshold, and almost sure
convergence of the sample-mean process `M_k`, all under standard Lean axioms.

## Main declarations
- `gaussianSamplingKernel`, `gaussianMLEstimator`, `gaussianTrainKernel`, `gaussianTrainChain`.
- `gaussianTrainKernel_apply`, `integral_sq_gaussianTrainKernel`,
  `martingale_gaussianTrainChain_sigma_sq`, `ae_tendsto_gaussianTrainChain_sigma_sq`.
- `chiSquaredDivMoment`, `integral_rpow_div_chiSquaredMeasure`,
  `chiSquaredDivMoment_trichotomy`, `gurland_gamma_ratio_lt`, `chiSquaredDivMoment_half_le_exp`.
- `integral_rpow_gaussianTrainChain_sigma_sq`, `gaussianGammaBound`, `thm_Gaussian`,
  `gaussianBiasedMLEstimator`, `thm_Gaussian_biasedML`, `gaussian_union_bound`,
  `collapsesToZeroAE_gaussianTrainChain`, `gaussian_sample_complexity`,
  `ae_tendsto_gaussianTrainChain_mean`.

## Source correspondence
- `arXiv:2412.17646v1` (`content_arxiv.tex`):
  - Gaussian recursive training process and Cochran one-step law (`sec:Gaussian`, lines 196–214):
    `gaussianSamplingKernel`, `gaussianMLEstimator`, `gaussianTrainKernel`,
    `gaussianTrainKernel_apply`, `integral_sq_gaussianTrainKernel`,
    `martingale_gaussianTrainChain_sigma_sq`, `ae_tendsto_gaussianTrainChain_sigma_sq`.
  - Fractional moments of `χ²_m / m` and Gurland's bound (`\label{sec:Gaussian}`,
    `\eqref{eq:EsqrtUbound}`): `integral_rpow_div_chiSquaredMeasure`,
    `chiSquaredDivMoment_trichotomy`, `gurland_gamma_ratio_lt`, `chiSquaredDivMoment_half_le_exp`.
  - Gamma moment bound (`\eqref{eq:GaussianGammabound}`), Theorem (`\label{thm:Gaussian}`),
    biased ML estimator remark, union bound (`\eqref{eq:Gaussian}`), almost sure collapse,
    sample complexity, and almost sure convergence of `M_k`:
    `integral_rpow_gaussianTrainChain_sigma_sq`, `gaussianGammaBound`, `thm_Gaussian`,
    `gaussianBiasedMLEstimator`, `thm_Gaussian_biasedML`, `gaussian_union_bound`,
    `collapsesToZeroAE_gaussianTrainChain`, `gaussian_sample_complexity`,
    `ae_tendsto_gaussianTrainChain_mean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2412_17646

/-! ### 1. Gaussian Recursive Training Process and Cochran One-Step Law -/

section GaussianProcess

/-- Gaussian sampling kernel sending `(μ, σ) : ℝ × ℝ≥0` to `N(μ, σ²)`. -/
def gaussianSamplingKernel : Kernel (ℝ × ℝ≥0) ℝ where
  toFun p := gaussianReal p.1 (p.2 ^ 2)
  measurable' :=
    measurable_gaussianReal.comp (measurable_fst.prodMk (measurable_snd.pow_const 2))

instance instIsMarkovKernelGaussianSamplingKernel : IsMarkovKernel gaussianSamplingKernel :=
  ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))⟩

/-- Unapplied definition of `gaussianSamplingKernel`. -/
theorem gaussianSamplingKernel_def :
    (gaussianSamplingKernel : (ℝ × ℝ≥0) → Measure ℝ) = fun p ↦ gaussianReal p.1 (p.2 ^ 2) := by
  unfold gaussianSamplingKernel
  rfl

@[simp]
theorem gaussianSamplingKernel_apply (p : ℝ × ℝ≥0) :
    gaussianSamplingKernel p = gaussianReal p.1 (p.2 ^ 2) := by
  unfold gaussianSamplingKernel
  rfl

private theorem measurable_sampleMean_fin (n : ℕ) :
    Measurable (sampleMean : (Fin n → ℝ) → ℝ) := by
  rw [sampleMean_def]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const _

private theorem measurable_nnreal_coe : Measurable (fun s : ℝ≥0 ↦ (s : ℝ)) :=
  NNReal.continuous_coe.measurable

private theorem measure_pi_dirac_fin {n : ℕ} (c : ℝ) :
    (Measure.pi fun _ : Fin n ↦ Measure.dirac c) = Measure.dirac (fun _ : Fin n ↦ c) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  classical
  simp only [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_apply,
    Set.mem_univ_pi, Pi.one_apply]
  by_cases h : ∀ i : Fin n, c ∈ s i
  · simp [h, Measure.dirac_apply' _ (hs _)]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (hi (h' i))]
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [Measure.dirac_apply' _ (hs i), hi])).symm

private theorem map_prodMap_measure {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    (μ.prod ν).map (Prod.map f g) = (μ.map f).prod (ν.map g) := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply (hf.prodMap hg) (hs.prod ht),
    Measure.map_apply hf hs, Measure.map_apply hg ht]
  have hpre : Prod.map f g ⁻¹' (s ×ˢ t) = (f ⁻¹' s) ×ˢ (g ⁻¹' t) := by
    ext ⟨a, b⟩
    simp
  rw [hpre, Measure.prod_prod]

private theorem integral_measure_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {κ : Kernel α β} {f : β → ℝ} (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ y, f y ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  have h1 : Integrable f ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply]
  have h2 := Kernel.integral_comp h1
  rwa [← Measure.comp_eq_comp_const_apply, Kernel.const_apply] at h2

/-- Cochran one-step pushforward law for a Gaussian estimator scaling `sampleSumSqDev` by `d > 0`:
the sample mean and scaled sample standard deviation are independent with laws `N(μ, σ² / n)` and
`σ * √(χ²_{n-1} / d)`. -/
private theorem map_gaussianScaleEstimator_pi_gaussianReal {n : ℕ} (hn : 2 ≤ n)
    {d : ℝ} (hd : 0 < d) (μ : ℝ) (σ : ℝ≥0) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal μ (σ ^ 2)).map
        (fun x ↦ (sampleMean x, (Real.sqrt (sampleSumSqDev x / d)).toNNReal)) =
      (gaussianReal μ (σ ^ 2 / (n : ℝ≥0))).prod
        ((chiSquaredMeasure ((n : ℝ) - 1)).map
          (fun u ↦ ((σ : ℝ) * Real.sqrt (u / d)).toNNReal)) := by
  have hn0 : 0 < n := by omega
  have hm_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have : IsProbabilityMeasure (chiSquaredMeasure ((n : ℝ) - 1)) :=
    isProbabilityMeasure_chiSquaredMeasure hm_pos.le
  let est : (Fin n → ℝ) → ℝ × ℝ≥0 :=
    fun x ↦ (sampleMean x, (Real.sqrt (sampleSumSqDev x / d)).toNNReal)
  have hest_meas : Measurable est :=
    (measurable_sampleMean_fin n).prodMk
      (((measurable_sampleSumSqDev.div_const d).sqrt).real_toNNReal)
  rcases eq_or_ne σ 0 with rfl | hσne
  · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, gaussianReal_zero_var,
      NNReal.coe_zero, zero_mul, Real.toNNReal_zero]
    rw [measure_pi_dirac_fin μ, Measure.map_dirac' hest_meas,
      Measure.map_const, measure_univ, one_smul, Measure.prod_dirac,
      Measure.map_dirac' measurable_prodMk_right]
    congr 1
    have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
    simp only [est, sampleMean_const μ,
      show sampleSumSqDev (fun _ : Fin n ↦ μ) = 0 from
        (sampleSumSqDev_eq_zero_iff_eq _).mpr fun _ _ ↦ rfl]
    simp
  · have hσpos : 0 < (σ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσne)
    let g : ℝ → ℝ≥0 := fun u ↦ ((σ : ℝ) * Real.sqrt (u / d)).toNNReal
    have hg_meas : Measurable g :=
      (measurable_const.mul ((measurable_id.div_const d).sqrt)).real_toNNReal
    have hcomp : est =
        Prod.map id g ∘ (fun x : Fin n → ℝ ↦ (sampleMean x, sampleSumSqDev x / (σ : ℝ) ^ 2)) := by
      funext x
      simp only [Function.comp_apply, Prod.map_apply, id_eq, g, est]
      congr 1
      have h1 : sampleSumSqDev x / d =
          (σ : ℝ) ^ 2 * (sampleSumSqDev x / (σ : ℝ) ^ 2 / d) := by
        field_simp [hσpos.ne', hd.ne']
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσpos.le]
    have hpair_meas : Measurable (fun x : Fin n → ℝ ↦
        (sampleMean x, sampleSumSqDev x / (σ : ℝ) ^ 2)) :=
      (measurable_sampleMean_fin n).prodMk (measurable_sampleSumSqDev.div_const _)
    have hvar_eq : (⟨(σ : ℝ) ^ 2, sq_nonneg (σ : ℝ)⟩ : ℝ≥0) = σ ^ 2 :=
      Subtype.ext (NNReal.coe_pow σ 2).symm
    have hvar_div_eq : (⟨(σ : ℝ) ^ 2 / (n : ℝ), by positivity⟩ : ℝ≥0) = σ ^ 2 / (n : ℝ≥0) := by
      apply Subtype.ext
      change (σ : ℝ) ^ 2 / (n : ℝ) = ((σ ^ 2 / (n : ℝ≥0) : ℝ≥0) : ℝ)
      rw [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast]
    have hpi_eq : (Measure.pi fun _ : Fin n ↦ gaussianReal μ (σ ^ 2)) =
        (Measure.pi fun _ : Fin n ↦ gaussianReal μ ⟨(σ : ℝ) ^ 2, sq_nonneg (σ : ℝ)⟩) :=
      congrArg Measure.pi (funext fun _ ↦ congrArg (gaussianReal μ) hvar_eq.symm)
    have hprod_eq : gaussianReal μ ⟨(σ : ℝ) ^ 2 / (n : ℝ), by positivity⟩ =
        gaussianReal μ (σ ^ 2 / (n : ℝ≥0)) :=
      congrArg (gaussianReal μ) hvar_div_eq
    change (Measure.pi fun _ : Fin n ↦ gaussianReal μ (σ ^ 2)).map est = _
    rw [hcomp, ← Measure.map_map (measurable_id.prodMap hg_meas) hpair_meas, hpi_eq,
      map_sampleMean_sampleSumSqDev_pi_gaussianReal_fin hn0 μ hσpos, hprod_eq,
      map_prodMap_measure measurable_id hg_meas, Measure.map_id]

/-- General fractional-moment recursion and integrability for one step of a `d`-scaled Gaussian
kernel (`2 ≤ n`, `0 < d`, `0 ≤ t`). -/
private theorem integrable_and_integral_rpow_scaleKernel {n : ℕ} (hn : 2 ≤ n) {d : ℝ}
    (hd : 0 < d) (μ : ℝ) (σ : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    let μstep := (gaussianReal μ (σ ^ 2 / (n : ℝ≥0))).prod
      ((chiSquaredMeasure ((n : ℝ) - 1)).map (fun u ↦ ((σ : ℝ) * Real.sqrt (u / d)).toNNReal))
    Integrable (fun p : ℝ × ℝ≥0 ↦ (p.2 : ℝ) ^ (2 * t)) μstep ∧
      ∫ p, (p.2 : ℝ) ^ (2 * t) ∂μstep =
        (σ : ℝ) ^ (2 * t) * ∫ u, (u / d) ^ t ∂chiSquaredMeasure ((n : ℝ) - 1) := by
  intro μstep
  have hm_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have : IsProbabilityMeasure (chiSquaredMeasure ((n : ℝ) - 1)) :=
    isProbabilityMeasure_chiSquaredMeasure hm_pos.le
  let g : ℝ → ℝ≥0 := fun u ↦ ((σ : ℝ) * Real.sqrt (u / d)).toNNReal
  have hg_meas : Measurable g :=
    (measurable_const.mul ((measurable_id.div_const d).sqrt)).real_toNNReal
  have hmeas_pow : Measurable fun s : ℝ≥0 ↦ (s : ℝ) ^ (2 * t) :=
    measurable_nnreal_coe.pow_const (2 * t)
  have hae : (fun u : ℝ ↦ (g u : ℝ) ^ (2 * t)) =ᵐ[chiSquaredMeasure ((n : ℝ) - 1)]
      fun u : ℝ ↦ (σ : ℝ) ^ (2 * t) * (u / d) ^ t := by
    filter_upwards [ae_nonneg_chiSquaredMeasure ((n : ℝ) - 1)] with u hu
    have hnn : 0 ≤ (σ : ℝ) * Real.sqrt (u / d) :=
      mul_nonneg σ.coe_nonneg (Real.sqrt_nonneg _)
    simp only [g, Real.coe_toNNReal _ hnn]
    rw [Real.mul_rpow σ.coe_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (div_nonneg hu hd.le)]
    congr 2
    ring
  have hdiv_int : Integrable (fun u : ℝ ↦ (u / d) ^ t) (chiSquaredMeasure ((n : ℝ) - 1)) := by
    have hae' : (fun u : ℝ ↦ (u / d) ^ t) =ᵐ[chiSquaredMeasure ((n : ℝ) - 1)]
        fun u : ℝ ↦ u ^ t / d ^ t := by
      filter_upwards [ae_nonneg_chiSquaredMeasure ((n : ℝ) - 1)] with u hu
      exact Real.div_rpow hu hd.le t
    exact (((integrable_rpow_chiSquaredMeasure_iff hm_pos t).mpr (by linarith)).div_const _).congr
      hae'.symm
  have hcomp_int : Integrable (fun u : ℝ ↦ (g u : ℝ) ^ (2 * t))
      (chiSquaredMeasure ((n : ℝ) - 1)) :=
    (hdiv_int.const_mul _).congr hae.symm
  have hmap_int : Integrable (fun s : ℝ≥0 ↦ (s : ℝ) ^ (2 * t))
      ((chiSquaredMeasure ((n : ℝ) - 1)).map g) :=
    (integrable_map_measure hmeas_pow.aestronglyMeasurable hg_meas.aemeasurable).mpr hcomp_int
  have hsnd_eq : μstep.map Prod.snd = (chiSquaredMeasure ((n : ℝ) - 1)).map g := by
    simp only [μstep, g, Measure.map_snd_prod, measure_univ, one_smul]
  have hint_prod : Integrable (fun p : ℝ × ℝ≥0 ↦ (p.2 : ℝ) ^ (2 * t)) μstep := by
    change Integrable ((fun s : ℝ≥0 ↦ (s : ℝ) ^ (2 * t)) ∘ Prod.snd) μstep
    refine (integrable_map_measure ?_ measurable_snd.aemeasurable).mp ?_
    · exact hmeas_pow.aestronglyMeasurable
    · rwa [hsnd_eq]
  refine ⟨hint_prod, ?_⟩
  change ∫ p : ℝ × ℝ≥0, (fun s : ℝ≥0 ↦ (s : ℝ) ^ (2 * t)) (Prod.snd p) ∂μstep = _
  rw [← integral_map measurable_snd.aemeasurable hmeas_pow.aestronglyMeasurable, hsnd_eq,
    integral_map hg_meas.aemeasurable hmeas_pow.aestronglyMeasurable,
    integral_congr_ae hae, integral_const_mul]

/-- Inductive moment formula and integrability for any Markov chain whose transition kernel `κ`
multiplies the `2t`-th moment of the second coordinate by a constant `c`. -/
private theorem integrable_and_integral_rpow_markovChain {κ : Kernel (ℝ × ℝ≥0) (ℝ × ℝ≥0)}
    [IsMarkovKernel κ] {t c : ℝ}
    (hstep_int : ∀ p : ℝ × ℝ≥0, Integrable (fun q : ℝ × ℝ≥0 ↦ (q.2 : ℝ) ^ (2 * t)) (κ p))
    (hstep_val : ∀ p : ℝ × ℝ≥0, ∫ q, (q.2 : ℝ) ^ (2 * t) ∂κ p = (p.2 : ℝ) ^ (2 * t) * c)
    (μ₀ : ℝ) (σ₀ : ℝ≥0) (k : ℕ) :
    Integrable (fun ω : ℕ → ℝ × ℝ≥0 ↦ ((ω k).2 : ℝ) ^ (2 * t))
        (TauCeti.Probability.markovChainLaw (Measure.dirac (μ₀, σ₀)) κ) ∧
      ∫ ω, ((ω k).2 : ℝ) ^ (2 * t) ∂
          TauCeti.Probability.markovChainLaw (Measure.dirac (μ₀, σ₀)) κ =
        (σ₀ : ℝ) ^ (2 * t) * c ^ k := by
  let P := TauCeti.Probability.markovChainLaw (Measure.dirac (μ₀, σ₀)) κ
  have hmeas_f : Measurable fun p : ℝ × ℝ≥0 ↦ (p.2 : ℝ) ^ (2 * t) :=
    (measurable_nnreal_coe.comp measurable_snd).pow_const (2 * t)
  suffices hmarg : ∀ m : ℕ,
      Integrable (fun p : ℝ × ℝ≥0 ↦ (p.2 : ℝ) ^ (2 * t)) (P.map fun ω ↦ ω m) ∧
        ∫ p, (p.2 : ℝ) ^ (2 * t) ∂(P.map fun ω ↦ ω m) = (σ₀ : ℝ) ^ (2 * t) * c ^ m by
    obtain ⟨hint, heq⟩ := hmarg k
    refine ⟨(integrable_map_measure hmeas_f.aestronglyMeasurable
      (measurable_pi_apply k).aemeasurable).mp hint, ?_⟩
    have hmap := integral_map (μ := P) (φ := fun ω : ℕ → ℝ × ℝ≥0 ↦ ω k)
      (f := fun p : ℝ × ℝ≥0 ↦ (p.2 : ℝ) ^ (2 * t))
      (measurable_pi_apply k).aemeasurable hmeas_f.aestronglyMeasurable
    exact hmap.symm.trans heq
  intro m
  induction m with
  | zero =>
    rw [TauCeti.Probability.markovChainLaw_map_eval_zero]
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac' _ _ hmeas_f.stronglyMeasurable, pow_zero, mul_one]
  | succ m ih =>
    rw [TauCeti.Probability.markovChainLaw_map_eval_succ]
    have hnorm_eq : ∀ p : ℝ × ℝ≥0,
        ∫ q, ‖(q.2 : ℝ) ^ (2 * t)‖ ∂κ p = (p.2 : ℝ) ^ (2 * t) * c := fun p ↦ by
      have hnn : ∀ q : ℝ × ℝ≥0, ‖(q.2 : ℝ) ^ (2 * t)‖ = (q.2 : ℝ) ^ (2 * t) := fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg q.2.coe_nonneg _)]
      simp_rw [hnn]
      exact hstep_val p
    have hint_bind : Integrable (fun q : ℝ × ℝ≥0 ↦ (q.2 : ℝ) ^ (2 * t))
        (κ ∘ₘ (P.map fun ω ↦ ω m)) := by
      rw [Measure.integrable_comp_iff hmeas_f.aestronglyMeasurable]
      refine ⟨Eventually.of_forall hstep_int, ?_⟩
      simp_rw [hnorm_eq]
      exact ih.1.mul_const c
    refine ⟨hint_bind, ?_⟩
    rw [integral_measure_comp hint_bind]
    simp_rw [hstep_val]
    rw [integral_mul_const, ih.2, mul_assoc, pow_succ]

/-- Unbiased-variance Gaussian estimator mapping `n` samples `x : Fin n → ℝ` to the sample mean
and the square root of the bias-adjusted sample variance `(∑ (x i - x̄)²) / (n - 1)`. -/
def gaussianMLEstimator (n : ℕ) (x : Fin n → ℝ) : ℝ × ℝ≥0 :=
  (sampleMean x, (Real.sqrt (sampleSumSqDev x / ((n : ℝ) - 1))).toNNReal)

/-- Unapplied definition of `gaussianMLEstimator`. -/
theorem gaussianMLEstimator_def (n : ℕ) :
    gaussianMLEstimator n =
      fun x ↦ (sampleMean x, (Real.sqrt (sampleSumSqDev x / ((n : ℝ) - 1))).toNNReal) := by
  unfold gaussianMLEstimator
  rfl

@[simp]
theorem gaussianMLEstimator_apply (n : ℕ) (x : Fin n → ℝ) :
    gaussianMLEstimator n x =
      (sampleMean x, (Real.sqrt (sampleSumSqDev x / ((n : ℝ) - 1))).toNNReal) := by
  unfold gaussianMLEstimator
  rfl

/-- Measurability of `gaussianMLEstimator`. -/
theorem measurable_gaussianMLEstimator (n : ℕ) : Measurable (gaussianMLEstimator n) := by
  rw [gaussianMLEstimator_def]
  exact (measurable_sampleMean_fin n).prodMk
    (((measurable_sampleSumSqDev.div_const _).sqrt).real_toNNReal)

/-- One-step transition kernel on `ℝ × ℝ≥0` for the Gaussian recursive training process with
sample size `n` and bias-adjusted variance estimator. -/
def gaussianTrainKernel (n : ℕ) : Kernel (ℝ × ℝ≥0) (ℝ × ℝ≥0) :=
  recursiveTrainKernel n gaussianSamplingKernel (gaussianMLEstimator n)
    (measurable_gaussianMLEstimator n)

/-- Unapplied definition of `gaussianTrainKernel`. -/
theorem gaussianTrainKernel_def (n : ℕ) :
    gaussianTrainKernel n =
      recursiveTrainKernel n gaussianSamplingKernel (gaussianMLEstimator n)
        (measurable_gaussianMLEstimator n) := by
  unfold gaussianTrainKernel
  rfl

instance instIsMarkovKernelGaussianTrainKernel (n : ℕ) :
    IsMarkovKernel (gaussianTrainKernel n) := by
  rw [gaussianTrainKernel_def]
  infer_instance

/-- Path law on `ℕ → ℝ × ℝ≥0` of the Gaussian recursive training process with sample size `n`
and initial parameter distribution `ν`. -/
def gaussianTrainChain (n : ℕ) (ν : Measure (ℝ × ℝ≥0)) : Measure (ℕ → ℝ × ℝ≥0) :=
  recursiveTrainChain ν n gaussianSamplingKernel (gaussianMLEstimator n)
    (measurable_gaussianMLEstimator n)

/-- Unapplied definition of `gaussianTrainChain`. -/
theorem gaussianTrainChain_def (n : ℕ) (ν : Measure (ℝ × ℝ≥0)) :
    gaussianTrainChain n ν =
      recursiveTrainChain ν n gaussianSamplingKernel (gaussianMLEstimator n)
        (measurable_gaussianMLEstimator n) := by
  unfold gaussianTrainChain
  rfl

private theorem gaussianTrainChain_eq_markovChainLaw (n : ℕ) (ν : Measure (ℝ × ℝ≥0)) :
    gaussianTrainChain n ν =
      TauCeti.Probability.markovChainLaw ν (gaussianTrainKernel n) := by
  rw [gaussianTrainChain_def, recursiveTrainChain_def]
  rfl

instance instIsProbabilityMeasureGaussianTrainChain (n : ℕ) (ν : Measure (ℝ × ℝ≥0))
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (gaussianTrainChain n ν) := by
  rw [gaussianTrainChain_def]
  infer_instance

instance instIsFiniteMeasureGaussianTrainChain (n : ℕ) (ν : Measure (ℝ × ℝ≥0))
    [IsFiniteMeasure ν] : IsFiniteMeasure (gaussianTrainChain n ν) := by
  rw [gaussianTrainChain_def]
  infer_instance

instance instSFiniteGaussianTrainChain (n : ℕ) (ν : Measure (ℝ × ℝ≥0))
    [SFinite ν] : SFinite (gaussianTrainChain n ν) := by
  rw [gaussianTrainChain_def]
  infer_instance

/-- Cochran's theorem one-step law for the Gaussian recursive training kernel: for `2 ≤ n` and
any `(μ, σ) : ℝ × ℝ≥0`, the next sample mean and bias-adjusted standard deviation are independent
with laws `N(μ, σ² / n)` and `σ * √(χ²_{n-1} / (n - 1))`. -/
theorem gaussianTrainKernel_apply {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) (σ : ℝ≥0) :
    gaussianTrainKernel n (μ, σ) =
      (gaussianReal μ (σ ^ 2 / (n : ℝ≥0))).prod
        ((chiSquaredMeasure ((n : ℝ) - 1)).map
          (fun u ↦ ((σ : ℝ) * Real.sqrt (u / ((n : ℝ) - 1))).toNNReal)) := by
  have hm_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [gaussianTrainKernel_def, recursiveTrainKernel_apply]
  simp only [gaussianSamplingKernel_apply, gaussianMLEstimator_def]
  exact map_gaussianScaleEstimator_pi_gaussianReal hn hm_pos μ σ

/-- General fractional-moment recursion for a single step of `gaussianTrainKernel`: for `2 ≤ n`,
`0 ≤ t`, and any `(μ, σ)`, the `2t`-th moment of the next standard deviation equals
`σ^{2t} * E[(χ²_{n-1} / (n - 1))^t]`. -/
theorem integral_rpow_gaussianTrainKernel_sigma_sq {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) (σ : ℝ≥0)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ p, (p.2 : ℝ) ^ (2 * t) ∂gaussianTrainKernel n (μ, σ) =
      (σ : ℝ) ^ (2 * t) *
        ∫ u, (u / ((n : ℝ) - 1)) ^ t ∂chiSquaredMeasure ((n : ℝ) - 1) := by
  have hm_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [gaussianTrainKernel_apply hn μ σ]
  exact (integrable_and_integral_rpow_scaleKernel hn hm_pos μ σ ht).2

/-- Integrability of `p ↦ (p.2 : ℝ) ^ (2 * t)` under `gaussianTrainKernel n (μ, σ)` for `2 ≤ n`
and `0 ≤ t`. -/
theorem integrable_rpow_gaussianTrainKernel_sigma_sq {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) (σ : ℝ≥0)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : ℝ × ℝ≥0 ↦ (p.2 : ℝ) ^ (2 * t)) (gaussianTrainKernel n (μ, σ)) := by
  have hm_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [gaussianTrainKernel_apply hn μ σ]
  exact (integrable_and_integral_rpow_scaleKernel hn hm_pos μ σ ht).1

/-- Unbiasedness of the variance coordinate `Σ²` under one step of the Gaussian recursive training
kernel for `2 ≤ n`: `E[Σ₁² | M₀ = μ, Σ₀ = σ] = σ²`. -/
theorem integral_sq_gaussianTrainKernel {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) (σ : ℝ≥0) :
    ∫ p, (p.2 : ℝ) ^ 2 ∂gaussianTrainKernel n (μ, σ) = (σ : ℝ) ^ 2 := by
  have hm_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h1 := integral_rpow_gaussianTrainKernel_sigma_sq hn μ σ (t := 1) zero_le_one
  simp only [mul_one, Real.rpow_two, Real.rpow_one] at h1
  rw [h1, integral_div, integral_id_chiSquaredMeasure hm_pos.le, div_self hm_pos.ne', mul_one]

private theorem integrable_and_integral_rpow_sigma_sq {n : ℕ} (hn : 2 ≤ n)
    (μ₀ : ℝ) (σ₀ : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    Integrable (fun ω : ℕ → ℝ × ℝ≥0 ↦ ((ω k).2 : ℝ) ^ (2 * t))
        (gaussianTrainChain n (Measure.dirac (μ₀, σ₀))) ∧
      ∫ ω, ((ω k).2 : ℝ) ^ (2 * t) ∂gaussianTrainChain n (Measure.dirac (μ₀, σ₀)) =
        (σ₀ : ℝ) ^ (2 * t) *
          (∫ u, (u / ((n : ℝ) - 1)) ^ t ∂chiSquaredMeasure ((n : ℝ) - 1)) ^ k := by
  rw [gaussianTrainChain_eq_markovChainLaw]
  exact integrable_and_integral_rpow_markovChain
    (fun p ↦ integrable_rpow_gaussianTrainKernel_sigma_sq hn p.1 p.2 ht)
    (fun p ↦ integral_rpow_gaussianTrainKernel_sigma_sq hn p.1 p.2 ht) μ₀ σ₀ k

/-- The variance process `k ↦ Σ_k²` is a martingale with respect to the history filtration
`Filtration.piLE` under `gaussianTrainChain n (Measure.dirac (μ₀, σ₀))` for `2 ≤ n`. -/
theorem martingale_gaussianTrainChain_sigma_sq {n : ℕ} (hn : 2 ≤ n) (μ₀ : ℝ) (σ₀ : ℝ≥0) :
    MeasureTheory.Martingale (fun k (ω : ℕ → ℝ × ℝ≥0) ↦ ((ω k).2 : ℝ) ^ 2) Filtration.piLE
      (gaussianTrainChain n (Measure.dirac (μ₀, σ₀))) := by
  let κ := gaussianTrainKernel n
  let ν := Measure.dirac (μ₀, σ₀)
  let P := gaussianTrainChain n ν
  have hP_eq : P = TauCeti.Probability.markovChainLaw ν κ :=
    gaussianTrainChain_eq_markovChainLaw n ν
  have hmeas_sq : Measurable fun p : ℝ × ℝ≥0 ↦ (p.2 : ℝ) ^ 2 :=
    (measurable_nnreal_coe.comp measurable_snd).pow_const 2
  have hint_k : ∀ k : ℕ, Integrable (fun ω : ℕ → ℝ × ℝ≥0 ↦ ((ω k).2 : ℝ) ^ 2) P := by
    intro k
    have h := (integrable_and_integral_rpow_sigma_sq hn μ₀ σ₀ (t := 1) zero_le_one k).1
    simpa only [mul_one, Real.rpow_two] using h
  refine martingale_nat ?_ hint_k fun k ↦ ?_
  · intro k
    exact hmeas_sq.stronglyMeasurable.comp_measurable (Filtration.adapted_piLE k)
  · have hshift_int : Integrable (fun ω : ℕ → ℝ × ℝ≥0 ↦ ((ω 1).2 : ℝ) ^ 2)
        (TauCeti.Probability.markovChainLaw ((κ ^ k : Kernel _ _) ∘ₘ ν) κ) := by
      have hmap : (TauCeti.Probability.markovChainLaw ((κ ^ k : Kernel _ _) ∘ₘ ν) κ).map
          (fun ω ↦ ω 1) = P.map (fun ω ↦ ω (k + 1)) := by
        rw [Measure.markovChainLaw_map_eval, pow_one, hP_eq,
          TauCeti.Probability.markovChainLaw_map_eval_succ, Measure.markovChainLaw_map_eval]
      refine (integrable_map_measure hmeas_sq.aestronglyMeasurable
        (measurable_pi_apply 1).aemeasurable).mp ?_
      rw [hmap]
      exact (integrable_map_measure hmeas_sq.aestronglyMeasurable
        (measurable_pi_apply (k + 1)).aemeasurable).mpr (hint_k (k + 1))
    have hcond := Measure.condExp_shift_iterate_markovChainLaw ν κ k hshift_int
    rw [← hP_eq] at hcond
    have heq : ∀ p : ℝ × ℝ≥0,
        (∫ y : ℕ → ℝ × ℝ≥0, ((y 1).2 : ℝ) ^ 2 ∂
          TauCeti.Probability.markovChainLaw (Measure.dirac p) κ) = (p.2 : ℝ) ^ 2 := by
      intro p
      have hmap := integral_map
        (μ := TauCeti.Probability.markovChainLaw (Measure.dirac p) κ)
        (φ := fun y : ℕ → ℝ × ℝ≥0 ↦ y 1)
        (f := fun q : ℝ × ℝ≥0 ↦ (q.2 : ℝ) ^ 2)
        (measurable_pi_apply 1).aemeasurable hmeas_sq.aestronglyMeasurable
      rw [← hmap, Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind κ.measurable]
      exact integral_sq_gaussianTrainKernel hn p.1 p.2
    filter_upwards [hcond] with ω hω
    simpa only [TauCeti.Probability.shift_iterate_apply, Nat.add_comm 1 k, heq] using hω.symm

/-- Constant expectation of `Σ_k²` along the Gaussian recursive training chain:
`E[Σ_k²] = σ₀²` for every round `k`. -/
theorem integral_sq_gaussianTrainChain {n : ℕ} (hn : 2 ≤ n) (μ₀ : ℝ) (σ₀ : ℝ≥0) (k : ℕ) :
    ∫ ω, ((ω k).2 : ℝ) ^ 2 ∂gaussianTrainChain n (Measure.dirac (μ₀, σ₀)) = (σ₀ : ℝ) ^ 2 := by
  have hm_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h := (integrable_and_integral_rpow_sigma_sq hn μ₀ σ₀ (t := 1) zero_le_one k).2
  simp only [mul_one, Real.rpow_two, Real.rpow_one] at h
  rw [h, integral_div, integral_id_chiSquaredMeasure hm_pos.le, div_self hm_pos.ne', one_pow,
    mul_one]

/-- By martingale convergence for nonnegative `L¹`-bounded martingales, `Σ_k²` converges almost
surely to a finite limit along sample paths of the Gaussian recursive training chain. -/
theorem ae_tendsto_gaussianTrainChain_sigma_sq {n : ℕ} (hn : 2 ≤ n) (μ₀ : ℝ) (σ₀ : ℝ≥0) :
    ∀ᵐ ω ∂gaussianTrainChain n (Measure.dirac (μ₀, σ₀)),
      ∃ c, Filter.Tendsto (fun k ↦ ((ω k).2 : ℝ) ^ 2) Filter.atTop (𝓝 c) := by
  let P := gaussianTrainChain n (Measure.dirac (μ₀, σ₀))
  have hmart := martingale_gaussianTrainChain_sigma_sq hn μ₀ σ₀
  refine hmart.submartingale.exists_ae_tendsto_of_bdd
    (lt_of_le_of_lt (b := ((σ₀ ^ 2 : ℝ≥0) : ℝ≥0∞)) (iSup_le fun k ↦ ?_) ENNReal.coe_lt_top)
  have hint : Integrable (fun ω : ℕ → ℝ × ℝ≥0 ↦ ((ω k).2 : ℝ) ^ 2) P := by
    have h := (integrable_and_integral_rpow_sigma_sq hn μ₀ σ₀ (t := 1) zero_le_one k).1
    simpa only [mul_one, Real.rpow_two] using h
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
  have hnn : ∀ ω : ℕ → ℝ × ℝ≥0, ‖((ω k).2 : ℝ) ^ 2‖ₑ = ENNReal.ofReal (((ω k).2 : ℝ) ^ 2) :=
    fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  simp_rw [hnn]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun ω ↦ sq_nonneg ((ω k).2 : ℝ)),
    integral_sq_gaussianTrainChain hn μ₀ σ₀ k]
  rw [← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal]

end GaussianProcess

/-! ### 2. Fractional Moments of `χ²_m / m` and Gurland's Gamma-Ratio Bound -/

section ChiSquaredMoments

/-- The `t`-th fractional moment `Γ(t + m / 2) / ((m / 2)^t * Γ(m / 2))` of `U ~ χ²_m / m`. -/
def chiSquaredDivMoment (m t : ℝ) : ℝ :=
  Real.Gamma (t + m / 2) / ((m / 2) ^ t * Real.Gamma (m / 2))

/-- Unapplied definition of `chiSquaredDivMoment`. -/
theorem chiSquaredDivMoment_def :
    chiSquaredDivMoment =
      fun m t ↦ Real.Gamma (t + m / 2) / ((m / 2) ^ t * Real.Gamma (m / 2)) := by
  unfold chiSquaredDivMoment
  rfl

@[simp]
theorem chiSquaredDivMoment_apply (m t : ℝ) :
    chiSquaredDivMoment m t = Real.Gamma (t + m / 2) / ((m / 2) ^ t * Real.Gamma (m / 2)) := by
  unfold chiSquaredDivMoment
  rfl

/-- Exact formula for the `t`-th fractional moment of `U ~ χ²_m / m`: for `0 < m` and
`-(m / 2) < t`, `E[(U / m)^t] = Γ(t + m / 2) / ((m / 2)^t * Γ(m / 2))`. -/
theorem integral_rpow_div_chiSquaredMeasure {m t : ℝ} (hm : 0 < m) (ht : -(m / 2) < t) :
    ∫ u, (u / m) ^ t ∂chiSquaredMeasure m = chiSquaredDivMoment m t := by
  have hae : (fun u : ℝ ↦ (u / m) ^ t) =ᵐ[chiSquaredMeasure m] fun u : ℝ ↦ u ^ t / m ^ t := by
    filter_upwards [ae_nonneg_chiSquaredMeasure m] with u hu
    exact Real.div_rpow hu hm.le t
  rw [integral_congr_ae hae, integral_div, integral_rpow_chiSquaredMeasure hm ht,
    chiSquaredDivMoment_apply, add_comm (m / 2) t,
    Real.div_rpow hm.le (by positivity : (0 : ℝ) ≤ 2)]
  have h2t : (2 : ℝ) ^ t ≠ 0 := (Real.rpow_pos_of_pos two_pos t).ne'
  have hmt : m ^ t ≠ 0 := (Real.rpow_pos_of_pos hm t).ne'
  have hG : Real.Gamma (m / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hm)).ne'
  field_simp [h2t, hmt, hG]

/-- At `t = 0`, the fractional moment of `χ²_m / m` equals `1`. -/
theorem chiSquaredDivMoment_zero {m : ℝ} (hm : 0 < m) : chiSquaredDivMoment m 0 = 1 := by
  rw [chiSquaredDivMoment_apply, zero_add, Real.rpow_zero, one_mul,
    div_self (Real.Gamma_pos_of_pos (half_pos hm)).ne']

/-- At `t = 1`, the fractional moment of `χ²_m / m` equals `1`. -/
theorem chiSquaredDivMoment_one {m : ℝ} (hm : 0 < m) : chiSquaredDivMoment m 1 = 1 := by
  have hm2 : 0 < m / 2 := half_pos hm
  rw [chiSquaredDivMoment_apply, add_comm 1 (m / 2), Real.Gamma_add_one hm2.ne',
    Real.rpow_one, div_self (mul_pos hm2 (Real.Gamma_pos_of_pos hm2)).ne']

/-- Strict positivity of `chiSquaredDivMoment m t` for `0 < m` and `-(m / 2) < t`. -/
theorem chiSquaredDivMoment_pos {m t : ℝ} (hm : 0 < m) (ht : -(m / 2) < t) :
    0 < chiSquaredDivMoment m t := by
  rw [chiSquaredDivMoment_apply]
  have h1 : 0 < t + m / 2 := by linarith
  exact div_pos (Real.Gamma_pos_of_pos h1)
    (mul_pos (Real.rpow_pos_of_pos (half_pos hm) t) (Real.Gamma_pos_of_pos (half_pos hm)))

/-- Strict trichotomy for the fractional moment `E[(χ²_m / m)^t]` (`0 < m`): it equals `1` at
`t = 0` and `t = 1`, is strictly less than `1` for `0 < t < 1`, and is strictly greater than `1`
for `1 < t`. -/
theorem chiSquaredDivMoment_trichotomy {m : ℝ} (hm : 0 < m) :
    chiSquaredDivMoment m 0 = 1 ∧
    chiSquaredDivMoment m 1 = 1 ∧
    (∀ t, 0 < t → t < 1 → chiSquaredDivMoment m t < 1) ∧
    (∀ t, 1 < t → 1 < chiSquaredDivMoment m t) := by
  have : IsProbabilityMeasure (chiSquaredMeasure m) :=
    isProbabilityMeasure_chiSquaredMeasure hm.le
  have hnot_const : ¬ (fun u : ℝ ↦ u / m) =ᵐ[chiSquaredMeasure m] fun _ ↦ (1 : ℝ) := by
    intro h
    have h1 : ∀ᵐ u ∂chiSquaredMeasure m, u = m := by
      filter_upwards [h] with u hu
      exact (div_eq_one_iff_eq hm.ne').mp hu
    have hcomp : chiSquaredMeasure m ({m}ᶜ) = 0 := by
      rw [← mem_ae_iff]
      filter_upwards [h1] with u hu
      exact hu
    have hsing : chiSquaredMeasure m {m} = 0 := chiSquaredMeasure_singleton hm m
    have huniv : chiSquaredMeasure m Set.univ = 0 := by
      rw [← Set.union_compl_self {m}, measure_union disjoint_compl_right
        (measurableSet_singleton m).compl, hsing, hcomp, add_zero]
    rw [measure_univ] at huniv
    exact one_ne_zero huniv
  have hint_id : Integrable (fun u : ℝ ↦ u / m) (chiSquaredMeasure m) := by
    have h1 := (integrable_rpow_chiSquaredMeasure_iff hm 1).mpr (by linarith)
    simpa only [Real.rpow_one] using h1.div_const m
  have hmean : ∫ u, u / m ∂chiSquaredMeasure m = 1 := by
    rw [integral_div, integral_id_chiSquaredMeasure hm.le, div_self hm.ne']
  have hlin_int : ∀ t : ℝ, Integrable (fun u : ℝ ↦ 1 + t * (u / m - 1)) (chiSquaredMeasure m) :=
    fun t ↦ (integrable_const 1).add ((hint_id.sub (integrable_const 1)).const_mul t)
  have hlin_val : ∀ t : ℝ, ∫ u, (1 + t * (u / m - 1)) ∂chiSquaredMeasure m = 1 := by
    intro t
    have hsub_int : Integrable (fun u : ℝ ↦ u / m - 1) (chiSquaredMeasure m) :=
      hint_id.sub (integrable_const 1)
    rw [integral_add (integrable_const 1) (hsub_int.const_mul t), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_sub hint_id (integrable_const 1), hmean,
      integral_const, probReal_univ, one_smul, sub_self, mul_zero, add_zero]
  have hint_rpow :
      ∀ t : ℝ, 0 < t → Integrable (fun u : ℝ ↦ (u / m) ^ t) (chiSquaredMeasure m) := by
    intro t ht
    have hae : (fun u : ℝ ↦ (u / m) ^ t) =ᵐ[chiSquaredMeasure m] fun u : ℝ ↦ u ^ t / m ^ t := by
      filter_upwards [ae_nonneg_chiSquaredMeasure m] with u hu
      exact Real.div_rpow hu hm.le t
    exact (((integrable_rpow_chiSquaredMeasure_iff hm t).mpr (by linarith)).div_const _).congr
      hae.symm
  refine ⟨chiSquaredDivMoment_zero hm, chiSquaredDivMoment_one hm, ?_, ?_⟩
  · intro t ht0 ht1
    rw [← integral_rpow_div_chiSquaredMeasure hm (by linarith)]
    have hle_ae : (fun u : ℝ ↦ (u / m) ^ t) ≤ᵐ[chiSquaredMeasure m]
        fun u : ℝ ↦ 1 + t * (u / m - 1) := by
      filter_upwards [ae_nonneg_chiSquaredMeasure m] with u hu
      have h1 : (1 + (u / m - 1)) ^ t ≤ 1 + t * (u / m - 1) :=
        rpow_one_add_le_one_add_mul_self (by linarith [div_nonneg hu hm.le]) ht0.le ht1.le
      simpa only [add_sub_cancel] using h1
    have hle : ∫ u, (u / m) ^ t ∂chiSquaredMeasure m ≤ 1 := by
      rw [← hlin_val t]
      exact integral_mono_ae (hint_rpow t ht0) (hlin_int t) hle_ae
    refine lt_of_le_of_ne hle fun heq ↦ hnot_const ?_
    rw [← hlin_val t] at heq
    have hae_eq := (integral_eq_iff_of_ae_le (hint_rpow t ht0) (hlin_int t) hle_ae).mp heq
    filter_upwards [hae_eq, ae_nonneg_chiSquaredMeasure m] with u hu hnn
    by_contra hne
    have hlt := rpow_one_add_lt_one_add_mul_self (s := u / m - 1)
      (by linarith [div_nonneg hnn hm.le]) (sub_ne_zero.mpr hne) ht0 ht1
    rw [add_sub_cancel] at hlt
    exact hlt.ne hu
  · intro t ht1
    rw [← integral_rpow_div_chiSquaredMeasure hm (by linarith)]
    have hle_ae : (fun u : ℝ ↦ 1 + t * (u / m - 1)) ≤ᵐ[chiSquaredMeasure m]
        fun u : ℝ ↦ (u / m) ^ t := by
      filter_upwards [ae_nonneg_chiSquaredMeasure m] with u hu
      have h1 : 1 + t * (u / m - 1) ≤ (1 + (u / m - 1)) ^ t :=
        one_add_mul_self_le_rpow_one_add (by linarith [div_nonneg hu hm.le]) ht1.le
      simpa only [add_sub_cancel] using h1
    have hle : 1 ≤ ∫ u, (u / m) ^ t ∂chiSquaredMeasure m := by
      rw [← hlin_val t]
      exact integral_mono_ae (hlin_int t) (hint_rpow t (by linarith)) hle_ae
    refine lt_of_le_of_ne hle fun heq ↦ hnot_const ?_
    rw [← hlin_val t] at heq
    have hae_eq :=
      (integral_eq_iff_of_ae_le (hlin_int t) (hint_rpow t (by linarith)) hle_ae).mp heq
    filter_upwards [hae_eq, ae_nonneg_chiSquaredMeasure m] with u hu hnn
    by_contra hne
    have hlt := one_add_mul_self_lt_rpow_one_add (s := u / m - 1)
      (by linarith [div_nonneg hnn hm.le]) (sub_ne_zero.mpr hne) ht1
    rw [add_sub_cancel] at hlt
    exact hlt.ne hu

private theorem gamma_ratio_sq_le_self {y : ℝ} (hy : 0 < y) :
    Real.Gamma (y + 1 / 2) ^ 2 / Real.Gamma y ^ 2 ≤ y := by
  have h2y : 0 < 2 * y := by positivity
  have hlt := (chiSquaredDivMoment_trichotomy h2y).2.2.1 (1 / 2) (by norm_num) (by norm_num)
  rw [chiSquaredDivMoment_apply] at hlt
  have h2y_half : 2 * y / 2 = y := by ring
  rw [h2y_half, add_comm (1 / 2 : ℝ) y] at hlt
  have hGy : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy
  have hy_half : 0 < y ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hy _
  have hle1 : Real.Gamma (y + 1 / 2) / Real.Gamma y ≤ y ^ (1 / 2 : ℝ) :=
    (div_le_iff₀ hGy).mpr ((div_lt_one (mul_pos hy_half hGy)).mp hlt).le
  have hnn : 0 ≤ Real.Gamma (y + 1 / 2) / Real.Gamma y :=
    div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le hGy.le
  have hsq : (Real.Gamma (y + 1 / 2) / Real.Gamma y) ^ 2 ≤ (y ^ (1 / 2 : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith) hle1
  have hrhs : (y ^ (1 / 2 : ℝ)) ^ 2 = y := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hy.le]
  rw [div_pow, hrhs] at hsq
  exact hsq

/-- Gurland's Gamma-ratio inequality (`\eqref{eq:EsqrtUbound}`): for every `0 < m`,
`Γ((m + 1) / 2) / Γ(m / 2) < m / √(2m + 1)`. -/
theorem gurland_gamma_ratio_lt {m : ℝ} (hm : 0 < m) :
    Real.Gamma ((m + 1) / 2) / Real.Gamma (m / 2) < m / Real.sqrt (2 * m + 1) := by
  let R : ℝ → ℝ := fun u ↦ Real.Gamma (u + 1 / 2) ^ 2 / Real.Gamma u ^ 2
  let g : ℝ → ℝ := fun u ↦ u ^ 2 / (u + 1 / 4)
  have hg_pos : ∀ {u : ℝ}, 0 < u → 0 < g u := fun {u} hu ↦
    div_pos (sq_pos_of_pos hu) (by linarith)
  have hR_pos : ∀ {u : ℝ}, 0 < u → 0 < R u := fun {u} hu ↦
    div_pos (sq_pos_of_pos (Real.Gamma_pos_of_pos (by linarith)))
      (sq_pos_of_pos (Real.Gamma_pos_of_pos hu))
  have hstep : ∀ {u : ℝ}, 0 < u → R u / g u < R (u + 1) / g (u + 1) := by
    intro u hu
    have hRrec : R (u + 1) = ((u + 1 / 2) / u) ^ 2 * R u := by
      dsimp only [R]
      rw [show u + 1 + 1 / 2 = (u + 1 / 2) + 1 by ring,
        Real.Gamma_add_one (by linarith : u + 1 / 2 ≠ 0),
        Real.Gamma_add_one hu.ne']
      ring
    have halg : (u + 1 / 4) * (u + 1) ^ 2 < (u + 1 + 1 / 4) * (u + 1 / 2) ^ 2 := by
      nlinarith
    have hfactor : g (u + 1) / g u < ((u + 1 / 2) / u) ^ 2 := by
      dsimp only [g]
      have hu4 : 0 < u + 1 / 4 := by linarith
      have hu5 : 0 < u + 1 + 1 / 4 := by linarith
      rw [div_div_div_eq, div_pow, div_lt_div_iff₀ (mul_pos hu5 (sq_pos_of_pos hu))
        (sq_pos_of_pos hu)]
      nlinarith [sq_pos_of_pos hu]
    rw [hRrec]
    have hgu : 0 < g u := hg_pos hu
    have hgu1 : 0 < g (u + 1) := hg_pos (by linarith)
    rw [div_lt_div_iff₀ hgu hgu1]
    have h1 := mul_lt_mul_of_pos_right hfactor (mul_pos (hR_pos hu) hgu)
    have hlhs : g (u + 1) / g u * (R u * g u) = R u * g (u + 1) := by
      field_simp [hgu.ne']
    rw [hlhs] at h1
    linarith
  have hmono_nat : ∀ {u : ℝ} (hu : 0 < u) (N : ℕ), R u / g u ≤ R (u + N) / g (u + N) := by
    intro u hu N
    induction N with
    | zero => simp
    | succ N ih =>
      have huN : 0 < u + (N : ℝ) := by positivity
      calc
        R u / g u ≤ R (u + N) / g (u + N) := ih
        _ ≤ R (u + N + 1) / g (u + N + 1) := (hstep huN).le
        _ = R (u + ↑(N + 1)) / g (u + ↑(N + 1)) := by push_cast; ring_nf
  have hle_one : ∀ {u : ℝ}, 0 < u → R u / g u ≤ 1 := by
    intro u hu
    have hupper : ∀ N : ℕ, R u / g u ≤ 1 + 1 / (4 * (u + (N : ℝ))) := by
      intro N
      have huN : 0 < u + (N : ℝ) := by positivity
      have h1 : R (u + N) ≤ u + N := gamma_ratio_sq_le_self huN
      have h2 : R (u + N) / g (u + N) ≤ (u + N) / g (u + N) :=
        div_le_div_of_nonneg_right h1 (hg_pos huN).le
      have h3 : (u + (N : ℝ)) / g (u + (N : ℝ)) = 1 + 1 / (4 * (u + (N : ℝ))) := by
        dsimp only [g]
        field_simp [huN.ne']
      exact (hmono_nat hu N).trans (h2.trans_eq h3)
    have htend : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) + 1 / (4 * (u + (N : ℝ))))
        Filter.atTop (𝓝 (1 + 0)) := by
      refine tendsto_const_nhds.add ?_
      refine tendsto_const_nhds.div_atTop ?_
      exact (tendsto_atTop_add_const_left Filter.atTop u
        tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
    rw [add_zero] at htend
    exact ge_of_tendsto htend (Eventually.of_forall hupper)
  have hx : 0 < m / 2 := half_pos hm
  have hstrict : R (m / 2) / g (m / 2) < 1 :=
    (hstep hx).trans_le (hle_one (by linarith))
  have hR_lt_g : R (m / 2) < g (m / 2) := (div_lt_one (hg_pos hx)).mp hstrict
  have hsq_lt : (Real.Gamma ((m + 1) / 2) / Real.Gamma (m / 2)) ^ 2 <
      (m / Real.sqrt (2 * m + 1)) ^ 2 := by
    have hL : (Real.Gamma ((m + 1) / 2) / Real.Gamma (m / 2)) ^ 2 = R (m / 2) := by
      dsimp only [R]
      rw [div_pow, show m / 2 + 1 / 2 = (m + 1) / 2 by ring]
    have hR : (m / Real.sqrt (2 * m + 1)) ^ 2 = g (m / 2) := by
      dsimp only [g]
      rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * m + 1)]
      field_simp
      ring
    rw [hL, hR]
    exact hR_lt_g
  have hpos_rhs : 0 ≤ m / Real.sqrt (2 * m + 1) := div_nonneg hm.le (Real.sqrt_nonneg _)
  exact lt_of_pow_lt_pow_left₀ 2 hpos_rhs hsq_lt

/-- Chain of explicit upper bounds on the `t = 1/2` moment of `χ²_m / m`
(`\eqref{eq:EsqrtUbound}`): for `2 ≤ m`,
`E[√(χ²_m / m)] ≤ (1 + 1/(2m))^{-1/2} ≤ exp(-(1/(4m))*(1 - 1/(2m))) ≤ exp(-1/(4m + 3))`. -/
theorem chiSquaredDivMoment_half_le_chain {m : ℝ} (hm : 2 ≤ m) :
    chiSquaredDivMoment m (1 / 2) ≤ (1 + 1 / (2 * m)) ^ (-(1 / 2 : ℝ)) ∧
    (1 + 1 / (2 * m)) ^ (-(1 / 2 : ℝ)) ≤ Real.exp (-(1 / (4 * m)) * (1 - 1 / (2 * m))) ∧
    Real.exp (-(1 / (4 * m)) * (1 - 1 / (2 * m))) ≤ Real.exp (-(1 / (4 * m + 3))) := by
  have hm_pos : 0 < m := by linarith
  have hgur := gurland_gamma_ratio_lt hm_pos
  have h1 : chiSquaredDivMoment m (1 / 2) ≤ (1 + 1 / (2 * m)) ^ (-(1 / 2 : ℝ)) := by
    rw [chiSquaredDivMoment_apply, show (1 / 2 : ℝ) + m / 2 = (m + 1) / 2 by ring,
      div_mul_eq_div_div_swap]
    have hhalf_pos : 0 < (m / 2) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (half_pos hm_pos) _
    have hstep1 : Real.Gamma ((m + 1) / 2) / Real.Gamma (m / 2) / (m / 2) ^ (1 / 2 : ℝ) ≤
        (m / Real.sqrt (2 * m + 1)) / (m / 2) ^ (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_right hgur.le hhalf_pos.le
    refine hstep1.trans_eq ?_
    rw [← Real.sqrt_eq_rpow, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + 1 / (2 * m)),
      ← Real.sqrt_eq_rpow]
    have hprod : Real.sqrt (2 * m + 1) * Real.sqrt (m / 2) = m * Real.sqrt (1 + 1 / (2 * m)) := by
      have hsq_eq : (2 * m + 1) * (m / 2) = m ^ 2 * (1 + 1 / (2 * m)) := by
        field_simp [hm_pos.ne']
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * m + 1), hsq_eq,
        Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm_pos.le]
    rw [div_div, hprod, div_mul_eq_div_div, div_self hm_pos.ne', one_div]
  have h2 : (1 + 1 / (2 * m)) ^ (-(1 / 2 : ℝ)) ≤
      Real.exp (-(1 / (4 * m)) * (1 - 1 / (2 * m))) := by
    let x : ℝ := 1 / (2 * m)
    have hx_pos : 0 < x := by positivity
    have hinv_le : (1 + x)⁻¹ ≤ 1 - x + x ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith [pow_pos hx_pos 3]
    have h1_exp : (1 + x)⁻¹ ≤ Real.exp (-x + x ^ 2) := by
      refine hinv_le.trans ?_
      have h := Real.add_one_le_exp (-x + x ^ 2)
      linarith
    have hpow_le : ((1 + x)⁻¹) ^ (1 / 2 : ℝ) ≤ (Real.exp (-x + x ^ 2)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (inv_nonneg.mpr (by linarith)) h1_exp (by norm_num)
    rw [← Real.rpow_neg_eq_inv_rpow, ← Real.exp_mul] at hpow_le
    refine hpow_le.trans_eq ?_
    congr 1
    dsimp only [x]
    field_simp [hm_pos.ne']
    ring
  have h3 : Real.exp (-(1 / (4 * m)) * (1 - 1 / (2 * m))) ≤ Real.exp (-(1 / (4 * m + 3))) := by
    apply Real.exp_le_exp.mpr
    have hsub : 1 / (4 * m + 3) ≤ 1 / (4 * m) * (1 - 1 / (2 * m)) := by
      have h4m3 : 0 < 4 * m + 3 := by positivity
      have hrewrite : 1 / (4 * m) * (1 - 1 / (2 * m)) = (2 * m - 1) / (8 * m ^ 2) := by
        field_simp [hm_pos.ne']
        ring
      rw [hrewrite, div_le_div_iff₀ h4m3 (by positivity : (0 : ℝ) < 8 * m ^ 2)]
      nlinarith
    linarith
  exact ⟨h1, h2, h3⟩

/-- Simplified exponential upper bound for the `t = 1/2` moment of `χ²_m / m`: for `2 ≤ m`,
`chiSquaredDivMoment m (1 / 2) ≤ Real.exp (-(1 / (4 * m + 3)))`. -/
theorem chiSquaredDivMoment_half_le_exp {m : ℝ} (hm : 2 ≤ m) :
    chiSquaredDivMoment m (1 / 2) ≤ Real.exp (-(1 / (4 * m + 3))) :=
  have ⟨h1, h2, h3⟩ := chiSquaredDivMoment_half_le_chain hm
  h1.trans (h2.trans h3)

end ChiSquaredMoments

/-! ### 3. Gamma Moment Bound, Theorem 3, Biased ML Remark, Union Bound, and Convergence -/

section MainTheorems

/-- Exact `2t`-th moment formula for `Σ_k` under the Gaussian recursive training chain:
for `3 ≤ n` and `0 ≤ t`,
`E[Σ_k^{2t}] = σ₀^{2t} * (Γ(t + (n - 1)/2) / (((n - 1)/2)^t * Γ((n - 1)/2)))^k`. -/
theorem integral_rpow_gaussianTrainChain_sigma_sq {n : ℕ} (hn : 3 ≤ n)
    (μ₀ : ℝ) (σ₀ : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ∫ ω, ((ω k).2 : ℝ) ^ (2 * t) ∂gaussianTrainChain n (Measure.dirac (μ₀, σ₀)) =
      (σ₀ : ℝ) ^ (2 * t) *
        (Real.Gamma (t + ((n : ℝ) - 1) / 2) /
          ((((n : ℝ) - 1) / 2) ^ t * Real.Gamma (((n : ℝ) - 1) / 2))) ^ k := by
  have hn2 : 2 ≤ n := by omega
  have hm_pos : 0 < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [(integrable_and_integral_rpow_sigma_sq hn2 μ₀ σ₀ ht k).2,
    integral_rpow_div_chiSquaredMeasure hm_pos (by linarith), chiSquaredDivMoment_apply]

/-- Gamma-function tail bound (`\eqref{eq:GaussianGammabound}`): for `3 ≤ n`, `0 < ε`, and
`0 ≤ t`,
`Pr(Σ_k ≥ ε) ≤ (σ₀² / ε²)^t * (Γ(t + (n - 1)/2) / (((n - 1)/2)^t * Γ((n - 1)/2)))^k`. -/
theorem gaussianGammaBound {n : ℕ} (hn : 3 ≤ n) (μ₀ : ℝ) (σ₀ : ℝ≥0)
    {ε t : ℝ} (hε : 0 < ε) (ht0 : 0 ≤ t) (k : ℕ) :
    (gaussianTrainChain n (Measure.dirac (μ₀, σ₀))).real {ω | ε ≤ ((ω k).2 : ℝ)} ≤
      ((σ₀ : ℝ) ^ 2 / ε ^ 2) ^ t *
        (Real.Gamma (t + ((n : ℝ) - 1) / 2) /
          ((((n : ℝ) - 1) / 2) ^ t * Real.Gamma (((n : ℝ) - 1) / 2))) ^ k := by
  let P := gaussianTrainChain n (Measure.dirac (μ₀, σ₀))
  have hn2 : 2 ≤ n := by omega
  have hm_pos : 0 < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rcases ht0.eq_or_lt with rfl | ht_pos
  · rw [Real.rpow_zero, one_mul, zero_add, Real.rpow_zero, one_mul,
      div_self (Real.Gamma_pos_of_pos (half_pos hm_pos)).ne', one_pow]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · have h2t_pos : 0 < 2 * t := by positivity
    have hε_pow_pos : 0 < ε ^ (2 * t) := Real.rpow_pos_of_pos hε (2 * t)
    have hsub : {ω : ℕ → ℝ × ℝ≥0 | ε ≤ ((ω k).2 : ℝ)} ⊆
        {ω : ℕ → ℝ × ℝ≥0 | ε ^ (2 * t) ≤ ((ω k).2 : ℝ) ^ (2 * t)} := fun ω hω ↦
      Real.rpow_le_rpow hε.le hω h2t_pos.le
    have hint := (integrable_and_integral_rpow_sigma_sq hn2 μ₀ σ₀ ht0 k).1
    have hmarkov : ε ^ (2 * t) * P.real {ω | ε ^ (2 * t) ≤ ((ω k).2 : ℝ) ^ (2 * t)} ≤
        ∫ ω, ((ω k).2 : ℝ) ^ (2 * t) ∂P :=
      mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (ω k).2.coe_nonneg _) hint _
    have hmono : P.real {ω | ε ≤ ((ω k).2 : ℝ)} ≤
        P.real {ω | ε ^ (2 * t) ≤ ((ω k).2 : ℝ) ^ (2 * t)} :=
      measureReal_mono hsub
    have hdiv : P.real {ω | ε ≤ ((ω k).2 : ℝ)} ≤
        (∫ ω, ((ω k).2 : ℝ) ^ (2 * t) ∂P) / ε ^ (2 * t) :=
      hmono.trans ((le_div_iff₀' hε_pow_pos).mpr hmarkov)
    rw [integral_rpow_gaussianTrainChain_sigma_sq hn μ₀ σ₀ ht0 k, mul_div_right_comm] at hdiv
    refine hdiv.trans_eq ?_
    congr 1
    rw [Real.div_rpow (sq_nonneg _) (sq_nonneg _), ← Real.rpow_two (σ₀ : ℝ),
      ← Real.rpow_two ε, ← Real.rpow_mul σ₀.coe_nonneg, ← Real.rpow_mul hε.le]

/-- Exponential collapse-rate bound for the Gaussian recursive training process
(`\label{thm:Gaussian}`): for `3 ≤ n`, `0 < ε`, initial parameters `(μ₀, σ₀)`, and round `k`,
`Pr(Σ_k > ε) ≤ (σ₀ / ε) * exp(-k / (4n - 1))`. -/
theorem thm_Gaussian {n : ℕ} (hn : 3 ≤ n) (μ₀ : ℝ) (σ₀ : ℝ≥0) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    (gaussianTrainChain n (Measure.dirac (μ₀, σ₀))).real {ω | ε < ((ω k).2 : ℝ)} ≤
      (σ₀ : ℝ) / ε * Real.exp (-(k : ℝ) / (4 * (n : ℝ) - 1)) := by
  have hm2 : (2 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm_pos : 0 < (n : ℝ) - 1 := by linarith
  have hsub : {ω : ℕ → ℝ × ℝ≥0 | ε < ((ω k).2 : ℝ)} ⊆
      {ω : ℕ → ℝ × ℝ≥0 | ε ≤ ((ω k).2 : ℝ)} :=
    fun _ (hω : ε < _) ↦ le_of_lt hω
  have h1 : (gaussianTrainChain n (Measure.dirac (μ₀, σ₀))).real {ω | ε < ((ω k).2 : ℝ)} ≤
      (gaussianTrainChain n (Measure.dirac (μ₀, σ₀))).real {ω | ε ≤ ((ω k).2 : ℝ)} :=
    measureReal_mono hsub
  have h2 := gaussianGammaBound hn μ₀ σ₀ hε (t := 1 / 2) (by norm_num) k
  have hbase : ((σ₀ : ℝ) ^ 2 / ε ^ 2) ^ (1 / 2 : ℝ) = (σ₀ : ℝ) / ε := by
    rw [← div_pow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (div_nonneg σ₀.coe_nonneg hε.le)]
  have hmom_pos : 0 ≤ chiSquaredDivMoment ((n : ℝ) - 1) (1 / 2) :=
    (chiSquaredDivMoment_pos hm_pos (by linarith)).le
  have hpow : chiSquaredDivMoment ((n : ℝ) - 1) (1 / 2) ^ k ≤
      Real.exp (-(k : ℝ) / (4 * (n : ℝ) - 1)) := by
    calc
      chiSquaredDivMoment ((n : ℝ) - 1) (1 / 2) ^ k
        ≤ Real.exp (-(1 / (4 * ((n : ℝ) - 1) + 3))) ^ k :=
          pow_le_pow_left₀ hmom_pos (chiSquaredDivMoment_half_le_exp hm2) k
      _ = Real.exp ((k : ℝ) * -(1 / (4 * ((n : ℝ) - 1) + 3))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (-(k : ℝ) / (4 * (n : ℝ) - 1)) := by congr 1; ring
  refine h1.trans (h2.trans ?_)
  rw [hbase, ← chiSquaredDivMoment_apply]
  exact mul_le_mul_of_nonneg_left hpow (div_nonneg σ₀.coe_nonneg hε.le)

/-- Biased maximum-likelihood Gaussian estimator mapping `n` samples `x : Fin n → ℝ` to the
sample mean and the square root of the ML variance `(∑ (x i - x̄)²) / n`. -/
def gaussianBiasedMLEstimator (n : ℕ) (x : Fin n → ℝ) : ℝ × ℝ≥0 :=
  (sampleMean x, (Real.sqrt (sampleSumSqDev x / (n : ℝ))).toNNReal)

/-- Unapplied definition of `gaussianBiasedMLEstimator`. -/
theorem gaussianBiasedMLEstimator_def (n : ℕ) :
    gaussianBiasedMLEstimator n =
      fun x ↦ (sampleMean x, (Real.sqrt (sampleSumSqDev x / (n : ℝ))).toNNReal) := by
  unfold gaussianBiasedMLEstimator
  rfl

@[simp]
theorem gaussianBiasedMLEstimator_apply (n : ℕ) (x : Fin n → ℝ) :
    gaussianBiasedMLEstimator n x =
      (sampleMean x, (Real.sqrt (sampleSumSqDev x / (n : ℝ))).toNNReal) := by
  unfold gaussianBiasedMLEstimator
  rfl

/-- Measurability of `gaussianBiasedMLEstimator`. -/
theorem measurable_gaussianBiasedMLEstimator (n : ℕ) :
    Measurable (gaussianBiasedMLEstimator n) := by
  rw [gaussianBiasedMLEstimator_def]
  exact (measurable_sampleMean_fin n).prodMk
    (((measurable_sampleSumSqDev.div_const _).sqrt).real_toNNReal)

/-- One-step transition kernel for Gaussian recursive training with the biased ML variance
estimator `σ̂²_ML = ((n - 1) / n) * σ̂²_MLu`. -/
def gaussianBiasedTrainKernel (n : ℕ) : Kernel (ℝ × ℝ≥0) (ℝ × ℝ≥0) :=
  recursiveTrainKernel n gaussianSamplingKernel (gaussianBiasedMLEstimator n)
    (measurable_gaussianBiasedMLEstimator n)

/-- Unapplied definition of `gaussianBiasedTrainKernel`. -/
theorem gaussianBiasedTrainKernel_def (n : ℕ) :
    gaussianBiasedTrainKernel n =
      recursiveTrainKernel n gaussianSamplingKernel (gaussianBiasedMLEstimator n)
        (measurable_gaussianBiasedMLEstimator n) := by
  unfold gaussianBiasedTrainKernel
  rfl

instance instIsMarkovKernelGaussianBiasedTrainKernel (n : ℕ) :
    IsMarkovKernel (gaussianBiasedTrainKernel n) := by
  rw [gaussianBiasedTrainKernel_def]
  infer_instance

/-- Path law of the Gaussian recursive training chain with the biased ML variance estimator. -/
def gaussianBiasedTrainChain (n : ℕ) (ν : Measure (ℝ × ℝ≥0)) : Measure (ℕ → ℝ × ℝ≥0) :=
  recursiveTrainChain ν n gaussianSamplingKernel (gaussianBiasedMLEstimator n)
    (measurable_gaussianBiasedMLEstimator n)

/-- Unapplied definition of `gaussianBiasedTrainChain`. -/
theorem gaussianBiasedTrainChain_def (n : ℕ) (ν : Measure (ℝ × ℝ≥0)) :
    gaussianBiasedTrainChain n ν =
      recursiveTrainChain ν n gaussianSamplingKernel (gaussianBiasedMLEstimator n)
        (measurable_gaussianBiasedMLEstimator n) := by
  unfold gaussianBiasedTrainChain
  rfl

private theorem gaussianBiasedTrainChain_eq_markovChainLaw (n : ℕ) (ν : Measure (ℝ × ℝ≥0)) :
    gaussianBiasedTrainChain n ν =
      TauCeti.Probability.markovChainLaw ν (gaussianBiasedTrainKernel n) := by
  rw [gaussianBiasedTrainChain_def, recursiveTrainChain_def]
  rfl

instance instIsProbabilityMeasureGaussianBiasedTrainChain (n : ℕ) (ν : Measure (ℝ × ℝ≥0))
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (gaussianBiasedTrainChain n ν) := by
  rw [gaussianBiasedTrainChain_def]
  infer_instance

/-- Cochran one-step law for the biased ML Gaussian recursive training kernel: the variance
scales by `χ²_{n-1} / n` instead of `χ²_{n-1} / (n - 1)`. -/
theorem gaussianBiasedTrainKernel_apply {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) (σ : ℝ≥0) :
    gaussianBiasedTrainKernel n (μ, σ) =
      (gaussianReal μ (σ ^ 2 / (n : ℝ≥0))).prod
        ((chiSquaredMeasure ((n : ℝ) - 1)).map
          (fun u ↦ ((σ : ℝ) * Real.sqrt (u / (n : ℝ))).toNNReal)) := by
  have hn_pos : 0 < (n : ℝ) := by positivity
  rw [gaussianBiasedTrainKernel_def, recursiveTrainKernel_apply]
  simp only [gaussianSamplingKernel_apply, gaussianBiasedMLEstimator_def]
  exact map_gaussianScaleEstimator_pi_gaussianReal hn hn_pos μ σ

/-- Remark for the biased ML variance estimator: since `σ̂²_ML = ((n - 1)/n) * σ̂²_MLu < σ̂²_MLu`,
the Gaussian recursive training chain using `gaussianBiasedMLEstimator` satisfies the exact same
exponential collapse-rate bound as the bias-adjusted chain. -/
theorem thm_Gaussian_biasedML {n : ℕ} (hn : 3 ≤ n) (μ₀ : ℝ) (σ₀ : ℝ≥0)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    (gaussianBiasedTrainChain n (Measure.dirac (μ₀, σ₀))).real {ω | ε < ((ω k).2 : ℝ)} ≤
      (σ₀ : ℝ) / ε * Real.exp (-(k : ℝ) / (4 * (n : ℝ) - 1)) := by
  have hn2 : 2 ≤ n := by omega
  have hm2 : (2 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm_pos : 0 < (n : ℝ) - 1 := by linarith
  have hn_pos : 0 < (n : ℝ) := by positivity
  let P := gaussianBiasedTrainChain n (Measure.dirac (μ₀, σ₀))
  let c : ℝ := ∫ u, (u / (n : ℝ)) ^ (1 / 2 : ℝ) ∂chiSquaredMeasure ((n : ℝ) - 1)
  have hstep : ∀ p : ℝ × ℝ≥0,
      Integrable (fun q : ℝ × ℝ≥0 ↦ (q.2 : ℝ) ^ (2 * (1 / 2 : ℝ)))
          (gaussianBiasedTrainKernel n p) ∧
        ∫ q, (q.2 : ℝ) ^ (2 * (1 / 2 : ℝ)) ∂gaussianBiasedTrainKernel n p =
          (p.2 : ℝ) ^ (2 * (1 / 2 : ℝ)) * c := fun p ↦ by
    rw [gaussianBiasedTrainKernel_apply hn2 p.1 p.2]
    exact integrable_and_integral_rpow_scaleKernel hn2 hn_pos p.1 p.2 (by norm_num)
  have hchain := integrable_and_integral_rpow_markovChain
    (fun p ↦ (hstep p).1) (fun p ↦ (hstep p).2) μ₀ σ₀ k
  rw [← gaussianBiasedTrainChain_eq_markovChainLaw] at hchain
  simp only [show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one] at hchain
  have hc_nonneg : 0 ≤ c := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_nonneg_chiSquaredMeasure ((n : ℝ) - 1)] with u hu
    exact Real.rpow_nonneg (div_nonneg hu hn_pos.le) _
  have hc_le : c ≤ chiSquaredDivMoment ((n : ℝ) - 1) (1 / 2) := by
    rw [← integral_rpow_div_chiSquaredMeasure hm_pos (by linarith)]
    have hint1 : Integrable (fun u : ℝ ↦ (u / (n : ℝ)) ^ (1 / 2 : ℝ))
        (chiSquaredMeasure ((n : ℝ) - 1)) := by
      have hae : (fun u : ℝ ↦ (u / (n : ℝ)) ^ (1 / 2 : ℝ)) =ᵐ[chiSquaredMeasure ((n : ℝ) - 1)]
          fun u : ℝ ↦ u ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) := by
        filter_upwards [ae_nonneg_chiSquaredMeasure ((n : ℝ) - 1)] with u hu
        exact Real.div_rpow hu hn_pos.le _
      exact (((integrable_rpow_chiSquaredMeasure_iff hm_pos (1 / 2)).mpr (by linarith)).div_const
        _).congr hae.symm
    have hint2 : Integrable (fun u : ℝ ↦ (u / ((n : ℝ) - 1)) ^ (1 / 2 : ℝ))
        (chiSquaredMeasure ((n : ℝ) - 1)) := by
      have hae : (fun u : ℝ ↦ (u / ((n : ℝ) - 1)) ^ (1 / 2 : ℝ))
          =ᵐ[chiSquaredMeasure ((n : ℝ) - 1)]
          fun u : ℝ ↦ u ^ (1 / 2 : ℝ) / ((n : ℝ) - 1) ^ (1 / 2 : ℝ) := by
        filter_upwards [ae_nonneg_chiSquaredMeasure ((n : ℝ) - 1)] with u hu
        exact Real.div_rpow hu hm_pos.le _
      exact (((integrable_rpow_chiSquaredMeasure_iff hm_pos (1 / 2)).mpr (by linarith)).div_const
        _).congr hae.symm
    refine integral_mono_ae hint1 hint2 ?_
    filter_upwards [ae_nonneg_chiSquaredMeasure ((n : ℝ) - 1)] with u hu
    exact Real.rpow_le_rpow (div_nonneg hu hn_pos.le)
      (div_le_div_of_nonneg_left hu hm_pos (by linarith)) (by norm_num)
  have hc_exp : c ≤ Real.exp (-(1 / (4 * ((n : ℝ) - 1) + 3))) :=
    hc_le.trans (chiSquaredDivMoment_half_le_exp hm2)
  have hmarkov : ε * P.real {ω | ε ≤ ((ω k).2 : ℝ)} ≤ ∫ ω, ((ω k).2 : ℝ) ∂P :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ (ω k).2.coe_nonneg) hchain.1 ε
  have hmono : P.real {ω | ε < ((ω k).2 : ℝ)} ≤ P.real {ω | ε ≤ ((ω k).2 : ℝ)} :=
    measureReal_mono fun _ (h : ε < _) ↦ le_of_lt h
  calc
    P.real {ω | ε < ((ω k).2 : ℝ)}
      ≤ P.real {ω | ε ≤ ((ω k).2 : ℝ)} := hmono
    _ ≤ ((σ₀ : ℝ) * c ^ k) / ε := by
        rw [← hchain.2]
        exact (le_div_iff₀' hε).mpr hmarkov
    _ = (σ₀ : ℝ) / ε * c ^ k := by ring
    _ ≤ (σ₀ : ℝ) / ε * Real.exp (-(1 / (4 * ((n : ℝ) - 1) + 3))) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc_nonneg hc_exp k)
          (div_nonneg σ₀.coe_nonneg hε.le)
    _ = (σ₀ : ℝ) / ε * Real.exp (-(k : ℝ) / (4 * (n : ℝ) - 1)) := by
        rw [← Real.exp_nat_mul]
        congr 2
        ring

/-- Geometric tail union bound (`\eqref{eq:Gaussian}`): for `3 ≤ n`, `0 < ε`, and any starting
round `m : ℕ`,
`Pr(⋃ k ≥ m, Σ_k > ε) ≤ ((σ₀ / ε) / (1 - exp(-1 / (4n - 1)))) * exp(-m / (4n - 1))`. -/
theorem gaussian_union_bound {n : ℕ} (hn : 3 ≤ n) (μ₀ : ℝ) (σ₀ : ℝ≥0)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    (gaussianTrainChain n (Measure.dirac (μ₀, σ₀))).real
        (⋃ k ≥ m, {ω | ε < ((ω k).2 : ℝ)}) ≤
      ((σ₀ : ℝ) / ε) / (1 - Real.exp (-(1 / (4 * (n : ℝ) - 1)))) *
        Real.exp (-(m : ℝ) / (4 * (n : ℝ) - 1)) := by
  let P := gaussianTrainChain n (Measure.dirac (μ₀, σ₀))
  let r : ℝ := Real.exp (-(1 / (4 * (n : ℝ) - 1)))
  have hden_pos : 0 < 4 * (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [one_div_pos.mpr hden_pos])
  have hunion_eq : (⋃ k ≥ m, {ω : ℕ → ℝ × ℝ≥0 | ε < ((ω k).2 : ℝ)}) =
      ⋃ j : ℕ, {ω : ℕ → ℝ × ℝ≥0 | ε < ((ω (m + j)).2 : ℝ)} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨k, hkm, hk⟩ ↦ ⟨k - m, by rwa [Nat.add_sub_cancel' hkm]⟩,
      fun ⟨j, hj⟩ ↦ ⟨m + j, Nat.le_add_right m j, hj⟩⟩
  have hterm : ∀ j : ℕ, P.real {ω | ε < ((ω (m + j)).2 : ℝ)} ≤
      ((σ₀ : ℝ) / ε * Real.exp (-(m : ℝ) / (4 * (n : ℝ) - 1))) * r ^ j := by
    intro j
    refine (thm_Gaussian hn μ₀ σ₀ hε (m + j)).trans_eq ?_
    dsimp only [r]
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  have hsum_rhs : Summable fun j : ℕ ↦
      ((σ₀ : ℝ) / ε * Real.exp (-(m : ℝ) / (4 * (n : ℝ) - 1))) * r ^ j :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left _
  have hsum_lhs : Summable fun j : ℕ ↦ P.real {ω | ε < ((ω (m + j)).2 : ℝ)} :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hterm hsum_rhs
  have hle_tsum : P.real (⋃ j : ℕ, {ω | ε < ((ω (m + j)).2 : ℝ)}) ≤
      ∑' j : ℕ, P.real {ω | ε < ((ω (m + j)).2 : ℝ)} := by
    have h1 : P (⋃ j : ℕ, {ω | ε < ((ω (m + j)).2 : ℝ)}) ≤
        ∑' j : ℕ, P {ω | ε < ((ω (m + j)).2 : ℝ)} := measure_iUnion_le _
    have h2 : ∑' j : ℕ, P {ω | ε < ((ω (m + j)).2 : ℝ)} =
        ENNReal.ofReal (∑' j : ℕ, P.real {ω | ε < ((ω (m + j)).2 : ℝ)}) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_lhs]
      refine tsum_congr fun j ↦ ?_
      exact (ofReal_measureReal (measure_ne_top P _)).symm
    rw [h2] at h1
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)] at h3
  rw [hunion_eq]
  calc
    P.real (⋃ j : ℕ, {ω | ε < ((ω (m + j)).2 : ℝ)})
      ≤ ∑' j : ℕ, P.real {ω | ε < ((ω (m + j)).2 : ℝ)} := hle_tsum
    _ ≤ ∑' j : ℕ, ((σ₀ : ℝ) / ε * Real.exp (-(m : ℝ) / (4 * (n : ℝ) - 1))) * r ^ j :=
        hsum_lhs.tsum_le_tsum hterm hsum_rhs
    _ = ((σ₀ : ℝ) / ε * Real.exp (-(m : ℝ) / (4 * (n : ℝ) - 1))) * (1 - r)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt_one]
    _ = ((σ₀ : ℝ) / ε) / (1 - r) * Real.exp (-(m : ℝ) / (4 * (n : ℝ) - 1)) := by ring

/-- Almost sure collapse of the standard deviation parameter `Σ_k → 0` for the Gaussian recursive
training process with `3 ≤ n` (`\label{thm:Gaussian}`). -/
theorem collapsesToZeroAE_gaussianTrainChain {n : ℕ} (hn : 3 ≤ n) (μ₀ : ℝ) (σ₀ : ℝ≥0) :
    CollapsesToZeroAE (gaussianTrainChain n (Measure.dirac (μ₀, σ₀)))
      (fun k ω ↦ ((ω k).2 : ℝ)) := by
  let P := gaussianTrainChain n (Measure.dirac (μ₀, σ₀))
  have hden_pos : 0 < 4 * (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hAE_eps : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, ∃ m : ℕ, ∀ k ≥ m, ((ω k).2 : ℝ) ≤ ε := by
    intro ε hε
    let B : ℕ → Set (ℕ → ℝ × ℝ≥0) := fun m ↦ ⋃ k ≥ m, {ω | ε < ((ω k).2 : ℝ)}
    have hnull : P (⋂ m : ℕ, B m) = 0 := by
      have hreal_zero : P.real (⋂ m : ℕ, B m) = 0 := by
        refine le_antisymm ?_ measureReal_nonneg
        have htend : Filter.Tendsto
            (fun m : ℕ ↦ ((σ₀ : ℝ) / ε) / (1 - Real.exp (-(1 / (4 * (n : ℝ) - 1)))) *
              Real.exp (-(m : ℝ) / (4 * (n : ℝ) - 1))) Filter.atTop (𝓝 0) := by
          have hexp : Filter.Tendsto (fun m : ℕ ↦ Real.exp (-(m : ℝ) / (4 * (n : ℝ) - 1)))
              Filter.atTop (𝓝 0) := by
            have hneg : Filter.Tendsto (fun m : ℕ ↦ -(m : ℝ) / (4 * (n : ℝ) - 1))
                Filter.atTop Filter.atBot := by
              have h1 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) / (4 * (n : ℝ) - 1))
                  Filter.atTop Filter.atTop :=
                tendsto_natCast_atTop_atTop.atTop_div_const hden_pos
              have h2 := Filter.tendsto_neg_atTop_atBot.comp h1
              exact h2.congr fun m ↦ (neg_div (4 * (n : ℝ) - 1) (m : ℝ)).symm
            exact Real.tendsto_exp_atBot.comp hneg
          simpa only [mul_zero] using hexp.const_mul _
        exact ge_of_tendsto htend (Eventually.of_forall fun m ↦
          (measureReal_mono (Set.iInter_subset B m)).trans (gaussian_union_bound hn μ₀ σ₀ hε m))
      rwa [measureReal_def, ENNReal.toReal_eq_zero_iff,
        or_iff_left (measure_ne_top P _)] at hreal_zero
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω
    simp only [B, Set.mem_compl_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq,
      not_forall, not_exists, not_lt] at hω
    exact hω
  have hall : ∀ᵐ ω ∂P, ∀ q : ℕ, ∃ m : ℕ, ∀ k ≥ m, ((ω k).2 : ℝ) ≤ 1 / ((q : ℝ) + 1) :=
    ae_all_iff.mpr fun q ↦ hAE_eps (1 / ((q : ℝ) + 1)) (by positivity)
  rw [collapsesToZeroAE_iff]
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm⟩ := hω q
  refine ⟨m, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ω k).2.coe_nonneg]
  exact (hm k hk).trans_lt hq

/-- Sample complexity threshold for Gaussian model collapse: if `3 ≤ n`, `0 < σ₀`, `0 < ε`,
`0 < δ`, and `(4n - 1) * log(σ₀ / (ε * δ)) < k`, then `Pr(Σ_k > ε) < δ`. -/
theorem gaussian_sample_complexity {n : ℕ} (hn : 3 ≤ n) (μ₀ : ℝ) {σ₀ : ℝ≥0}
    (hσ₀ : 0 < (σ₀ : ℝ)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {k : ℕ}
    (hk : (4 * (n : ℝ) - 1) * Real.log ((σ₀ : ℝ) / (ε * δ)) < (k : ℝ)) :
    (gaussianTrainChain n (Measure.dirac (μ₀, σ₀))).real {ω | ε < ((ω k).2 : ℝ)} < δ := by
  have hden_pos : 0 < 4 * (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h1 := thm_Gaussian hn μ₀ σ₀ hε k
  refine h1.trans_lt ?_
  have hlog : Real.log ((σ₀ : ℝ) / (ε * δ)) < (k : ℝ) / (4 * (n : ℝ) - 1) :=
    (lt_div_iff₀' hden_pos).mpr hk
  have hexp : Real.exp (-(k : ℝ) / (4 * (n : ℝ) - 1)) < (ε * δ) / (σ₀ : ℝ) := by
    rw [neg_div, Real.exp_neg, lt_div_iff₀ hσ₀]
    have hgt := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log (div_pos hσ₀ (mul_pos hε hδ))] at hgt
    have hinv : (Real.exp ((k : ℝ) / (4 * (n : ℝ) - 1)))⁻¹ < ((σ₀ : ℝ) / (ε * δ))⁻¹ :=
      inv_strictAnti₀ (div_pos hσ₀ (mul_pos hε hδ)) hgt
    rw [inv_div] at hinv
    exact (lt_div_iff₀ hσ₀).mp hinv
  calc
    (σ₀ : ℝ) / ε * Real.exp (-(k : ℝ) / (4 * (n : ℝ) - 1))
      < (σ₀ : ℝ) / ε * ((ε * δ) / (σ₀ : ℝ)) :=
        mul_lt_mul_of_pos_left hexp (div_pos hσ₀ hε)
    _ = δ := by field_simp [hσ₀.ne', hε.ne']

/-- First absolute moment of a centered real Gaussian: `∫ |x - μ| dN(μ, v) ≤ √v`. -/
private theorem integral_abs_sub_gaussianReal_le_sqrt (μ : ℝ) (v : ℝ≥0) :
    ∫ x, |x - μ| ∂gaussianReal μ v ≤ Real.sqrt (v : ℝ) := by
  have hmem2 : MemLp (fun x : ℝ ↦ x - μ) 2 (gaussianReal μ v) :=
    (memLp_id_gaussianReal 2).sub (memLp_const μ)
  have hmem1 : MemLp (fun x : ℝ ↦ x - μ) 1 (gaussianReal μ v) :=
    hmem2.mono_exponent one_le_two
  have hlp : eLpNorm (fun x : ℝ ↦ x - μ) 1 (gaussianReal μ v) ≤
      eLpNorm (fun x : ℝ ↦ x - μ) 2 (gaussianReal μ v) :=
    eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  have hsq_int : Integrable (fun x : ℝ ↦ (x - μ) ^ 2) (gaussianReal μ v) :=
    (memLp_two_iff_integrable_sq hmem2.aestronglyMeasurable).mp hmem2
  have hvar : ∫ x, (x - μ) ^ 2 ∂gaussianReal μ v = (v : ℝ) := by
    have hv := variance_fun_id_gaussianReal (μ := μ) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    exact hv
  have h1 : eLpNorm (fun x : ℝ ↦ x - μ) 1 (gaussianReal μ v) =
      ENNReal.ofReal (∫ x, |x - μ| ∂gaussianReal μ v) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hmem1.aestronglyMeasurable]
    have hnn : ∀ x : ℝ, ‖x - μ‖ₑ = ENNReal.ofReal |x - μ| := fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
    simp_rw [hnn]
    exact (ofReal_integral_eq_lintegral_ofReal (hmem1.integrable le_rfl).abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
  have h2 : eLpNorm (fun x : ℝ ↦ x - μ) 2 (gaussianReal μ v) =
      ENNReal.ofReal (Real.sqrt (v : ℝ)) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hmem2.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    have hnn : ∀ x : ℝ, ‖x - μ‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((x - μ) ^ 2) := fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_two, sq_abs]
    simp only [ENNReal.toReal_ofNat]
    simp_rw [hnn]
    rw [← ofReal_integral_eq_lintegral_ofReal hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _),
      hvar, ENNReal.ofReal_rpow_of_nonneg v.coe_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      ← Real.sqrt_eq_rpow]
  rw [h1, h2] at hlp
  exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hlp

/-- Almost sure convergence of the sample-mean process `M_k` in the Gaussian recursive training
chain (`3 ≤ n`): the step increments `|M_{k+1} - M_k|` have exponentially decaying `L¹` norms
`E[|M_{k+1} - M_k|] ≤ (σ₀ / √n) * exp(-k / (4n - 1))`, so `∑_k |M_{k+1} - M_k| < ∞` almost
surely and `M_k` converges almost surely to a finite limit. -/
theorem ae_tendsto_gaussianTrainChain_mean {n : ℕ} (hn : 3 ≤ n) (μ₀ : ℝ) (σ₀ : ℝ≥0) :
    ∀ᵐ ω ∂gaussianTrainChain n (Measure.dirac (μ₀, σ₀)),
      ∃ c, Filter.Tendsto (fun k ↦ (ω k).1) Filter.atTop (𝓝 c) := by
  let κ := gaussianTrainKernel n
  let P := gaussianTrainChain n (Measure.dirac (μ₀, σ₀))
  have hn2 : 2 ≤ n := by omega
  have hm2 : (2 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm_pos : 0 < (n : ℝ) - 1 := by linarith
  have hden_pos : 0 < 4 * (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hmeas_inc : ∀ k : ℕ,
      Measurable fun ω : ℕ → ℝ × ℝ≥0 ↦ ENNReal.ofReal |((ω (k + 1)).1 - (ω k).1)| := fun k ↦
    ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp
        ((measurable_fst.comp (measurable_pi_apply (k + 1))).sub
          (measurable_fst.comp (measurable_pi_apply k))))
  have hstep_lintegral : ∀ k : ℕ,
      ∫⁻ ω, ENNReal.ofReal |((ω (k + 1)).1 - (ω k).1)| ∂P ≤
        ENNReal.ofReal ((σ₀ : ℝ) / Real.sqrt (n : ℝ) *
          Real.exp (-(k : ℝ) / (4 * (n : ℝ) - 1))) := by
    intro k
    have hpair : P.map (fun ω ↦ (ω k, ω (k + 1))) = (P.map fun ω ↦ ω k) ⊗ₘ κ := by
      dsimp only [P, κ]
      rw [gaussianTrainChain_eq_markovChainLaw,
        TauCeti.Probability.markovChainLaw_map_pair_succ]
    have hpair_meas : Measurable fun ω : ℕ → ℝ × ℝ≥0 ↦ (ω k, ω (k + 1)) :=
      (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
    have hf_meas : Measurable fun z : (ℝ × ℝ≥0) × (ℝ × ℝ≥0) ↦
        ENNReal.ofReal |(z.2.1 - z.1.1)| :=
      ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp
          ((measurable_fst.comp measurable_snd).sub (measurable_fst.comp measurable_fst)))
    change ∫⁻ ω, (fun z : (ℝ × ℝ≥0) × (ℝ × ℝ≥0) ↦ ENNReal.ofReal |(z.2.1 - z.1.1)|)
      (ω k, ω (k + 1)) ∂P ≤ _
    rw [← lintegral_map hf_meas hpair_meas, hpair, Measure.lintegral_compProd hf_meas]
    have hinner : ∀ p : ℝ × ℝ≥0,
        ∫⁻ q, ENNReal.ofReal |(q.1 - p.1)| ∂κ p ≤
          ENNReal.ofReal ((p.2 : ℝ) / Real.sqrt (n : ℝ)) := by
      intro p
      have : IsProbabilityMeasure (chiSquaredMeasure ((n : ℝ) - 1)) :=
        isProbabilityMeasure_chiSquaredMeasure hm_pos.le
      dsimp only [κ]
      rw [gaussianTrainKernel_apply hn2 p.1 p.2]
      have hf1 : Measurable fun x : ℝ ↦ ENNReal.ofReal |x - p.1| :=
        ENNReal.measurable_ofReal.comp
          (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
      change ∫⁻ q : ℝ × ℝ≥0, (fun x : ℝ ↦ ENNReal.ofReal |x - p.1|) (Prod.fst q) ∂_ ≤ _
      rw [← lintegral_map hf1 measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
      have hint_abs : Integrable (fun x : ℝ ↦ |x - p.1|)
          (gaussianReal p.1 (p.2 ^ 2 / (n : ℝ≥0))) :=
        (((memLp_id_gaussianReal 1).sub (memLp_const p.1)).integrable le_rfl).abs
      rw [← ofReal_integral_eq_lintegral_ofReal hint_abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (integral_abs_sub_gaussianReal_le_sqrt p.1 (p.2 ^ 2 / (n : ℝ≥0))).trans_eq ?_
      simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast,
        Real.sqrt_div (sq_nonneg _), Real.sqrt_sq p.2.coe_nonneg]
    calc
      ∫⁻ p, ∫⁻ q, ENNReal.ofReal |(q.1 - p.1)| ∂κ p ∂(P.map fun ω ↦ ω k)
        ≤ ∫⁻ p, ENNReal.ofReal ((p.2 : ℝ) / Real.sqrt (n : ℝ)) ∂(P.map fun ω ↦ ω k) :=
          lintegral_mono hinner
      _ = ∫⁻ ω, ENNReal.ofReal (((ω k).2 : ℝ) / Real.sqrt (n : ℝ)) ∂P := by
          have hm : Measurable fun p : ℝ × ℝ≥0 ↦ ENNReal.ofReal ((p.2 : ℝ) / Real.sqrt (n : ℝ)) :=
            ENNReal.measurable_ofReal.comp
              ((measurable_nnreal_coe.comp measurable_snd).div_const _)
          rw [lintegral_map hm (measurable_pi_apply k)]
      _ = ENNReal.ofReal (∫ ω, ((ω k).2 : ℝ) / Real.sqrt (n : ℝ) ∂P) := by
          have hint_k : Integrable (fun ω : ℕ → ℝ × ℝ≥0 ↦ ((ω k).2 : ℝ)) P := by
            have h := (integrable_and_integral_rpow_sigma_sq hn2 μ₀ σ₀ (t := 1 / 2)
              (by norm_num) k).1
            simpa only [show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one] using h
          exact (ofReal_integral_eq_lintegral_ofReal (hint_k.div_const _)
            (Eventually.of_forall fun ω ↦
              div_nonneg (ω k).2.coe_nonneg (Real.sqrt_nonneg _))).symm
      _ ≤ ENNReal.ofReal ((σ₀ : ℝ) / Real.sqrt (n : ℝ) *
            Real.exp (-(k : ℝ) / (4 * (n : ℝ) - 1))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_div]
          have hmom := integral_rpow_gaussianTrainChain_sigma_sq hn μ₀ σ₀ (t := 1 / 2)
            (by norm_num) k
          simp only [show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one] at hmom
          rw [hmom, ← chiSquaredDivMoment_apply, mul_div_right_comm]
          have hmom_pos : 0 ≤ chiSquaredDivMoment ((n : ℝ) - 1) (1 / 2) :=
            (chiSquaredDivMoment_pos hm_pos (by linarith)).le
          have hpow : chiSquaredDivMoment ((n : ℝ) - 1) (1 / 2) ^ k ≤
              Real.exp (-(k : ℝ) / (4 * (n : ℝ) - 1)) := by
            calc
              chiSquaredDivMoment ((n : ℝ) - 1) (1 / 2) ^ k
                ≤ Real.exp (-(1 / (4 * ((n : ℝ) - 1) + 3))) ^ k :=
                  pow_le_pow_left₀ hmom_pos (chiSquaredDivMoment_half_le_exp hm2) k
              _ = Real.exp (-(k : ℝ) / (4 * (n : ℝ) - 1)) := by
                  rw [← Real.exp_nat_mul]; congr 1; ring
          exact mul_le_mul_of_nonneg_left hpow
            (div_nonneg σ₀.coe_nonneg (Real.sqrt_nonneg _))
  have htsum_lt_top :
      ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal |((ω (k + 1)).1 - (ω k).1)| ∂P < ∞ := by
    rw [lintegral_tsum fun k ↦ (hmeas_inc k).aemeasurable]
    let r : ℝ := Real.exp (-(1 / (4 * (n : ℝ) - 1)))
    have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
    have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [one_div_pos.mpr hden_pos])
    have hgeom : Summable fun k : ℕ ↦
        (σ₀ : ℝ) / Real.sqrt (n : ℝ) * Real.exp (-(k : ℝ) / (4 * (n : ℝ) - 1)) := by
      have hrewrite : (fun k : ℕ ↦
          (σ₀ : ℝ) / Real.sqrt (n : ℝ) * Real.exp (-(k : ℝ) / (4 * (n : ℝ) - 1))) =
          fun k : ℕ ↦ (σ₀ : ℝ) / Real.sqrt (n : ℝ) * r ^ k := by
        funext k
        dsimp only [r]
        rw [← Real.exp_nat_mul]
        congr 2
        ring
      rw [hrewrite]
      exact (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left _
    calc
      ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal |((ω (k + 1)).1 - (ω k).1)| ∂P
        ≤ ∑' k : ℕ, ENNReal.ofReal ((σ₀ : ℝ) / Real.sqrt (n : ℝ) *
            Real.exp (-(k : ℝ) / (4 * (n : ℝ) - 1))) :=
          tsum_le_tsum hstep_lintegral
      _ = ENNReal.ofReal (∑' k : ℕ, (σ₀ : ℝ) / Real.sqrt (n : ℝ) *
            Real.exp (-(k : ℝ) / (4 * (n : ℝ) - 1))) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun k ↦ mul_nonneg (div_nonneg σ₀.coe_nonneg (Real.sqrt_nonneg _))
              (Real.exp_pos _).le) hgeom).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ ω ∂P, (∑' k : ℕ, ENNReal.ofReal |((ω (k + 1)).1 - (ω k).1)|) < ∞ :=
    ae_lt_top (Measurable.tsum hmeas_inc) htsum_lt_top.ne
  filter_upwards [hae_fin] with ω hω
  have hsumm_abs : Summable fun k : ℕ ↦ |((ω (k + 1)).1 - (ω k).1)| := by
    have hsum_toReal : Summable fun k : ℕ ↦
        (ENNReal.ofReal |((ω (k + 1)).1 - (ω k).1)|).toReal :=
      ENNReal.summable_toReal hω.ne
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using hsum_toReal
  have hsumm : Summable fun k : ℕ ↦ (ω (k + 1)).1 - (ω k).1 :=
    Summable.of_abs hsumm_abs
  refine ⟨(ω 0).1 + ∑' k : ℕ, ((ω (k + 1)).1 - (ω k).1), ?_⟩
  have htele : (fun k : ℕ ↦ (ω k).1) =
      fun k : ℕ ↦ (ω 0).1 + ∑ i ∈ Finset.range k, ((ω (i + 1)).1 - (ω i).1) := by
    funext k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      ring
  rw [htele]
  exact tendsto_const_nhds.add hsumm.hasSum.tendsto_sum_nat

end MainTheorems

end Papers.arxiv_2412_17646
