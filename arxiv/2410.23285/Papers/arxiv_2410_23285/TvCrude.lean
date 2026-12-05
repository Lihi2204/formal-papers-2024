module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Defs
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Papers.arxiv_2410_23285.Schedule
public import Papers.arxiv_2410_23285.GaussianSmoothing
public import Papers.arxiv_2410_23285.TailAndCondBounds
public import Papers.arxiv_2410_23285.PosteriorComparison

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Sum
import TauCeti.Probability.Moments.SubGaussian

/-!
# Accelerated Sampler, Gaussian Convolutions, and Crude Total-Variation Reduction

Formalizes the accelerated diffusion sampler (`eq:sampler-mid`, `eq:sampler-final`), its reverse
Markov transition kernel and marginal laws, Gaussian convolution laws and Lebesgue densities,
the density-ratio set `\mathcal{F}_t` (`def:set-F`) and event `\mathcal{B}_t`
(`eq:event-pdf-ratio`), the Gaussian-perturbation, score-error, and quadratic density-ratio
bounds (`eq:prob-It-term1`, `eq:prob-It-term2`, `eq:prob-It-term3`), and the reduction of
`lem:TV-crude` to the midpoint discretization total-variation distance in `arXiv:2410.23285v3`
under standard Lean axioms.

## Main declarations

* `samplerMidDet`, `samplerMid`, `samplerFinal`, `samplerStepKernel`, `samplerLaw`
* `gaussConvLaw`, `gaussConvDensity`, `gaussConvLaw_eq_withDensity`
* `yMidLaw`, `yMidDensity`, `xShiftLaw`, `xShiftDensity`, `yStarMidShiftLaw`,
  `yStarMidShiftDensity`, `setF`, `eventBt`
* `prob_density_ratio_ge_two_le_two_mul_probTvDist`, `probTvDist_gaussConvLaw_le`
* `probTvDist_gaussConv_tildeLaw_le`, `probTvDist_xShiftLaw_tildeLaw_le`,
  `probTvDist_gaussConv_tildeLaw_tauMid_le`, `probTvDist_yMidLaw_yStarMidShiftLaw_le`
* `prob_not_mem_eventBt_le_of_midpoint_tv`, `sqrt_dim_mul_one_sub_alpha_sq_div_tau_le`,
  `prob_not_mem_eventBt_le_of_midpoint_tv_sq`
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology Convolution Papers.arxiv_2410_23285
open MeasureTheory ProbabilityTheory Real

/-! ### 1. Accelerated sampler definitions -/

section SamplerDefs

/-- Deterministic component of the intermediate point `Y_t^{\mathrm{mid}}` (`eq:sampler-mid`). -/
def samplerMidDet {d : ℕ} (T : ℕ) (C₀ C₁ : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (√(alpha T C₀ C₁ t))⁻¹ • (y + ((1 - alpha T C₀ C₁ t) / (2 * alpha T C₀ C₁ t)) • s t y)

/-- Unfolding formula for `samplerMidDet`. -/
theorem samplerMidDet_def {d : ℕ} (T : ℕ) (C₀ C₁ : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (y : EuclideanSpace ℝ (Fin d)) :
    samplerMidDet T C₀ C₁ s t y =
      (√(alpha T C₀ C₁ t))⁻¹ • (y + ((1 - alpha T C₀ C₁ t) / (2 * alpha T C₀ C₁ t)) • s t y) := by
  rw [samplerMidDet]

/-- Measurability of `samplerMidDet` when `s t` is measurable. -/
theorem measurable_samplerMidDet {d : ℕ} (T : ℕ) (C₀ C₁ : ℝ)
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hs : Measurable (s t)) : Measurable (samplerMidDet T C₀ C₁ s t) := by
  rw [show samplerMidDet T C₀ C₁ s t = fun y ↦ (√(alpha T C₀ C₁ t))⁻¹ •
      (y + ((1 - alpha T C₀ C₁ t) / (2 * alpha T C₀ C₁ t)) • s t y) from
    funext (samplerMidDet_def T C₀ C₁ s t)]
  fun_prop

/-- Intermediate sampler point `Y_t^{\mathrm{mid}}(y, z^{\mathrm{mid}})` (`eq:sampler-mid`). -/
def samplerMid {d : ℕ} (T : ℕ) (C₀ C₁ : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (y zMid : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  samplerMidDet T C₀ C₁ s t y + (1 - alpha T C₀ C₁ t) • zMid

/-- Unfolding formula for `samplerMid`. -/
theorem samplerMid_def {d : ℕ} (T : ℕ) (C₀ C₁ : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (y zMid : EuclideanSpace ℝ (Fin d)) :
    samplerMid T C₀ C₁ s t y zMid =
      samplerMidDet T C₀ C₁ s t y + (1 - alpha T C₀ C₁ t) • zMid := by rw [samplerMid]

/-- Joint measurability of `samplerMid` in `(y, zMid)` when `s t` is measurable. -/
theorem measurable_samplerMid_uncurry {d : ℕ} (T : ℕ) (C₀ C₁ : ℝ)
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hs : Measurable (s t)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      samplerMid T C₀ C₁ s t p.1 p.2) := by
  simp_rw [samplerMid_def]; have := measurable_samplerMidDet T C₀ C₁ hs; fun_prop

/-- One-step accelerated sampler update `Y_{t-1}(y, z^{\mathrm{mid}}, z)` (`eq:sampler-final`). -/
def samplerFinal {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (y zMid z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (√(alpha T C₀ C₁ t))⁻¹ •
    (y + (1 - alpha T C₀ C₁ t) •
      (s t y + clip T C₀ C₁ C_clip t
        ((alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t y zMid) -
          s t (y + (1 - alpha T C₀ C₁ t) • zMid))) +
      √(sigmaSq T C₀ C₁ t) • z)

/-- Unfolding formula for `samplerFinal`. -/
theorem samplerFinal_def {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (y zMid z : EuclideanSpace ℝ (Fin d)) :
    samplerFinal T C₀ C₁ C_clip s t y zMid z =
      (√(alpha T C₀ C₁ t))⁻¹ •
        (y + (1 - alpha T C₀ C₁ t) •
          (s t y + clip T C₀ C₁ C_clip t
            ((alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t y zMid) -
              s t (y + (1 - alpha T C₀ C₁ t) • zMid))) +
          √(sigmaSq T C₀ C₁ t) • z) := by rw [samplerFinal]

private lemma measurable_samplerMid_comp {d : ℕ} {α : Type*} [MeasurableSpace α]
    (T : ℕ) (C₀ C₁ : ℝ)
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hs_t : Measurable (s t))
    {fy fzMid : α → EuclideanSpace ℝ (Fin d)} (hy : Measurable fy) (hzMid : Measurable fzMid) :
    Measurable (fun a ↦ samplerMid T C₀ C₁ s t (fy a) (fzMid a)) := by
  simp_rw [samplerMid_def]; have := measurable_samplerMidDet T C₀ C₁ hs_t; fun_prop

private lemma measurable_samplerFinal_comp {d : ℕ} {α : Type*} [MeasurableSpace α]
    (T : ℕ) (C₀ C₁ C_clip : ℝ)
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hs_t : Measurable (s t)) (hs_prev : Measurable (s (t - 1)))
    {fy fzMid fz : α → EuclideanSpace ℝ (Fin d)}
    (hy : Measurable fy) (hzMid : Measurable fzMid) (hz : Measurable fz) :
    Measurable (fun a ↦ samplerFinal T C₀ C₁ C_clip s t (fy a) (fzMid a) (fz a)) := by
  simp_rw [samplerFinal_def]
  have := measurable_samplerMid_comp T C₀ C₁ hs_t hy hzMid
  have := measurable_clip (d := d) T C₀ C₁ C_clip t
  fun_prop

/-- Joint measurability of `samplerFinal` in `(y, (zMid, z))` when `s t` and `s (t - 1)` are
measurable. -/
theorem measurable_samplerFinal_uncurry {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ)
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hs_t : Measurable (s t)) (hs_prev : Measurable (s (t - 1))) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      samplerFinal T C₀ C₁ C_clip s t p.1 p.2.1 p.2.2) :=
  measurable_samplerFinal_comp T C₀ C₁ C_clip hs_t hs_prev measurable_fst
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)

/-- Reverse transition Markov kernel of one accelerated sampler step at index `t`. -/
def samplerStepKernel {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin d))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))).map
    (fun p ↦ samplerFinal T C₀ C₁ C_clip s t p.1 p.2.1 p.2.2)

/-- Unfolding formula for `samplerStepKernel`. -/
theorem samplerStepKernel_def {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    samplerStepKernel T C₀ C₁ C_clip s t =
      (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin d))
          ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
            (stdGaussian (EuclideanSpace ℝ (Fin d))))).map
        (fun p ↦ samplerFinal T C₀ C₁ C_clip s t p.1 p.2.1 p.2.2) := by rw [samplerStepKernel]

/-- Evaluation of `samplerStepKernel` as the pushforward of independent standard Gaussians
`(Z_t^{\mathrm{mid}}, Z_t)` when `s t` and `s (t - 1)` are measurable. -/
theorem samplerStepKernel_apply {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ)
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hs_t : Measurable (s t)) (hs_prev : Measurable (s (t - 1)))
    (y : EuclideanSpace ℝ (Fin d)) :
    samplerStepKernel T C₀ C₁ C_clip s t y =
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun p ↦ samplerFinal T C₀ C₁ C_clip s t y p.1 p.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : E × (E × E) → E := fun p ↦ samplerFinal T C₀ C₁ C_clip s t p.1 p.2.1 p.2.2
  have hm := measurable_samplerFinal_uncurry T C₀ C₁ C_clip hs_t hs_prev
  rw [samplerStepKernel_def]
  change ((Kernel.id ×ₖ Kernel.const E ((stdGaussian E).prod (stdGaussian E))).map F) y = _
  rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  apply Measure.ext_of_lintegral; intro f hf
  have hfm : Measurable (fun p : E × E ↦ F (y, p)) :=
    measurable_samplerFinal_comp T C₀ C₁ C_clip hs_t hs_prev
      measurable_const measurable_fst measurable_snd
  rw [MeasureTheory.lintegral_map hf hm, MeasureTheory.lintegral_map hf hfm,
    MeasureTheory.lintegral_prod (fun a ↦ f (F a)) (hf.comp hm).aemeasurable, lintegral_dirac]

/-- `samplerStepKernel` is a Markov kernel whenever `s t` and `s (t - 1)` are measurable. -/
theorem isMarkovKernel_samplerStepKernel {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ)
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hs_t : Measurable (s t)) (hs_prev : Measurable (s (t - 1))) :
    IsMarkovKernel (samplerStepKernel T C₀ C₁ C_clip s t) := ⟨fun y ↦ by
  rw [samplerStepKernel_apply T C₀ C₁ C_clip hs_t hs_prev y]
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      samplerFinal T C₀ C₁ C_clip s t y p.1 p.2) :=
    measurable_samplerFinal_comp T C₀ C₁ C_clip hs_t hs_prev
      measurable_const measurable_fst measurable_snd
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance⟩

private def samplerLawAux {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → Measure (EuclideanSpace ℝ (Fin d))
  | 0 => stdGaussian (EuclideanSpace ℝ (Fin d))
  | k + 1 => (samplerLawAux T C₀ C₁ C_clip s k).bind
      (samplerStepKernel T C₀ C₁ C_clip s (T - k))

/-- Marginal law `p_{Y_t}` of the accelerated sampler initialized at `Y_T ~ N(0, I_d)` and
propagated backward from `T` down to `1`. -/
def samplerLaw {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  samplerLawAux T C₀ C₁ C_clip s (T - t)

/-- Terminal initialization `samplerLaw ... T = stdGaussian`. -/
@[simp] theorem samplerLaw_top {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    samplerLaw T C₀ C₁ C_clip s T = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  simp [samplerLaw, samplerLawAux]

/-- For `t ≥ T`, `samplerLaw ... t = stdGaussian`. -/
theorem samplerLaw_of_ge {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : T ≤ t) :
    samplerLaw T C₀ C₁ C_clip s t = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  simp [samplerLaw, Nat.sub_eq_zero_of_le ht, samplerLawAux]

/-- Backward recursion `samplerLaw ... t = (samplerLaw ... (t + 1)).bind (samplerStepKernel ...
(t + 1))` for `t < T`. -/
theorem samplerLaw_step_lt {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : t < T) :
    samplerLaw T C₀ C₁ C_clip s t =
      (samplerLaw T C₀ C₁ C_clip s (t + 1)).bind
        (samplerStepKernel T C₀ C₁ C_clip s (t + 1)) := by
  simp only [samplerLaw, show T - t = (T - (t + 1)) + 1 by omega, samplerLawAux,
    show T - (T - (t + 1)) = t + 1 by omega]

/-- Backward recursion `samplerLaw ... (t - 1) = (samplerLaw ... t).bind (samplerStepKernel ... t)`
for `1 ≤ t ≤ T`. -/
theorem samplerLaw_pred_eq_bind {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ T) :
    samplerLaw T C₀ C₁ C_clip s (t - 1) =
      (samplerLaw T C₀ C₁ C_clip s t).bind (samplerStepKernel T C₀ C₁ C_clip s t) := by
  have h := samplerLaw_step_lt T C₀ C₁ C_clip s (t := t - 1) (by omega)
  rwa [show t - 1 + 1 = t by omega] at h

/-- `samplerLaw T C₀ C₁ C_clip s t` is a probability measure for `1 ≤ t` whenever `s k` is
measurable for `1 ≤ k ≤ T`. -/
theorem isProbabilityMeasure_samplerLaw {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ)
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ∀ k, 1 ≤ k → k ≤ T → Measurable (s k)) {t : ℕ} (ht : 1 ≤ t) :
    IsProbabilityMeasure (samplerLaw T C₀ C₁ C_clip s t) := by
  have haux : ∀ k, k ≤ T - t → IsProbabilityMeasure (samplerLawAux T C₀ C₁ C_clip s k) := by
    intro k hk; induction k with
    | zero => simp only [samplerLawAux]; infer_instance
    | succ m ih =>
      have := ih (by omega)
      have := isMarkovKernel_samplerStepKernel T C₀ C₁ C_clip
        (hs (T - m) (by omega) (by omega)) (hs (T - m - 1) (by omega) (by omega))
      change IsProbabilityMeasure ((samplerStepKernel T C₀ C₁ C_clip s (T - m)) ∘ₘ
        samplerLawAux T C₀ C₁ C_clip s m); infer_instance
  exact haux (T - t) le_rfl

end SamplerDefs

/-! ### 2. Gaussian convolution laws, explicit densities, `setF`, and `eventBt` -/

section GaussConv

/-- Law of `X + σ Z` where `X ~ μ` and `Z ~ N(0, I_d)` are independent. -/
def gaussConvLaw {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (μ.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map (fun p ↦ p.1 + σ • p.2)

/-- Unfolding formula for `gaussConvLaw`. -/
theorem gaussConvLaw_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ) :
    gaussConvLaw μ σ =
      (μ.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map (fun p ↦ p.1 + σ • p.2) := by
  rw [gaussConvLaw]

/-- `gaussConvLaw μ σ` is a probability measure whenever `μ` is. -/
scoped instance isProbabilityMeasure_gaussConvLaw {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (σ : ℝ) :
    IsProbabilityMeasure (gaussConvLaw μ σ) := by
  rw [gaussConvLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- At `σ = 0`, `gaussConvLaw μ 0 = μ`. -/
@[simp] theorem gaussConvLaw_zero {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    gaussConvLaw μ 0 = μ := by
  rw [gaussConvLaw_def]; simp only [zero_smul, add_zero]; simp

private lemma stdGaussian_map_smul {d : ℕ} (σ : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ σ • z) =
      multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) (Matrix.PosSemidef.one (R := ℝ) (n := Fin d)) 0 σ
  simpa only [multivariateGaussian_zero_one, smul_zero, add_zero, zero_add] using h

/-- Convolution representation `gaussConvLaw μ σ = μ ∗ N(0, σ² I_d)`. -/
theorem gaussConvLaw_eq_conv {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ) :
    gaussConvLaw μ σ = μ ∗ multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [gaussConvLaw_def, ← stdGaussian_map_smul σ]
  apply Measure.ext_of_lintegral; intro f hf
  rw [Measure.lintegral_conv hf, MeasureTheory.lintegral_map hf (by fun_prop),
    MeasureTheory.lintegral_prod
      (fun a : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f (a.1 + σ • a.2))
      (hf.comp (by fun_prop)).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hfx : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ f (x + y)) := hf.comp (by fun_prop)
  rw [MeasureTheory.lintegral_map hfx (by fun_prop)]

private lemma multivariateGaussian_map_add_const {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    {v : ℝ} (hv : 0 ≤ v) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (v • (1 : Matrix (Fin d) (Fin d) ℝ))).map
      (fun z ↦ m + z) =
      multivariateGaussian m (v • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) (Matrix.PosSemidef.one.smul hv) m 1
  simpa only [one_smul, smul_zero, add_zero, one_pow] using h

private lemma conv_multivariateGaussian_eq_comp {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {f : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)} (hf : Measurable f) {v : ℝ} (hv : 0 ≤ v) :
    (μ.map f) ∗ multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (⟨fun x ↦ multivariateGaussian (f x) (v • (1 : Matrix (Fin d) (Fin d) ℝ)),
        by fun_prop⟩ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) ∘ₘ μ := by
  apply Measure.ext_of_lintegral; intro g hg
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫⁻ z, g (x + z) ∂multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    (hg.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
  rw [Measure.lintegral_conv hg, MeasureTheory.lintegral_map hm hf,
    Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  change ∫⁻ z, g (f x + z) ∂multivariateGaussian 0 (v • 1) =
    ∫⁻ y, g y ∂multivariateGaussian (f x) (v • 1)
  rw [← multivariateGaussian_map_add_const (f x) hv, MeasureTheory.lintegral_map hg (by fun_prop)]

/-- Explicit Lebesgue density of `gaussConvLaw μ σ` for `σ > 0`. -/
def gaussConvDensity {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, (2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) ∂μ

/-- Unfolding formula for `gaussConvDensity`. -/
theorem gaussConvDensity_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    gaussConvDensity μ σ y =
      ∫ x, (2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) ∂μ := by
  rw [gaussConvDensity]

private lemma integrable_gaussConvKernel {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {σ : ℝ} (hσ : 0 < σ) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ (2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2))) μ :=
  Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
    ((2 * π * σ ^ 2) ^ (-(d : ℝ) / 2)) (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))

/-- Strict positivity of `gaussConvDensity μ σ y` for a probability measure `μ` and `σ > 0`. -/
theorem gaussConvDensity_pos {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (y : EuclideanSpace ℝ (Fin d)) :
    0 < gaussConvDensity μ σ y := by
  rw [gaussConvDensity_def, integral_pos_iff_support_of_nonneg
    (fun _ ↦ by positivity) (integrable_gaussConvKernel μ hσ y)]
  simp [show Function.support (fun x : EuclideanSpace ℝ (Fin d) ↦
      (2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2))) = Set.univ from
    Set.eq_univ_iff_forall.mpr fun _ ↦ (by positivity : (0 : ℝ) < _).ne']

/-- Nonnegativity of `gaussConvDensity μ σ y` for a probability measure `μ` and `σ > 0`. -/
theorem gaussConvDensity_nonneg {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussConvDensity μ σ y := (gaussConvDensity_pos μ hσ y).le

/-- Continuity of `gaussConvDensity μ σ` for a finite measure `μ` and `σ > 0`. -/
theorem continuous_gaussConvDensity {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {σ : ℝ} (hσ : 0 < σ) : Continuous (gaussConvDensity μ σ) := by
  rw [show gaussConvDensity μ σ = fun y ↦ ∫ x, (2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) ∂μ from funext (gaussConvDensity_def μ σ)]
  refine continuous_of_dominated (fun y ↦ (integrable_gaussConvKernel μ hσ y).aestronglyMeasurable)
    (fun y ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
    (integrable_const _) (ae_of_all _ fun _ ↦ by fun_prop)

/-- Measurability of `gaussConvDensity μ σ` for a finite measure `μ` and `σ > 0`. -/
theorem measurable_gaussConvDensity {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {σ : ℝ} (hσ : 0 < σ) : Measurable (gaussConvDensity μ σ) :=
  (continuous_gaussConvDensity μ hσ).measurable

private lemma multivariateGaussianPDFReal_iso {d : ℕ} {v : ℝ} (hv : 0 < v)
    (m x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal m (v • (1 : Matrix (Fin d) (Fin d) ℝ)) x =
      (2 * π * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - m‖ ^ 2 / (2 * v)) := by
  have hinv : (v • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = v⁻¹ • 1 :=
    Matrix.inv_eq_left_inv (by simp [smul_smul, mul_inv_cancel₀ hv.ne'])
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, hinv,
    show (v⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (x - m) = v⁻¹ • (x - m) by simp,
    inner_smul_right, real_inner_self_eq_norm_sq, ← Real.rpow_natCast v d, ← Real.rpow_mul hv.le,
    show (d : ℝ) * (-(1 : ℝ) / 2) = -(d : ℝ) / 2 by ring, ← Real.mul_rpow (by positivity) hv.le]
  congr 2; ring

/-- `gaussConvLaw μ σ` has Lebesgue density `gaussConvDensity μ σ` for `σ > 0`. -/
theorem gaussConvLaw_eq_withDensity {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) :
    gaussConvLaw μ σ = volume.withDensity (fun y ↦ ENNReal.ofReal (gaussConvDensity μ σ y)) := by
  have hv : 0 < σ ^ 2 := sq_pos_of_pos hσ
  rw [gaussConvLaw_eq_conv,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (Matrix.PosDef.one.smul hv) 0]
  ext A hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    Measure.lintegral_conv (measurable_one.indicator hA)]
  have h_in (x : EuclideanSpace ℝ (Fin d)) :
      ∫⁻ z, A.indicator 1 (x + z)
        ∂(volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 (σ ^ 2 • 1))) =
      ∫⁻ y, ENNReal.ofReal ((2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2))) * A.indicator 1 y ∂volume := by
    rw [lintegral_withDensity_eq_lintegral_mul (g := fun z ↦ A.indicator 1 (x + z)) _
      (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)
      ((measurable_one.indicator hA).comp (measurable_const.add measurable_id))]
    refine (lintegral_congr fun z ↦ ?_).trans (lintegral_add_left_eq_self _ x)
    dsimp only [Pi.mul_apply]; simp only [TauCeti.Probability.multivariateGaussianPDF_def,
      multivariateGaussianPDFReal_iso hv, sub_zero, add_sub_cancel_left]
  simp_rw [h_in]
  rw [lintegral_lintegral_swap (f := fun x y ↦ ENNReal.ofReal ((2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2))) * A.indicator 1 y)
    (((continuous_const.mul (by fun_prop)).measurable.ennreal_ofReal.mul
      ((measurable_one.indicator hA).comp measurable_snd)).aemeasurable),
    lintegral_withDensity_eq_lintegral_mul _
      (measurable_gaussConvDensity μ hσ).ennreal_ofReal (measurable_one.indicator hA)]
  refine lintegral_congr fun y ↦ ?_
  dsimp only [Pi.mul_apply]; rw [lintegral_mul_const _ (by fun_prop)]; congr 1
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussConvKernel μ hσ y)
    (ae_of_all _ fun _ ↦ by positivity), ← gaussConvDensity_def]

end GaussConv

/-! ### 3. Marginal laws, densities, `setF`, and `eventBt` (`def:set-F`, `eq:event-pdf-ratio`) -/

section EventDefs

private lemma isProbabilityMeasure_map_forwardLaw {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀] {C₀ C₁ : ℝ} {t : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) :
    IsProbabilityMeasure ((forwardLaw P₀ (alpha T C₀ C₁) t).map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance

private lemma gaussConvLaw_map_eq_map_prod {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) {C₀ C₁ : ℝ} (t : ℕ) (σ : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) :
    gaussConvLaw ((forwardLaw P₀ (alpha T C₀ C₁) t).map f) σ =
      ((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun p ↦ f p.1 + σ • p.2) := by
  rw [gaussConvLaw_def]
  have hprod : ((forwardLaw P₀ (alpha T C₀ C₁) t).map f).prod
      (stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (Prod.map f id) := by
    conv_lhs => rw [← Measure.map_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))]
    exact Measure.map_prod_map _ _ hf measurable_id
  rw [hprod, Measure.map_map (by fun_prop) (hf.prodMap measurable_id)]; rfl

/-- Marginal law `p_{Y_t^{\mathrm{mid}}(X_t)}` of the intermediate point driven by `X_t`. -/
def yMidLaw {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  gaussConvLaw ((forwardLaw P₀ (alpha T C₀ C₁) t).map (samplerMidDet T C₀ C₁ s t))
    (1 - alpha T C₀ C₁ t)

/-- Unfolding formula for `yMidLaw`. -/
theorem yMidLaw_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    yMidLaw P₀ T C₀ C₁ s t =
      gaussConvLaw ((forwardLaw P₀ (alpha T C₀ C₁) t).map (samplerMidDet T C₀ C₁ s t))
        (1 - alpha T C₀ C₁ t) := by rw [yMidLaw]

/-- `yMidLaw` is a probability measure whenever `P₀` is and `s t` is measurable. -/
theorem isProbabilityMeasure_yMidLaw {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] (T : ℕ) (C₀ C₁ : ℝ)
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hs : Measurable (s t)) : IsProbabilityMeasure (yMidLaw P₀ T C₀ C₁ s t) := by
  have := isProbabilityMeasure_map_forwardLaw P₀ (T := T) (C₀ := C₀) (C₁ := C₁) (t := t)
    (measurable_samplerMidDet T C₀ C₁ hs)
  rw [yMidLaw_def]; infer_instance

/-- Pushforward representation of `yMidLaw` under `(X_t, Z_t^{\mathrm{mid}})`. -/
theorem yMidLaw_eq_map_prod {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (T : ℕ) (C₀ C₁ : ℝ) {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hs : Measurable (s t)) :
    yMidLaw P₀ T C₀ C₁ s t =
      ((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun p ↦ samplerMid T C₀ C₁ s t p.1 p.2) := by
  rw [yMidLaw_def, gaussConvLaw_map_eq_map_prod P₀ t _ (measurable_samplerMidDet T C₀ C₁ hs)]
  simp_rw [samplerMid_def]

/-- Lebesgue density `p_{Y_t^{\mathrm{mid}}(X_t)}`. -/
def yMidDensity {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussConvDensity ((forwardLaw P₀ (alpha T C₀ C₁) t).map (samplerMidDet T C₀ C₁ s t))
    (1 - alpha T C₀ C₁ t) y

/-- Unfolding formula for `yMidDensity`. -/
theorem yMidDensity_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (y : EuclideanSpace ℝ (Fin d)) :
    yMidDensity P₀ T C₀ C₁ s t y =
      gaussConvDensity ((forwardLaw P₀ (alpha T C₀ C₁) t).map (samplerMidDet T C₀ C₁ s t))
        (1 - alpha T C₀ C₁ t) y := by rw [yMidDensity]

/-- `yMidLaw` has Lebesgue density `yMidDensity` when `1 - α_t > 0` and `s t` is measurable. -/
theorem yMidLaw_eq_withDensity {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {T : ℕ} {C₀ C₁ : ℝ}
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hs : Measurable (s t)) (hσ : 0 < 1 - alpha T C₀ C₁ t) :
    yMidLaw P₀ T C₀ C₁ s t =
      volume.withDensity (fun y ↦ ENNReal.ofReal (yMidDensity P₀ T C₀ C₁ s t y)) := by
  have := isProbabilityMeasure_map_forwardLaw P₀ (T := T) (C₀ := C₀) (C₁ := C₁) (t := t)
    (measurable_samplerMidDet T C₀ C₁ hs)
  rw [yMidLaw_def, gaussConvLaw_eq_withDensity _ hσ]; simp_rw [yMidDensity_def]

/-- Marginal law `p_{X_t + (1 - α_t) Z_t^{\mathrm{mid}}}`. -/
def xShiftLaw {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  gaussConvLaw (forwardLaw P₀ (alpha T C₀ C₁) t) (1 - alpha T C₀ C₁ t)

/-- Unfolding formula for `xShiftLaw`. -/
theorem xShiftLaw_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (t : ℕ) :
    xShiftLaw P₀ T C₀ C₁ t =
      gaussConvLaw (forwardLaw P₀ (alpha T C₀ C₁) t) (1 - alpha T C₀ C₁ t) := by rw [xShiftLaw]

/-- `xShiftLaw` is a probability measure whenever `P₀` is. -/
scoped instance isProbabilityMeasure_xShiftLaw {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ) :
    IsProbabilityMeasure (xShiftLaw P₀ T C₀ C₁ t) := by rw [xShiftLaw_def]; infer_instance

/-- Lebesgue density `p_{X_t + (1 - α_t) Z_t^{\mathrm{mid}}}`. -/
def xShiftDensity {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussConvDensity (forwardLaw P₀ (alpha T C₀ C₁) t) (1 - alpha T C₀ C₁ t) y

/-- Unfolding formula for `xShiftDensity`. -/
theorem xShiftDensity_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (t : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    xShiftDensity P₀ T C₀ C₁ t y =
      gaussConvDensity (forwardLaw P₀ (alpha T C₀ C₁) t) (1 - alpha T C₀ C₁ t) y := by
  rw [xShiftDensity]

/-- `xShiftLaw` has Lebesgue density `xShiftDensity` when `1 - α_t > 0`. -/
theorem xShiftLaw_eq_withDensity {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {T : ℕ} {C₀ C₁ : ℝ} {t : ℕ} (hσ : 0 < 1 - alpha T C₀ C₁ t) :
    xShiftLaw P₀ T C₀ C₁ t =
      volume.withDensity (fun y ↦ ENNReal.ofReal (xShiftDensity P₀ T C₀ C₁ t y)) := by
  rw [xShiftLaw_def, gaussConvLaw_eq_withDensity _ hσ]; simp_rw [xShiftDensity_def]

/-- Marginal law `p_{Y_t^{\star,\mathrm{mid}}(X_t) + (1 - α_t) Z_t^{\mathrm{mid}}}`. -/
def yStarMidShiftLaw {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (t : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  gaussConvLaw ((forwardLaw P₀ (alpha T C₀ C₁) t).map (yStarMid P₀ T C₀ C₁ t))
    (1 - alpha T C₀ C₁ t)

/-- Unfolding formula for `yStarMidShiftLaw`. -/
theorem yStarMidShiftLaw_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ)
    (C₀ C₁ : ℝ) (t : ℕ) :
    yStarMidShiftLaw P₀ T C₀ C₁ t =
      gaussConvLaw ((forwardLaw P₀ (alpha T C₀ C₁) t).map (yStarMid P₀ T C₀ C₁ t))
        (1 - alpha T C₀ C₁ t) := by rw [yStarMidShiftLaw]

/-- `yStarMidShiftLaw` is a probability measure whenever `tau t ∈ (0, 1)`. -/
theorem isProbabilityMeasure_yStarMidShiftLaw {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀] {T : ℕ} {C₀ C₁ : ℝ}
    {t : ℕ} (hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1) :
    IsProbabilityMeasure (yStarMidShiftLaw P₀ T C₀ C₁ t) := by
  have := isProbabilityMeasure_map_forwardLaw P₀ (T := T) (C₀ := C₀) (C₁ := C₁) (t := t)
    (continuous_yStarMid P₀ hτ).measurable
  rw [yStarMidShiftLaw_def]; infer_instance

/-- Pushforward representation of `yStarMidShiftLaw` under `(X_t, Z_t^{\mathrm{mid}})`. -/
theorem yStarMidShiftLaw_eq_map_prod {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {T : ℕ} {C₀ C₁ : ℝ} {t : ℕ}
    (hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1) :
    yStarMidShiftLaw P₀ T C₀ C₁ t =
      ((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun p ↦ yStarMid P₀ T C₀ C₁ t p.1 + (1 - alpha T C₀ C₁ t) • p.2) := by
  rw [yStarMidShiftLaw_def,
    gaussConvLaw_map_eq_map_prod P₀ t _ (continuous_yStarMid P₀ hτ).measurable]

/-- Lebesgue density `p_{Y_t^{\star,\mathrm{mid}}(X_t) + (1 - α_t) Z_t^{\mathrm{mid}}}`. -/
def yStarMidShiftDensity {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (t : ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussConvDensity ((forwardLaw P₀ (alpha T C₀ C₁) t).map (yStarMid P₀ T C₀ C₁ t))
    (1 - alpha T C₀ C₁ t) y

/-- Unfolding formula for `yStarMidShiftDensity`. -/
theorem yStarMidShiftDensity_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ)
    (C₀ C₁ : ℝ) (t : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    yStarMidShiftDensity P₀ T C₀ C₁ t y =
      gaussConvDensity ((forwardLaw P₀ (alpha T C₀ C₁) t).map (yStarMid P₀ T C₀ C₁ t))
        (1 - alpha T C₀ C₁ t) y := by rw [yStarMidShiftDensity]

/-- `yStarMidShiftLaw` has Lebesgue density `yStarMidShiftDensity` when `tau t ∈ (0, 1)` and
`1 - α_t > 0`. -/
theorem yStarMidShiftLaw_eq_withDensity {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {T : ℕ} {C₀ C₁ : ℝ} {t : ℕ}
    (hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1) (hσ : 0 < 1 - alpha T C₀ C₁ t) :
    yStarMidShiftLaw P₀ T C₀ C₁ t =
      volume.withDensity (fun y ↦ ENNReal.ofReal (yStarMidShiftDensity P₀ T C₀ C₁ t y)) := by
  have := isProbabilityMeasure_map_forwardLaw P₀ (T := T) (C₀ := C₀) (C₁ := C₁) (t := t)
    (continuous_yStarMid P₀ hτ).measurable
  rw [yStarMidShiftLaw_def, gaussConvLaw_eq_withDensity _ hσ]; simp_rw [yStarMidShiftDensity_def]

private lemma measurable_yMidDensity {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {T : ℕ} {C₀ C₁ : ℝ}
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hs : Measurable (s t)) (hσ : 0 < 1 - alpha T C₀ C₁ t) :
    Measurable (yMidDensity P₀ T C₀ C₁ s t) := by
  have := isProbabilityMeasure_map_forwardLaw P₀ (T := T) (C₀ := C₀) (C₁ := C₁) (t := t)
    (measurable_samplerMidDet T C₀ C₁ hs)
  rw [show yMidDensity P₀ T C₀ C₁ s t = _ from funext (yMidDensity_def P₀ T C₀ C₁ s t)]
  exact measurable_gaussConvDensity _ hσ

private lemma measurable_yStarMidShiftDensity {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {T : ℕ} {C₀ C₁ : ℝ} {t : ℕ}
    (hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1) (hσ : 0 < 1 - alpha T C₀ C₁ t) :
    Measurable (yStarMidShiftDensity P₀ T C₀ C₁ t) := by
  have := isProbabilityMeasure_map_forwardLaw P₀ (T := T) (C₀ := C₀) (C₁ := C₁) (t := t)
    (continuous_yStarMid P₀ hτ).measurable
  rw [show yStarMidShiftDensity P₀ T C₀ C₁ t = _ from
    funext (yStarMidShiftDensity_def P₀ T C₀ C₁ t)]
  exact measurable_gaussConvDensity _ hσ

/-- Density-ratio set `\mathcal{F}_t` (`def:set-F`). -/
def setF {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  {p | yMidDensity P₀ T C₀ C₁ s t p.1 ≤ 4 * tildeDensity P₀ (tauMid T C₀ C₁ t) p.1 ∧
       xShiftDensity P₀ T C₀ C₁ t p.2.1 ≤ 2 * tildeDensity P₀ (tau T C₀ C₁ t) p.2.1 ∧
       yStarMidShiftDensity P₀ T C₀ C₁ t p.2.2 ≤
         2 * tildeDensity P₀ (tauMid T C₀ C₁ t) p.2.2}

/-- Unfolding formula for `setF`. -/
theorem setF_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    setF P₀ T C₀ C₁ s t =
      {p | yMidDensity P₀ T C₀ C₁ s t p.1 ≤ 4 * tildeDensity P₀ (tauMid T C₀ C₁ t) p.1 ∧
           xShiftDensity P₀ T C₀ C₁ t p.2.1 ≤ 2 * tildeDensity P₀ (tau T C₀ C₁ t) p.2.1 ∧
           yStarMidShiftDensity P₀ T C₀ C₁ t p.2.2 ≤
             2 * tildeDensity P₀ (tauMid T C₀ C₁ t) p.2.2} := by rw [setF]

/-- Membership characterization for `setF`. -/
@[simp] theorem mem_setF_iff {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ)
    (C₀ C₁ : ℝ) (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    p ∈ setF P₀ T C₀ C₁ s t ↔
      yMidDensity P₀ T C₀ C₁ s t p.1 ≤ 4 * tildeDensity P₀ (tauMid T C₀ C₁ t) p.1 ∧
      xShiftDensity P₀ T C₀ C₁ t p.2.1 ≤ 2 * tildeDensity P₀ (tau T C₀ C₁ t) p.2.1 ∧
      yStarMidShiftDensity P₀ T C₀ C₁ t p.2.2 ≤
        2 * tildeDensity P₀ (tauMid T C₀ C₁ t) p.2.2 := by rw [setF_def, Set.mem_ofPred_eq]

/-- Density-ratio event `\mathcal{B}_t` (`eq:event-pdf-ratio`) on `(X_t, Z_t^{\mathrm{mid}})`. -/
def eventBt {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  {p | (samplerMid T C₀ C₁ s t p.1 p.2, p.1 + (1 - alpha T C₀ C₁ t) • p.2,
        yStarMid P₀ T C₀ C₁ t p.1 + (1 - alpha T C₀ C₁ t) • p.2) ∈ setF P₀ T C₀ C₁ s t}

/-- Unfolding formula for `eventBt`. -/
theorem eventBt_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    eventBt P₀ T C₀ C₁ s t =
      {p | (samplerMid T C₀ C₁ s t p.1 p.2, p.1 + (1 - alpha T C₀ C₁ t) • p.2,
            yStarMid P₀ T C₀ C₁ t p.1 + (1 - alpha T C₀ C₁ t) • p.2) ∈
          setF P₀ T C₀ C₁ s t} := by rw [eventBt]

/-- Membership characterization for `eventBt`. -/
@[simp] theorem mem_eventBt_iff {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ)
    (C₀ C₁ : ℝ) (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    p ∈ eventBt P₀ T C₀ C₁ s t ↔
      yMidDensity P₀ T C₀ C₁ s t (samplerMid T C₀ C₁ s t p.1 p.2) ≤
        4 * tildeDensity P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2) ∧
      xShiftDensity P₀ T C₀ C₁ t (p.1 + (1 - alpha T C₀ C₁ t) • p.2) ≤
        2 * tildeDensity P₀ (tau T C₀ C₁ t) (p.1 + (1 - alpha T C₀ C₁ t) • p.2) ∧
      yStarMidShiftDensity P₀ T C₀ C₁ t
          (yStarMid P₀ T C₀ C₁ t p.1 + (1 - alpha T C₀ C₁ t) • p.2) ≤
        2 * tildeDensity P₀ (tauMid T C₀ C₁ t)
          (yStarMid P₀ T C₀ C₁ t p.1 + (1 - alpha T C₀ C₁ t) • p.2) := by
  rw [eventBt_def, Set.mem_ofPred_eq, mem_setF_iff]

/-- Measurability of `setF P₀ T C₀ C₁ s t`. -/
theorem measurableSet_setF {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {C₀ C₁ : ℝ}
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) (ht₂ : t ≤ T) (hs : Measurable (s t)) :
    MeasurableSet (setF P₀ T C₀ C₁ s t) := by
  have hσ : 0 < 1 - alpha T C₀ C₁ t := sub_pos.mpr (alpha_lt_one hT hC₀ hC₁ hStep ht₂)
  have hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have hτMid : tauMid T C₀ C₁ t ∈ Set.Ioo 0 1 := by
    rw [tauMid_def, ← tau_def]
    exact ⟨tau_pos hT hC₀ hC₁ hStep (t - 1), tau_lt_one hT hC₀ hC₁ hStep (t - 1)⟩
  have hm2 : Measurable (xShiftDensity P₀ T C₀ C₁ t) := by
    rw [show xShiftDensity P₀ T C₀ C₁ t = _ from funext (xShiftDensity_def P₀ T C₀ C₁ t)]
    exact measurable_gaussConvDensity _ hσ
  have hm_t := (contDiff_tildeDensity P₀ hτ).continuous.measurable
  have hm_mid := (contDiff_tildeDensity P₀ hτMid).continuous.measurable
  rw [setF_def]
  exact (measurableSet_le ((measurable_yMidDensity P₀ hs hσ).comp measurable_fst)
      ((hm_mid.comp measurable_fst).const_mul 4)).inter
    ((measurableSet_le (hm2.comp (measurable_fst.comp measurable_snd))
      ((hm_t.comp (measurable_fst.comp measurable_snd)).const_mul 2)).inter
      (measurableSet_le ((measurable_yStarMidShiftDensity P₀ hτ hσ).comp
        (measurable_snd.comp measurable_snd))
        ((hm_mid.comp (measurable_snd.comp measurable_snd)).const_mul 2)))

/-- Measurability of `eventBt P₀ T C₀ C₁ s t`. -/
theorem measurableSet_eventBt {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {C₀ C₁ : ℝ}
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) (ht₂ : t ≤ T) (hs : Measurable (s t)) :
    MeasurableSet (eventBt P₀ T C₀ C₁ s t) := by
  have hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have := measurable_samplerMid_uncurry T C₀ C₁ hs
  have := (continuous_yStarMid P₀ hτ).measurable
  rw [eventBt_def]
  exact (measurableSet_setF P₀ hT hC₀ hC₁ hStep ht₂ hs).preimage (by fun_prop)

end EventDefs

/-! ### 4. Density-ratio TV bound, data processing, and KL/Pinsker estimates -/

section TvBounds

/-- Density-ratio tail inequality (`proof-lemma.tex:9–15`): if `μ` and `ν` have densities `p` and
`q` with respect to a common measure `ρ`, then `μ{y | 2 q(y) ≤ p(y)} ≤ 2 d_TV(μ, ν)`. -/
theorem prob_density_ratio_ge_two_le_two_mul_probTvDist {α : Type*} [MeasurableSpace α]
    {ρ μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p q : α → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hμ : μ = ρ.withDensity (fun y ↦ ENNReal.ofReal (p y)))
    (hν : ν = ρ.withDensity (fun y ↦ ENNReal.ofReal (q y))) :
    μ.real {y | 2 * q y ≤ p y} ≤ 2 * probTvDist μ ν := by
  set S : Set α := {y | 2 * q y ≤ p y}
  have hS : MeasurableSet S := measurableSet_le (hq.const_mul 2) hp
  have h2ν : 2 * ν S ≤ μ S := by
    rw [hμ, hν, withDensity_apply _ hS, withDensity_apply _ hS,
      ← lintegral_const_mul _ hq.ennreal_ofReal]
    refine setLIntegral_mono' hS fun y hy ↦ ?_
    rw [← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal hy
  have hreal : 2 * ν.real S ≤ μ.real S := by
    have h := ENNReal.toReal_mono (measure_ne_top μ S) h2ν
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  have htv := (le_abs_self _).trans (abs_measureReal_sub_le_probTvDist μ ν hS); linarith

private lemma measure_le_add_probTvDist {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : Set α} (hB : MeasurableSet B) :
    μ B ≤ ν B + ENNReal.ofReal (probTvDist μ ν) := by
  refine (etvDist_le_two_mul_iff (by simp)).mp ?_ B hB
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), probTvDist_def, ← mul_assoc]
  norm_num; rw [ofReal_tvDist]

private lemma probTvDist_le_of_etvDist_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {c : ℝ} (hc : 0 ≤ c) (h : etvDist μ ν ≤ 2 * ENNReal.ofReal c) : probTvDist μ ν ≤ c := by
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hc] at hreal
  rw [probTvDist_def, tvDist]; linarith

/-- Data processing inequality for `probTvDist` under a measurable map. -/
theorem probTvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist (μ.map f) (ν.map f) ≤ probTvDist μ ν := by
  refine probTvDist_le_of_etvDist_le (probTvDist_nonneg μ ν)
    ((etvDist_le_two_mul_iff (by simp)).mpr fun A hA ↦ ?_)
  rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
  exact measure_le_add_probTvDist μ ν (hf hA)

private lemma probTvDist_prod_right_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) (ρ : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    probTvDist (μ.prod ρ) (ν.prod ρ) ≤ probTvDist μ ν := by
  refine probTvDist_le_of_etvDist_le (probTvDist_nonneg μ ν)
    ((etvDist_le_two_mul_iff (by simp)).mpr fun A hA ↦ ?_)
  rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
  calc ∫⁻ y, μ ((fun x ↦ (x, y)) ⁻¹' A) ∂ρ
      ≤ ∫⁻ y, (ν ((fun x ↦ (x, y)) ⁻¹' A) + ENNReal.ofReal (probTvDist μ ν)) ∂ρ :=
        lintegral_mono fun y ↦ measure_le_add_probTvDist μ ν
          (hA.preimage (measurable_id.prodMk measurable_const))
    _ = (∫⁻ y, ν ((fun x ↦ (x, y)) ⁻¹' A) ∂ρ) + ENNReal.ofReal (probTvDist μ ν) := by
        rw [lintegral_add_right _ measurable_const]; simp

/-- Data processing inequality for Gaussian smoothing: `d_TV(X + σ Z, Y + σ Z) ≤ d_TV(X, Y)`. -/
theorem probTvDist_gaussConvLaw_le {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (σ : ℝ) :
    probTvDist (gaussConvLaw μ σ) (gaussConvLaw ν σ) ≤ probTvDist μ ν := by
  rw [gaussConvLaw_def, gaussConvLaw_def]
  exact (probTvDist_map_le (by fun_prop) _ _).trans (probTvDist_prod_right_le μ ν _)

private lemma probTvDist_le_sqrt_half_of_klDiv_le {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ} (hc : 0 ≤ c) (hkl : InformationTheory.klDiv μ ν ≤ ENNReal.ofReal c) :
    probTvDist μ ν ≤ √(c / 2) := by
  have hpin : etvDist μ ν ^ 2 ≤ ENNReal.ofReal (2 * c) := by
    refine (TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)).trans ?_
    calc 2 * InformationTheory.klDiv μ ν ≤ 2 * ENNReal.ofReal c := by gcongr
      _ = ENNReal.ofReal (2 * c) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpin
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at hreal
  have hsq : probTvDist μ ν ^ 2 ≤ c / 2 := by rw [probTvDist_def, tvDist, mul_pow]; linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- Gaussian perturbation total-variation bound (`eq:prob-It-term1`, general form):
`d_TV(X̃_τ + σ Z, X̃_τ) ≤ √d σ² / (2 τ)` for `τ > 0` and any `σ : ℝ`. -/
theorem probTvDist_gaussConv_tildeLaw_le {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) (σ : ℝ) :
    probTvDist (gaussConvLaw (tildeLaw P₀ τ) σ) (tildeLaw P₀ τ) ≤
      √(d : ℝ) * σ ^ 2 / (2 * τ) := by
  rw [probTvDist_comm]
  let κ₁ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun x₀ ↦ multivariateGaussian (√(1 - τ) • x₀) (τ • 1), measurable' := by fun_prop }
  let κ₂ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun x₀ ↦ multivariateGaussian (√(1 - τ) • x₀) ((τ + σ ^ 2) • 1)
      measurable' := by fun_prop }
  have : IsMarkovKernel κ₁ := ⟨fun x₀ ↦ by
    change IsProbabilityMeasure (multivariateGaussian _ _); infer_instance⟩
  have : IsMarkovKernel κ₂ := ⟨fun x₀ ↦ by
    change IsProbabilityMeasure (multivariateGaussian _ _); infer_instance⟩
  set u : ℝ := σ ^ 2 / τ; have hτs : 0 < τ + σ ^ 2 := by positivity
  have hkl_pt (x₀ : EuclideanSpace ℝ (Fin d)) :
      InformationTheory.klDiv (κ₁ x₀) (κ₂ x₀) ≤ ENNReal.ofReal ((d : ℝ) / 2 * u ^ 2) := by
    change InformationTheory.klDiv
      (multivariateGaussian (√(1 - τ) • x₀) (τ • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (multivariateGaussian (√(1 - τ) • x₀) ((τ + σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) ≤ _
    rw [InformationTheory.klDiv_multivariateGaussian_same_mean _
      (Matrix.PosDef.one.smul hτ) (Matrix.PosDef.one.smul hτs)]
    have hdet : Real.log (((τ + σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det /
        (τ • (1 : Matrix (Fin d) (Fin d) ℝ)).det) = (d : ℝ) * Real.log (1 + u) := by
      rw [Matrix.det_smul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, mul_one,
        ← div_pow, Real.log_pow, show (τ + σ ^ 2) / τ = 1 + u by dsimp [u]; field_simp [hτ.ne']]
    have hinv : ((τ + σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = (τ + σ ^ 2)⁻¹ • 1 :=
      Matrix.inv_eq_left_inv (by simp [smul_smul, mul_inv_cancel₀ hτs.ne'])
    have htr : (((τ + σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *
        (τ • (1 : Matrix (Fin d) (Fin d) ℝ))).trace = (d : ℝ) * (1 + u)⁻¹ := by
      rw [hinv, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, one_mul, smul_smul,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
      congr 1; dsimp [u]; field_simp [hτ.ne', hτs.ne']
    rw [Fintype.card_fin, hdet, htr]; refine ENNReal.ofReal_le_ofReal ?_
    have hu : 0 ≤ u := by positivity
    have h1u : (0 : ℝ) < 1 + u := by linarith
    have hlog := Real.log_le_sub_one_of_pos h1u
    have halg : u - 1 + (1 + u)⁻¹ ≤ u ^ 2 := by
      rw [show u - 1 + (1 + u)⁻¹ = u ^ 2 / (1 + u) by field_simp [h1u.ne']; ring]
      exact div_le_self (sq_nonneg u) (by linarith)
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hkl : InformationTheory.klDiv (tildeLaw P₀ τ) (gaussConvLaw (tildeLaw P₀ τ) σ) ≤
      ENNReal.ofReal ((d : ℝ) / 2 * u ^ 2) := by
    rw [gaussConvLaw_eq_conv, tildeLaw_def, Measure.conv_assoc,
      TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0
        (Matrix.PosSemidef.one.smul hτ.le) (Matrix.PosSemidef.one.smul (sq_nonneg σ)),
      add_zero, ← add_smul, conv_multivariateGaussian_eq_comp P₀ (by fun_prop) hτ.le,
      conv_multivariateGaussian_eq_comp P₀ (by fun_prop) (by positivity)]
    exact (InformationTheory.klDiv_comp_same_le_lintegral (μ := P₀) (κ := κ₁) (η := κ₂)).trans
      ((lintegral_mono hkl_pt).trans_eq (by simp))
  refine (probTvDist_le_sqrt_half_of_klDiv_le (by positivity) hkl).trans_eq ?_
  rw [show (d : ℝ) / 2 * u ^ 2 / 2 = (d : ℝ) * (u / 2) ^ 2 by ring,
    Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]; dsimp [u]; ring

/-- Specialization of `eq:prob-It-term1` to `X_t + (1 - α_t) Z` vs `X_t`. -/
theorem probTvDist_xShiftLaw_tildeLaw_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ T) :
    probTvDist (xShiftLaw P₀ T C₀ C₁ t) (tildeLaw P₀ (tau T C₀ C₁ t)) ≤
      √(d : ℝ) * (1 - alpha T C₀ C₁ t) ^ 2 / (2 * tau T C₀ C₁ t) := by
  rw [xShiftLaw_def, forwardLaw_eq_tildeLaw P₀ hT hC₀ hC₁ hStep ht₁ ht₂]
  exact probTvDist_gaussConv_tildeLaw_le P₀ (tau_pos hT hC₀ hC₁ hStep t) _

/-- Specialization of `eq:prob-It-term1` to `X_{t-1} + (1 - α_t) Z` vs `X_{t-1}`. -/
theorem probTvDist_gaussConv_tildeLaw_tauMid_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 4) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) :
    probTvDist (gaussConvLaw (tildeLaw P₀ (tauMid T C₀ C₁ t)) (1 - alpha T C₀ C₁ t))
        (tildeLaw P₀ (tauMid T C₀ C₁ t)) ≤
      √(d : ℝ) * (1 - alpha T C₀ C₁ t) ^ 2 / tau T C₀ C₁ t := by
  have hStep2 : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  have hτ_pos := tau_pos hT hC₀ hC₁ hStep2 t
  have hτMid_ge : (1 / 2) * tau T C₀ C₁ t ≤ tauMid T C₀ C₁ t :=
    (half_tau_le_tauPrev hT hC₀ hC₁ hStep ht₁).trans
      (tauPrev_lt_tauMid hT hC₀ hC₁ hStep2 ht₁ ht₂).le
  exact (probTvDist_gaussConv_tildeLaw_le P₀ (by linarith) _).trans
    (div_le_div_of_nonneg_left (by positivity) hτ_pos (by linarith))

/-- Score-error total-variation bound (`eq:prob-It-term2`, `proof-lemma.tex:63–73`):
`d_TV(Y_t^{\mathrm{mid}}(X_t), Y_t^{\star,\mathrm{mid}}(X_t) + (1 - α_t) Z) ≤ ε_t`. -/
theorem probTvDist_yMidLaw_yStarMidShiftLaw_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ : ℝ} {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) (ht₁ : 1 ≤ t) (ht₂ : t ≤ T)
    (hScore : ScoreAssumption P₀ T C₀ C₁ s ε ε_score) :
    probTvDist (yMidLaw P₀ T C₀ C₁ s t) (yStarMidShiftLaw P₀ T C₀ C₁ t) ≤ ε t := by
  have hsc := (scoreAssumption_iff P₀ T C₀ C₁ s ε ε_score).mp hScore
  obtain ⟨hs_meas, hs_int, hs_eq⟩ := hsc.1 t ht₁ ht₂
  have hε_nn := hsc.2.2.1 t
  have hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  set α := alpha T C₀ C₁ t; set σ := 1 - α; let μ := forwardLaw P₀ (alpha T C₀ C₁) t
  have hα_pos : 0 < α := by linarith [alpha_gt_half hT hC₀ hC₁ hStep t]
  have hσ_pos : 0 < σ := sub_pos.mpr (alpha_lt_one hT hC₀ hC₁ hStep ht₂)
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ_pos
  have := isProbabilityMeasure_yMidLaw P₀ T C₀ C₁ hs_meas
  have := isProbabilityMeasure_yStarMidShiftLaw P₀ hτ
  let κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun x ↦ multivariateGaussian (samplerMidDet T C₀ C₁ s t x) (σ ^ 2 • 1)
      measurable' := by have := measurable_samplerMidDet T C₀ C₁ hs_meas; fun_prop }
  let η : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun x ↦ multivariateGaussian (yStarMid P₀ T C₀ C₁ t x) (σ ^ 2 • 1)
      measurable' := by have := (continuous_yStarMid P₀ hτ).measurable; fun_prop }
  have : IsMarkovKernel κ := ⟨fun _ ↦ by
    change IsProbabilityMeasure (multivariateGaussian _ _); infer_instance⟩
  have : IsMarkovKernel η := ⟨fun _ ↦ by
    change IsProbabilityMeasure (multivariateGaussian _ _); infer_instance⟩
  have hkl_pt (x : EuclideanSpace ℝ (Fin d)) :
      InformationTheory.klDiv (κ x) (η x) =
        ENNReal.ofReal ((8 * α ^ 3)⁻¹ * ‖s t x - tildeScore P₀ (tau T C₀ C₁ t) x‖ ^ 2) := by
    change InformationTheory.klDiv (multivariateGaussian (samplerMidDet T C₀ C₁ s t x) (σ ^ 2 • 1))
      (multivariateGaussian (yStarMid P₀ T C₀ C₁ t x) (σ ^ 2 • 1)) = _
    rw [InformationTheory.klDiv_multivariateGaussian_same_cov _ _ (Matrix.PosDef.one.smul hσ2_pos)]
    have hinv : (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = (σ ^ 2)⁻¹ • 1 :=
      Matrix.inv_eq_left_inv (by simp [smul_smul, mul_inv_cancel₀ hσ2_pos.ne'])
    have hdiff : yStarMid P₀ T C₀ C₁ t x - samplerMidDet T C₀ C₁ s t x =
        ((√α)⁻¹ * (σ / (2 * α))) • (tildeScore P₀ (tau T C₀ C₁ t) x - s t x) := by
      rw [yStarMid_def, samplerMidDet_def, ← smul_sub, add_sub_add_left_eq_sub, ← smul_sub,
        smul_smul]
    have hnorm : ‖yStarMid P₀ T C₀ C₁ t x - samplerMidDet T C₀ C₁ s t x‖ ^ 2 =
        (σ ^ 2 / (4 * α ^ 3)) * ‖s t x - tildeScore P₀ (tau T C₀ C₁ t) x‖ ^ 2 := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, inv_pow,
        Real.sq_sqrt hα_pos.le, div_pow, mul_pow, norm_sub_rev]
      congr 1; field_simp [hα_pos.ne']; ring
    rw [hinv, show ((σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin
        (yStarMid P₀ T C₀ C₁ t x - samplerMidDet T C₀ C₁ s t x) =
        (σ ^ 2)⁻¹ • (yStarMid P₀ T C₀ C₁ t x - samplerMidDet T C₀ C₁ s t x) by simp,
      inner_smul_right, real_inner_self_eq_norm_sq, hnorm]
    congr 1; field_simp [hσ_pos.ne', hα_pos.ne']; ring
  have hkl : InformationTheory.klDiv (yMidLaw P₀ T C₀ C₁ s t) (yStarMidShiftLaw P₀ T C₀ C₁ t) ≤
      ENNReal.ofReal ((8 * α ^ 3)⁻¹ * (ε t) ^ 2) := by
    rw [yMidLaw_def, gaussConvLaw_eq_conv,
      conv_multivariateGaussian_eq_comp μ (measurable_samplerMidDet T C₀ C₁ hs_meas) hσ2_pos.le,
      yStarMidShiftLaw_def, gaussConvLaw_eq_conv,
      conv_multivariateGaussian_eq_comp μ (continuous_yStarMid P₀ hτ).measurable hσ2_pos.le]
    refine (InformationTheory.klDiv_comp_same_le_lintegral (μ := μ) (κ := κ) (η := η)).trans ?_
    simp_rw [hkl_pt]; rw [← ofReal_integral_eq_lintegral_ofReal (hs_int.const_mul _)
      (ae_of_all _ fun _ ↦ by positivity), integral_const_mul, hs_eq]
  have hinv_le : (8 * α ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    have := alpha_gt_half hT hC₀ hC₁ hStep t; nlinarith [sq_nonneg α])
  exact (probTvDist_le_sqrt_half_of_klDiv_le (by positivity) hkl).trans
    ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ε t)])).trans_eq (Real.sqrt_sq hε_nn))

/-- Triangle-inequality + DPI bound for `yStarMidShiftLaw` against `tildeLaw (tauMid t)`. -/
theorem probTvDist_yStarMidShiftLaw_tildeLaw_tauMid_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 4) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) :
    probTvDist (yStarMidShiftLaw P₀ T C₀ C₁ t) (tildeLaw P₀ (tauMid T C₀ C₁ t)) ≤
      probTvDist ((tildeLaw P₀ (tau T C₀ C₁ t)).map (yStarMid P₀ T C₀ C₁ t))
        (tildeLaw P₀ (tauMid T C₀ C₁ t)) +
      √(d : ℝ) * (1 - alpha T C₀ C₁ t) ^ 2 / tau T C₀ C₁ t := by
  have hStep2 : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  have hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀ hC₁ hStep2 t, tau_lt_one hT hC₀ hC₁ hStep2 t⟩
  set νMid := gaussConvLaw (tildeLaw P₀ (tauMid T C₀ C₁ t)) (1 - alpha T C₀ C₁ t)
  have h1 : probTvDist (yStarMidShiftLaw P₀ T C₀ C₁ t) νMid ≤
      probTvDist ((tildeLaw P₀ (tau T C₀ C₁ t)).map (yStarMid P₀ T C₀ C₁ t))
        (tildeLaw P₀ (tauMid T C₀ C₁ t)) := by
    rw [yStarMidShiftLaw_def, forwardLaw_eq_tildeLaw P₀ hT hC₀ hC₁ hStep2 (by omega) ht₂]
    have : IsProbabilityMeasure ((tildeLaw P₀ (tau T C₀ C₁ t)).map (yStarMid P₀ T C₀ C₁ t)) :=
      (Measure.isProbabilityMeasure_map_iff
        (continuous_yStarMid P₀ hτ).measurable.aemeasurable).mpr inferInstance
    exact probTvDist_gaussConvLaw_le _ _ _
  exact (probTvDist_triangle _ νMid _).trans
    (add_le_add h1 (probTvDist_gaussConv_tildeLaw_tauMid_le P₀ hT hC₀ hC₁ hStep ht₁ ht₂))

private lemma stdGaussian_abs_inner_gt_le {d T : ℕ} (hT : 2 ≤ T)
    (v : EuclideanSpace ℝ (Fin d)) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real {z | 2 * ‖v‖ * √(Real.log T) < |⟪z, v⟫|} ≤
      2 * (T : ℝ) ^ (-(2 : ℝ)) := by
  have hT_pos : (0 : ℝ) < T := by positivity
  by_cases hv : v = 0
  · subst hv; rw [show {z : EuclideanSpace ℝ (Fin d) | 2 * ‖(0 : EuclideanSpace ℝ (Fin d))‖ *
      √(Real.log T) < |⟪z, 0⟫|} = ∅ from by ext z; simp, measureReal_empty]; positivity
  have hlog : 0 ≤ Real.log T := (log_ge_half hT).trans' (by norm_num)
  have hε : 0 ≤ 2 * ‖v‖ * √(Real.log T) := by positivity
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
        rw [multivariateGaussian_zero_one]; exact HasLaw.id
  have h_in := hasLaw_inner_right_multivariateGaussian
    (Matrix.PosSemidef.one (R := ℝ) (n := Fin d)) hZ v
  have hv_sq : v.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec v.ofLp = ‖v‖ ^ 2 := by
    rw [Matrix.one_mulVec, EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  have h_law : HasLaw (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, v⟫)
      (gaussianReal 0 ⟨‖v‖ ^ 2, sq_nonneg _⟩) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [show (⟨v.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec v.ofLp,
        Matrix.PosSemidef.one.dotProduct_mulVec_nonneg v.ofLp⟩ : ℝ≥0) =
        ⟨‖v‖ ^ 2, sq_nonneg _⟩ from NNReal.eq hv_sq] at h_in
    simpa only [inner_zero_left, id_eq] using h_in
  have h_sg := h_law.hasSubgaussianMGF
  have hsub : {z : EuclideanSpace ℝ (Fin d) | 2 * ‖v‖ * √(Real.log T) < |⟪z, v⟫|} ⊆
      {z | 2 * ‖v‖ * √(Real.log T) ≤ ⟪z, v⟫} ∪
        {z | 2 * ‖v‖ * √(Real.log T) ≤ -⟪z, v⟫} := fun z hz ↦ by
    change 2 * ‖v‖ * √(Real.log T) < |⟪z, v⟫| at hz
    rcases lt_abs.mp hz with h | h <;> [exact Or.inl h.le; exact Or.inr h.le]
  have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hexp : Real.exp (-(2 * ‖v‖ * √(Real.log T)) ^ 2 / (2 * (‖v‖ ^ 2 : ℝ))) =
      (T : ℝ) ^ (-(2 : ℝ)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hlog,
      show -((2 : ℝ) ^ 2 * ‖v‖ ^ 2 * Real.log T) / (2 * ‖v‖ ^ 2) = -(2 : ℝ) * Real.log T by
        field_simp [hv_ne], Real.rpow_def_of_pos hT_pos, mul_comm]
  have h1 : (stdGaussian (EuclideanSpace ℝ (Fin d))).real
      {z | 2 * ‖v‖ * √(Real.log T) ≤ ⟪z, v⟫} ≤ (T : ℝ) ^ (-(2 : ℝ)) := by
    have h := h_sg.measure_ge_le hε
    change _ ≤ Real.exp (-(2 * ‖v‖ * √(Real.log T)) ^ 2 / (2 * (‖v‖ ^ 2 : ℝ))) at h; rwa [hexp] at h
  have h2 : (stdGaussian (EuclideanSpace ℝ (Fin d))).real
      {z | 2 * ‖v‖ * √(Real.log T) ≤ -⟪z, v⟫} ≤ (T : ℝ) ^ (-(2 : ℝ)) := by
    have h := h_sg.neg.measure_ge_le hε
    change (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {z | 2 * ‖v‖ * √(Real.log T) ≤ -⟪z, v⟫} ≤
      Real.exp (-(2 * ‖v‖ * √(Real.log T)) ^ 2 / (2 * (‖v‖ ^ 2 : ℝ))) at h
    rwa [hexp] at h
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_); linarith

private lemma yMidLaw_F4_inter_F2c_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ : ℝ} {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) (ht₂ : t ≤ T) (hs : Measurable (s t)) :
    (yMidLaw P₀ T C₀ C₁ s t).real
      ({y | yMidDensity P₀ T C₀ C₁ s t y ≤ 2 * yStarMidShiftDensity P₀ T C₀ C₁ t y} ∩
        {y | 4 * tildeDensity P₀ (tauMid T C₀ C₁ t) y < yMidDensity P₀ T C₀ C₁ s t y}) ≤
      4 * probTvDist (yStarMidShiftLaw P₀ T C₀ C₁ t) (tildeLaw P₀ (tauMid T C₀ C₁ t)) := by
  have hσ : 0 < 1 - alpha T C₀ C₁ t := sub_pos.mpr (alpha_lt_one hT hC₀ hC₁ hStep ht₂)
  have hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have hτMid : tauMid T C₀ C₁ t ∈ Set.Ioo 0 1 := by
    rw [tauMid_def, ← tau_def]
    exact ⟨tau_pos hT hC₀ hC₁ hStep (t - 1), tau_lt_one hT hC₀ hC₁ hStep (t - 1)⟩
  have := isProbabilityMeasure_yMidLaw P₀ T C₀ C₁ hs
  have := isProbabilityMeasure_yStarMidShiftLaw P₀ hτ
  have hm_d1 := measurable_yMidDensity P₀ hs hσ
  have hm_d3 := measurable_yStarMidShiftDensity P₀ hτ hσ
  have hm_mid := (contDiff_tildeDensity P₀ hτMid).continuous.measurable
  let F4 := {y | yMidDensity P₀ T C₀ C₁ s t y ≤ 2 * yStarMidShiftDensity P₀ T C₀ C₁ t y}
  let F2c := {y | 4 * tildeDensity P₀ (tauMid T C₀ C₁ t) y < yMidDensity P₀ T C₀ C₁ s t y}
  let S3 := {y | 2 * tildeDensity P₀ (tauMid T C₀ C₁ t) y ≤ yStarMidShiftDensity P₀ T C₀ C₁ t y}
  have hA : MeasurableSet (F4 ∩ F2c) :=
    (measurableSet_le hm_d1 (hm_d3.const_mul 2)).inter (measurableSet_lt (hm_mid.const_mul 4) hm_d1)
  have hsub : F4 ∩ F2c ⊆ S3 := fun y ⟨h1, h2⟩ ↦ by dsimp [F4, F2c, S3] at *; linarith
  have hmeas_le : yMidLaw P₀ T C₀ C₁ s t (F4 ∩ F2c) ≤ 2 * yStarMidShiftLaw P₀ T C₀ C₁ t S3 :=
    calc yMidLaw P₀ T C₀ C₁ s t (F4 ∩ F2c)
        = ∫⁻ y in F4 ∩ F2c, ENNReal.ofReal (yMidDensity P₀ T C₀ C₁ s t y) ∂volume := by
            rw [yMidLaw_eq_withDensity P₀ hs hσ, withDensity_apply _ hA]
      _ ≤ ∫⁻ y in F4 ∩ F2c,
            (2 : ℝ≥0∞) * ENNReal.ofReal (yStarMidShiftDensity P₀ T C₀ C₁ t y) ∂volume :=
            setLIntegral_mono' hA fun y hy ↦ by
              rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
              exact ENNReal.ofReal_le_ofReal hy.1
      _ = 2 * yStarMidShiftLaw P₀ T C₀ C₁ t (F4 ∩ F2c) := by
            rw [lintegral_const_mul _ hm_d3.ennreal_ofReal, ← withDensity_apply _ hA,
              ← yStarMidShiftLaw_eq_withDensity P₀ hτ hσ]
      _ ≤ 2 * yStarMidShiftLaw P₀ T C₀ C₁ t S3 :=
            mul_le_mul_of_nonneg_left (measure_mono hsub) (by norm_num)
  have hreal : (yMidLaw P₀ T C₀ C₁ s t).real (F4 ∩ F2c) ≤
      2 * (yStarMidShiftLaw P₀ T C₀ C₁ t).real S3 := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) hmeas_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  linarith [prob_density_ratio_ge_two_le_two_mul_probTvDist hm_d3 hm_mid
    (yStarMidShiftLaw_eq_withDensity P₀ hτ hσ) (tildeLaw_eq_withDensity P₀ hτMid)]

private lemma exp_samplerMidDet_le_of_mem_Dt {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) {C₀ C₁ : ℝ}
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 4) (ht₂ : t ≤ T) (x y : EuclideanSpace ℝ (Fin d))
    (hδ : ‖tildeScore P₀ (tau T C₀ C₁ t) x - s t x‖ ≤ (6 * √(Real.log T))⁻¹)
    (hinn : |⟪y - samplerMidDet T C₀ C₁ s t x, tildeScore P₀ (tau T C₀ C₁ t) x - s t x⟫| ≤
      2 * (1 - alpha T C₀ C₁ t) * ‖tildeScore P₀ (tau T C₀ C₁ t) x - s t x‖ * √(Real.log T)) :
    Real.exp (-‖y - samplerMidDet T C₀ C₁ s t x‖ ^ 2 / (2 * (1 - alpha T C₀ C₁ t) ^ 2)) ≤
      (3 / 2 : ℝ) *
        Real.exp (-‖y - yStarMid P₀ T C₀ C₁ t x‖ ^ 2 / (2 * (1 - alpha T C₀ C₁ t) ^ 2)) := by
  have hStep2 : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  set α := alpha T C₀ C₁ t; set σ := 1 - α
  set δ := tildeScore P₀ (tau T C₀ C₁ t) x - s t x
  set u := y - samplerMidDet T C₀ C₁ s t x
  set w := yStarMid P₀ T C₀ C₁ t x - samplerMidDet T C₀ C₁ s t x
  have h1α : σ ≤ 1 / 4 := (one_sub_alpha_le hT hC₀ hC₁ hStep2 t).trans hStep
  have hα_ge : 3 / 4 ≤ α := by linarith
  have hα_pos : 0 < α := by linarith
  have hσ_pos : 0 < σ := sub_pos.mpr (alpha_lt_one hT hC₀ hC₁ hStep2 ht₂)
  have hsqrt_α_pos : 0 < √α := Real.sqrt_pos.mpr hα_pos
  have hα3 : (27 / 64 : ℝ) ≤ α ^ 3 := by nlinarith [show (9 / 16 : ℝ) ≤ α ^ 2 by nlinarith]
  have hα_cubed : (√α * α) ^ 2 = α ^ 3 := by rw [mul_pow, Real.sq_sqrt hα_pos.le]; ring
  have hα32_ge : (5 / 8 : ℝ) ≤ √α * α := by
    by_contra hlt; push Not at hlt; have : 0 ≤ √α * α := by positivity
    have hsq_lt : (√α * α) ^ 2 < 25 / 64 := by nlinarith
    linarith
  have hlog_ge := log_ge_half hT
  have hsqrt_log_pos : 0 < √(Real.log T) := Real.sqrt_pos.mpr (by linarith)
  set c : ℝ := σ / (2 * √α * α)
  have hw_eq : w = c • δ := by
    dsimp only [w, δ, c, σ, α]
    rw [yStarMid_def, samplerMidDet_def, ← smul_sub, add_sub_add_left_eq_sub, ← smul_sub,
      smul_smul]; congr 1; ring
  have hinner_bd : -2 * ⟪u, w⟫ ≤ 2 * c * |⟪u, δ⟫| := by
    rw [hw_eq, inner_smul_right]; have := neg_le_abs ⟪u, δ⟫; nlinarith [show 0 ≤ c by positivity]
  have hwnorm_sq : ‖w‖ ^ 2 = c ^ 2 * ‖δ‖ ^ 2 := by
    rw [hw_eq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have hδlog : ‖δ‖ * √(Real.log T) ≤ 1 / 6 :=
    (mul_le_mul_of_nonneg_right hδ hsqrt_log_pos.le).trans_eq (by field_simp [hsqrt_log_pos.ne'])
  have hterm1 : 2 * c * |⟪u, δ⟫| / (2 * σ ^ 2) ≤ 4 / 15 :=
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinn (show 0 ≤ 2 * c by positivity))
      (by positivity)).trans_eq (by
      dsimp only [c]; field_simp [hσ_pos.ne', hα_pos.ne', hsqrt_α_pos.ne'])).trans
      ((div_le_div₀ (by positivity) hδlog (by norm_num) hα32_ge).trans_eq (by norm_num))
  have hterm2 : c ^ 2 * ‖δ‖ ^ 2 / (2 * σ ^ 2) ≤ 4 / 243 := by
    have hδ_sq : ‖δ‖ ^ 2 ≤ 1 / 18 := (pow_le_pow_left₀ (norm_nonneg _) hδ 2).trans (by
      rw [inv_pow, mul_pow, Real.sq_sqrt (by linarith)]
      exact (inv_anti₀ (by norm_num) (by nlinarith : (18 : ℝ) ≤ (6 : ℝ) ^ 2 * Real.log T)).trans_eq
        (by norm_num))
    rw [show c ^ 2 * ‖δ‖ ^ 2 / (2 * σ ^ 2) = ‖δ‖ ^ 2 / (8 * α ^ 3) by
      rw [← hα_cubed]; dsimp only [c]; field_simp [hσ_pos.ne', hα_pos.ne', hsqrt_α_pos.ne']; ring]
    exact (div_le_div₀ (by positivity) hδ_sq (by norm_num : (0 : ℝ) < 8 * (27 / 64))
      (by linarith : 8 * (27 / 64) ≤ 8 * α ^ 3)).trans_eq (by norm_num)
  have harg_le : (‖u - w‖ ^ 2 - ‖u‖ ^ 2) / (2 * σ ^ 2) ≤ 1 / 3 := by
    have hdiff_sq : ‖u - w‖ ^ 2 - ‖u‖ ^ 2 = -2 * ⟪u, w⟫ + ‖w‖ ^ 2 := by rw [norm_sub_sq_real]; ring
    have hdiv := div_le_div_of_nonneg_right (by linarith : ‖u - w‖ ^ 2 - ‖u‖ ^ 2 ≤
      2 * c * |⟪u, δ⟫| + c ^ 2 * ‖δ‖ ^ 2) (show 0 ≤ 2 * σ ^ 2 by positivity)
    rw [add_div] at hdiv; linarith
  have hexp13 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have h := Real.exp_bound (x := (1 / 3 : ℝ)) (n := 2) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    norm_num at h; linarith [(abs_le.mp h).2]
  rw [show y - yStarMid P₀ T C₀ C₁ t x = u - w by dsimp only [u, w]; abel,
    show -‖u‖ ^ 2 / (2 * σ ^ 2) =
      (‖u - w‖ ^ 2 - ‖u‖ ^ 2) / (2 * σ ^ 2) + -‖u - w‖ ^ 2 / (2 * σ ^ 2) by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr harg_le).trans hexp13) (Real.exp_pos _).le

private lemma yMidLaw_F4_compl_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ : ℝ} {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 4) (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (hScore : ScoreAssumption P₀ T C₀ C₁ s ε ε_score) :
    (yMidLaw P₀ T C₀ C₁ s t).real
      {y | yMidDensity P₀ T C₀ C₁ s t y ≤ 2 * yStarMidShiftDensity P₀ T C₀ C₁ t y}ᶜ ≤
      8 * (T : ℝ) ^ (-(2 : ℝ)) + 144 * (ε t) ^ 2 * Real.log T := by
  have hStep2 : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  obtain ⟨hs_meas, hs_int, hs_eq⟩ :=
    ((scoreAssumption_iff P₀ T C₀ C₁ s ε ε_score).mp hScore).1 t (by omega) ht₂
  let E := EuclideanSpace ℝ (Fin d); let μ := forwardLaw P₀ (alpha T C₀ C₁) t
  let P := μ.prod (stdGaussian E)
  set α := alpha T C₀ C₁ t; set σ := 1 - α; set τ := tau T C₀ C₁ t
  have hσ : 0 < σ := sub_pos.mpr (alpha_lt_one hT hC₀ hC₁ hStep2 ht₂)
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hτ : τ ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀ hC₁ hStep2 t, tau_lt_one hT hC₀ hC₁ hStep2 t⟩
  have hlog_pos : 0 < Real.log T := by linarith [log_ge_half hT]
  have hm_det := measurable_samplerMidDet T C₀ C₁ hs_meas
  have hm_ystar := (continuous_yStarMid P₀ hτ).measurable
  let δ : E → E := fun x ↦ tildeScore P₀ τ x - s t x
  have hm_δ : Measurable δ := (contDiff_tildeScore P₀ hτ).continuous.measurable.sub hs_meas
  let D_t : Set (E × E) := {p | ‖δ p.1‖ ≤ (6 * √(Real.log T))⁻¹ ∧
    |⟪p.2 - samplerMidDet T C₀ C₁ s t p.1, δ p.1⟫| ≤ 2 * σ * ‖δ p.1‖ * √(Real.log T)}
  have hDt_meas : MeasurableSet D_t :=
    (measurableSet_le (hm_δ.comp measurable_fst).norm measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp (continuous_inner.measurable.comp
        ((measurable_snd.sub (hm_det.comp measurable_fst)).prodMk (hm_δ.comp measurable_fst))))
        (((hm_δ.comp measurable_fst).norm.const_mul (2 * σ)).mul_const √(Real.log T)))
  let K : E → E → ℝ := fun x y ↦ (2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) *
    Real.exp (-‖y - samplerMidDet T C₀ C₁ s t x‖ ^ 2 / (2 * σ ^ 2))
  let KStar : E → E → ℝ := fun x y ↦ (2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) *
    Real.exp (-‖y - yStarMid P₀ T C₀ C₁ t x‖ ^ 2 / (2 * σ ^ 2))
  have hm_K : Measurable (Function.uncurry K) := measurable_const.mul (Real.measurable_exp.comp
    ((((measurable_snd.sub (hm_det.comp measurable_fst)).norm.pow_const 2).neg).div_const _))
  have hK_bd (f : E → E) (hf : Measurable f) (y : E) : Integrable (fun x ↦
      (2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖y - f x‖ ^ 2 / (2 * σ ^ 2))) μ :=
    Integrable.of_bound (measurable_const.mul (Real.measurable_exp.comp
      ((((measurable_const.sub hf).norm.pow_const 2).neg).div_const _))).aestronglyMeasurable
      ((2 * π * σ ^ 2) ^ (-(d : ℝ) / 2)) (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
  have hK_int (y : E) := hK_bd _ hm_det y; have hKStar_int (y : E) := hK_bd _ hm_ystar y
  let F4 : Set E := {y | yMidDensity P₀ T C₀ C₁ s t y ≤ 2 * yStarMidShiftDensity P₀ T C₀ C₁ t y}
  have hF4 : MeasurableSet F4 := measurableSet_le
    (measurable_yMidDensity P₀ hs_meas hσ) ((measurable_yStarMidShiftDensity P₀ hτ hσ).const_mul 2)
  let g : E × E → ℝ := D_tᶜ.indicator (Function.uncurry K)
  have hg_slice (y : E) : Integrable (fun x ↦ g (x, y)) μ := by
    rw [show (fun x ↦ g (x, y)) = ((fun x : E ↦ (x, y)) ⁻¹' D_tᶜ).indicator (fun x ↦ K x y) from
      funext fun x ↦ by by_cases hx : (x, y) ∈ D_t <;> simp [g, hx]]
    exact (hK_int y).indicator (hDt_meas.compl.preimage (measurable_id.prodMk measurable_const))
  have hy_bd : ∀ y ∈ F4ᶜ, yMidDensity P₀ T C₀ C₁ s t y ≤ 4 * ∫ x, g (x, y) ∂μ := fun y hy ↦ by
    change ¬ yMidDensity P₀ T C₀ C₁ s t y ≤ 2 * yStarMidShiftDensity P₀ T C₀ C₁ t y at hy
    refine (by linarith : yMidDensity P₀ T C₀ C₁ s t y ≤
      4 * (yMidDensity P₀ T C₀ C₁ s t y - (3 / 2 : ℝ) * yStarMidShiftDensity P₀ T C₀ C₁ t y)).trans
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [yMidDensity_def, gaussConvDensity_def,
      integral_map hm_det.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      yStarMidShiftDensity_def, gaussConvDensity_def,
      integral_map hm_ystar.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      ← integral_const_mul (3 / 2 : ℝ), ← integral_sub (hK_int y) ((hKStar_int y).const_mul _)]
    refine integral_mono ((hK_int y).sub ((hKStar_int y).const_mul _)) (hg_slice y) fun x ↦ ?_
    by_cases hmem : (x, y) ∈ D_t
    · rw [show g (x, y) = 0 from Set.indicator_of_notMem (by simp [hmem]) _]
      have hexp := exp_samplerMidDet_le_of_mem_Dt P₀ s t hT hC₀ hC₁ hStep ht₂ x y hmem.1 hmem.2
      dsimp only [K, KStar] at *
      linarith [mul_le_mul_of_nonneg_left hexp (show 0 ≤ (2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) by
        positivity)]
    · rw [show g (x, y) = K x y from Set.indicator_of_mem hmem _]
      have : 0 ≤ KStar x y := by dsimp only [KStar]; positivity
      linarith
  have hinner_eq (x : E) : ∫⁻ y, ENNReal.ofReal (g (x, y)) ∂volume =
      ∫⁻ z, D_tᶜ.indicator (1 : E × E → ℝ≥0∞) (x, samplerMid T C₀ C₁ s t x z)
        ∂(stdGaussian E) := by
    have hpt (y : E) : ENNReal.ofReal (g (x, y)) =
        (TauCeti.Probability.multivariateGaussianPDF (samplerMidDet T C₀ C₁ s t x) (σ ^ 2 • 1) *
          (D_tᶜ.indicator (1 : E × E → ℝ≥0∞) ∘ Prod.mk x)) y := by
      by_cases hmem : (x, y) ∈ D_tᶜ
      · simp only [g, Set.indicator_of_mem hmem, Function.uncurry_apply_pair, Pi.mul_apply,
          Function.comp_apply, Pi.one_apply, mul_one,
          TauCeti.Probability.multivariateGaussianPDF_def, multivariateGaussianPDFReal_iso hσ2]; rfl
      · simp [g, hmem]
    have hmap : (stdGaussian E).map (fun z ↦ samplerMid T C₀ C₁ s t x z) =
        multivariateGaussian (samplerMidDet T C₀ C₁ s t x) (σ ^ 2 • 1) := by
      have h := TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : E) Matrix.PosSemidef.one (samplerMidDet T C₀ C₁ s t x) σ
      simp_rw [samplerMid_def]; simpa only [multivariateGaussian_zero_one, smul_zero,
        add_zero] using h
    rw [lintegral_congr hpt, ← lintegral_withDensity_eq_lintegral_mul volume
        (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)
        ((measurable_one.indicator hDt_meas.compl).comp measurable_prodMk_left),
      ← TauCeti.Probability.multivariateGaussian_eq_withDensity (Matrix.PosDef.one.smul hσ2) _,
      ← hmap, lintegral_map ((measurable_one.indicator hDt_meas.compl).comp measurable_prodMk_left)
        (by simp_rw [samplerMid_def]; fun_prop)]; rfl
  let f_mid_pair : E × E → E × E := fun p ↦ (p.1, samplerMid T C₀ C₁ s t p.1 p.2)
  have hm_mid_pair := measurable_fst.prodMk (measurable_samplerMid_uncurry T C₀ C₁ hs_meas)
  have hk_nn : ∀ p ∈ D_tᶜ, 0 ≤ Function.uncurry K p := fun _ _ ↦ by
    dsimp only [Function.uncurry, K]; positivity
  have hF4c_enn : yMidLaw P₀ T C₀ C₁ s t F4ᶜ ≤ 4 * P (f_mid_pair ⁻¹' D_tᶜ) :=
    calc yMidLaw P₀ T C₀ C₁ s t F4ᶜ
        = ∫⁻ y, F4ᶜ.indicator
            (fun y ↦ ENNReal.ofReal (yMidDensity P₀ T C₀ C₁ s t y)) y ∂volume := by
          rw [yMidLaw_eq_withDensity P₀ hs_meas hσ, withDensity_apply _ hF4.compl,
            ← lintegral_indicator hF4.compl]
      _ ≤ ∫⁻ y, (4 : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (g (x, y)) ∂μ ∂volume :=
          lintegral_mono fun y ↦ by
            by_cases hy : y ∈ F4ᶜ
            · rw [Set.indicator_of_mem hy, ← ENNReal.ofReal_ofNat 4,
                ← ofReal_integral_eq_lintegral_ofReal (hg_slice y)
                  (ae_of_all _ fun x ↦ Set.indicator_nonneg hk_nn _),
                ← ENNReal.ofReal_mul (by norm_num)]
              exact ENNReal.ofReal_le_ofReal (hy_bd y hy)
            · simp [hy]
      _ = 4 * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (g (x, y)) ∂volume ∂μ := by
          rw [lintegral_const_mul' (4 : ℝ≥0∞) _ (by norm_num)]
          exact congrArg (4 * ·) (lintegral_lintegral_swap (f :=
            fun y x ↦ ENNReal.ofReal (g (x, y)))
            ((hm_K.indicator hDt_meas.compl).ennreal_ofReal.comp measurable_swap).aemeasurable)
      _ = 4 * P (f_mid_pair ⁻¹' D_tᶜ) := by
          simp_rw [hinner_eq]; congr 1
          rw [← lintegral_prod (fun p : E × E ↦ D_tᶜ.indicator (1 : E × E → ℝ≥0∞) (f_mid_pair p))
              ((measurable_one.indicator hDt_meas.compl).comp hm_mid_pair).aemeasurable,
            show (fun p : E × E ↦ D_tᶜ.indicator (1 : E × E → ℝ≥0∞) (f_mid_pair p)) =
              (f_mid_pair ⁻¹' D_tᶜ).indicator (1 : E × E → ℝ≥0∞) from funext fun p ↦ by
                by_cases hp : f_mid_pair p ∈ D_t <;> simp [Set.indicator, hp],
            lintegral_indicator_one (hDt_meas.compl.preimage hm_mid_pair)]
  have hF4c_real : (yMidLaw P₀ T C₀ C₁ s t).real F4ᶜ ≤ 4 * P.real (f_mid_pair ⁻¹' D_tᶜ) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) hF4c_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  let E₁ : Set (E × E) := {p | (6 * √(Real.log T))⁻¹ < ‖δ p.1‖}
  let E₂ : Set (E × E) := {p | 2 * ‖δ p.1‖ * √(Real.log T) < |⟪p.2, δ p.1⟫|}
  have hE₂ : MeasurableSet E₂ := measurableSet_lt
    (((hm_δ.comp measurable_fst).norm.const_mul 2).mul_const √(Real.log T))
    (continuous_abs.measurable.comp (continuous_inner.measurable.comp
      (measurable_snd.prodMk (hm_δ.comp measurable_fst))))
  have hsub : f_mid_pair ⁻¹' D_tᶜ ⊆ E₁ ∪ E₂ := fun p hp ↦ by
    change ¬ (‖δ p.1‖ ≤ (6 * √(Real.log T))⁻¹ ∧
      |⟪samplerMid T C₀ C₁ s t p.1 p.2 - samplerMidDet T C₀ C₁ s t p.1, δ p.1⟫| ≤
        2 * σ * ‖δ p.1‖ * √(Real.log T)) at hp
    by_cases h1 : (6 * √(Real.log T))⁻¹ < ‖δ p.1‖
    · exact Or.inl h1
    · refine Or.inr ?_
      have h2 := not_le.mp fun hle ↦ hp ⟨not_lt.mp h1, hle⟩
      rw [samplerMid_def, add_sub_cancel_left, inner_smul_left, conj_trivial, abs_mul,
        abs_of_pos hσ] at h2
      exact lt_of_mul_lt_mul_left (by linarith : σ * (2 * ‖δ p.1‖ * √(Real.log T)) <
        σ * |⟪p.2, δ p.1⟫|) hσ.le
  have hP_E₁ : P.real E₁ ≤ 36 * (ε t) ^ 2 * Real.log T := by
    rw [measureReal_def, show E₁ = {x | (6 * √(Real.log T))⁻¹ < ‖δ x‖} ×ˢ Set.univ from by
        ext p; simp [E₁], Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
    have hsub_sq : {x | (6 * √(Real.log T))⁻¹ < ‖δ x‖} ⊆
        {x | (36 * Real.log T)⁻¹ ≤ ‖s t x - tildeScore P₀ τ x‖ ^ 2} := fun x hx ↦ by
      change (6 * √(Real.log T))⁻¹ < ‖δ x‖ at hx
      change (36 * Real.log T)⁻¹ ≤ ‖s t x - tildeScore P₀ τ x‖ ^ 2
      have hsq := pow_le_pow_left₀ (by positivity) hx.le 2
      rwa [inv_pow, mul_pow, Real.sq_sqrt hlog_pos.le, show (6 : ℝ) ^ 2 = 36 by norm_num,
        norm_sub_rev] at hsq
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      hs_int (36 * Real.log T)⁻¹
    rw [hs_eq] at hmarkov; have hpos : 0 < 36 * Real.log T := by positivity
    calc μ.real {x | (6 * √(Real.log T))⁻¹ < ‖δ x‖}
        ≤ (36 * Real.log T) * ((36 * Real.log T)⁻¹ *
            μ.real {x | (36 * Real.log T)⁻¹ ≤ ‖s t x - tildeScore P₀ τ x‖ ^ 2}) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]; exact measureReal_mono hsub_sq
      _ ≤ 36 * (ε t) ^ 2 * Real.log T := by nlinarith [mul_le_mul_of_nonneg_left hmarkov hpos.le]
  have hP_E₂ : P.real E₂ ≤ 2 * (T : ℝ) ^ (-(2 : ℝ)) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_; rw [Measure.prod_apply hE₂]
    calc ∫⁻ x, stdGaussian E (Prod.mk x ⁻¹' E₂) ∂μ
        ≤ ∫⁻ _ : E, ENNReal.ofReal (2 * (T : ℝ) ^ (-(2 : ℝ))) ∂μ := lintegral_mono fun x ↦ by
            rw [← ofReal_measureReal (measure_ne_top _ _)]
            exact ENNReal.ofReal_le_ofReal (stdGaussian_abs_inner_gt_le hT (δ x))
      _ = ENNReal.ofReal (2 * (T : ℝ) ^ (-(2 : ℝ))) := by
            rw [lintegral_const, show μ Set.univ = 1 from measure_univ, mul_one]
  have hP_bad : P.real (f_mid_pair ⁻¹' D_tᶜ) ≤
      2 * (T : ℝ) ^ (-(2 : ℝ)) + 36 * (ε t) ^ 2 * Real.log T :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))
  linarith

/-- Reduction of `lem:TV-crude` (`proof-lemma.tex:9–135`) to the midpoint discretization
total-variation distance `d_TV(Y_t^{\star,\mathrm{mid}}(X_t), X_{t-1})`. -/
theorem prob_not_mem_eventBt_le_of_midpoint_tv
    {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ : ℝ} {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 4) (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (hScore : ScoreAssumption P₀ T C₀ C₁ s ε ε_score) :
    ((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).real
      (eventBt P₀ T C₀ C₁ s t)ᶜ ≤
      7 * (√(d : ℝ) * (1 - alpha T C₀ C₁ t) ^ 2 / tau T C₀ C₁ t) +
      (8 * (T : ℝ) ^ (-(2 : ℝ)) + 144 * (ε t) ^ 2 * Real.log T) +
      6 * probTvDist ((tildeLaw P₀ (tau T C₀ C₁ t)).map (yStarMid P₀ T C₀ C₁ t))
        (tildeLaw P₀ (tauMid T C₀ C₁ t)) := by
  have hStep2 : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  have hs_meas := ((scoreAssumption_iff P₀ T C₀ C₁ s ε ε_score).mp hScore).1 t (by omega) ht₂ |>.1
  have hσ : 0 < 1 - alpha T C₀ C₁ t := sub_pos.mpr (alpha_lt_one hT hC₀ hC₁ hStep2 ht₂)
  have hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀ hC₁ hStep2 t, tau_lt_one hT hC₀ hC₁ hStep2 t⟩
  have hτMid : tauMid T C₀ C₁ t ∈ Set.Ioo 0 1 := by
    rw [tauMid_def, ← tau_def]
    exact ⟨tau_pos hT hC₀ hC₁ hStep2 (t - 1), tau_lt_one hT hC₀ hC₁ hStep2 (t - 1)⟩
  let P := (forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
  let f₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ samplerMid T C₀ C₁ s t p.1 p.2
  let f₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.1 + (1 - alpha T C₀ C₁ t) • p.2
  let f₃ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ yStarMid P₀ T C₀ C₁ t p.1 + (1 - alpha T C₀ C₁ t) • p.2
  let F2c := {y | 4 * tildeDensity P₀ (tauMid T C₀ C₁ t) y < yMidDensity P₀ T C₀ C₁ s t y}
  let F4 := {y | yMidDensity P₀ T C₀ C₁ s t y ≤ 2 * yStarMidShiftDensity P₀ T C₀ C₁ t y}
  let S₂ := {y | 2 * tildeDensity P₀ (tau T C₀ C₁ t) y ≤ xShiftDensity P₀ T C₀ C₁ t y}
  let S₃ := {y | 2 * tildeDensity P₀ (tauMid T C₀ C₁ t) y ≤ yStarMidShiftDensity P₀ T C₀ C₁ t y}
  have hm_d1 := measurable_yMidDensity P₀ hs_meas hσ
  have hm_d2 : Measurable (xShiftDensity P₀ T C₀ C₁ t) := by
    rw [show xShiftDensity P₀ T C₀ C₁ t = _ from funext (xShiftDensity_def P₀ T C₀ C₁ t)]
    exact measurable_gaussConvDensity _ hσ
  have hm_d3 := measurable_yStarMidShiftDensity P₀ hτ hσ
  have hm_t := (contDiff_tildeDensity P₀ hτ).continuous.measurable
  have hm_mid := (contDiff_tildeDensity P₀ hτMid).continuous.measurable
  have hsub : (eventBt P₀ T C₀ C₁ s t)ᶜ ⊆ (f₁ ⁻¹' F2c) ∪ (f₂ ⁻¹' S₂) ∪ (f₃ ⁻¹' S₃) := fun p hp ↦ by
    simp only [Set.mem_compl_iff, mem_eventBt_iff, not_and_or, not_le] at hp
    rcases hp with h1 | h2 | h3 <;>
      [exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2.le); exact Or.inr h3.le]
  have hunion : P.real (eventBt P₀ T C₀ C₁ s t)ᶜ ≤
      P.real (f₁ ⁻¹' F2c) + P.real (f₂ ⁻¹' S₂) + P.real (f₃ ⁻¹' S₃) :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by
      have := measureReal_union_le (μ := P) (f₁ ⁻¹' F2c) (f₂ ⁻¹' S₂); linarith))
  have := (continuous_yStarMid P₀ hτ).measurable
  have hP₁ : P.real (f₁ ⁻¹' F2c) = (yMidLaw P₀ T C₀ C₁ s t).real F2c := by
    rw [yMidLaw_eq_map_prod P₀ T C₀ C₁ hs_meas, measureReal_def, measureReal_def,
      Measure.map_apply (measurable_samplerMid_uncurry T C₀ C₁ hs_meas)
        (measurableSet_lt (hm_mid.const_mul 4) hm_d1)]
  have hP₂ : P.real (f₂ ⁻¹' S₂) = (xShiftLaw P₀ T C₀ C₁ t).real S₂ := by
    rw [xShiftLaw_def, gaussConvLaw_def, measureReal_def, measureReal_def,
      Measure.map_apply (by fun_prop) (measurableSet_le (hm_t.const_mul 2) hm_d2)]
  have hP₃ : P.real (f₃ ⁻¹' S₃) = (yStarMidShiftLaw P₀ T C₀ C₁ t).real S₃ := by
    rw [yStarMidShiftLaw_eq_map_prod P₀ hτ, measureReal_def, measureReal_def,
      Measure.map_apply (by fun_prop) (measurableSet_le (hm_mid.const_mul 2) hm_d3)]
  have := isProbabilityMeasure_yMidLaw P₀ T C₀ C₁ hs_meas
  have := isProbabilityMeasure_yStarMidShiftLaw P₀ hτ
  have hF2c_split : (yMidLaw P₀ T C₀ C₁ s t).real F2c ≤
      (yMidLaw P₀ T C₀ C₁ s t).real (F4 ∩ F2c) + (yMidLaw P₀ T C₀ C₁ s t).real F4ᶜ :=
    (measureReal_mono fun y hy ↦ by
      by_cases h4 : y ∈ F4 <;> [exact Or.inl ⟨h4, hy⟩; exact Or.inr h4]).trans
      (measureReal_union_le _ _)
  have hbd₁a := yMidLaw_F4_inter_F2c_le P₀ hT hC₀ hC₁ hStep2 ht₂ hs_meas
  have hbd₁b := yMidLaw_F4_compl_le P₀ hT hC₀ hC₁ hStep ht₁ ht₂ hScore
  have hbd₂ := prob_density_ratio_ge_two_le_two_mul_probTvDist hm_d2 hm_t
    (xShiftLaw_eq_withDensity P₀ hσ) (tildeLaw_eq_withDensity P₀ hτ)
  have hbd₃ := prob_density_ratio_ge_two_le_two_mul_probTvDist hm_d3 hm_mid
    (yStarMidShiftLaw_eq_withDensity P₀ hτ hσ) (tildeLaw_eq_withDensity P₀ hτMid)
  have hterm1 := probTvDist_xShiftLaw_tildeLaw_le P₀ hT hC₀ hC₁ hStep2 (by omega) ht₂
  have hterm3 := probTvDist_yStarMidShiftLaw_tildeLaw_tauMid_le P₀ hT hC₀ hC₁ hStep ht₁ ht₂
  linarith [show 2 * (√(d : ℝ) * (1 - alpha T C₀ C₁ t) ^ 2 / (2 * tau T C₀ C₁ t)) =
    √(d : ℝ) * (1 - alpha T C₀ C₁ t) ^ 2 / tau T C₀ C₁ t by ring]

/-- Absorption inequality: `√d (1 - α_t)² / τ_t ≤ 4 ((1 - α_t) d log T / τ_t)²` for `d ≥ 1` and
`T ≥ 2`. -/
theorem sqrt_dim_mul_one_sub_alpha_sq_div_tau_le {d T : ℕ} {C₀ C₁ : ℝ}
    (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) (t : ℕ) :
    √(d : ℝ) * (1 - alpha T C₀ C₁ t) ^ 2 / tau T C₀ C₁ t ≤
      4 * ((1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t) ^ 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : √(d : ℝ) ≤ d :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by positivity))
  have hsqrt_le : √(d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have h4log : (1 : ℝ) ≤ 4 * Real.log T ^ 2 := by nlinarith [log_ge_half hT]
  have hτ_pos := tau_pos hT hC₀ hC₁ hStep t; have hτ_lt := tau_lt_one hT hC₀ hC₁ hStep t
  have hinv_le : (tau T C₀ C₁ t)⁻¹ ≤ (tau T C₀ C₁ t ^ 2)⁻¹ := by
    rw [inv_le_inv₀ hτ_pos (sq_pos_of_pos hτ_pos)]; nlinarith
  rw [div_eq_mul_inv, div_pow, div_eq_mul_inv, mul_pow, mul_pow,
    show 4 * ((1 - alpha T C₀ C₁ t) ^ 2 * (d : ℝ) ^ 2 * Real.log T ^ 2 *
      (tau T C₀ C₁ t ^ 2)⁻¹) = (4 * (d : ℝ) ^ 2 * Real.log T ^ 2) *
      (1 - alpha T C₀ C₁ t) ^ 2 * (tau T C₀ C₁ t ^ 2)⁻¹ by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)) hinv_le
    (inv_nonneg.mpr hτ_pos.le) (by positivity)

/-- Absorbed form of `prob_not_mem_eventBt_le_of_midpoint_tv` combining the Gaussian-shift terms
into `((1 - α_t) d log T / τ_t)²`. -/
theorem prob_not_mem_eventBt_le_of_midpoint_tv_sq
    {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ : ℝ} {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ}
    (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 4) (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (hScore : ScoreAssumption P₀ T C₀ C₁ s ε ε_score) :
    ((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).real
      (eventBt P₀ T C₀ C₁ s t)ᶜ ≤
      28 * ((1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t) ^ 2 +
      (8 * (T : ℝ) ^ (-(2 : ℝ)) + 144 * (ε t) ^ 2 * Real.log T) +
      6 * probTvDist ((tildeLaw P₀ (tau T C₀ C₁ t)).map (yStarMid P₀ T C₀ C₁ t))
        (tildeLaw P₀ (tauMid T C₀ C₁ t)) :=
  by linarith [prob_not_mem_eventBt_le_of_midpoint_tv P₀ hT hC₀ hC₁ hStep ht₁ ht₂ hScore,
    sqrt_dim_mul_one_sub_alpha_sq_div_tau_le hd hT hC₀ hC₁ (by linarith) t]

end TvBounds

end

end Papers.arxiv_2410_23285
