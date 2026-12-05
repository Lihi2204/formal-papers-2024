module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lubicz, Maciej Skorski, "Quantifying
   Jitter Transfer for Differential Measurement: Enhancing Security of Oscillator-Based TRNGs",
   arXiv:2410.08259 (v1), https://arxiv.org/abs/2410.08259. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.InverseGaussian.Basic

import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.InverseGaussian.Moments
import TauCeti.Probability.Distributions.InverseGaussian.Transforms
import TauCeti.Probability.Distributions.Mixture.Basic
import TauCeti.Probability.Moments.Mixture

/-!
# Normal Variance-Mean Mixtures and the Normal-Inverse Gaussian Distribution

Probability distributions and mixture identities from Section 2.1 and Appendix A.1–A.2 of
David Lubicz and Maciej Skorski, *Quantifying Jitter Transfer for Differential Measurement:
Enhancing Security of Oscillator-Based TRNGs* (`arXiv:2410.08259v1`):
* Normal variance-mean mixtures `normalVarianceMeanMixture α β σ ν` (`Y ~ α + β V + σ √V N(0, 1)`),
  random-variable realization, scale invariance, MGF, CGF, mean, and variance.
* The Normal-Inverse Gaussian distribution `nigMeasure α β μ δ` defined by its Bessel-$K_1$ density
  `nigPDFReal`, its inner GIG (`q = -1`) integral evaluation, Barndorff-Nielsen's variance-mean
  mixture representation, normalization, MGF, CGF, mean, and variance.
* Oscillator phase-distribution carriers (`sampledPhaseLaw`, `phaseIncrementLaw`, `nigAlpha`,
  `nigBeta`, `nigDelta`, `transferredVolatility`) and the Appendix A.1 MGF/NIG identities.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_08259

open TauCeti.Probability

/-! ### Section 1: Normal Variance-Mean Mixtures -/

/-- Conditional Gaussian kernel `N(α + β * v, σ ^ 2 * v)` of a normal variance-mean mixture. -/
def normalVarianceMeanKernel (α β σ v : ℝ) : Measure ℝ :=
  gaussianReal (α + β * v) (Real.toNNReal (σ ^ 2 * v))

/-- Normal variance-mean mixture `Y ~ α + β V + σ √V N(0, 1)` with mixing measure `ν` on `ℝ`. -/
def normalVarianceMeanMixture (α β σ : ℝ) (ν : Measure ℝ) : Measure ℝ :=
  ν.bind (normalVarianceMeanKernel α β σ)

theorem normalVarianceMeanKernel_def (α β σ v : ℝ) :
    normalVarianceMeanKernel α β σ v = gaussianReal (α + β * v) (Real.toNNReal (σ ^ 2 * v)) := rfl
theorem normalVarianceMeanMixture_def (α β σ : ℝ) (ν : Measure ℝ) :
    normalVarianceMeanMixture α β σ ν = ν.bind (normalVarianceMeanKernel α β σ) := rfl

@[fun_prop]
theorem measurable_normalVarianceMeanKernel (α β σ : ℝ) :
    Measurable (normalVarianceMeanKernel α β σ) :=
  measurable_gaussianReal.comp
    (f := fun v : ℝ ↦ (α + β * v, Real.toNNReal (σ ^ 2 * v))) (by fun_prop)

instance isProbabilityMeasure_normalVarianceMeanKernel (α β σ v : ℝ) :
    IsProbabilityMeasure (normalVarianceMeanKernel α β σ v) := by
  rw [normalVarianceMeanKernel_def]; infer_instance

instance isProbabilityMeasure_normalVarianceMeanMixture (α β σ : ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (normalVarianceMeanMixture α β σ ν) :=
  isProbabilityMeasure_bind (measurable_normalVarianceMeanKernel α β σ).aemeasurable
    (ae_of_all _ fun _ ↦ inferInstance)

/-- Pushforward of `N(0, 1)` under `z ↦ α + β * v + σ * √v * z` for `0 ≤ v`. -/
theorem map_gaussianReal_zero_one_eq_normalVarianceMeanKernel (α β σ : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    (gaussianReal 0 1).map (fun z : ℝ ↦ α + β * v + σ * √v * z) =
      normalVarianceMeanKernel α β σ v := by
  have hcomp : (fun z : ℝ ↦ α + β * v + σ * √v * z) =
      (fun y : ℝ ↦ (α + β * v) + y) ∘ (fun z : ℝ ↦ (σ * √v) * z) := by ext z; simp
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, mul_zero, zero_add, mul_one, normalVarianceMeanKernel_def]
  congr 1; apply NNReal.coe_injective
  rw [NNReal.coe_mk, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) hv), mul_pow, Real.sq_sqrt hv]

/-- **Random-variable realization of a normal variance-mean mixture** (`main.tex`, lines 132–134,
733–734): for independent `V ~ ν` (`0 ≤ V` a.s.) and `N ~ N(0, 1)`,
`α + β V + σ √V N ~ normalVarianceMeanMixture α β σ ν`. -/
theorem hasLaw_normalVarianceMeanMixture_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {V N : Ω → ℝ} {ν : Measure ℝ} (α β σ : ℝ) (hV : HasLaw V ν P)
    (hν : ∀ᵐ v ∂ν, 0 ≤ v) (hN : HasLaw N (gaussianReal 0 1) P) (hind : IndepFun V N P) :
    HasLaw (fun ω ↦ α + β * V ω + σ * √(V ω) * N ω) (normalVarianceMeanMixture α β σ ν) P := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hV.isProbabilityMeasure_iff.mp inferInstance
  let g : ℝ × ℝ → ℝ := fun p ↦ α + β * p.1 + σ * √p.1 * p.2
  have hg : Measurable g := by fun_prop
  have hcomp : HasLaw (fun ω ↦ g (V ω, N ω)) ((ν.prod (gaussianReal 0 1)).map g) P :=
    (hasLaw_map hg.aemeasurable).fun_comp (hind.hasLaw_prod hV hN)
  suffices hmap : (ν.prod (gaussianReal 0 1)).map g = normalVarianceMeanMixture α β σ ν by
    simpa only [g, hmap] using hcomp
  rw [Measure.prod_eq_of_sfinite ν (gaussianReal 0 1),
    Measure.map_bind Measurable.map_prodMk_left.aemeasurable hg.aemeasurable,
    normalVarianceMeanMixture_def]
  refine Measure.bind_congr_right ?_
  filter_upwards [hν] with v hv
  rw [Measure.map_map hg measurable_prodMk_left]
  exact map_gaussianReal_zero_one_eq_normalVarianceMeanKernel α β σ hv

/-- Scaling identity for `normalVarianceMeanKernel` under `v ↦ c * v` for `0 ≤ c` and `0 ≤ v`. -/
theorem normalVarianceMeanKernel_mul_of_nonneg (α β σ : ℝ) {c v : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v) :
    normalVarianceMeanKernel α β σ (c * v) = normalVarianceMeanKernel α (β * c) (σ * √c) v := by
  rw [normalVarianceMeanKernel_def, normalVarianceMeanKernel_def]; congr 1
  · ring
  · apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) (mul_nonneg hc hv)),
      Real.coe_toNNReal _ (mul_nonneg (sq_nonneg (σ * √c)) hv), mul_pow, Real.sq_sqrt hc]; ring

/-- **Scale rescaling of the mixing measure** under `v ↦ c * v` (`0 < c`). -/
theorem normalVarianceMeanMixture_map_const_mul (α β σ : ℝ) {c : ℝ} (hc : 0 < c) {ν : Measure ℝ}
    (hν : ∀ᵐ v ∂ν, 0 ≤ v) :
    normalVarianceMeanMixture α β σ (ν.map (fun v ↦ c * v)) =
      normalVarianceMeanMixture α (β * c) (σ * √c) ν := by
  rw [normalVarianceMeanMixture_def, normalVarianceMeanMixture_def,
    Measure.bind_map (by fun_prop) (measurable_normalVarianceMeanKernel α β σ).aemeasurable]
  refine Measure.bind_congr_right ?_
  filter_upwards [hν] with v hv; exact normalVarianceMeanKernel_mul_of_nonneg α β σ hc.le hv

/-- **Unit-volatility normalization** of a normal variance-mean mixture for `0 < σ`. -/
theorem normalVarianceMeanMixture_eq_unit_scale (α β : ℝ) {σ : ℝ} (hσ : 0 < σ) {ν : Measure ℝ}
    (hν : ∀ᵐ v ∂ν, 0 ≤ v) :
    normalVarianceMeanMixture α β σ ν =
      normalVarianceMeanMixture α (β / σ ^ 2) 1 (ν.map (fun v ↦ σ ^ 2 * v)) := by
  rw [normalVarianceMeanMixture_map_const_mul α (β / σ ^ 2) 1 (sq_pos_of_pos hσ) hν,
    div_mul_cancel₀ β (sq_pos_of_pos hσ).ne', one_mul, Real.sqrt_sq hσ.le]

/-- MGF of the conditional kernel `normalVarianceMeanKernel α β σ v` at `0 ≤ v`. -/
theorem mgf_id_normalVarianceMeanKernel_of_nonneg (α β σ : ℝ) {v : ℝ} (hv : 0 ≤ v) (s : ℝ) :
    mgf id (normalVarianceMeanKernel α β σ v) s =
      Real.exp (α * s) * Real.exp ((β * s + σ ^ 2 * s ^ 2 / 2) * v) := by
  have h1 : mgf id (normalVarianceMeanKernel α β σ v) s =
      Real.exp ((α + β * v) * s + (Real.toNNReal (σ ^ 2 * v) : ℝ) * s ^ 2 / 2) := by
    rw [normalVarianceMeanKernel_def, mgf_id_gaussianReal]
  rw [h1, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) hv), ← Real.exp_add]; congr 1; ring

private lemma lintegral_exp_normalVarianceMeanKernel_of_nonneg (α β σ : ℝ) {v : ℝ} (hv : 0 ≤ v)
    (s : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂normalVarianceMeanKernel α β σ v =
      ENNReal.ofReal (Real.exp (α * s)) *
        ENNReal.ofReal (Real.exp ((β * s + σ ^ 2 * s ^ 2 / 2) * v)) := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp (s * x)) (normalVarianceMeanKernel α β σ v) := by
    rw [normalVarianceMeanKernel_def]; exact integrable_exp_mul_gaussianReal s
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
  change ENNReal.ofReal (mgf id (normalVarianceMeanKernel α β σ v) s) = _
  rw [mgf_id_normalVarianceMeanKernel_of_nonneg α β σ hv s, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- **Exponential-integrability domain of a normal variance-mean mixture** (`main.tex`, A.1). -/
theorem mem_integrableExpSet_id_normalVarianceMeanMixture_iff (α β σ : ℝ) {ν : Measure ℝ}
    (hν : ∀ᵐ v ∂ν, 0 ≤ v) (s : ℝ) :
    s ∈ integrableExpSet id (normalVarianceMeanMixture α β σ ν) ↔
      (β * s + σ ^ 2 * s ^ 2 / 2) ∈ integrableExpSet id ν := by
  rw [normalVarianceMeanMixture_def,
    Measure.mem_integrableExpSet_bind_iff ν (measurable_normalVarianceMeanKernel α β σ).aemeasurable
      measurable_id s]
  have hcongr : (∫⁻ v, ∫⁻ x, ENNReal.ofReal (Real.exp (s * x))
      ∂normalVarianceMeanKernel α β σ v ∂ν) =
      ENNReal.ofReal (Real.exp (α * s)) *
        ∫⁻ v, ENNReal.ofReal (Real.exp ((β * s + σ ^ 2 * s ^ 2 / 2) * v)) ∂ν := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    exact lintegral_congr_ae (hν.mono fun v hv ↦
      lintegral_exp_normalVarianceMeanKernel_of_nonneg α β σ hv s)
  simp only [id_eq]; rw [hcongr]
  have hpos : ENNReal.ofReal (Real.exp (α * s)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have htop : ENNReal.ofReal (Real.exp (α * s)) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [ENNReal.mul_lt_top_iff]; simp only [integrableExpSet, mem_ofPred_eq, id_eq]
  constructor
  · rintro (⟨_, hlt⟩ | h0 | h0)
    · exact ⟨by fun_prop, by
        simpa only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal (Real.exp_pos _).le]
          using hlt⟩
    · exact absurd h0 hpos
    · refine ⟨by fun_prop, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]; simp [Real.eNorm_eq_ofReal (Real.exp_pos _).le, h0]
  · intro hint
    refine Or.inl ⟨htop.lt_top, ?_⟩
    simpa only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal (Real.exp_pos _).le] using hint.2

/-- **MGF of a normal variance-mean mixture** (`main.tex`, line 735). -/
theorem mgf_id_normalVarianceMeanMixture (α β σ : ℝ) {ν : Measure ℝ} (hν : ∀ᵐ v ∂ν, 0 ≤ v)
    {s : ℝ} (hs : (β * s + σ ^ 2 * s ^ 2 / 2) ∈ integrableExpSet id ν) :
    mgf id (normalVarianceMeanMixture α β σ ν) s =
      Real.exp (α * s) * mgf id ν (β * s + σ ^ 2 * s ^ 2 / 2) := by
  have hs' := (mem_integrableExpSet_id_normalVarianceMeanMixture_iff α β σ hν s).mpr hs
  rw [normalVarianceMeanMixture_def] at hs' ⊢
  rw [Measure.mgf_bind ν (measurable_normalVarianceMeanKernel α β σ).aemeasurable id s hs']
  have hcongr : ∫ v, mgf id (normalVarianceMeanKernel α β σ v) s ∂ν =
      ∫ v, Real.exp (α * s) * Real.exp ((β * s + σ ^ 2 * s ^ 2 / 2) * v) ∂ν :=
    integral_congr_ae (hν.mono fun v hv ↦ mgf_id_normalVarianceMeanKernel_of_nonneg α β σ hv s)
  rw [hcongr, integral_const_mul]; rfl

/-- **CGF of a normal variance-mean mixture** (`main.tex`, lines 735, 760–762). -/
theorem cgf_id_normalVarianceMeanMixture (α β σ : ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, 0 ≤ v) {s : ℝ}
    (hs : (β * s + σ ^ 2 * s ^ 2 / 2) ∈ integrableExpSet id ν) :
    cgf id (normalVarianceMeanMixture α β σ ν) s =
      α * s + cgf id ν (β * s + σ ^ 2 * s ^ 2 / 2) := by
  have hpos : 0 < mgf id ν (β * s + σ ^ 2 * s ^ 2 / 2) := mgf_pos' (NeZero.ne ν) hs
  rw [cgf, mgf_id_normalVarianceMeanMixture α β σ hν hs,
    Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp, cgf]

/-- Second moment (`L²` membership) of a normal variance-mean mixture when `V ~ ν` is in `L²`. -/
theorem memLp_two_id_normalVarianceMeanMixture (α β σ : ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, 0 ≤ v) (hmem : MemLp id 2 ν) :
    MemLp id 2 (normalVarianceMeanMixture α β σ ν) := by
  rw [normalVarianceMeanMixture_def,
    Measure.memLp_two_bind_iff (measurable_normalVarianceMeanKernel α β σ) aestronglyMeasurable_id]
  refine ⟨ae_of_all _ fun v ↦ by
    rw [normalVarianceMeanKernel_def]; exact memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top, ?_⟩
  have hint1 : Integrable id ν := hmem.integrable one_le_two
  have hpoly : Integrable (fun v : ℝ ↦ σ ^ 2 * v + (α ^ 2 + 2 * α * β * v + β ^ 2 * v ^ 2)) ν :=
    (hint1.const_mul (σ ^ 2)).add (((integrable_const (α ^ 2)).add
      (hint1.const_mul (2 * α * β))).add (hmem.integrable_sq.const_mul (β ^ 2)))
  refine hpoly.congr (hν.mono fun v hv ↦ ?_)
  simp only [id_eq, Real.norm_eq_abs, sq_abs, normalVarianceMeanKernel_def,
    integral_sq_gaussianReal, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) hv)]; ring

/-- First-moment integrability of a normal variance-mean mixture when `V ~ ν` is in `L²`. -/
theorem integrable_id_normalVarianceMeanMixture (α β σ : ℝ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ∀ᵐ v ∂ν, 0 ≤ v) (hmem : MemLp id 2 ν) :
    Integrable id (normalVarianceMeanMixture α β σ ν) :=
  (memLp_two_id_normalVarianceMeanMixture α β σ hν hmem).integrable one_le_two

/-- **Mean of a normal variance-mean mixture** (`main.tex`, lines 180, 779–781). -/
theorem integral_id_normalVarianceMeanMixture (α β σ : ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, 0 ≤ v) (hmem : MemLp id 2 ν) :
    ∫ x, x ∂normalVarianceMeanMixture α β σ ν = α + β * ∫ v, v ∂ν := by
  have hint : Integrable (fun x : ℝ ↦ x) (normalVarianceMeanMixture α β σ ν) :=
    integrable_id_normalVarianceMeanMixture α β σ hν hmem
  have hint_v : Integrable (fun v : ℝ ↦ v) ν := hmem.integrable one_le_two
  rw [normalVarianceMeanMixture_def] at hint ⊢
  rw [Measure.integral_bind (measurable_normalVarianceMeanKernel α β σ).aemeasurable hint]
  simp only [normalVarianceMeanKernel_def, integral_id_gaussianReal]
  rw [integral_add (integrable_const α) (hint_v.const_mul β),
    integral_const, probReal_univ, one_smul, integral_const_mul]

/-- **Variance of a normal variance-mean mixture** (`main.tex`, lines 181, 779–782). -/
theorem variance_id_normalVarianceMeanMixture (α β σ : ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, 0 ≤ v) (hmem : MemLp id 2 ν) :
    variance id (normalVarianceMeanMixture α β σ ν) =
      β ^ 2 * variance id ν + σ ^ 2 * ∫ v, v ∂ν := by
  have hmem_mix := memLp_two_id_normalVarianceMeanMixture α β σ hν hmem
  rw [normalVarianceMeanMixture_def] at hmem_mix ⊢
  rw [variance_bind (measurable_normalVarianceMeanKernel α β σ)
    (ae_of_all _ fun _ ↦ inferInstance) hmem_mix]
  have hvar1 : (∫ v, variance id (normalVarianceMeanKernel α β σ v) ∂ν) = σ ^ 2 * ∫ v, v ∂ν := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [hν] with v hv
    rw [normalVarianceMeanKernel_def, variance_id_gaussianReal,
      Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) hv)]
  have hvar2 : variance (fun v ↦ ∫ x, id x ∂normalVarianceMeanKernel α β σ v) ν =
      β ^ 2 * variance id ν := by
    simp only [id_eq, normalVarianceMeanKernel_def, integral_id_gaussianReal]
    rw [variance_const_add (by fun_prop) α, variance_const_mul]; rfl
  rw [hvar1, hvar2, add_comm]

/-! ### Section 2: Normal-Inverse Gaussian Distribution `NIG(α, β, μ, δ)` -/

/-- Real-valued density of `NIG(α, β, μ, δ)` (`main.tex`, lines 135–138). -/
def nigPDFReal (α β μ δ x : ℝ) : ℝ :=
  if |β| < α ∧ 0 < δ then
    (α * δ * Real.besselK 1 (α * √(δ ^ 2 + (x - μ) ^ 2))) / (π * √(δ ^ 2 + (x - μ) ^ 2)) *
      Real.exp (δ * √(α ^ 2 - β ^ 2) + β * (x - μ))
  else 0

/-- `ℝ≥0∞`-valued density of `NIG(α, β, μ, δ)`. -/
def nigPDF (α β μ δ x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (nigPDFReal α β μ δ x)

/-- The Normal-Inverse Gaussian measure `NIG(α, β, μ, δ)` on `ℝ` (`main.tex`, lines 135–138). -/
def nigMeasure (α β μ δ : ℝ) : Measure ℝ := volume.withDensity (nigPDF α β μ δ)

theorem nigPDFReal_def (α β μ δ x : ℝ) :
    nigPDFReal α β μ δ x =
      if |β| < α ∧ 0 < δ then
        (α * δ * Real.besselK 1 (α * √(δ ^ 2 + (x - μ) ^ 2))) / (π * √(δ ^ 2 + (x - μ) ^ 2)) *
          Real.exp (δ * √(α ^ 2 - β ^ 2) + β * (x - μ))
      else 0 := rfl
theorem nigPDF_def (α β μ δ x : ℝ) : nigPDF α β μ δ x = ENNReal.ofReal (nigPDFReal α β μ δ x) := rfl
theorem nigMeasure_def (α β μ δ : ℝ) : nigMeasure α β μ δ = volume.withDensity (nigPDF α β μ δ) :=
  rfl

@[simp]
theorem nigPDFReal_of_valid {α β μ δ : ℝ} (hβ : |β| < α) (hδ : 0 < δ) (x : ℝ) :
    nigPDFReal α β μ δ x =
      (α * δ * Real.besselK 1 (α * √(δ ^ 2 + (x - μ) ^ 2))) / (π * √(δ ^ 2 + (x - μ) ^ 2)) *
        Real.exp (δ * √(α ^ 2 - β ^ 2) + β * (x - μ)) := ite_eq_left ⟨hβ, hδ⟩

@[simp]
theorem nigPDFReal_of_not_valid {α β μ δ : ℝ} (h : ¬ (|β| < α ∧ 0 < δ)) (x : ℝ) :
    nigPDFReal α β μ δ x = 0 := ite_eq_right h

private lemma pos_of_abs_lt {α β : ℝ} (hβ : |β| < α) : 0 < α := lt_of_le_of_lt (abs_nonneg β) hβ
private lemma sub_sq_pos_of_abs_lt {α β : ℝ} (hβ : |β| < α) : 0 < α ^ 2 - β ^ 2 := by
  have h1 : β ^ 2 < α ^ 2 := by
    rw [← sq_abs β]; exact sq_lt_sq.mpr (by rwa [abs_abs, abs_of_pos (pos_of_abs_lt hβ)])
  linarith

/-- `nigPDFReal α β μ δ x` is strictly positive for valid parameters `|β| < α` and `0 < δ`. -/
theorem nigPDFReal_pos {α β μ δ : ℝ} (hβ : |β| < α) (hδ : 0 < δ) (x : ℝ) :
    0 < nigPDFReal α β μ δ x := by
  have hα : 0 < α := pos_of_abs_lt hβ
  have hsqrt : 0 < √(δ ^ 2 + (x - μ) ^ 2) :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg _))
  rw [nigPDFReal_of_valid hβ hδ]
  exact mul_pos (div_pos (mul_pos (mul_pos hα hδ) (Real.besselK_pos 1 (mul_pos hα hsqrt)))
    (mul_pos pi_pos hsqrt)) (Real.exp_pos _)

/-- `nigPDFReal α β μ δ x` is nonnegative everywhere. -/
theorem nigPDFReal_nonneg (α β μ δ x : ℝ) : 0 ≤ nigPDFReal α β μ δ x := by
  by_cases h : |β| < α ∧ 0 < δ
  · exact (nigPDFReal_pos h.1 h.2 x).le
  · simp [nigPDFReal_of_not_valid h]

@[simp]
theorem toReal_nigPDF (α β μ δ x : ℝ) : (nigPDF α β μ δ x).toReal = nigPDFReal α β μ δ x :=
  ENNReal.toReal_ofReal (nigPDFReal_nonneg α β μ δ x)

private lemma measurable_besselK_one : Measurable (Real.besselK 1) := by
  rw [show Real.besselK 1 = fun x ↦
      ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.cosh (1 * t) from
    funext (Real.besselK_def 1)]
  exact (show Continuous fun p : ℝ × ℝ ↦
      Real.exp (-p.1 * Real.cosh p.2) * Real.cosh (1 * p.2) by fun_prop)
    |>.stronglyMeasurable.integral_prod_right.measurable

@[fun_prop]
theorem measurable_nigPDFReal (α β μ δ : ℝ) : Measurable (nigPDFReal α β μ δ) := by
  by_cases h : |β| < α ∧ 0 < δ
  · rw [show nigPDFReal α β μ δ = fun x ↦
      (α * δ * Real.besselK 1 (α * √(δ ^ 2 + (x - μ) ^ 2))) / (π * √(δ ^ 2 + (x - μ) ^ 2)) *
        Real.exp (δ * √(α ^ 2 - β ^ 2) + β * (x - μ)) from funext (nigPDFReal_of_valid h.1 h.2)]
    exact ((measurable_const.mul (measurable_besselK_one.comp (by fun_prop))).div
      (by fun_prop)).mul (by fun_prop)
  · rw [show nigPDFReal α β μ δ = fun _ ↦ 0 from funext (nigPDFReal_of_not_valid h)]
    exact measurable_const

@[fun_prop]
theorem measurable_nigPDF (α β μ δ : ℝ) : Measurable (nigPDF α β μ δ) :=
  (measurable_nigPDFReal α β μ δ).ennreal_ofReal

@[simp]
theorem nigMeasure_of_not_valid {α β μ δ : ℝ} (h : ¬ (|β| < α ∧ 0 < δ)) :
    nigMeasure α β μ δ = 0 := by
  rw [nigMeasure_def, show nigPDF α β μ δ = 0 from funext fun x ↦ by
    simp [nigPDF_def, nigPDFReal_of_not_valid h], withDensity_zero]

/-- **Pointwise GIG factorization of the IG-Gaussian product density** for `|β| < α` and `0 < δ`. -/
theorem inverseGaussianPDFReal_mul_gaussianPDFReal_eq_gigKernel {α β μ δ : ℝ}
    (hβ : |β| < α) (hδ : 0 < δ) (x v : ℝ) :
    inverseGaussianPDFReal (δ / √(α ^ 2 - β ^ 2)) (δ ^ 2) v *
        gaussianPDFReal (μ + β * v) (Real.toNNReal (1 ^ 2 * v)) x =
      (δ / (2 * π)) * Real.exp (δ * √(α ^ 2 - β ^ 2) + β * (x - μ)) *
        gigKernel (-1) (α ^ 2) (δ ^ 2 + (x - μ) ^ 2) v := by
  rcases le_or_gt v 0 with hv | hv
  · simp [inverseGaussianPDFReal_of_nonpos hv, gigKernel_of_nonpos _ _ _ hv]
  · set γ := √(α ^ 2 - β ^ 2)
    have hγ2 : γ ^ 2 = α ^ 2 - β ^ 2 := Real.sq_sqrt (sub_sq_pos_of_abs_lt hβ).le
    have hα2_eq : α ^ 2 = γ ^ 2 + β ^ 2 := by linarith
    have hγ : 0 < γ := Real.sqrt_pos.mpr (sub_sq_pos_of_abs_lt hβ)
    have hμ_ig : 0 < δ / γ := div_pos hδ hγ
    rw [inverseGaussianPDFReal_of_pos hμ_ig (sq_pos_of_pos hδ) hv, gaussianPDFReal,
      Real.coe_toNNReal _ (mul_nonneg (sq_nonneg 1) hv.le), one_pow, one_mul,
      gigKernel_of_pos (-1) (α ^ 2) (δ ^ 2 + (x - μ) ^ 2) hv]
    have hpref : √(δ ^ 2 / (2 * π * v ^ 3)) * (√(2 * π * v))⁻¹ =
        (δ / (2 * π)) * v ^ ((-1 : ℝ) - 1) := by
      have hrad : δ ^ 2 / (2 * π * v ^ 3) * (2 * π * v)⁻¹ =
          (δ / (2 * π * v ^ 2)) ^ 2 := by field_simp [hv.ne', pi_pos.ne']
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), hrad,
        Real.sqrt_sq (by positivity : 0 ≤ δ / (2 * π * v ^ 2)),
        show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hv.le, Real.rpow_two]
      field_simp [hv.ne', pi_pos.ne']
    have hexp : -(δ ^ 2 * (v - δ / γ) ^ 2) / (2 * (δ / γ) ^ 2 * v) +
        -(x - (μ + β * v)) ^ 2 / (2 * v) =
        (δ * γ + β * (x - μ)) + -(α ^ 2 * v + (δ ^ 2 + (x - μ) ^ 2) / v) / 2 := by
      rw [hα2_eq]; field_simp [hv.ne', hδ.ne', hγ.ne', hμ_ig.ne']; ring
    calc
      √(δ ^ 2 / (2 * π * v ^ 3)) * Real.exp (-(δ ^ 2 * (v - δ / γ) ^ 2) / (2 * (δ / γ) ^ 2 * v)) *
          ((√(2 * π * v))⁻¹ * Real.exp (-(x - (μ + β * v)) ^ 2 / (2 * v)))
        = (√(δ ^ 2 / (2 * π * v ^ 3)) * (√(2 * π * v))⁻¹) *
            (Real.exp (-(δ ^ 2 * (v - δ / γ) ^ 2) / (2 * (δ / γ) ^ 2 * v)) *
              Real.exp (-(x - (μ + β * v)) ^ 2 / (2 * v))) := by ring
      _ = (δ / (2 * π)) * v ^ ((-1 : ℝ) - 1) *
            Real.exp ((δ * γ + β * (x - μ)) +
              -(α ^ 2 * v + (δ ^ 2 + (x - μ) ^ 2) / v) / 2) := by rw [hpref, ← Real.exp_add, hexp]
      _ = (δ / (2 * π)) * Real.exp (δ * γ + β * (x - μ)) *
            (v ^ ((-1 : ℝ) - 1) * Real.exp (-(α ^ 2 * v + (δ ^ 2 + (x - μ) ^ 2) / v) / 2)) := by
            rw [Real.exp_add]; ring

/-- Integrability of the joint IG-Gaussian mixture integrand in `v` for every `x : ℝ`. -/
theorem integrable_inverseGaussianPDFReal_mul_gaussianPDFReal {α β μ δ : ℝ}
    (hβ : |β| < α) (hδ : 0 < δ) (x : ℝ) :
    Integrable (fun v : ℝ ↦
      inverseGaussianPDFReal (δ / √(α ^ 2 - β ^ 2)) (δ ^ 2) v *
        gaussianPDFReal (μ + β * v) (Real.toNNReal (1 ^ 2 * v)) x) := by
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos (pos_of_abs_lt hβ)
  have hrad : 0 < δ ^ 2 + (x - μ) ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg _)
  simp_rw [inverseGaussianPDFReal_mul_gaussianPDFReal_eq_gigKernel hβ hδ x]
  refine Integrable.const_mul ?_ _
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact (integrableOn_zero.congr_fun
    (fun v hv ↦ (gigKernel_of_nonpos (-1) (α ^ 2) (δ ^ 2 + (x - μ) ^ 2) hv).symm)
    measurableSet_Iic).union (integrableOn_gigKernel_Ioi (-1) hα2 hrad)

/-- **Exact integral evaluation of the IG-Gaussian mixture density** via GIG (`q = -1`). -/
theorem integral_inverseGaussianPDFReal_mul_gaussianPDFReal {α β μ δ : ℝ}
    (hβ : |β| < α) (hδ : 0 < δ) (x : ℝ) :
    (∫ v, inverseGaussianPDFReal (δ / √(α ^ 2 - β ^ 2)) (δ ^ 2) v *
        gaussianPDFReal (μ + β * v) (Real.toNNReal (1 ^ 2 * v)) x) =
      nigPDFReal α β μ δ x := by
  have hα : 0 < α := pos_of_abs_lt hβ
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
  have hrad : 0 < δ ^ 2 + (x - μ) ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg _)
  have hsqrt : 0 < √(δ ^ 2 + (x - μ) ^ 2) := Real.sqrt_pos.mpr hrad
  simp_rw [inverseGaussianPDFReal_mul_gaussianPDFReal_eq_gigKernel hβ hδ x]
  rw [integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
    fun v hv ↦ gigKernel_of_nonpos (-1) (α ^ 2) (δ ^ 2 + (x - μ) ^ 2) (not_lt.mp hv),
    integral_gigKernel_Ioi (-1) hα2 hrad, gigNormConst_def, Real.besselK_neg_left,
    nigPDFReal_of_valid hβ hδ]
  have hpow : ((δ ^ 2 + (x - μ) ^ 2) / α ^ 2) ^ ((-1 : ℝ) / 2) = α / √(δ ^ 2 + (x - μ) ^ 2) := by
    rw [show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (div_pos hrad hα2).le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div, Real.sqrt_div hα2.le, Real.sqrt_sq hα.le]
  have hmul_sqrt : √(α ^ 2 * (δ ^ 2 + (x - μ) ^ 2)) = α * √(δ ^ 2 + (x - μ) ^ 2) := by
    rw [Real.sqrt_mul hα2.le, Real.sqrt_sq hα.le]
  rw [hpow, hmul_sqrt]; field_simp [pi_pos.ne', hsqrt.ne']

/-- **Barndorff-Nielsen's variance-mean mixture representation of `nigMeasure`** (`main.tex`,
lines 132–138, 162–172, 746). -/
theorem nigMeasure_eq_normalVarianceMeanMixture {α β μ δ : ℝ} (hβ : |β| < α) (hδ : 0 < δ) :
    nigMeasure α β μ δ =
      normalVarianceMeanMixture μ β 1 (inverseGaussianMeasure (δ / √(α ^ 2 - β ^ 2)) (δ ^ 2)) := by
  let f : ℝ → ℝ → ℝ≥0∞ := fun v x ↦ gaussianPDF (μ + β * v) (Real.toNNReal (1 ^ 2 * v)) x
  have hf : Measurable f.uncurry :=
    measurable_uncurry_gaussianPDF.comp
      (f := fun p : ℝ × ℝ ↦ (μ + β * p.1, Real.toNNReal (1 ^ 2 * p.1), p.2)) (by fun_prop)
  have hKf : normalVarianceMeanKernel μ β 1 =ᵐ[
      inverseGaussianMeasure (δ / √(α ^ 2 - β ^ 2)) (δ ^ 2)]
      fun v ↦ volume.withDensity (f v) := by
    filter_upwards [ae_pos_inverseGaussianMeasure (δ / √(α ^ 2 - β ^ 2)) (δ ^ 2)] with v hv
    exact gaussianReal_of_var_ne_zero (μ + β * v) (by simp [hv])
  rw [normalVarianceMeanMixture_def,
    Measure.bind_eq_withDensity_of_ae_eq
      (inverseGaussianMeasure (δ / √(α ^ 2 - β ^ 2)) (δ ^ 2)) volume hf hKf,
    nigMeasure_def]
  congr 1; ext x; symm
  rw [inverseGaussianMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_inverseGaussianPDF _ _)
      (by dsimp [f]; fun_prop)]
  simp only [Pi.mul_apply, f, inverseGaussianPDF_eq_ofReal, gaussianPDF_def,
    ← ENNReal.ofReal_mul (inverseGaussianPDFReal_nonneg _ _ _)]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_inverseGaussianPDFReal_mul_gaussianPDFReal hβ hδ x)
    (ae_of_all _ fun v ↦ mul_nonneg (inverseGaussianPDFReal_nonneg _ _ _)
      (gaussianPDFReal_nonneg _ _ _)),
    integral_inverseGaussianPDFReal_mul_gaussianPDFReal hβ hδ x, nigPDF_def]

/-- For `|β| < α` and `0 < δ`, `nigMeasure α β μ δ` is a probability measure. -/
theorem isProbabilityMeasure_nigMeasure {α β μ δ : ℝ} (hβ : |β| < α) (hδ : 0 < δ) :
    IsProbabilityMeasure (nigMeasure α β μ δ) := by
  have hγ : 0 < √(α ^ 2 - β ^ 2) := Real.sqrt_pos.mpr (sub_sq_pos_of_abs_lt hβ)
  have : IsProbabilityMeasure (inverseGaussianMeasure (δ / √(α ^ 2 - β ^ 2)) (δ ^ 2)) :=
    isProbabilityMeasure_inverseGaussianMeasure (div_pos hδ hγ) (sq_pos_of_pos hδ)
  rw [nigMeasure_eq_normalVarianceMeanMixture hβ hδ]; infer_instance

@[simp]
theorem isProbabilityMeasure_nigMeasure_iff (α β μ δ : ℝ) :
    IsProbabilityMeasure (nigMeasure α β μ δ) ↔ |β| < α ∧ 0 < δ := by
  refine ⟨fun h ↦ ?_, fun h ↦ isProbabilityMeasure_nigMeasure h.1 h.2⟩
  by_contra hp; rw [nigMeasure_of_not_valid hp] at h; exact not_isProbabilityMeasure_zero h

/-- The real NIG density is Lebesgue integrable on `ℝ` for all parameters. -/
theorem integrable_nigPDFReal (α β μ δ : ℝ) : Integrable (nigPDFReal α β μ δ) := by
  by_cases h : |β| < α ∧ 0 < δ
  · have : IsProbabilityMeasure (nigMeasure α β μ δ) := isProbabilityMeasure_nigMeasure h.1 h.2
    exact integrable_of_eq_withDensity (nigMeasure_def α β μ δ)
      (measurable_nigPDFReal α β μ δ).aemeasurable (ae_of_all _ (nigPDFReal_nonneg α β μ δ))
  · rw [show nigPDFReal α β μ δ = fun _ ↦ 0 from funext (nigPDFReal_of_not_valid h)]
    exact integrable_zero _ _ _

/-- **Normalization of the NIG density**: `∫ x, nigPDFReal α β μ δ x = 1` (`|β| < α`, `0 < δ`). -/
theorem integral_nigPDFReal_eq_one {α β μ δ : ℝ} (hβ : |β| < α) (hδ : 0 < δ) :
    ∫ x, nigPDFReal α β μ δ x = 1 := by
  have : IsProbabilityMeasure (nigMeasure α β μ δ) := isProbabilityMeasure_nigMeasure hβ hδ
  have h1 : (nigMeasure α β μ δ).real univ = 1 := probReal_univ
  rw [nigMeasure_def, funext (nigPDF_def α β μ δ),
    measureReal_withDensity_ofReal (ae_of_all _ fun x ↦ nigPDFReal_nonneg α β μ δ x)
      MeasurableSet.univ (measurable_nigPDFReal α β μ δ).aemeasurable,
    Measure.restrict_univ] at h1
  exact h1

private lemma nig_exp_domain_le {α β δ s : ℝ} (hβ : |β| < α) (hδ : 0 < δ) (hs : |β + s| ≤ α) :
    β * s + 1 ^ 2 * s ^ 2 / 2 ≤ (δ ^ 2) / (2 * (δ / √(α ^ 2 - β ^ 2)) ^ 2) := by
  have hγ2 : (√(α ^ 2 - β ^ 2)) ^ 2 = α ^ 2 - β ^ 2 := Real.sq_sqrt (sub_sq_pos_of_abs_lt hβ).le
  have hsq : (β + s) ^ 2 ≤ α ^ 2 := by
    rw [← sq_abs (β + s)]; exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_pos (pos_of_abs_lt hβ)])
  have hrhs : (δ ^ 2) / (2 * (δ / √(α ^ 2 - β ^ 2)) ^ 2) = (α ^ 2 - β ^ 2) / 2 := by
    rw [div_pow, hγ2]; field_simp [hδ.ne', (sub_sq_pos_of_abs_lt hβ).ne']
  rw [hrhs]; linarith

private lemma nig_ig_cgf_eq {α β δ s : ℝ} (hβ : |β| < α) (hδ : 0 < δ) :
    (δ ^ 2) / (δ / √(α ^ 2 - β ^ 2)) *
        (1 - √(1 - 2 * (δ / √(α ^ 2 - β ^ 2)) ^ 2 * (β * s + 1 ^ 2 * s ^ 2 / 2) / (δ ^ 2))) =
      δ * (√(α ^ 2 - β ^ 2) - √(α ^ 2 - (β + s) ^ 2)) := by
  set γ := √(α ^ 2 - β ^ 2)
  have hγ : 0 < γ := Real.sqrt_pos.mpr (sub_sq_pos_of_abs_lt hβ)
  have hγ2 : γ ^ 2 = α ^ 2 - β ^ 2 := Real.sq_sqrt (sub_sq_pos_of_abs_lt hβ).le
  have hα2_eq : α ^ 2 = γ ^ 2 + β ^ 2 := by linarith
  have hrad : 1 - 2 * (δ / γ) ^ 2 * (β * s + 1 ^ 2 * s ^ 2 / 2) / (δ ^ 2) =
      (α ^ 2 - (β + s) ^ 2) / γ ^ 2 := by
    rw [hα2_eq]; field_simp [hδ.ne', hγ.ne']; ring
  rw [hrad, Real.sqrt_div' _ (sq_nonneg γ), Real.sqrt_sq hγ.le]; field_simp [hδ.ne', hγ.ne']

/-- **MGF of the Normal-Inverse Gaussian distribution** (`main.tex`, lines 743–746). -/
theorem mgf_id_nigMeasure {α β μ δ s : ℝ} (hβ : |β| < α) (hδ : 0 < δ) (hs : |β + s| ≤ α) :
    mgf id (nigMeasure α β μ δ) s =
      Real.exp (μ * s + δ * (√(α ^ 2 - β ^ 2) - √(α ^ 2 - (β + s) ^ 2))) := by
  have hγ : 0 < √(α ^ 2 - β ^ 2) := Real.sqrt_pos.mpr (sub_sq_pos_of_abs_lt hβ)
  have hμ_ig : 0 < δ / √(α ^ 2 - β ^ 2) := div_pos hδ hγ
  have hlam_ig : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hle := nig_exp_domain_le hβ hδ hs
  have hmem : (β * s + 1 ^ 2 * s ^ 2 / 2) ∈
      integrableExpSet id (inverseGaussianMeasure (δ / √(α ^ 2 - β ^ 2)) (δ ^ 2)) := by
    rw [integrableExpSet_id_inverseGaussianMeasure hμ_ig hlam_ig, mem_Iic]; exact hle
  rw [nigMeasure_eq_normalVarianceMeanMixture hβ hδ,
    mgf_id_normalVarianceMeanMixture μ β 1
      ((ae_pos_inverseGaussianMeasure _ _).mono fun _ hv ↦ hv.le) hmem,
    mgf_id_inverseGaussianMeasure hμ_ig hlam_ig hle, ← Real.exp_add, nig_ig_cgf_eq hβ hδ]

/-- **CGF of the Normal-Inverse Gaussian distribution** (`main.tex`, lines 743–746, 767). -/
theorem cgf_id_nigMeasure {α β μ δ s : ℝ} (hβ : |β| < α) (hδ : 0 < δ) (hs : |β + s| ≤ α) :
    cgf id (nigMeasure α β μ δ) s =
      μ * s + δ * (√(α ^ 2 - β ^ 2) - √(α ^ 2 - (β + s) ^ 2)) := by
  rw [cgf, mgf_id_nigMeasure hβ hδ hs, Real.log_exp]

/-- **Mean of the Normal-Inverse Gaussian distribution**: `E[NIG] = μ + δ β / √(α² - β²)`. -/
theorem integral_id_nigMeasure {α β μ δ : ℝ} (hβ : |β| < α) (hδ : 0 < δ) :
    ∫ x, x ∂nigMeasure α β μ δ = μ + δ * β / √(α ^ 2 - β ^ 2) := by
  have hγ : 0 < √(α ^ 2 - β ^ 2) := Real.sqrt_pos.mpr (sub_sq_pos_of_abs_lt hβ)
  have hμ_ig : 0 < δ / √(α ^ 2 - β ^ 2) := div_pos hδ hγ
  have hlam_ig : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have : IsProbabilityMeasure (inverseGaussianMeasure (δ / √(α ^ 2 - β ^ 2)) (δ ^ 2)) :=
    isProbabilityMeasure_inverseGaussianMeasure hμ_ig hlam_ig
  rw [nigMeasure_eq_normalVarianceMeanMixture hβ hδ,
    integral_id_normalVarianceMeanMixture μ β 1
      ((ae_pos_inverseGaussianMeasure _ _).mono fun _ hv ↦ hv.le)
      (memLp_id_inverseGaussianMeasure _ _ 2),
    integral_id_inverseGaussianMeasure hμ_ig hlam_ig]; ring

/-- **Variance of the Normal-Inverse Gaussian distribution**: `Var[NIG] = δ α² / (√(α² - β²))³`. -/
theorem variance_id_nigMeasure {α β μ δ : ℝ} (hβ : |β| < α) (hδ : 0 < δ) :
    variance id (nigMeasure α β μ δ) = δ * α ^ 2 / (√(α ^ 2 - β ^ 2)) ^ 3 := by
  set γ := √(α ^ 2 - β ^ 2)
  have hγ : 0 < γ := Real.sqrt_pos.mpr (sub_sq_pos_of_abs_lt hβ)
  have hγ2 : γ ^ 2 = α ^ 2 - β ^ 2 := Real.sq_sqrt (sub_sq_pos_of_abs_lt hβ).le
  have hα2_eq : α ^ 2 = γ ^ 2 + β ^ 2 := by linarith
  have hμ_ig : 0 < δ / γ := div_pos hδ hγ
  have hlam_ig : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have : IsProbabilityMeasure (inverseGaussianMeasure (δ / γ) (δ ^ 2)) :=
    isProbabilityMeasure_inverseGaussianMeasure hμ_ig hlam_ig
  rw [nigMeasure_eq_normalVarianceMeanMixture hβ hδ,
    variance_id_normalVarianceMeanMixture μ β 1
      ((ae_pos_inverseGaussianMeasure _ _).mono fun _ hv ↦ hv.le)
      (memLp_id_inverseGaussianMeasure _ _ 2),
    variance_id_inverseGaussianMeasure hμ_ig hlam_ig,
    integral_id_inverseGaussianMeasure hμ_ig hlam_ig, hα2_eq]
  field_simp [hδ.ne', hγ.ne']; ring

/-! ### Section 3: Shared Oscillator Phase-Distribution Carriers -/

/-- Exact distribution of the sampled oscillator phase `Φ₁(T_k)` at the `k`-th rising edge
(`main.tex`, Theorem 1, Eqs. (5)–(6), lines 148–154). -/
def sampledPhaseLaw (ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k : ℝ) : Measure ℝ :=
  normalVarianceMeanMixture ϕ₁ f₁ σ₁
    (inverseGaussianMeasure ((k - ϕ₀) / f₀) ((k - ϕ₀) ^ 2 / σ₀ ^ 2))

/-- Exact distribution of the one-cycle phase increment `Φ₁(T_{k+1}) - Φ₁(T_k)` (`main.tex`,
Theorem 1, Eq. (8), line 162). -/
def phaseIncrementLaw (f₀ σ₀ f₁ σ₁ : ℝ) : Measure ℝ :=
  normalVarianceMeanMixture 0 f₁ σ₁ (inverseGaussianMeasure (1 / f₀) (1 / σ₀ ^ 2))

/-- NIG tail-heaviness parameter `α = √(f₀² / (σ₀² σ₁²) + f₁² / σ₁⁴)` (`main.tex`, Eq. (9)). -/
def nigAlpha (f₀ σ₀ f₁ σ₁ : ℝ) : ℝ := √(f₀ ^ 2 / (σ₀ ^ 2 * σ₁ ^ 2) + f₁ ^ 2 / σ₁ ^ 4)
/-- NIG asymmetry parameter `β = f₁ / σ₁²` (`main.tex`, Eq. (9)). -/
def nigBeta (f₁ σ₁ : ℝ) : ℝ := f₁ / σ₁ ^ 2
/-- NIG scale parameter `δ = σ₁ / σ₀` (`main.tex`, Eq. (9)). -/
def nigDelta (σ₀ σ₁ : ℝ) : ℝ := σ₁ / σ₀
/-- Effective transferred jitter volatility `σ' = √((f₁ / f₀)² σ₀² + σ₁²)` (`main.tex`, (13)). -/
def transferredVolatility (f₀ σ₀ f₁ σ₁ : ℝ) : ℝ := √((f₁ / f₀) ^ 2 * σ₀ ^ 2 + σ₁ ^ 2)

theorem sampledPhaseLaw_def (ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k : ℝ) :
    sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k =
      normalVarianceMeanMixture ϕ₁ f₁ σ₁
        (inverseGaussianMeasure ((k - ϕ₀) / f₀) ((k - ϕ₀) ^ 2 / σ₀ ^ 2)) := rfl
theorem phaseIncrementLaw_def (f₀ σ₀ f₁ σ₁ : ℝ) :
    phaseIncrementLaw f₀ σ₀ f₁ σ₁ =
      normalVarianceMeanMixture 0 f₁ σ₁ (inverseGaussianMeasure (1 / f₀) (1 / σ₀ ^ 2)) := rfl
theorem nigAlpha_def (f₀ σ₀ f₁ σ₁ : ℝ) :
    nigAlpha f₀ σ₀ f₁ σ₁ = √(f₀ ^ 2 / (σ₀ ^ 2 * σ₁ ^ 2) + f₁ ^ 2 / σ₁ ^ 4) := rfl
theorem nigBeta_def (f₁ σ₁ : ℝ) : nigBeta f₁ σ₁ = f₁ / σ₁ ^ 2 := rfl
theorem nigDelta_def (σ₀ σ₁ : ℝ) : nigDelta σ₀ σ₁ = σ₁ / σ₀ := rfl
theorem transferredVolatility_def (f₀ σ₀ f₁ σ₁ : ℝ) :
    transferredVolatility f₀ σ₀ f₁ σ₁ = √((f₁ / f₀) ^ 2 * σ₀ ^ 2 + σ₁ ^ 2) := rfl

theorem transferredVolatility_sq {f₀ σ₀ f₁ σ₁ : ℝ} :
    transferredVolatility f₀ σ₀ f₁ σ₁ ^ 2 = (f₁ / f₀) ^ 2 * σ₀ ^ 2 + σ₁ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem nigAlpha_sq_sub_nigBeta_sq {f₀ σ₀ f₁ σ₁ : ℝ} :
    nigAlpha f₀ σ₀ f₁ σ₁ ^ 2 - nigBeta f₁ σ₁ ^ 2 = f₀ ^ 2 / (σ₀ ^ 2 * σ₁ ^ 2) := by
  rw [nigAlpha_def, nigBeta_def, Real.sq_sqrt (by positivity), div_pow, ← pow_mul]; ring

theorem sqrt_nigAlpha_sq_sub_nigBeta_sq {f₀ σ₀ f₁ σ₁ : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    √(nigAlpha f₀ σ₀ f₁ σ₁ ^ 2 - nigBeta f₁ σ₁ ^ 2) = f₀ / (σ₀ * σ₁) := by
  rw [nigAlpha_sq_sub_nigBeta_sq, ← mul_pow, ← div_pow,
    Real.sqrt_sq (div_pos hf₀ (mul_pos hσ₀ hσ₁)).le]

theorem abs_nigBeta_lt_nigAlpha {f₀ σ₀ f₁ σ₁ : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    |nigBeta f₁ σ₁| < nigAlpha f₀ σ₀ f₁ σ₁ := by
  rw [← Real.sqrt_sq_eq_abs, nigAlpha_def, nigBeta_def]
  refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
  have hpos : 0 < f₀ ^ 2 / (σ₀ ^ 2 * σ₁ ^ 2) := by positivity
  have hsq : (f₁ / σ₁ ^ 2) ^ 2 = f₁ ^ 2 / σ₁ ^ 4 := by rw [div_pow, ← pow_mul]
  linarith

theorem nigDelta_pos {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    0 < nigDelta σ₀ σ₁ := div_pos hσ₁ hσ₀

/-- **Equivalence of the one-cycle phase-increment mixture and the NIG distribution** (`main.tex`,
Theorem 1, Eqs. (8)–(9), lines 162–172, and Appendix A.1, line 746). -/
theorem phaseIncrementLaw_eq_nigMeasure {f₀ σ₀ f₁ σ₁ : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hf₁ : 0 < f₁) (hσ₁ : 0 < σ₁) :
    phaseIncrementLaw f₀ σ₀ f₁ σ₁ =
      nigMeasure (nigAlpha f₀ σ₀ f₁ σ₁) (nigBeta f₁ σ₁) 0 (nigDelta σ₀ σ₁) := by
  have hβpos : 0 < nigBeta f₁ σ₁ := div_pos hf₁ (sq_pos_of_pos hσ₁)
  have hβ : |nigBeta f₁ σ₁| < nigAlpha f₀ σ₀ f₁ σ₁ := by
    rw [abs_of_pos hβpos]
    exact lt_of_le_of_lt (le_abs_self _) (abs_nigBeta_lt_nigAlpha hf₀ hσ₀ hσ₁)
  rw [phaseIncrementLaw_def,
    normalVarianceMeanMixture_eq_unit_scale 0 f₁ hσ₁
      ((ae_pos_inverseGaussianMeasure _ _).mono fun _ hv ↦ hv.le),
    inverseGaussianMeasure_map_const_mul (sq_pos_of_pos hσ₁),
    nigMeasure_eq_normalVarianceMeanMixture hβ (nigDelta_pos hσ₀ hσ₁),
    sqrt_nigAlpha_sq_sub_nigBeta_sq hf₀ hσ₀ hσ₁, nigBeta_def, nigDelta_def]
  congr 2 <;> field_simp [hf₀.ne', hσ₀.ne', hσ₁.ne']

/-- **First Appendix A.1 MGF identity** (`main.tex`, Eq. (24), line 735). -/
theorem mgf_id_phaseIncrementLaw_eq_mgf_inverseGaussianMeasure {f₀ σ₀ f₁ σ₁ s : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀)
    (hs : f₁ * s + σ₁ ^ 2 * s ^ 2 / 2 ≤ f₀ ^ 2 / (2 * σ₀ ^ 2)) :
    mgf id (phaseIncrementLaw f₀ σ₀ f₁ σ₁) s =
      mgf id (inverseGaussianMeasure (1 / f₀) (1 / σ₀ ^ 2)) (f₁ * s + σ₁ ^ 2 * s ^ 2 / 2) := by
  have hμ : 0 < 1 / f₀ := one_div_pos.mpr hf₀
  have hlam : 0 < 1 / σ₀ ^ 2 := one_div_pos.mpr (sq_pos_of_pos hσ₀)
  have hdom : (1 / σ₀ ^ 2) / (2 * (1 / f₀) ^ 2) = f₀ ^ 2 / (2 * σ₀ ^ 2) := by
    field_simp [hf₀.ne', hσ₀.ne']
  have hmem : (f₁ * s + σ₁ ^ 2 * s ^ 2 / 2) ∈
      integrableExpSet id (inverseGaussianMeasure (1 / f₀) (1 / σ₀ ^ 2)) := by
    rw [integrableExpSet_id_inverseGaussianMeasure hμ hlam, mem_Iic, hdom]; exact hs
  rw [phaseIncrementLaw_def,
    mgf_id_normalVarianceMeanMixture 0 f₁ σ₁
      ((ae_pos_inverseGaussianMeasure _ _).mono fun _ hv ↦ hv.le) hmem,
    zero_mul, Real.exp_zero, one_mul]

/-- **Second Appendix A.1 MGF identity** (`main.tex`, Eq. (25), line 739). -/
theorem mgf_id_phaseIncrementLaw {f₀ σ₀ f₁ σ₁ s : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀)
    (hs : f₁ * s + σ₁ ^ 2 * s ^ 2 / 2 ≤ f₀ ^ 2 / (2 * σ₀ ^ 2)) :
    mgf id (phaseIncrementLaw f₀ σ₀ f₁ σ₁) s =
      Real.exp ((f₀ - √(f₀ ^ 2 - 2 * f₁ * s * σ₀ ^ 2 - s ^ 2 * σ₀ ^ 2 * σ₁ ^ 2)) / σ₀ ^ 2) := by
  have hμ : 0 < 1 / f₀ := one_div_pos.mpr hf₀
  have hlam : 0 < 1 / σ₀ ^ 2 := one_div_pos.mpr (sq_pos_of_pos hσ₀)
  have hdom : (1 / σ₀ ^ 2) / (2 * (1 / f₀) ^ 2) = f₀ ^ 2 / (2 * σ₀ ^ 2) := by
    field_simp [hf₀.ne', hσ₀.ne']
  rw [mgf_id_phaseIncrementLaw_eq_mgf_inverseGaussianMeasure hf₀ hσ₀ hs,
    mgf_id_inverseGaussianMeasure hμ hlam (hdom ▸ hs)]
  congr 1
  have hrad : 1 - 2 * (1 / f₀) ^ 2 * (f₁ * s + σ₁ ^ 2 * s ^ 2 / 2) / (1 / σ₀ ^ 2) =
      (f₀ ^ 2 - 2 * f₁ * s * σ₀ ^ 2 - s ^ 2 * σ₀ ^ 2 * σ₁ ^ 2) / f₀ ^ 2 := by
    field_simp [hf₀.ne', hσ₀.ne']; ring
  rw [hrad, Real.sqrt_div' _ (sq_nonneg f₀), Real.sqrt_sq hf₀.le]; field_simp [hf₀.ne', hσ₀.ne']

/-- Algebraic equivalence of the IG mixture CGF exponent and the NIG CGF exponent
(`main.tex`, Listing 1, lines 759–772). -/
theorem nig_cgf_exponent_eq {f₀ σ₀ f₁ σ₁ : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (s : ℝ) :
    nigDelta σ₀ σ₁ *
        (√(nigAlpha f₀ σ₀ f₁ σ₁ ^ 2 - nigBeta f₁ σ₁ ^ 2) -
          √(nigAlpha f₀ σ₀ f₁ σ₁ ^ 2 - (nigBeta f₁ σ₁ + s) ^ 2)) =
      (f₀ - √(f₀ ^ 2 - 2 * f₁ * s * σ₀ ^ 2 - s ^ 2 * σ₀ ^ 2 * σ₁ ^ 2)) / σ₀ ^ 2 := by
  rw [sqrt_nigAlpha_sq_sub_nigBeta_sq hf₀ hσ₀ hσ₁]
  have hrad : nigAlpha f₀ σ₀ f₁ σ₁ ^ 2 - (nigBeta f₁ σ₁ + s) ^ 2 =
      (f₀ ^ 2 - 2 * f₁ * s * σ₀ ^ 2 - s ^ 2 * σ₀ ^ 2 * σ₁ ^ 2) / (σ₀ * σ₁) ^ 2 := by
    have hα2 : nigAlpha f₀ σ₀ f₁ σ₁ ^ 2 = f₀ ^ 2 / (σ₀ ^ 2 * σ₁ ^ 2) + f₁ ^ 2 / σ₁ ^ 4 :=
      Real.sq_sqrt (by positivity)
    rw [hα2, nigBeta_def]; field_simp [hσ₀.ne', hσ₁.ne']; ring
  rw [hrad, Real.sqrt_div' _ (sq_nonneg (σ₀ * σ₁)), Real.sqrt_sq (mul_pos hσ₀ hσ₁).le,
    nigDelta_def]
  field_simp [hσ₀.ne', hσ₁.ne']

/-- **Third Appendix A.1 MGF identity** (`main.tex`, Eq. (26), line 744). -/
theorem mgf_id_phaseIncrementLaw_eq_nig {f₀ σ₀ f₁ σ₁ s : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (hs : f₁ * s + σ₁ ^ 2 * s ^ 2 / 2 ≤ f₀ ^ 2 / (2 * σ₀ ^ 2)) :
    mgf id (phaseIncrementLaw f₀ σ₀ f₁ σ₁) s =
      Real.exp (nigDelta σ₀ σ₁ *
        (√(nigAlpha f₀ σ₀ f₁ σ₁ ^ 2 - nigBeta f₁ σ₁ ^ 2) -
          √(nigAlpha f₀ σ₀ f₁ σ₁ ^ 2 - (nigBeta f₁ σ₁ + s) ^ 2))) := by
  rw [mgf_id_phaseIncrementLaw hf₀ hσ₀ hs, nig_cgf_exponent_eq hf₀ hσ₀ hσ₁ s]

/-- **CGF of the one-cycle phase increment** (`main.tex`, Appendix A.1 & A.4, lines 740, 801). -/
theorem cgf_id_phaseIncrementLaw {f₀ σ₀ f₁ σ₁ s : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀)
    (hs : f₁ * s + σ₁ ^ 2 * s ^ 2 / 2 ≤ f₀ ^ 2 / (2 * σ₀ ^ 2)) :
    cgf id (phaseIncrementLaw f₀ σ₀ f₁ σ₁) s =
      (f₀ - √(f₀ ^ 2 - 2 * f₁ * s * σ₀ ^ 2 - s ^ 2 * σ₀ ^ 2 * σ₁ ^ 2)) / σ₀ ^ 2 := by
  rw [cgf, mgf_id_phaseIncrementLaw hf₀ hσ₀ hs, Real.log_exp]

end Papers.arxiv_2410_08259

end
