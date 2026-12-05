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

public import Papers.arxiv_2412_17646.GaussianMixtureApproxML
public import Papers.arxiv_2412_17646.RecursiveTraining

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Martingale.Convergence
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Model Collapse Rate for Symmetric Gaussian Mixture Recursive Training

Formalizes the recursive training Markov chain for the symmetric two-component Gaussian mixture
model `(1 / 2) N(-μ, σ ^ 2) + (1 / 2) N(μ, σ ^ 2)` on parameter space `ℝ≥0 × ℝ≥0`, the second-moment
energy conservation identity, martingale property, and almost sure energy convergence of
`M_k ^ 2 + Σ_k ^ 2`, the folded-normal symmetry reduction to `|N(μ, σ ^ 2)|`, Gurland's Gamma
ratio inequality and the chi-squared half-moment bound, the one-step and multi-step expectation
contraction of `Σ_k`, the exponential tail rate bound, almost sure collapse `Σ_k → 0` and sample
path convergence of `M_k`, and the linear-in-`n` sample complexity bound in `arXiv:2412.17646v1`,
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.17646».gmmSamplingKernel`,
  `Papers.«arxiv-2412.17646».gmmApproxTrainKernel`,
  `Papers.«arxiv-2412.17646».gmmApproxTrainChain`,
  `Papers.«arxiv-2412.17646».gmmEnergy`: sampling kernel, adaptive approximate joint ML transition
  kernel, recursive training path law, and squared-norm parameter energy `μ ^ 2 + σ ^ 2`.
- `Papers.«arxiv-2412.17646».integral_gmmSecondMoment_pi_symGaussianMixture`,
  `Papers.«arxiv-2412.17646».integral_gmmEnergy_recursiveTrainKernel`,
  `Papers.«arxiv-2412.17646».martingale_gmmEnergy_recursiveTrainChain`,
  `Papers.«arxiv-2412.17646».martingale_gmmEnergy_gmmApproxTrainChain`,
  `Papers.«arxiv-2412.17646».ae_tendsto_gmmEnergy_gmmApproxTrainChain`: unbiasedness of the sample
  second moment, general energy martingale property for any circle-preserving GMM estimator, and
  almost sure convergence of `M_k ^ 2 + Σ_k ^ 2`.
- `Papers.«arxiv-2412.17646».map_abs_symGaussianMixture`,
  `Papers.«arxiv-2412.17646».map_abs_pi_symGaussianMixture`,
  `Papers.«arxiv-2412.17646».integral_sqrt_approxJointMLVar_symGaussianMixture`: symmetry reduction
  of `|X_i|` from `symGaussianMixture μ σ` to `gaussianReal μ (σ ^ 2)`.
- `Papers.«arxiv-2412.17646».gamma_half_add_div_lt`,
  `Papers.«arxiv-2412.17646».chiSquared_half_moment_le_exp`,
  `Papers.«arxiv-2412.17646».integral_snd_gmmApproxTrainKernel_le`: Gurland's Gamma ratio bound,
  chi-squared half-moment bound, and one-step contraction
  `E[Σ_{k+1} | M_k, Σ_k] ≤ Σ_k exp(-1 / (4 n))`.
- `Papers.«arxiv-2412.17646».integral_sigma_gmmApproxTrainChain_le`,
  `Papers.«arxiv-2412.17646».thm_gmm`,
  `Papers.«arxiv-2412.17646».collapsesToZeroAE_gmmApproxTrainChain`,
  `Papers.«arxiv-2412.17646».ae_tendsto_mean_gmmApproxTrainChain`,
  `Papers.«arxiv-2412.17646».gmm_collapse_prob_lt_of_gt`: multi-step moment contraction, main GMM
  collapse rate theorem, almost sure collapse `Σ_k → 0`, almost sure convergence of `M_k`, and
  sample complexity bound.

## Source correspondence

- `arXiv:2412.17646v1` (`content_arxiv.tex`):
  - Section 3.2 (GMM recursive training setup and `M_k ^ 2 + Σ_k ^ 2` martingale):
    `gmmSamplingKernel`, `gmmApproxTrainKernel`, `gmmApproxTrainChain`, `gmmEnergy`,
    `integral_gmmSecondMoment_pi_symGaussianMixture`, `integral_gmmEnergy_recursiveTrainKernel`,
    `martingale_gmmEnergy_recursiveTrainChain`, `martingale_gmmEnergy_gmmApproxTrainChain`,
    `ae_tendsto_gmmEnergy_gmmApproxTrainChain`.
  - Section 3.2 (folded-normal symmetry reduction): `map_abs_symGaussianMixture`,
    `map_abs_pi_symGaussianMixture`, `integral_sqrt_approxJointMLVar_symGaussianMixture`.
  - `\eqref{eq:EsqrtUbound}` and Appendix `\label{sec:gmmthmproof}` (`\label{alg:approx}`):
    `gamma_half_add_div_lt`, `chiSquared_half_moment_le_exp`,
    `integral_snd_gmmApproxTrainKernel_le_mul_exp`, `integral_snd_gmmApproxTrainKernel_le`.
  - `\label{thm:gmm}` and sample complexity display:
    `integral_sigma_gmmApproxTrainChain_le`, `thm_gmm`, `collapsesToZeroAE_gmmApproxTrainChain`,
    `isModelCollapseInfiniteRange_gmmApproxTrainChain`, `ae_tendsto_mean_gmmApproxTrainChain`,
    `gmm_collapse_prob_lt_of_gt`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2412_17646

section ChainAndEnergyMartingale

/-- Sampling kernel for the symmetric two-component Gaussian mixture model on parameter space
`ℝ≥0 × ℝ≥0`, mapping `(μ, σ)` to `(1 / 2) N(-μ, σ ^ 2) + (1 / 2) N(μ, σ ^ 2)`. -/
def gmmSamplingKernel : Kernel (ℝ≥0 × ℝ≥0) ℝ where
  toFun p := symGaussianMixture (p.1 : ℝ) p.2
  measurable' :=
    measurable_symGaussianMixture.comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)

/-- Unapplied definitional formula for `gmmSamplingKernel`. -/
theorem gmmSamplingKernel_def :
    (gmmSamplingKernel : (ℝ≥0 × ℝ≥0) → Measure ℝ) =
      fun p ↦ symGaussianMixture (p.1 : ℝ) p.2 :=
  (rfl)

/-- Pointwise evaluation of `gmmSamplingKernel`. -/
@[simp]
theorem gmmSamplingKernel_apply (p : ℝ≥0 × ℝ≥0) :
    gmmSamplingKernel p = symGaussianMixture (p.1 : ℝ) p.2 :=
  (rfl)

/-- `gmmSamplingKernel` is a Markov kernel. -/
instance instIsMarkovKernelGmmSamplingKernel : IsMarkovKernel gmmSamplingKernel :=
  ⟨fun p ↦ by rw [gmmSamplingKernel_apply]; infer_instance⟩

/-- One-step transition kernel on `ℝ≥0 × ℝ≥0` for symmetric GMM recursive training with sample size
`n` and the adaptive approximate joint ML estimator `approxJointMLEst n`. -/
def gmmApproxTrainKernel (n : ℕ) : Kernel (ℝ≥0 × ℝ≥0) (ℝ≥0 × ℝ≥0) :=
  recursiveTrainKernel n gmmSamplingKernel (approxJointMLEst n) (measurable_approxJointMLEst n)

/-- Unapplied definitional equality for `gmmApproxTrainKernel`. -/
theorem gmmApproxTrainKernel_def (n : ℕ) :
    gmmApproxTrainKernel n =
      recursiveTrainKernel n gmmSamplingKernel (approxJointMLEst n)
        (measurable_approxJointMLEst n) :=
  (rfl)

/-- Pointwise evaluation of `gmmApproxTrainKernel n` at `p`. -/
@[simp]
theorem gmmApproxTrainKernel_apply (n : ℕ) (p : ℝ≥0 × ℝ≥0) :
    gmmApproxTrainKernel n p =
      (Measure.pi fun _ : Fin n ↦ symGaussianMixture (p.1 : ℝ) p.2).map (approxJointMLEst n) := by
  rw [gmmApproxTrainKernel_def, recursiveTrainKernel_apply]
  simp only [gmmSamplingKernel_apply]

/-- `gmmApproxTrainKernel n` is a Markov kernel for every sample size `n`. -/
instance instIsMarkovKernelGmmApproxTrainKernel (n : ℕ) :
    IsMarkovKernel (gmmApproxTrainKernel n) := by
  rw [gmmApproxTrainKernel_def]
  infer_instance

/-- Path law on `ℕ → ℝ≥0 × ℝ≥0` of the symmetric GMM recursive training process with sample size
`n` and initial parameter distribution `ν`. -/
def gmmApproxTrainChain (n : ℕ) (ν : Measure (ℝ≥0 × ℝ≥0)) : Measure (ℕ → ℝ≥0 × ℝ≥0) :=
  recursiveTrainChain ν n gmmSamplingKernel (approxJointMLEst n) (measurable_approxJointMLEst n)

/-- Unapplied definitional equality for `gmmApproxTrainChain`. -/
theorem gmmApproxTrainChain_def (n : ℕ) (ν : Measure (ℝ≥0 × ℝ≥0)) :
    gmmApproxTrainChain n ν =
      recursiveTrainChain ν n gmmSamplingKernel (approxJointMLEst n)
        (measurable_approxJointMLEst n) :=
  (rfl)

/-- `gmmApproxTrainChain n ν` is a probability measure whenever `ν` is a probability measure. -/
instance instIsProbabilityMeasureGmmApproxTrainChain (n : ℕ) (ν : Measure (ℝ≥0 × ℝ≥0))
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (gmmApproxTrainChain n ν) := by
  rw [gmmApproxTrainChain_def]
  infer_instance

/-- `gmmApproxTrainChain n ν` is a finite measure whenever `ν` is finite. -/
instance instIsFiniteMeasureGmmApproxTrainChain (n : ℕ) (ν : Measure (ℝ≥0 × ℝ≥0))
    [IsFiniteMeasure ν] : IsFiniteMeasure (gmmApproxTrainChain n ν) := by
  rw [gmmApproxTrainChain_def]
  infer_instance

/-- `gmmApproxTrainChain n ν` is s-finite whenever `ν` is s-finite. -/
instance instSFiniteGmmApproxTrainChain (n : ℕ) (ν : Measure (ℝ≥0 × ℝ≥0))
    [SFinite ν] : SFinite (gmmApproxTrainChain n ν) := by
  rw [gmmApproxTrainChain_def]
  infer_instance

/-- Time-zero marginal of `gmmApproxTrainChain n ν` equals `ν`. -/
@[simp]
theorem map_eval_zero_gmmApproxTrainChain (n : ℕ) (ν : Measure (ℝ≥0 × ℝ≥0)) :
    (gmmApproxTrainChain n ν).map (fun ω ↦ ω 0) = ν := by
  rw [gmmApproxTrainChain_def, map_eval_zero_recursiveTrainChain]

/-- Time-`k` marginal of `gmmApproxTrainChain n ν` equals `((gmmApproxTrainKernel n) ^ k) ∘ₘ ν`. -/
theorem map_eval_gmmApproxTrainChain (n : ℕ) (ν : Measure (ℝ≥0 × ℝ≥0)) (k : ℕ) :
    (gmmApproxTrainChain n ν).map (fun ω ↦ ω k) =
      ((gmmApproxTrainKernel n ^ k : Kernel (ℝ≥0 × ℝ≥0) (ℝ≥0 × ℝ≥0)) ∘ₘ ν) := by
  rw [gmmApproxTrainChain_def, gmmApproxTrainKernel_def, map_eval_recursiveTrainChain]

/-- Squared-norm energy functional `(μ, σ) ↦ μ ^ 2 + σ ^ 2` on `ℝ≥0 × ℝ≥0`. -/
def gmmEnergy (p : ℝ≥0 × ℝ≥0) : ℝ :=
  (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2

/-- Unapplied definitional equality for `gmmEnergy`. -/
theorem gmmEnergy_def :
    gmmEnergy = fun p : ℝ≥0 × ℝ≥0 ↦ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 :=
  (rfl)

/-- Pointwise evaluation of `gmmEnergy`. -/
@[simp]
theorem gmmEnergy_apply (p : ℝ≥0 × ℝ≥0) :
    gmmEnergy p = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 :=
  (rfl)

/-- `gmmEnergy` is everywhere nonnegative. -/
theorem gmmEnergy_nonneg (p : ℝ≥0 × ℝ≥0) : 0 ≤ gmmEnergy p := by
  rw [gmmEnergy_apply]
  positivity

/-- `gmmEnergy` is measurable. -/
@[fun_prop]
theorem measurable_gmmEnergy : Measurable gmmEnergy := by
  rw [gmmEnergy_def]
  fun_prop

private theorem integrable_eval_sq_pi_symGaussianMixture (n : ℕ) (μ : ℝ) (σ : ℝ≥0) (i : Fin n) :
    Integrable (fun x : Fin n → ℝ ↦ x i ^ 2)
      (Measure.pi fun _ : Fin n ↦ symGaussianMixture μ σ) := by
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2) (symGaussianMixture μ σ) := by
    rw [symGaussianMixture_apply]
    exact integrable_pow_gaussianMixtureMeasure _ _ _ 2
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ symGaussianMixture μ σ) i
  change Integrable ((fun y : ℝ ↦ y ^ 2) ∘ (Function.eval i : (Fin n → ℝ) → ℝ)) _
  refine (integrable_map_measure ?_ hmp.measurable.aemeasurable).mp ?_
  · rw [hmp.map_eq]
    exact hsq.aestronglyMeasurable
  · rwa [hmp.map_eq]

/-- Integrability of `gmmSecondMoment` under `n` i.i.d. draws from `symGaussianMixture μ σ`. -/
theorem integrable_gmmSecondMoment_pi_symGaussianMixture (n : ℕ) (μ : ℝ) (σ : ℝ≥0) :
    Integrable (gmmSecondMoment : (Fin n → ℝ) → ℝ)
      (Measure.pi fun _ : Fin n ↦ symGaussianMixture μ σ) := by
  rw [gmmSecondMoment_def]
  have hsum : ∀ s : Finset (Fin n),
      Integrable (fun x : Fin n → ℝ ↦ ∑ i ∈ s, x i ^ 2)
        (Measure.pi fun _ : Fin n ↦ symGaussianMixture μ σ) := fun s ↦ by
    classical
    refine Finset.induction_on s (by simp) fun i t hi ih ↦ ?_
    have heq : (fun x : Fin n → ℝ ↦ ∑ j ∈ insert i t, x j ^ 2) =
        fun x ↦ x i ^ 2 + ∑ j ∈ t, x j ^ 2 := by
      ext x
      exact Finset.sum_insert hi
    rw [heq]
    exact (integrable_eval_sq_pi_symGaussianMixture n μ σ i).add ih
  exact (hsum Finset.univ).div_const (n : ℝ)

/-- Unbiasedness of `gmmSecondMoment` for `μ ^ 2 + σ ^ 2` under `n ≥ 1` i.i.d. draws from
`symGaussianMixture μ σ`. -/
theorem integral_gmmSecondMoment_pi_symGaussianMixture {n : ℕ} (hn : 1 ≤ n) (μ : ℝ) (σ : ℝ≥0) :
    ∫ x, gmmSecondMoment x ∂(Measure.pi fun _ : Fin n ↦ symGaussianMixture μ σ) =
      μ ^ 2 + (σ : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2) (symGaussianMixture μ σ) := by
    rw [symGaussianMixture_apply]
    exact integrable_pow_gaussianMixtureMeasure _ _ _ 2
  have hterm : ∀ i : Fin n,
      ∫ x, x i ^ 2 ∂(Measure.pi fun _ : Fin n ↦ symGaussianMixture μ σ) =
        μ ^ 2 + (σ : ℝ) ^ 2 := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ symGaussianMixture μ σ) i
    have hmap := integral_map hmp.measurable.aemeasurable (f := fun y : ℝ ↦ y ^ 2)
      (by rw [hmp.map_eq]; exact hsq.aestronglyMeasurable)
    rw [hmp.map_eq, integral_sq_symGaussianMixture] at hmap
    exact hmap.symm
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x : Fin n → ℝ ↦ x i ^ 2)
        (Measure.pi fun _ : Fin n ↦ symGaussianMixture μ σ) :=
    fun i _ ↦ integrable_eval_sq_pi_symGaussianMixture n μ σ i
  simp_rw [gmmSecondMoment_apply]
  rw [integral_div, integral_finsetSum _ hint]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hn_pos.ne'

/-- The adaptive approximate joint ML estimator satisfies the circle identity
`gmmEnergy (approxJointMLEst n x) = gmmSecondMoment x` for `3 ≤ n`. -/
theorem gmmEnergy_approxJointMLEst {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ) :
    gmmEnergy (approxJointMLEst n x) = gmmSecondMoment x := by
  rw [gmmEnergy_apply, approxJointMLEst_fst_coe, approxJointMLEst_snd_coe_sq hn]
  exact approxJointMLMean_sq_add_approxJointMLVar hn x

/-- One-step conditional expectation conservation of `gmmEnergy` under `recursiveTrainKernel` for
any measurable estimator `θHat` satisfying the GMM circle identity `μ̂ ^ 2 + σ̂ ^ 2 = σ̂_∞ ^ 2`. -/
theorem integral_gmmEnergy_recursiveTrainKernel {n : ℕ} (hn : 1 ≤ n)
    (θHat : (Fin n → ℝ) → ℝ≥0 × ℝ≥0) (hθ : Measurable θHat)
    (hcircle : ∀ x, gmmEnergy (θHat x) = gmmSecondMoment x) (p : ℝ≥0 × ℝ≥0) :
    ∫ q, gmmEnergy q ∂recursiveTrainKernel n gmmSamplingKernel θHat hθ p = gmmEnergy p := by
  rw [integral_recursiveTrainKernel n gmmSamplingKernel θHat hθ measurable_gmmEnergy p]
  simp_rw [gmmSamplingKernel_apply, hcircle]
  rw [integral_gmmSecondMoment_pi_symGaussianMixture hn (p.1 : ℝ) p.2, gmmEnergy_apply]

/-- One-step energy conservation `∫ q, (q.1 ^ 2 + q.2 ^ 2) ∂gmmApproxTrainKernel n p =
p.1 ^ 2 + p.2 ^ 2` for `3 ≤ n`. -/
theorem integral_gmmEnergy_gmmApproxTrainKernel {n : ℕ} (hn : 3 ≤ n) (p : ℝ≥0 × ℝ≥0) :
    ∫ q, gmmEnergy q ∂gmmApproxTrainKernel n p = gmmEnergy p := by
  rw [gmmApproxTrainKernel_def]
  exact integral_gmmEnergy_recursiveTrainKernel (by omega) (approxJointMLEst n)
    (measurable_approxJointMLEst n) (gmmEnergy_approxJointMLEst hn) p

private theorem lintegral_ofReal_markovChainLaw_eval_eq {Θ : Type*} [MeasurableSpace Θ]
    (κ : Kernel Θ Θ) [IsMarkovKernel κ] (ν : Measure Θ)
    {f : Θ → ℝ} (hf : Measurable f) (hf_nn : ∀ θ, 0 ≤ f θ)
    (hf_int : ∀ θ, Integrable f (κ θ))
    (hunbiased : ∀ θ, ∫ θ', f θ' ∂κ θ = f θ) (k : ℕ) :
    ∫⁻ θ, ENNReal.ofReal (f θ) ∂((κ ^ k : Kernel Θ Θ) ∘ₘ ν) =
      ∫⁻ θ, ENNReal.ofReal (f θ) ∂ν := by
  have hstep : ∀ θ, ∫⁻ θ', ENNReal.ofReal (f θ') ∂κ θ = ENNReal.ofReal (f θ) := by
    intro θ
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_int θ) (Eventually.of_forall hf_nn),
      hunbiased θ]
  induction k with
  | zero =>
    have h0 : ((κ ^ 0 : Kernel Θ Θ) ∘ₘ ν) = ν := by
      rw [pow_zero, Kernel.one_def, Measure.id_comp]
    rw [h0]
  | succ k ih =>
    have hsucc : ((κ ^ (k + 1) : Kernel Θ Θ) ∘ₘ ν) = κ ∘ₘ ((κ ^ k : Kernel Θ Θ) ∘ₘ ν) := by
      rw [← Measure.markovChainLaw_map_eval, markovChainLaw_map_eval_succ,
        Measure.markovChainLaw_map_eval]
    rw [hsucc, Measure.lintegral_bind κ.aemeasurable hf.ennreal_ofReal.aemeasurable]
    simp_rw [hstep]
    exact ih

private theorem integrable_eval_markovChainLaw_of_unbiased {Θ : Type*} [MeasurableSpace Θ]
    (κ : Kernel Θ Θ) [IsMarkovKernel κ] (ν : Measure Θ)
    {f : Θ → ℝ} (hf : Measurable f) (hf_nn : ∀ θ, 0 ≤ f θ)
    (hf_ν : Integrable f ν) (hf_int : ∀ θ, Integrable f (κ θ))
    (hunbiased : ∀ θ, ∫ θ', f θ' ∂κ θ = f θ) (k : ℕ) :
    Integrable (fun ω : ℕ → Θ ↦ f (ω k)) (markovChainLaw ν κ) := by
  have hmap : (markovChainLaw ν κ).map (fun ω ↦ ω k) = ((κ ^ k : Kernel Θ Θ) ∘ₘ ν) :=
    Measure.markovChainLaw_map_eval ν κ k
  have hν_lt : ∫⁻ θ, ENNReal.ofReal (f θ) ∂ν < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_ν (Eventually.of_forall hf_nn)]
    exact ENNReal.ofReal_lt_top
  have hm : AEStronglyMeasurable (fun ω : ℕ → Θ ↦ f (ω k)) (markovChainLaw ν κ) :=
    (hf.comp (measurable_pi_apply k)).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have henorm : ∀ ω : ℕ → Θ, ‖f (ω k)‖ₑ = ENNReal.ofReal (f (ω k)) := fun ω ↦ by
    rw [Real.eNorm_eq_ofReal (hf_nn (ω k))]
  simp_rw [henorm]
  change ∫⁻ ω, (fun θ ↦ ENNReal.ofReal (f θ)) (ω k) ∂markovChainLaw ν κ < ⊤
  rw [← lintegral_map hf.ennreal_ofReal (measurable_pi_apply k), hmap,
    lintegral_ofReal_markovChainLaw_eval_eq κ ν hf hf_nn hf_int hunbiased k]
  exact hν_lt

private theorem martingale_of_kernel_unbiased_integrable {Θ : Type*} [MeasurableSpace Θ]
    (κ : Kernel Θ Θ) [IsMarkovKernel κ] (ν : Measure Θ) [IsFiniteMeasure ν]
    {f : Θ → ℝ} (hf : Measurable f) (hf_nn : ∀ θ, 0 ≤ f θ)
    (hf_ν : Integrable f ν) (hf_int : ∀ θ, Integrable f (κ θ))
    (hunbiased : ∀ θ, ∫ θ', f θ' ∂κ θ = f θ) :
    MeasureTheory.Martingale (fun k (ω : ℕ → Θ) ↦ f (ω k)) Filtration.piLE
      (markovChainLaw ν κ) := by
  refine martingale_nat ?_ ?_ ?_
  · intro k
    exact hf.stronglyMeasurable.comp_measurable (Filtration.adapted_piLE k)
  · intro k
    exact integrable_eval_markovChainLaw_of_unbiased κ ν hf hf_nn hf_ν hf_int hunbiased k
  · intro k
    let μk : Measure Θ := (κ ^ k : Kernel Θ Θ) ∘ₘ ν
    have hμk_int : Integrable f μk := by
      have hint := integrable_eval_markovChainLaw_of_unbiased κ ν hf hf_nn hf_ν hf_int hunbiased k
      have hmap := Measure.markovChainLaw_map_eval ν κ k
      dsimp only [μk]
      rw [← hmap]
      exact (integrable_map_measure hf.aestronglyMeasurable
        (measurable_pi_apply k).aemeasurable).mpr hint
    have hg_int : Integrable (fun y : ℕ → Θ ↦ f (y 1)) (markovChainLaw μk κ) :=
      integrable_eval_markovChainLaw_of_unbiased κ μk hf hf_nn hμk_int hf_int hunbiased 1
    have hcond := Measure.condExp_shift_iterate_markovChainLaw (ν := ν) (κ := κ) k hg_int
    have hshift : (fun ω : ℕ → Θ ↦ f (((shift Θ)^[k] ω) 1)) = fun ω ↦ f (ω (k + 1)) := by
      ext ω
      rw [shift_iterate_apply, Nat.add_comm 1 k]
    rw [hshift] at hcond
    have hdirac : ∀ θ : Θ, ∫ y, f (y 1) ∂markovChainLaw (Measure.dirac θ) κ = f θ := by
      intro θ
      have hm1 : (markovChainLaw (Measure.dirac θ) κ).map (fun y ↦ y 1) = κ θ := by
        rw [Measure.markovChainLaw_map_eval, pow_one]
        ext s hs
        rw [Measure.bind_apply hs κ.aemeasurable, lintegral_dirac' _ (κ.measurable_coe hs)]
      change ∫ y, f ((fun z : ℕ → Θ ↦ z 1) y) ∂markovChainLaw (Measure.dirac θ) κ = f θ
      rw [← integral_map (measurable_pi_apply 1).aemeasurable
        (by rw [hm1]; exact (hf_int θ).aestronglyMeasurable), hm1, hunbiased θ]
    filter_upwards [hcond] with ω hω
    rw [hω, hdirac]

private theorem ae_tendsto_of_kernel_unbiased_integrable {Θ : Type*} [MeasurableSpace Θ]
    (κ : Kernel Θ Θ) [IsMarkovKernel κ] (ν : Measure Θ) [IsFiniteMeasure ν]
    {f : Θ → ℝ} (hf : Measurable f) (hf_nn : ∀ θ, 0 ≤ f θ)
    (hf_ν : Integrable f ν) (hf_int : ∀ θ, Integrable f (κ θ))
    (hunbiased : ∀ θ, ∫ θ', f θ' ∂κ θ = f θ) :
    ∀ᵐ ω ∂markovChainLaw ν κ, ∃ c, Tendsto (fun k ↦ f (ω k)) atTop (𝓝 c) := by
  have hmart := martingale_of_kernel_unbiased_integrable κ ν hf hf_nn hf_ν hf_int hunbiased
  let P := markovChainLaw ν κ
  have hν_lt : ∫⁻ θ, ENNReal.ofReal (f θ) ∂ν < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_ν (Eventually.of_forall hf_nn)]
    exact ENNReal.ofReal_lt_top
  let R : ℝ≥0 := (∫⁻ θ, ENNReal.ofReal (f θ) ∂ν).toNNReal
  refine hmart.submartingale.exists_ae_tendsto_of_bdd
    (lt_of_le_of_lt (b := (R : ℝ≥0∞)) (iSup_le fun k ↦ ?_) ENNReal.coe_lt_top)
  have hm : AEStronglyMeasurable (fun ω : ℕ → Θ ↦ f (ω k)) P :=
    (hf.comp (measurable_pi_apply k)).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hm]
  have henorm : ∀ ω : ℕ → Θ, ‖f (ω k)‖ₑ = ENNReal.ofReal (f (ω k)) := fun ω ↦ by
    rw [Real.eNorm_eq_ofReal (hf_nn (ω k))]
  simp_rw [henorm]
  have hmap : P.map (fun ω ↦ ω k) = ((κ ^ k : Kernel Θ Θ) ∘ₘ ν) :=
    Measure.markovChainLaw_map_eval ν κ k
  change ∫⁻ ω, (fun θ ↦ ENNReal.ofReal (f θ)) (ω k) ∂P ≤ (R : ℝ≥0∞)
  rw [← lintegral_map hf.ennreal_ofReal (measurable_pi_apply k), hmap,
    lintegral_ofReal_markovChainLaw_eval_eq κ ν hf hf_nn hf_int hunbiased k,
    ENNReal.coe_toNNReal hν_lt.ne]

/-- For any measurable GMM estimator `θHat` satisfying the circle identity
`gmmEnergy (θHat x) = gmmSecondMoment x` (including both exact joint ML solutions and the adaptive
approximate joint ML estimator) and any finite initial measure `ν` with integrable energy, the
process `k ↦ M_k ^ 2 + Σ_k ^ 2` is a martingale relative to `Filtration.piLE`. -/
theorem martingale_gmmEnergy_recursiveTrainChain {n : ℕ} (hn : 1 ≤ n)
    (ν : Measure (ℝ≥0 × ℝ≥0)) [IsFiniteMeasure ν] (hν : Integrable gmmEnergy ν)
    (θHat : (Fin n → ℝ) → ℝ≥0 × ℝ≥0) (hθ : Measurable θHat)
    (hcircle : ∀ x, gmmEnergy (θHat x) = gmmSecondMoment x) :
    MeasureTheory.Martingale (fun k (ω : ℕ → ℝ≥0 × ℝ≥0) ↦ gmmEnergy (ω k)) Filtration.piLE
      (recursiveTrainChain ν n gmmSamplingKernel θHat hθ) := by
  rw [recursiveTrainChain_def]
  refine martingale_of_kernel_unbiased_integrable
    (recursiveTrainKernel n gmmSamplingKernel θHat hθ) ν measurable_gmmEnergy gmmEnergy_nonneg hν
    (fun p ↦ ?_) (integral_gmmEnergy_recursiveTrainKernel hn θHat hθ hcircle)
  rw [recursiveTrainKernel_apply, gmmSamplingKernel_apply]
  refine (integrable_map_measure measurable_gmmEnergy.aestronglyMeasurable hθ.aemeasurable).mpr ?_
  change Integrable (fun x ↦ gmmEnergy (θHat x)) _
  simp_rw [hcircle]
  exact integrable_gmmSecondMoment_pi_symGaussianMixture n (p.1 : ℝ) p.2

/-- Under `gmmApproxTrainChain n ν` (`3 ≤ n`) with integrable initial energy, the energy process
`k ↦ M_k ^ 2 + Σ_k ^ 2` is a martingale relative to `Filtration.piLE`. -/
theorem martingale_gmmEnergy_gmmApproxTrainChain {n : ℕ} (hn : 3 ≤ n)
    (ν : Measure (ℝ≥0 × ℝ≥0)) [IsFiniteMeasure ν] (hν : Integrable gmmEnergy ν) :
    MeasureTheory.Martingale (fun k (ω : ℕ → ℝ≥0 × ℝ≥0) ↦ gmmEnergy (ω k)) Filtration.piLE
      (gmmApproxTrainChain n ν) := by
  rw [gmmApproxTrainChain_def]
  exact martingale_gmmEnergy_recursiveTrainChain (by omega) ν hν (approxJointMLEst n)
    (measurable_approxJointMLEst n) (gmmEnergy_approxJointMLEst hn)

/-- Under `gmmApproxTrainChain n (Measure.dirac (μ₀, σ₀))` (`3 ≤ n`), the parameter energy process
`k ↦ M_k ^ 2 + Σ_k ^ 2` is a martingale. -/
theorem martingale_gmmEnergy_gmmApproxTrainChain_dirac {n : ℕ} (hn : 3 ≤ n) (μ₀ σ₀ : ℝ≥0) :
    MeasureTheory.Martingale (fun k (ω : ℕ → ℝ≥0 × ℝ≥0) ↦ gmmEnergy (ω k)) Filtration.piLE
      (gmmApproxTrainChain n (Measure.dirac (μ₀, σ₀))) :=
  martingale_gmmEnergy_gmmApproxTrainChain hn (Measure.dirac (μ₀, σ₀))
    (integrable_dirac (by simp))

/-- Expected energy `E[M_k ^ 2 + Σ_k ^ 2] = μ₀ ^ 2 + σ₀ ^ 2` is conserved at every round `k` under
`gmmApproxTrainChain n (Measure.dirac (μ₀, σ₀))` (`3 ≤ n`). -/
theorem integral_gmmEnergy_gmmApproxTrainChain_dirac {n : ℕ} (hn : 3 ≤ n)
    (μ₀ σ₀ : ℝ≥0) (k : ℕ) :
    ∫ ω, gmmEnergy (ω k) ∂gmmApproxTrainChain n (Measure.dirac (μ₀, σ₀)) =
      (μ₀ : ℝ) ^ 2 + (σ₀ : ℝ) ^ 2 := by
  have hmart := martingale_gmmEnergy_gmmApproxTrainChain_dirac hn μ₀ σ₀
  have hce := hmart.setIntegral_eq (Nat.zero_le k) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hce
  rw [← hce]
  change ∫ ω, gmmEnergy ((fun z : ℕ → ℝ≥0 × ℝ≥0 ↦ z 0) ω)
    ∂gmmApproxTrainChain n (Measure.dirac (μ₀, σ₀)) = _
  rw [← integral_map (measurable_pi_apply 0).aemeasurable
    measurable_gmmEnergy.aestronglyMeasurable,
    map_eval_zero_gmmApproxTrainChain, integral_dirac, gmmEnergy_apply]

/-- Almost sure sample-path convergence of `M_k ^ 2 + Σ_k ^ 2` to a finite random variable under
`gmmApproxTrainChain n ν` (`3 ≤ n`) whenever `gmmEnergy` is `ν`-integrable. -/
theorem ae_tendsto_gmmEnergy_gmmApproxTrainChain {n : ℕ} (hn : 3 ≤ n)
    (ν : Measure (ℝ≥0 × ℝ≥0)) [IsFiniteMeasure ν] (hν : Integrable gmmEnergy ν) :
    ∀ᵐ ω ∂gmmApproxTrainChain n ν, ∃ c, Tendsto (fun k ↦ gmmEnergy (ω k)) atTop (𝓝 c) := by
  rw [gmmApproxTrainChain_def, recursiveTrainChain_def]
  refine ae_tendsto_of_kernel_unbiased_integrable
    (recursiveTrainKernel n gmmSamplingKernel (approxJointMLEst n) (measurable_approxJointMLEst n))
    ν measurable_gmmEnergy gmmEnergy_nonneg hν (fun p ↦ ?_)
    (integral_gmmEnergy_recursiveTrainKernel (by omega) (approxJointMLEst n)
      (measurable_approxJointMLEst n) (gmmEnergy_approxJointMLEst hn))
  rw [recursiveTrainKernel_apply, gmmSamplingKernel_apply]
  refine (integrable_map_measure measurable_gmmEnergy.aestronglyMeasurable
    (measurable_approxJointMLEst n).aemeasurable).mpr ?_
  change Integrable (fun x ↦ gmmEnergy (approxJointMLEst n x)) _
  simp_rw [gmmEnergy_approxJointMLEst hn]
  exact integrable_gmmSecondMoment_pi_symGaussianMixture n (p.1 : ℝ) p.2

end ChainAndEnergyMartingale

section SymmetryReduction

/-- Folded-normal symmetry identity: under `symGaussianMixture μ σ`, `|X|` has the same law as
`|Y|` for `Y ~ N(μ, σ ^ 2)`. -/
theorem map_abs_symGaussianMixture (μ : ℝ) (σ : ℝ≥0) :
    (symGaussianMixture μ σ).map abs = (gaussianReal μ (σ ^ 2)).map abs := by
  have habs_meas : Measurable (abs : ℝ → ℝ) := continuous_abs.measurable
  have hneg_meas : Measurable (fun y : ℝ ↦ -y) := measurable_neg
  have hneg : (gaussianReal (-μ) (σ ^ 2)).map abs = (gaussianReal μ (σ ^ 2)).map abs := by
    have hcomp : (abs : ℝ → ℝ) = abs ∘ (fun y : ℝ ↦ -y) := by
      ext y
      exact (abs_neg y).symm
    conv_lhs => rw [hcomp]
    rw [← Measure.map_map habs_meas hneg_meas, gaussianReal_map_neg, neg_neg]
  rw [symGaussianMixture_eq_half_add]
  have hlin :
      (((1 / 2 : ℝ≥0∞) • gaussianReal (-μ) (σ ^ 2) +
          (1 / 2 : ℝ≥0∞) • gaussianReal μ (σ ^ 2)).map abs) =
        (1 / 2 : ℝ≥0∞) • (gaussianReal (-μ) (σ ^ 2)).map abs +
          (1 / 2 : ℝ≥0∞) • (gaussianReal μ (σ ^ 2)).map abs := by
    ext s hs
    simp [Measure.map_apply habs_meas hs]
  rw [hlin, hneg, ← add_smul, ENNReal.add_halves, one_smul]

/-- Coordinatewise absolute-value pushforward of `n` i.i.d. draws from `symGaussianMixture μ σ`
coincides with that of `n` i.i.d. draws from `gaussianReal μ (σ ^ 2)`. -/
theorem map_abs_pi_symGaussianMixture (n : ℕ) (μ : ℝ) (σ : ℝ≥0) :
    (Measure.pi fun _ : Fin n ↦ symGaussianMixture μ σ).map (fun x i ↦ |x i|) =
      (Measure.pi fun _ : Fin n ↦ gaussianReal μ (σ ^ 2)).map (fun x i ↦ |x i|) := by
  have habs : Measurable (abs : ℝ → ℝ) := continuous_abs.measurable
  rw [Measure.pi_map_pi (fun _ ↦ habs.aemeasurable),
    Measure.pi_map_pi (fun _ ↦ habs.aemeasurable)]
  simp_rw [map_abs_symGaussianMixture μ σ]

/-- Expectation of `√(approxJointMLVar n x)` under `n` i.i.d. draws from `symGaussianMixture μ σ`
equals its expectation under `n` i.i.d. draws from `gaussianReal μ (σ ^ 2)`. -/
theorem integral_sqrt_approxJointMLVar_symGaussianMixture (n : ℕ) (μ : ℝ) (σ : ℝ≥0) :
    ∫ x, Real.sqrt (approxJointMLVar n x)
        ∂(Measure.pi fun _ : Fin n ↦ symGaussianMixture μ σ) =
      ∫ x, Real.sqrt (approxJointMLVar n x)
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal μ (σ ^ 2)) := by
  let absVec : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ |x i|
  have habsVec : Measurable absVec :=
    measurable_pi_iff.mpr fun i ↦ continuous_abs.measurable.comp (measurable_pi_apply i)
  let g : (Fin n → ℝ) → ℝ := fun x ↦ Real.sqrt (approxJointMLVar n x)
  have hg : Measurable g := Real.continuous_sqrt.measurable.comp (measurable_approxJointMLVar n)
  have hg_abs : ∀ x, g (absVec x) = g x := fun x ↦ by
    dsimp [g, absVec]
    rw [approxJointMLVar_abs]
  calc
    ∫ x, g x ∂(Measure.pi fun _ : Fin n ↦ symGaussianMixture μ σ)
      = ∫ x, g (absVec x) ∂(Measure.pi fun _ : Fin n ↦ symGaussianMixture μ σ) := by
          simp_rw [hg_abs]
    _ = ∫ y, g y ∂((Measure.pi fun _ : Fin n ↦ symGaussianMixture μ σ).map absVec) :=
          (integral_map habsVec.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ y, g y ∂((Measure.pi fun _ : Fin n ↦ gaussianReal μ (σ ^ 2)).map absVec) := by
          rw [map_abs_pi_symGaussianMixture]
    _ = ∫ x, g (absVec x) ∂(Measure.pi fun _ : Fin n ↦ gaussianReal μ (σ ^ 2)) :=
          integral_map habsVec.aemeasurable hg.aestronglyMeasurable
    _ = ∫ x, g x ∂(Measure.pi fun _ : Fin n ↦ gaussianReal μ (σ ^ 2)) := by
          simp_rw [hg_abs]

end SymmetryReduction

section GurlandAndContraction

private def gammaHalfRatioSq (u : ℝ) : ℝ :=
  (Real.Gamma (u + 1 / 2) / Real.Gamma u) ^ 2

private def gurlandBoundFn (u : ℝ) : ℝ :=
  u ^ 2 / (u + 1 / 4)

private theorem gammaHalfRatioSq_pos {u : ℝ} (hu : 0 < u) : 0 < gammaHalfRatioSq u := by
  unfold gammaHalfRatioSq
  have h1 : 0 < Real.Gamma (u + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma u := Real.Gamma_pos_of_pos hu
  positivity

private theorem gurlandBoundFn_pos {u : ℝ} (hu : 0 < u) : 0 < gurlandBoundFn u := by
  unfold gurlandBoundFn
  positivity

private theorem gammaHalfRatioSq_add_one {u : ℝ} (hu : 0 < u) :
    gammaHalfRatioSq (u + 1) = ((u + 1 / 2) ^ 2 / u ^ 2) * gammaHalfRatioSq u := by
  unfold gammaHalfRatioSq
  have h1 : u + 1 + 1 / 2 = (u + 1 / 2) + 1 := by ring
  rw [h1, Real.Gamma_add_one (by linarith), Real.Gamma_add_one hu.ne']
  field_simp

private theorem gammaHalfRatioSq_div_gurland_lt_succ {u : ℝ} (hu : 0 < u) :
    gammaHalfRatioSq u / gurlandBoundFn u <
      gammaHalfRatioSq (u + 1) / gurlandBoundFn (u + 1) := by
  have hR : 0 < gammaHalfRatioSq u := gammaHalfRatioSq_pos hu
  have hg0 : 0 < gurlandBoundFn u := gurlandBoundFn_pos hu
  rw [gammaHalfRatioSq_add_one hu]
  unfold gurlandBoundFn
  have hrat :
      ((u + 1 / 2) ^ 2 / u ^ 2) * gammaHalfRatioSq u / ((u + 1) ^ 2 / (u + 1 + 1 / 4)) =
        gammaHalfRatioSq u / (u ^ 2 / (u + 1 / 4)) *
          (((u + 1 / 2) ^ 2 * (u + 5 / 4)) / ((u + 1) ^ 2 * (u + 1 / 4))) := by
    field_simp
    ring
  rw [hrat]
  have hpoly : (u + 1) ^ 2 * (u + 1 / 4) < (u + 1 / 2) ^ 2 * (u + 5 / 4) := by
    have hdiff : (u + 1 / 2) ^ 2 * (u + 5 / 4) - (u + 1) ^ 2 * (u + 1 / 4) = 1 / 16 := by ring
    linarith
  have hgt1 : 1 < ((u + 1 / 2) ^ 2 * (u + 5 / 4)) / ((u + 1) ^ 2 * (u + 1 / 4)) :=
    (one_lt_div (by positivity)).mpr hpoly
  exact lt_mul_of_one_lt_right (div_pos hR hg0) hgt1

private theorem gammaHalfRatioSq_div_gurland_le_add_nat {u : ℝ} (hu : 0 < u) (N : ℕ) :
    gammaHalfRatioSq u / gurlandBoundFn u ≤
      gammaHalfRatioSq (u + N) / gurlandBoundFn (u + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have huN : 0 < u + (N : ℝ) := by positivity
    have hstep := (gammaHalfRatioSq_div_gurland_lt_succ huN).le
    have hcast : u + ((N + 1 : ℕ) : ℝ) = u + (N : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact ih.trans hstep

private theorem gammaHalfRatioSq_le_self {y : ℝ} (hy : 0 < y) : gammaHalfRatioSq y ≤ y := by
  let k : ℝ := 2 * y
  have hk : 0 < k := by positivity
  let μ := chiSquaredMeasure k
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_chiSquaredMeasure hk.le
  have hint_half : Integrable (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) μ :=
    (integrable_rpow_chiSquaredMeasure_iff hk (1 / 2)).mpr (by linarith)
  have hint_one : Integrable (fun x : ℝ ↦ x) μ := by
    have h1 := (integrable_rpow_chiSquaredMeasure_iff hk 1).mpr (by linarith)
    refine h1.congr ?_
    filter_upwards [ae_nonneg_chiSquaredMeasure k] with x _
    exact Real.rpow_one x
  set c : ℝ := ∫ x : ℝ, x ^ (1 / 2 : ℝ) ∂μ
  have hc_val : c = Real.sqrt 2 * (Real.Gamma (y + 1 / 2) / Real.Gamma y) := by
    dsimp [c, μ, k]
    rw [integral_rpow_chiSquaredMeasure hk (by linarith), ← Real.sqrt_eq_rpow]
    have hy2 : 2 * y / 2 = y := by ring
    rw [hy2, mul_div_assoc]
  have hae_sq : (fun x : ℝ ↦ (x ^ (1 / 2 : ℝ) - c) ^ 2) =ᵐ[μ]
      fun x : ℝ ↦ x - 2 * c * x ^ (1 / 2 : ℝ) + c ^ 2 := by
    filter_upwards [ae_nonneg_chiSquaredMeasure k] with x hx
    calc
      (x ^ (1 / 2 : ℝ) - c) ^ 2
        = (x ^ (1 / 2 : ℝ)) ^ 2 - 2 * c * x ^ (1 / 2 : ℝ) + c ^ 2 := by ring
      _ = x - 2 * c * x ^ (1 / 2 : ℝ) + c ^ 2 := by
            rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hx]
  have hnonneg : 0 ≤ ∫ x : ℝ, (x ^ (1 / 2 : ℝ) - c) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_congr_ae hae_sq] at hnonneg
  have hsub_int : Integrable (fun x : ℝ ↦ x - 2 * c * x ^ (1 / 2 : ℝ)) μ :=
    hint_one.sub (hint_half.const_mul (2 * c))
  rw [integral_add hsub_int (integrable_const (c ^ 2)),
    integral_sub hint_one (hint_half.const_mul (2 * c)),
    integral_const_mul, integral_const] at hnonneg
  have hmean : ∫ x : ℝ, x ∂μ = 2 * y := integral_id_chiSquaredMeasure hk.le
  have hhalf : ∫ x : ℝ, x ^ (1 / 2 : ℝ) ∂μ = c := rfl
  have huniv : μ.real univ = 1 := probReal_univ
  rw [hmean, hhalf, huniv, smul_eq_mul, one_mul] at hnonneg
  have hc_sq : c ^ 2 = 2 * gammaHalfRatioSq y := by
    rw [hc_val, mul_pow, Real.sq_sqrt (by norm_num)]
    rfl
  linarith

private theorem gammaHalfRatioSq_div_gurland_le_one {y : ℝ} (hy : 0 < y) :
    gammaHalfRatioSq y / gurlandBoundFn y ≤ 1 := by
  by_contra hgt
  push Not at hgt
  set ε : ℝ := gammaHalfRatioSq y / gurlandBoundFn y - 1
  have hε : 0 < ε := sub_pos.mpr hgt
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (4 * ε))
  have hyN : 0 < y + (N : ℝ) := by positivity
  have h1 : 1 + ε ≤ gammaHalfRatioSq (y + N) / gurlandBoundFn (y + N) := by
    have hle := gammaHalfRatioSq_div_gurland_le_add_nat hy N
    linarith
  have h2 : gammaHalfRatioSq (y + N) / gurlandBoundFn (y + N) ≤ 1 + 1 / (4 * (y + N)) := by
    have hle := gammaHalfRatioSq_le_self hyN
    have hg : 0 < gurlandBoundFn (y + N) := gurlandBoundFn_pos hyN
    calc
      gammaHalfRatioSq (y + N) / gurlandBoundFn (y + N)
        ≤ (y + N) / gurlandBoundFn (y + N) := div_le_div_of_nonneg_right hle hg.le
      _ = 1 + 1 / (4 * (y + N)) := by
            unfold gurlandBoundFn
            field_simp
  have h3 : 1 / (4 * (y + N)) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hN' : 1 < 4 * ε * (N : ℝ) := by
      have := (div_lt_iff₀ (by positivity : 0 < 4 * ε)).mp hN
      linarith
    nlinarith
  linarith

/-- Gurland's Gamma ratio inequality `Γ((m + 1) / 2) / Γ(m / 2) < m / √(2 m + 1)` for `0 < m`. -/
theorem gamma_half_add_div_lt {m : ℝ} (hm : 0 < m) :
    Real.Gamma ((m + 1) / 2) / Real.Gamma (m / 2) < m / Real.sqrt (2 * m + 1) := by
  let u : ℝ := m / 2
  have hu : 0 < u := by positivity
  have hlt1 : gammaHalfRatioSq u / gurlandBoundFn u < 1 :=
    (gammaHalfRatioSq_div_gurland_lt_succ hu).trans_le
      (gammaHalfRatioSq_div_gurland_le_one (by linarith))
  have hsq_lt : gammaHalfRatioSq u < gurlandBoundFn u :=
    (div_lt_one (gurlandBoundFn_pos hu)).mp hlt1
  have harg : (m + 1) / 2 = u + 1 / 2 := by dsimp [u]; ring
  have hg_eq : gurlandBoundFn u = (m / Real.sqrt (2 * m + 1)) ^ 2 := by
    unfold gurlandBoundFn
    dsimp [u]
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  unfold gammaHalfRatioSq at hsq_lt
  rw [← harg, hg_eq] at hsq_lt
  dsimp [u] at hsq_lt
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt

private theorem integrable_sqrt_div_chiSquaredMeasure {m : ℝ} (hm : 0 < m) :
    Integrable (fun u : ℝ ↦ Real.sqrt (u / m)) (chiSquaredMeasure m) := by
  have hrpow : Integrable (fun u : ℝ ↦ u ^ (1 / 2 : ℝ) / Real.sqrt m) (chiSquaredMeasure m) :=
    ((integrable_rpow_chiSquaredMeasure_iff hm (1 / 2)).mpr (by linarith)).div_const (Real.sqrt m)
  refine hrpow.congr ?_
  filter_upwards [ae_nonneg_chiSquaredMeasure m] with u hu
  rw [Real.sqrt_div hu, ← Real.sqrt_eq_rpow]

/-- Strict exponential upper bound `∫ u, √(u / m) ∂chiSquaredMeasure m < exp(-1 / (4 m + 3))` for
`0 < m`. -/
theorem chiSquared_half_moment_lt_exp {m : ℝ} (hm : 0 < m) :
    ∫ u, Real.sqrt (u / m) ∂chiSquaredMeasure m < Real.exp (-1 / (4 * m + 3)) := by
  have hae : (fun u : ℝ ↦ Real.sqrt (u / m)) =ᵐ[chiSquaredMeasure m]
      fun u : ℝ ↦ u ^ (1 / 2 : ℝ) / Real.sqrt m := by
    filter_upwards [ae_nonneg_chiSquaredMeasure m] with u hu
    rw [Real.sqrt_div hu, ← Real.sqrt_eq_rpow]
  have hval : ∫ u, Real.sqrt (u / m) ∂chiSquaredMeasure m =
      Real.sqrt (2 / m) * (Real.Gamma ((m + 1) / 2) / Real.Gamma (m / 2)) := by
    rw [integral_congr_ae hae, integral_div, integral_rpow_chiSquaredMeasure hm (by linarith),
      ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    have harg : m / 2 + 1 / 2 = (m + 1) / 2 := by ring
    rw [harg]
    ring
  rw [hval]
  have hgur : Real.sqrt (2 / m) * (Real.Gamma ((m + 1) / 2) / Real.Gamma (m / 2)) <
      Real.sqrt (2 / m) * (m / Real.sqrt (2 * m + 1)) :=
    mul_lt_mul_of_pos_left (gamma_half_add_div_lt hm) (Real.sqrt_pos.mpr (by positivity))
  have hsimp : Real.sqrt (2 / m) * (m / Real.sqrt (2 * m + 1)) =
      Real.sqrt (2 * m / (2 * m + 1)) := by
    have hlhs : 0 ≤ Real.sqrt (2 / m) * (m / Real.sqrt (2 * m + 1)) := by positivity
    rw [← Real.sqrt_sq hlhs]
    congr 1
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  rw [hsimp] at hgur
  have hexp : Real.sqrt (2 * m / (2 * m + 1)) < Real.exp (-1 / (4 * m + 3)) := by
    refine (Real.sqrt_lt' (Real.exp_pos _)).mpr ?_
    have hexp_sq : Real.exp (-1 / (4 * m + 3)) ^ 2 = Real.exp (-2 / (4 * m + 3)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hexp_sq]
    have h1 : (4 * m + 1) / (4 * m + 3) ≤ Real.exp (-2 / (4 * m + 3)) := by
      have hlin := Real.add_one_le_exp (-2 / (4 * m + 3))
      have hsub : -2 / (4 * m + 3) + 1 = (4 * m + 1) / (4 * m + 3) := by
        field_simp
        ring
      linarith
    have h2 : 2 * m / (2 * m + 1) < (4 * m + 1) / (4 * m + 3) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact h2.trans_le h1
  exact hgur.trans hexp

/-- Half-moment chi-squared bound `∫ u, √(u / m) ∂chiSquaredMeasure m ≤ exp(-1 / (4 m + 3))` for
`2 ≤ m`. -/
theorem chiSquared_half_moment_le_exp {m : ℝ} (hm : 2 ≤ m) :
    ∫ u, Real.sqrt (u / m) ∂chiSquaredMeasure m ≤ Real.exp (-1 / (4 * m + 3)) :=
  (chiSquared_half_moment_lt_exp (by linarith)).le

/-- Coercion of the second coordinate of `approxJointMLEst n x` equals
`√(approxJointMLVar n x)`. -/
theorem approxJointMLEst_snd_coe (n : ℕ) (x : Fin n → ℝ) :
    ((approxJointMLEst n x).2 : ℝ) = Real.sqrt (approxJointMLVar n x) := by
  rw [approxJointMLEst_apply, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]

/-- Closed-form identity `√(1 + approxJointMLKappa n) = exp(1 / (4 n (4 n - 1)))`. -/
theorem sqrt_one_add_approxJointMLKappa (n : ℕ) :
    Real.sqrt (1 + approxJointMLKappa n) =
      Real.exp (1 / (4 * (n : ℝ) * (4 * (n : ℝ) - 1))) := by
  rw [approxJointMLKappa_apply, add_sub_cancel]
  have hsq : Real.exp (1 / (2 * (n : ℝ) * (4 * (n : ℝ) - 1))) =
      Real.exp (1 / (4 * (n : ℝ) * (4 * (n : ℝ) - 1))) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    rcases eq_or_ne n 0 with rfl | hn0
    · norm_num
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have h4n1 : 0 < 4 * (n : ℝ) - 1 := by linarith
      field_simp
      ring
  rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]

private theorem measure_pi_dirac_const (n : ℕ) (c : ℝ) :
    (Measure.pi fun _ : Fin n ↦ Measure.dirac c) = Measure.dirac (fun _ : Fin n ↦ c) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  classical
  simp only [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_apply,
    Set.mem_univ_pi, Pi.one_apply]
  by_cases h : ∀ i, c ∈ s i
  · simp [h, Measure.dirac_apply' _ (hs _)]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (hi (h' i))]
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [Measure.dirac_apply' _ (hs i), hi])).symm

/-- Integrability of the variance-scale coordinate `q ↦ (q.2 : ℝ)` under one step of
`gmmApproxTrainKernel n` for `3 ≤ n`. -/
theorem integrable_snd_gmmApproxTrainKernel {n : ℕ} (hn : 3 ≤ n) (p : ℝ≥0 × ℝ≥0) :
    Integrable (fun q : ℝ≥0 × ℝ≥0 ↦ (q.2 : ℝ)) (gmmApproxTrainKernel n p) := by
  have henergy : Integrable gmmEnergy (gmmApproxTrainKernel n p) := by
    rw [gmmApproxTrainKernel_apply]
    refine (integrable_map_measure measurable_gmmEnergy.aestronglyMeasurable
      (measurable_approxJointMLEst n).aemeasurable).mpr ?_
    change Integrable (fun x ↦ gmmEnergy (approxJointMLEst n x)) _
    simp_rw [gmmEnergy_approxJointMLEst hn]
    exact integrable_gmmSecondMoment_pi_symGaussianMixture n (p.1 : ℝ) p.2
  have hdom : Integrable (fun q : ℝ≥0 × ℝ≥0 ↦ 1 + gmmEnergy q) (gmmApproxTrainKernel n p) :=
    (integrable_const 1).add henergy
  refine hdom.mono' (by fun_prop) (Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg q.2), gmmEnergy_apply]
  nlinarith [sq_nonneg ((q.2 : ℝ) - 1), sq_nonneg (q.1 : ℝ)]

/-- One-step expectation bound `∫ q, (q.2 : ℝ) ∂gmmApproxTrainKernel n p ≤
√(1 + κ(n)) * p.2 * exp(-1 / (4 n - 1))` for `3 ≤ n`. -/
theorem integral_snd_gmmApproxTrainKernel_le_mul_exp {n : ℕ} (hn : 3 ≤ n) (p : ℝ≥0 × ℝ≥0) :
    ∫ q, (q.2 : ℝ) ∂gmmApproxTrainKernel n p ≤
      Real.sqrt (1 + approxJointMLKappa n) * (p.2 : ℝ) *
        Real.exp (-1 / (4 * (n : ℝ) - 1)) := by
  rcases p with ⟨μ, σ⟩
  rw [gmmApproxTrainKernel_def,
    integral_recursiveTrainKernel n gmmSamplingKernel (approxJointMLEst n)
      (measurable_approxJointMLEst n) (f := fun q : ℝ≥0 × ℝ≥0 ↦ (q.2 : ℝ)) (by fun_prop) (μ, σ)]
  simp only [gmmSamplingKernel_apply, approxJointMLEst_snd_coe]
  rw [integral_sqrt_approxJointMLVar_symGaussianMixture]
  let P := Measure.pi fun _ : Fin n ↦ gaussianReal (μ : ℝ) (σ ^ 2)
  have hκ_pos : 0 ≤ 1 + approxJointMLKappa n := by
    have := approxJointMLKappa_pos (by omega : 1 ≤ n)
    linarith
  let m : ℝ := (n : ℝ) - 1
  have hm2 : 2 ≤ m := by
    dsimp [m]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hm_pos : 0 < m := by linarith
  have hpt : ∀ x : Fin n → ℝ,
      Real.sqrt (approxJointMLVar n x) ≤
        Real.sqrt (1 + approxJointMLKappa n) *
          Real.sqrt (sampleSumSqDev x / m) := fun x ↦ by
    rw [← Real.sqrt_mul hκ_pos]
    refine Real.sqrt_le_sqrt ?_
    calc
      approxJointMLVar n x ≤ (1 + approxJointMLKappa n) * gmmAbsVariance x :=
        approxJointMLVar_le_mul_gmmAbsVariance hn x
      _ ≤ (1 + approxJointMLKappa n) * (sampleSumSqDev x / m) :=
        mul_le_mul_of_nonneg_left
          (gmmAbsVariance_le_sampleSumSqDev_div_sub_one (by omega) x) hκ_pos
  rcases eq_zero_or_pos σ with rfl | hσ
  · have hP : P = Measure.dirac (fun _ : Fin n ↦ (μ : ℝ)) := by
      dsimp [P]
      simp only [zero_pow (by decide : 2 ≠ 0), gaussianReal_zero_var]
      exact measure_pi_dirac_const n (μ : ℝ)
    change ∫ x, Real.sqrt (approxJointMLVar n x) ∂P ≤ _
    rw [hP, integral_dirac, NNReal.coe_zero, mul_zero, zero_mul]
    have hdev0 : sampleSumSqDev (fun _ : Fin n ↦ (μ : ℝ)) = 0 :=
      (sampleSumSqDev_eq_zero_iff_eq _).mpr fun _ _ ↦ rfl
    have hle0 := hpt (fun _ : Fin n ↦ (μ : ℝ))
    rw [hdev0, zero_div, Real.sqrt_zero, mul_zero] at hle0
    exact hle0
  · have hσ_real : 0 < (σ : ℝ) := NNReal.coe_pos.mpr hσ
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    have hv_eq : (⟨(σ : ℝ) ^ 2, sq_nonneg (σ : ℝ)⟩ : ℝ≥0) = σ ^ 2 :=
      Subtype.ext (NNReal.coe_pow σ 2).symm
    have hlaw : HasLaw (fun x : Fin n → ℝ ↦ sampleSumSqDev x / (σ : ℝ) ^ 2)
        (chiSquaredMeasure m) P := by
      have hl := hasLaw_sampleSumSqDev_div_sq_pi_gaussianReal (ι := Fin n) (μ : ℝ) hσ_real
      rw [Fintype.card_fin, hv_eq] at hl
      exact hl
    have hrhs_eq : ∀ x : Fin n → ℝ,
        Real.sqrt (sampleSumSqDev x / m) =
          (σ : ℝ) * Real.sqrt ((sampleSumSqDev x / (σ : ℝ) ^ 2) / m) := fun x ↦ by
      rw [← Real.sqrt_sq hσ_real.le, ← Real.sqrt_mul (sq_nonneg (σ : ℝ))]
      congr 1
      field_simp
      rw [Real.sq_sqrt (sq_nonneg (σ : ℝ))]
    have hchi_int := integrable_sqrt_div_chiSquaredMeasure hm_pos
    have hpull_int : Integrable
        (fun x : Fin n → ℝ ↦ Real.sqrt ((sampleSumSqDev x / (σ : ℝ) ^ 2) / m)) P := by
      have hm_eq := hlaw.map_eq
      change Integrable ((fun u : ℝ ↦ Real.sqrt (u / m)) ∘
        fun x : Fin n → ℝ ↦ sampleSumSqDev x / (σ : ℝ) ^ 2) P
      refine (integrable_map_measure ?_ hlaw.aemeasurable).mp ?_
      · rw [hm_eq]
        exact hchi_int.aestronglyMeasurable
      · rw [hm_eq]
        exact hchi_int
    have hmaj_int : Integrable
        (fun x : Fin n → ℝ ↦ Real.sqrt (1 + approxJointMLKappa n) * (σ : ℝ) *
          Real.sqrt ((sampleSumSqDev x / (σ : ℝ) ^ 2) / m)) P :=
      hpull_int.const_mul (Real.sqrt (1 + approxJointMLKappa n) * (σ : ℝ))
    have hlhs_int : Integrable (fun x : Fin n → ℝ ↦ Real.sqrt (approxJointMLVar n x)) P := by
      refine hmaj_int.mono'
        (Real.continuous_sqrt.measurable.comp (measurable_approxJointMLVar n)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      simpa only [hrhs_eq x, mul_assoc] using hpt x
    have hmono : ∫ x, Real.sqrt (approxJointMLVar n x) ∂P ≤
        ∫ x, Real.sqrt (1 + approxJointMLKappa n) * (σ : ℝ) *
          Real.sqrt ((sampleSumSqDev x / (σ : ℝ) ^ 2) / m) ∂P := by
      refine integral_mono hlhs_int hmaj_int fun x ↦ ?_
      simpa only [hrhs_eq x, mul_assoc] using hpt x
    have hpull_val : ∫ x, Real.sqrt ((sampleSumSqDev x / (σ : ℝ) ^ 2) / m) ∂P =
        ∫ u, Real.sqrt (u / m) ∂chiSquaredMeasure m := by
      change ∫ x, (fun u : ℝ ↦ Real.sqrt (u / m)) (sampleSumSqDev x / (σ : ℝ) ^ 2) ∂P = _
      rw [← hlaw.map_eq, integral_map hlaw.aemeasurable
        (by rw [hlaw.map_eq]; exact hchi_int.aestronglyMeasurable)]
    have hexp_arg : 4 * m + 3 = 4 * (n : ℝ) - 1 := by dsimp [m]; ring
    calc
      ∫ x, Real.sqrt (approxJointMLVar n x) ∂P
        ≤ ∫ x, Real.sqrt (1 + approxJointMLKappa n) * (σ : ℝ) *
            Real.sqrt ((sampleSumSqDev x / (σ : ℝ) ^ 2) / m) ∂P := hmono
      _ = Real.sqrt (1 + approxJointMLKappa n) * (σ : ℝ) *
            ∫ u, Real.sqrt (u / m) ∂chiSquaredMeasure m := by
              rw [integral_const_mul, hpull_val]
      _ ≤ Real.sqrt (1 + approxJointMLKappa n) * (σ : ℝ) *
            Real.exp (-1 / (4 * (n : ℝ) - 1)) := by
              rw [← hexp_arg]
              exact mul_le_mul_of_nonneg_left (chiSquared_half_moment_le_exp hm2) (by positivity)

/-- Sharp one-step contraction `∫ q, (q.2 : ℝ) ∂gmmApproxTrainKernel n p ≤
p.2 * exp(-1 / (4 n))` for `3 ≤ n`. -/
theorem integral_snd_gmmApproxTrainKernel_le {n : ℕ} (hn : 3 ≤ n) (p : ℝ≥0 × ℝ≥0) :
    ∫ q, (q.2 : ℝ) ∂gmmApproxTrainKernel n p ≤
      (p.2 : ℝ) * Real.exp (-1 / (4 * (n : ℝ))) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have h4n1 : 4 * (n : ℝ) - 1 ≠ 0 := by linarith
  calc
    ∫ q, (q.2 : ℝ) ∂gmmApproxTrainKernel n p
      ≤ Real.sqrt (1 + approxJointMLKappa n) * (p.2 : ℝ) *
          Real.exp (-1 / (4 * (n : ℝ) - 1)) :=
            integral_snd_gmmApproxTrainKernel_le_mul_exp hn p
    _ = (p.2 : ℝ) *
          (Real.exp (1 / (4 * (n : ℝ) * (4 * (n : ℝ) - 1))) *
            Real.exp (-1 / (4 * (n : ℝ) - 1))) := by
              rw [sqrt_one_add_approxJointMLKappa]
              ring
    _ = (p.2 : ℝ) * Real.exp (-1 / (4 * (n : ℝ))) := by
          rw [← Real.exp_add]
          congr 2
          field_simp
          ring

end GurlandAndContraction

section CollapseRateAndComplexity

private theorem lintegral_snd_gmmApproxTrainChain_le {n : ℕ} (hn : 3 ≤ n)
    (ν : Measure (ℝ≥0 × ℝ≥0)) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((ω k).2 : ℝ) ∂gmmApproxTrainChain n ν ≤
      ENNReal.ofReal (Real.exp (-(k : ℝ) / (4 * (n : ℝ)))) *
        ∫⁻ p, ENNReal.ofReal (p.2 : ℝ) ∂ν := by
  let κ := gmmApproxTrainKernel n
  let r : ℝ := Real.exp (-1 / (4 * (n : ℝ)))
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hstep : ∀ p : ℝ≥0 × ℝ≥0,
      ∫⁻ q, ENNReal.ofReal (q.2 : ℝ) ∂κ p ≤ ENNReal.ofReal r * ENNReal.ofReal (p.2 : ℝ) := by
    intro p
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_snd_gmmApproxTrainKernel hn p)
      (Eventually.of_forall fun q ↦ NNReal.coe_nonneg q.2), ← ENNReal.ofReal_mul hr_nn]
    exact ENNReal.ofReal_le_ofReal
      (by rw [mul_comm]; exact integral_snd_gmmApproxTrainKernel_le hn p)
  have hmeas_snd : Measurable (fun p : ℝ≥0 × ℝ≥0 ↦ ENNReal.ofReal (p.2 : ℝ)) :=
    (measurable_subtype_coe.comp measurable_snd).ennreal_ofReal
  have hind : ∀ j : ℕ,
      ∫⁻ p, ENNReal.ofReal (p.2 : ℝ) ∂((κ ^ j : Kernel (ℝ≥0 × ℝ≥0) (ℝ≥0 × ℝ≥0)) ∘ₘ ν) ≤
        ENNReal.ofReal r ^ j * ∫⁻ p, ENNReal.ofReal (p.2 : ℝ) ∂ν := by
    intro j
    induction j with
    | zero =>
      have h0 : ((κ ^ 0 : Kernel (ℝ≥0 × ℝ≥0) (ℝ≥0 × ℝ≥0)) ∘ₘ ν) = ν := by
        rw [pow_zero, Kernel.one_def, Measure.id_comp]
      rw [h0, pow_zero, one_mul]
    | succ j ih =>
      have hsucc : ((κ ^ (j + 1) : Kernel (ℝ≥0 × ℝ≥0) (ℝ≥0 × ℝ≥0)) ∘ₘ ν) =
          κ ∘ₘ ((κ ^ j : Kernel (ℝ≥0 × ℝ≥0) (ℝ≥0 × ℝ≥0)) ∘ₘ ν) := by
        rw [← Measure.markovChainLaw_map_eval, markovChainLaw_map_eval_succ,
          Measure.markovChainLaw_map_eval]
      rw [hsucc, Measure.lintegral_bind κ.aemeasurable hmeas_snd.aemeasurable]
      calc
        ∫⁻ p, ∫⁻ q, ENNReal.ofReal (q.2 : ℝ) ∂κ p
            ∂((κ ^ j : Kernel (ℝ≥0 × ℝ≥0) (ℝ≥0 × ℝ≥0)) ∘ₘ ν)
          ≤ ∫⁻ p, ENNReal.ofReal r * ENNReal.ofReal (p.2 : ℝ)
              ∂((κ ^ j : Kernel (ℝ≥0 × ℝ≥0) (ℝ≥0 × ℝ≥0)) ∘ₘ ν) :=
                lintegral_mono hstep
        _ = ENNReal.ofReal r *
              ∫⁻ p, ENNReal.ofReal (p.2 : ℝ)
                ∂((κ ^ j : Kernel (ℝ≥0 × ℝ≥0) (ℝ≥0 × ℝ≥0)) ∘ₘ ν) :=
              lintegral_const_mul _ hmeas_snd
        _ ≤ ENNReal.ofReal r * (ENNReal.ofReal r ^ j * ∫⁻ p, ENNReal.ofReal (p.2 : ℝ) ∂ν) :=
              mul_le_mul_right ih _
        _ = ENNReal.ofReal r ^ (j + 1) * ∫⁻ p, ENNReal.ofReal (p.2 : ℝ) ∂ν := by
              rw [pow_succ', mul_assoc]
  have hpow : ENNReal.ofReal r ^ k = ENNReal.ofReal (Real.exp (-(k : ℝ) / (4 * (n : ℝ)))) := by
    rw [← ENNReal.ofReal_pow hr_nn]
    congr 1
    dsimp [r]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  change ∫⁻ ω, (fun p : ℝ≥0 × ℝ≥0 ↦ ENNReal.ofReal (p.2 : ℝ)) (ω k) ∂gmmApproxTrainChain n ν ≤ _
  rw [← lintegral_map hmeas_snd (measurable_pi_apply k), map_eval_gmmApproxTrainChain, ← hpow]
  exact hind k

/-- Integrability of `Σ_k` under `gmmApproxTrainChain n (Measure.dirac (μ₀, σ₀))` for `3 ≤ n`. -/
theorem integrable_sigma_gmmApproxTrainChain {n : ℕ} (hn : 3 ≤ n)
    (μ₀ σ₀ : ℝ≥0) (k : ℕ) :
    Integrable (fun ω : ℕ → ℝ≥0 × ℝ≥0 ↦ ((ω k).2 : ℝ))
      (gmmApproxTrainChain n (Measure.dirac (μ₀, σ₀))) := by
  have hm : Measurable (fun ω : ℕ → ℝ≥0 × ℝ≥0 ↦ ((ω k).2 : ℝ)) := by fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have henorm : ∀ ω : ℕ → ℝ≥0 × ℝ≥0,
      ‖((ω k).2 : ℝ)‖ₑ = ENNReal.ofReal ((ω k).2 : ℝ) := fun ω ↦ by
    rw [Real.eNorm_eq_ofReal (NNReal.coe_nonneg (ω k).2)]
  simp_rw [henorm]
  refine lt_of_le_of_lt (lintegral_snd_gmmApproxTrainChain_le hn (Measure.dirac (μ₀, σ₀)) k) ?_
  rw [lintegral_dirac]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Multi-step expectation contraction `E[Σ_k] ≤ σ₀ exp(-k / (4 n))` for symmetric GMM recursive
training with sample size `3 ≤ n`. -/
theorem integral_sigma_gmmApproxTrainChain_le {n : ℕ} (hn : 3 ≤ n)
    (μ₀ σ₀ : ℝ≥0) (k : ℕ) :
    ∫ ω, ((ω k).2 : ℝ) ∂gmmApproxTrainChain n (Measure.dirac (μ₀, σ₀)) ≤
      (σ₀ : ℝ) * Real.exp (-(k : ℝ) / (4 * (n : ℝ))) := by
  have hint := integrable_sigma_gmmApproxTrainChain hn μ₀ σ₀ k
  have hle := lintegral_snd_gmmApproxTrainChain_le hn (Measure.dirac (μ₀, σ₀)) k
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω ↦ (ω k).2.2),
    lintegral_dirac, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm _ (σ₀ : ℝ)] at hle
  have hnn : 0 ≤ (σ₀ : ℝ) * Real.exp (-(k : ℝ) / (4 * (n : ℝ))) := by positivity
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ (ω k).2.2),
    ENNReal.toReal_ofReal hnn] at htoReal

/-- Closed-tail exponential probability bound `Pr(Σ_k ≥ ε) ≤ (σ₀ / ε) exp(-k / (4 n))` for
symmetric GMM recursive training with `3 ≤ n` and `0 < ε`. -/
theorem thm_gmm_ge {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (μ₀ σ₀ : ℝ≥0) (k : ℕ) :
    (gmmApproxTrainChain n (Measure.dirac (μ₀, σ₀))).real {ω | ε ≤ ((ω k).2 : ℝ)} ≤
      (σ₀ : ℝ) / ε * Real.exp (-(k : ℝ) / (4 * (n : ℝ))) := by
  let P := gmmApproxTrainChain n (Measure.dirac (μ₀, σ₀))
  have hint := integrable_sigma_gmmApproxTrainChain hn μ₀ σ₀ k
  have hmarkov : ε * P.real {ω | ε ≤ ((ω k).2 : ℝ)} ≤ ∫ ω, ((ω k).2 : ℝ) ∂P :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ (ω k).2.2) hint ε
  have hbound := hmarkov.trans (integral_sigma_gmmApproxTrainChain_le hn μ₀ σ₀ k)
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  linarith

/-- Exponential collapse rate bound `Pr(Σ_k > ε) ≤ (σ₀ / ε) exp(-k / (4 n))` for symmetric GMM
recursive training with the adaptive approximate joint ML estimator and sample size `3 ≤ n`. -/
theorem thm_gmm {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (μ₀ σ₀ : ℝ≥0) (k : ℕ) :
    (gmmApproxTrainChain n (Measure.dirac (μ₀, σ₀))).real {ω | ε < ((ω k).2 : ℝ)} ≤
      (σ₀ : ℝ) / ε * Real.exp (-(k : ℝ) / (4 * (n : ℝ))) := by
  have hsub : {ω : ℕ → ℝ≥0 × ℝ≥0 | ε < ((ω k).2 : ℝ)} ⊆ {ω | ε ≤ ((ω k).2 : ℝ)} :=
    fun _ hω ↦ Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hω))
  exact (measureReal_mono hsub).trans (thm_gmm_ge hn hε μ₀ σ₀ k)

/-- Almost sure collapse `Σ_k → 0` of the component standard deviation parameter under symmetric
GMM recursive training for `3 ≤ n`. -/
theorem collapsesToZeroAE_gmmApproxTrainChain {n : ℕ} (hn : 3 ≤ n) (μ₀ σ₀ : ℝ≥0) :
    CollapsesToZeroAE (gmmApproxTrainChain n (Measure.dirac (μ₀, σ₀)))
      (fun k ω ↦ ((ω k).2 : ℝ)) := by
  let P := gmmApproxTrainChain n (Measure.dirac (μ₀, σ₀))
  let r : ℝ := Real.exp (-1 / (4 * (n : ℝ)))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    dsimp [r]
    rw [Real.exp_lt_one_iff]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hbc : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ((ω k).2 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let s : ℕ → Set (ℕ → ℝ≥0 × ℝ≥0) := fun k ↦ {ω | ε < ((ω k).2 : ℝ)}
    have hprob : ∀ k : ℕ, P (s k) ≤ ENNReal.ofReal ((σ₀ : ℝ) / ε * r ^ k) := by
      intro k
      have hreal := thm_gmm hn hε μ₀ σ₀ k
      have hrk : r ^ k = Real.exp (-(k : ℝ) / (4 * (n : ℝ))) := by
        dsimp [r]
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      have hps : P (s k) = ENNReal.ofReal (P.real (s k)) := by
        rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
      rw [hps]
      exact ENNReal.ofReal_le_ofReal (by rwa [hrk])
    have hsum_real : Summable (fun k : ℕ ↦ (σ₀ : ℝ) / ε * r ^ k) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left ((σ₀ : ℝ) / ε)
    have htsum_lt : (∑' k : ℕ, P (s k)) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hprob) ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_real]
      exact ENNReal.ofReal_lt_top
    filter_upwards [ae_eventually_notMem htsum_lt] with ω hω
    filter_upwards [hω] with k hk
    exact not_lt.mp hk
  rw [collapsesToZeroAE_iff]
  filter_upwards [ae_all_iff.mpr hbc] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hω m)
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg (ω k).2)]
  exact (hK k hk).trans_lt hm

/-- Infinite-range model collapse of `Σ_k` for any infinite parameter range `R ⊆ ℝ` when
`3 ≤ n`. -/
theorem isModelCollapseInfiniteRange_gmmApproxTrainChain {n : ℕ} (hn : 3 ≤ n)
    (μ₀ σ₀ : ℝ≥0) {R : Set ℝ} (hR : R.Infinite) :
    IsModelCollapseInfiniteRange (gmmApproxTrainChain n (Measure.dirac (μ₀, σ₀)))
      (fun k ω ↦ ((ω k).2 : ℝ)) R :=
  isModelCollapseInfiniteRange_of_collapsesToZeroAE hR
    (collapsesToZeroAE_gmmApproxTrainChain hn μ₀ σ₀)

/-- Combining energy martingale convergence of `M_k ^ 2 + Σ_k ^ 2` with almost sure collapse
`Σ_k → 0` yields almost sure convergence of the mean parameter `M_k` along sample paths. -/
theorem ae_tendsto_mean_gmmApproxTrainChain {n : ℕ} (hn : 3 ≤ n) (μ₀ σ₀ : ℝ≥0) :
    ∀ᵐ ω ∂gmmApproxTrainChain n (Measure.dirac (μ₀, σ₀)),
      ∃ m : ℝ, 0 ≤ m ∧ Tendsto (fun k ↦ ((ω k).1 : ℝ)) atTop (𝓝 m) := by
  have henergy := ae_tendsto_gmmEnergy_gmmApproxTrainChain hn (Measure.dirac (μ₀, σ₀))
    (integrable_dirac (by simp))
  have hsig := collapsesToZeroAE_gmmApproxTrainChain hn μ₀ σ₀
  rw [collapsesToZeroAE_iff] at hsig
  filter_upwards [henergy, hsig] with ω ⟨c, hc⟩ hσ
  have hσ_sq : Tendsto (fun k ↦ ((ω k).2 : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa using hσ.pow 2
  have hm_sq : Tendsto (fun k ↦ ((ω k).1 : ℝ) ^ 2) atTop (𝓝 c) := by
    have hsub := hc.sub hσ_sq
    simp only [sub_zero] at hsub
    refine hsub.congr fun k ↦ ?_
    rw [gmmEnergy_apply]
    ring
  have hc_nn : 0 ≤ c := ge_of_tendsto' hm_sq fun k ↦ sq_nonneg _
  refine ⟨Real.sqrt c, Real.sqrt_nonneg c, ?_⟩
  have hsqrt := (Real.continuous_sqrt.tendsto c).comp hm_sq
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (ω k).1.2

/-- Linear-in-`n` sample-round complexity bound: if `3 ≤ n`, `0 < σ₀`, `0 < ε`, `0 < δ`, and
`4 * n * log (σ₀ / (ε * δ)) < k`, then `Pr(Σ_k > ε) < δ`. -/
theorem gmm_collapse_prob_lt_of_gt {n : ℕ} (hn : 3 ≤ n) {μ₀ σ₀ : ℝ≥0} (hσ₀ : 0 < σ₀)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {k : ℕ}
    (hk : 4 * (n : ℝ) * Real.log ((σ₀ : ℝ) / (ε * δ)) < (k : ℝ)) :
    (gmmApproxTrainChain n (Measure.dirac (μ₀, σ₀))).real {ω | ε < ((ω k).2 : ℝ)} < δ := by
  have hσ_pos : 0 < (σ₀ : ℝ) := NNReal.coe_pos.mpr hσ₀
  have h4n_pos : 0 < 4 * (n : ℝ) := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlog_lt : Real.log ((σ₀ : ℝ) / (ε * δ)) < (k : ℝ) / (4 * (n : ℝ)) := by
    rw [lt_div_iff₀ h4n_pos]
    linarith
  have hneg_lt : -(k : ℝ) / (4 * (n : ℝ)) < -Real.log ((σ₀ : ℝ) / (ε * δ)) := by
    rw [neg_div]
    exact neg_lt_neg hlog_lt
  have hexp_lt : Real.exp (-(k : ℝ) / (4 * (n : ℝ))) < ε * δ / (σ₀ : ℝ) := by
    calc
      Real.exp (-(k : ℝ) / (4 * (n : ℝ)))
        < Real.exp (-Real.log ((σ₀ : ℝ) / (ε * δ))) := Real.exp_lt_exp.mpr hneg_lt
      _ = ((σ₀ : ℝ) / (ε * δ))⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = ε * δ / (σ₀ : ℝ) := inv_div _ _
  calc
    (gmmApproxTrainChain n (Measure.dirac (μ₀, σ₀))).real {ω | ε < ((ω k).2 : ℝ)}
      ≤ (σ₀ : ℝ) / ε * Real.exp (-(k : ℝ) / (4 * (n : ℝ))) := thm_gmm hn hε μ₀ σ₀ k
    _ < (σ₀ : ℝ) / ε * (ε * δ / (σ₀ : ℝ)) :=
          mul_lt_mul_of_pos_left hexp_lt (div_pos hσ_pos hε)
    _ = δ := by field_simp

/-- Concrete non-vacuity witness at `n = 10`, `μ₀ = 1`, `σ₀ = 1`, `ε = 1 / 10`, `δ = 1 / 10`,
and `k = 280` confirming joint satisfiability of the collapse rate and sample complexity bounds. -/
theorem gmm_collapse_witness_n10 :
    (gmmApproxTrainChain 10 (Measure.dirac (1, 1))).real
        {ω | (1 / 10 : ℝ) < ((ω 280).2 : ℝ)} < 1 / 10 ∧
      CollapsesToZeroAE (gmmApproxTrainChain 10 (Measure.dirac (1, 1)))
        (fun k ω ↦ ((ω k).2 : ℝ)) := by
  refine ⟨gmm_collapse_prob_lt_of_gt (by decide) (by norm_num) (by norm_num) (by norm_num) ?_,
    collapsesToZeroAE_gmmApproxTrainChain (by decide) 1 1⟩
  have hlog : Real.log ((1 : ℝ) / ((1 / 10 : ℝ) * (1 / 10 : ℝ))) < 7 := by
    have h100 : (1 : ℝ) / ((1 / 10 : ℝ) * (1 / 10 : ℝ)) = 100 := by norm_num
    rw [h100]
    have hexp7 : (100 : ℝ) < Real.exp 7 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have hpow : (2 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) h2 7
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp7
  norm_num at hlog ⊢
  linarith

end CollapseRateAndComplexity

end Papers.arxiv_2412_17646
