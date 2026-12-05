module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Sanz-Alonso, Omar Al-Ghattas, "A
   First Course in Monte Carlo Methods", arXiv:2405.16359 (v1),
   https://arxiv.org/abs/2405.16359. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.Prod
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Integral
import Papers.arxiv_2405_16359.MonteCarloIntegration
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Sequential Monte Carlo and Particle Filters

Formalization of the random probability metric, prediction/analysis/sampling operators, bootstrap
particle filter $L^2$ convergence, and linear-Gaussian optimal particle filter identities on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`TauCeti.Probability.empiricalFiniteMeasure`, `ProbabilityTheory.mahalanobisForm`,
`ProbabilityTheory.Kernel`, `TauCeti.Probability.multivariateGaussian`).

## Main declarations

* `randomProbExpectation`, `randomProbDist`, `randomProbDist_triangle`, `randomProbDist_comap`.
* `predictionOp`, `gaussianDynamicsKernel`, `likelihoodWeight`, `analysisMeasure`, `analysisOp`,
  `weightedEmpiricalMeasure`, `analysisMeasure_empiricalMeasure`, `iidSampleKernel`,
  `samplingLaw`, `empiricalKernel`.
* `HasLikelihoodBounds`, `exists_hasLikelihoodBounds_likelihoodWeight`, `prediction_contraction`,
  `analysis_lipschitz`, `sampling_error_le`.
* `bpfErrorConst`, `bpfSpace`, `trueFilter`, `bpfFilter`, `bpfLaw`,
  `bootstrapParticleFilter_error_succ_le`, `bootstrapParticleFilter_error_step_le`,
  `bootstrapParticleFilter_error_le`.
* `opfInnovationCov`, `opfKalmanGain`, `opfPosteriorCov`, `opfPosteriorMean`,
  `opf_complete_square`, `opf_observation_marginal`, `opf_posterior_eq_analysisMeasure`.

## Source correspondence

Chapter 9 (*Sequential Monte Carlo*, `\label{chap:particlefilters}`, `booksamp.tex`,
`arXiv:2405.16359v1`): `\label{eq:distancerandompdf}`, `\label{eq:kernel}`,
`\label{lemma:prediction}`, `\label{assumption}`, `\label{lemma:analysis}`,
`\label{lemma:sampling}`, `\label{eq:bootstrapsuccinct}`, Theorem "Error of Bootstrap Particle
Filter", and Section 9.3.2 linear-Gaussian optimal particle filter identities.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix RealInnerProductSpace
open MeasureTheory ProbabilityTheory Finset

universe u

namespace Papers.arxiv_2405_16359

/-! ### Random Probability Measures and Distance `d(π, π')` -/

section RandomProbMetric
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- Expectation $\mathbb{E}_\pi[h](\omega) = \int h \, d\pi(\omega)$ of a Markov kernel. -/
def randomProbExpectation (π : Kernel Ω E) (h : E → ℝ) (ω : Ω) : ℝ := ∫ x, h x ∂(π ω)
/-- Evaluation formula for `randomProbExpectation`. -/
@[simp] theorem randomProbExpectation_apply (π : Kernel Ω E) (h : E → ℝ) (ω : Ω) :
    randomProbExpectation π h ω = ∫ x, h x ∂(π ω) := rfl
/-- Deterministic probability measures via `Kernel.const` yield the Bochner integral. -/
@[simp] theorem randomProbExpectation_const (μ : Measure E) (h : E → ℝ) (ω : Ω) :
    randomProbExpectation (Kernel.const Ω μ) h ω = ∫ x, h x ∂μ := rfl
/-- Measurability of $\omega \mapsto \mathbb{E}_\pi[h](\omega)$ for measurable $h$. -/
theorem measurable_randomProbExpectation (π : Kernel Ω E) {h : E → ℝ} (hh : Measurable h) :
    Measurable (randomProbExpectation π h) := hh.stronglyMeasurable.integral_kernel.measurable
/-- Pointwise bound $|\mathbb{E}_\pi[h](\omega)| \le C$ whenever $|h| \le C$. -/
theorem abs_randomProbExpectation_le_of_abs_le (π : Kernel Ω E) [IsMarkovKernel π]
    {h : E → ℝ} {C : ℝ} (hC : 0 ≤ C) (hh : ∀ x, |h x| ≤ C) (ω : Ω) :
    |randomProbExpectation π h ω| ≤ C := by
  by_cases hint : Integrable h (π ω)
  · exact abs_integral_le_integral_abs.trans <|
      (integral_mono hint.abs (integrable_const C) hh).trans_eq (by simp)
  · simp [randomProbExpectation, integral_undef hint, hC]

/-- Random-probability distance
$d(\pi, \pi') = \sup_{|h|_\infty \le 1} \sqrt{\mathbb{E}[(\mathbb{E}_\pi[h] -
\mathbb{E}_{\pi'}[h])^2]}$. -/
def randomProbDist (P : Measure Ω) (π π' : Kernel Ω E) : ℝ :=
  sSup {r : ℝ | ∃ h : E → ℝ, Measurable h ∧ (∀ x, |h x| ≤ 1) ∧
    r = Real.sqrt (∫ ω, (randomProbExpectation π h ω - randomProbExpectation π' h ω) ^ 2 ∂P)}

private lemma abs_sub_rpe_le_two (π π' : Kernel Ω E) [IsMarkovKernel π] [IsMarkovKernel π']
    {h : E → ℝ} (hbd : ∀ x, |h x| ≤ 1) (ω : Ω) :
    |randomProbExpectation π h ω - randomProbExpectation π' h ω| ≤ 2 :=
  (abs_sub _ _).trans <| by
    linarith [abs_randomProbExpectation_le_of_abs_le π zero_le_one hbd ω,
      abs_randomProbExpectation_le_of_abs_le π' zero_le_one hbd ω]

private lemma memLp_sub_rpe (P : Measure Ω) [IsProbabilityMeasure P] (π π' : Kernel Ω E)
    [IsMarkovKernel π] [IsMarkovKernel π'] {h : E → ℝ} (hh : Measurable h)
    (hbd : ∀ x, |h x| ≤ 1) :
    MemLp (fun ω ↦ randomProbExpectation π h ω - randomProbExpectation π' h ω) 2 P :=
  MemLp.of_bound ((measurable_randomProbExpectation π hh).sub
    (measurable_randomProbExpectation π' hh)).aestronglyMeasurable 2
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_sub_rpe_le_two π π' hbd ω)

private lemma randomProbDistSet_nonempty (P : Measure Ω) (π π' : Kernel Ω E) :
    {r : ℝ | ∃ h : E → ℝ, Measurable h ∧ (∀ x, |h x| ≤ 1) ∧
      r = Real.sqrt (∫ ω, (randomProbExpectation π h ω -
        randomProbExpectation π' h ω) ^ 2 ∂P)}.Nonempty :=
  ⟨0, fun _ ↦ 0, measurable_const, fun _ ↦ by norm_num, by simp [randomProbExpectation]⟩

private lemma sqrt_integral_sq_sub_le_two (P : Measure Ω) [IsProbabilityMeasure P]
    (π π' : Kernel Ω E) [IsMarkovKernel π] [IsMarkovKernel π'] {h : E → ℝ}
    (hh : Measurable h) (hbd : ∀ x, |h x| ≤ 1) :
    Real.sqrt (∫ ω, (randomProbExpectation π h ω - randomProbExpectation π' h ω) ^ 2 ∂P) ≤ 2 := by
  have hle : ∫ ω, (randomProbExpectation π h ω - randomProbExpectation π' h ω) ^ 2 ∂P ≤ 4 :=
    (integral_mono (memLp_sub_rpe P π π' hh hbd).integrable_sq (integrable_const 4) fun ω ↦ by
      nlinarith [abs_le.mp (abs_sub_rpe_le_two π π' hbd ω)]).trans_eq (by simp)
  exact (Real.sqrt_le_sqrt hle).trans_eq (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp)

/-- Nonnegativity of `randomProbDist`: $d(\pi, \pi') \ge 0$. -/
theorem randomProbDist_nonneg (P : Measure Ω) (π π' : Kernel Ω E) : 0 ≤ randomProbDist P π π' :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ Real.sqrt_nonneg _
/-- Zero self-distance: $d(\pi, \pi) = 0$. -/
@[simp] theorem randomProbDist_self (P : Measure Ω) (π : Kernel Ω E) :
    randomProbDist P π π = 0 :=
  le_antisymm (csSup_le (randomProbDistSet_nonempty P π π) fun _ ⟨_, _, _, hr⟩ ↦ by simp [hr])
    (randomProbDist_nonneg P π π)
/-- Symmetry: $d(\pi, \pi') = d(\pi', \pi)$. -/
theorem randomProbDist_comm (P : Measure Ω) (π π' : Kernel Ω E) :
    randomProbDist P π π' = randomProbDist P π' π := by
  unfold randomProbDist; congr 1; ext r; simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h, hh, hbd, rfl⟩ <;> exact ⟨h, hh, hbd, by
    congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)⟩

section MetricBounds
variable (P : Measure Ω) [IsProbabilityMeasure P] (π π' : Kernel Ω E)
  [IsMarkovKernel π] [IsMarkovKernel π']
/-- Upper bound $d(\pi, \pi') \le 2$ for Markov kernels on a probability space. -/
theorem randomProbDist_le_two : randomProbDist P π π' ≤ 2 :=
  csSup_le (randomProbDistSet_nonempty P π π')
    fun _ ⟨_, hh, hbd, hr⟩ ↦ hr ▸ sqrt_integral_sq_sub_le_two P π π' hh hbd
/-- Every measurable test function $h$ with $|h| \le 1$ is bounded by `randomProbDist`. -/
theorem sqrt_integral_sq_sub_le_randomProbDist {h : E → ℝ} (hh : Measurable h)
    (hbd : ∀ x, |h x| ≤ 1) :
    Real.sqrt (∫ ω, (randomProbExpectation π h ω - randomProbExpectation π' h ω) ^ 2 ∂P) ≤
      randomProbDist P π π' :=
  le_csSup ⟨2, fun _ ⟨_, hh', hbd', hr⟩ ↦ hr ▸ sqrt_integral_sq_sub_le_two P π π' hh' hbd'⟩
    ⟨h, hh, hbd, rfl⟩
/-- Characterization of upper bounds on `randomProbDist`. -/
theorem randomProbDist_le_iff {c : ℝ} :
    randomProbDist P π π' ≤ c ↔
      ∀ h : E → ℝ, Measurable h → (∀ x, |h x| ≤ 1) →
        Real.sqrt (∫ ω, (randomProbExpectation π h ω - randomProbExpectation π' h ω) ^ 2 ∂P) ≤ c :=
  ⟨fun hle _ hh hbd ↦ (sqrt_integral_sq_sub_le_randomProbDist P π π' hh hbd).trans hle,
   fun hle ↦ csSup_le (randomProbDistSet_nonempty P π π') fun _ ⟨h, hh, hbd, hr⟩ ↦
     hr ▸ hle h hh hbd⟩
end MetricBounds

/-- Triangle inequality for `randomProbDist` via $L^2(P)$ Minkowski inequality. -/
theorem randomProbDist_triangle (P : Measure Ω) [IsProbabilityMeasure P]
    (π₁ π₂ π₃ : Kernel Ω E) [IsMarkovKernel π₁] [IsMarkovKernel π₂] [IsMarkovKernel π₃] :
    randomProbDist P π₁ π₃ ≤ randomProbDist P π₁ π₂ + randomProbDist P π₂ π₃ := by
  rw [randomProbDist_le_iff]; intro h hh hbd
  have hnorm : ∀ {f : Ω → ℝ} (hf : MemLp f 2 P),
      Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) = ‖hf.toLp f‖ := fun {f} hf ↦ by
    rw [show ∫ ω, (f ω) ^ 2 ∂P = ‖hf.toLp f‖ ^ 2 by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (hf.coeFn_toLp.mono fun ω hω ↦ by simp [hω, sq]),
      Real.sqrt_sq (norm_nonneg _)]
  have hu := memLp_sub_rpe P π₁ π₂ hh hbd; have hv := memLp_sub_rpe P π₂ π₃ hh hbd
  rw [show (fun ω ↦ (randomProbExpectation π₁ h ω - randomProbExpectation π₃ h ω) ^ 2) =
      fun ω ↦ (((fun ω ↦ randomProbExpectation π₁ h ω - randomProbExpectation π₂ h ω) +
        fun ω ↦ randomProbExpectation π₂ h ω - randomProbExpectation π₃ h ω) ω) ^ 2 from
      funext fun _ ↦ by simp only [Pi.add_apply]; ring,
    hnorm (hu.add hv), MemLp.toLp_add hu hv]
  exact (norm_add_le _ _).trans <| by
    rw [← hnorm hu, ← hnorm hv]
    exact add_le_add (sqrt_integral_sq_sub_le_randomProbDist P π₁ π₂ hh hbd)
      (sqrt_integral_sq_sub_le_randomProbDist P π₂ π₃ hh hbd)

/-- Invariance of `randomProbDist` under pulling back along a measure-preserving map. -/
theorem randomProbDist_comap {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {P : Measure Ω}
    {f : Ω' → Ω} (hf : MeasurePreserving f P' P) (π π' : Kernel Ω E) :
    randomProbDist P' (π.comap f hf.measurable) (π'.comap f hf.measurable) =
      randomProbDist P π π' := by
  unfold randomProbDist; congr 1; ext r; simp only [Set.mem_ofPred_eq]
  have hint : ∀ {h : E → ℝ}, Measurable h →
      ∫ ω', (randomProbExpectation (π.comap f hf.measurable) h ω' -
        randomProbExpectation (π'.comap f hf.measurable) h ω') ^ 2 ∂P' =
      ∫ ω, (randomProbExpectation π h ω - randomProbExpectation π' h ω) ^ 2 ∂P := fun {h} hh ↦
    (integral_map hf.measurable.aemeasurable (((measurable_randomProbExpectation π hh).sub
      (measurable_randomProbExpectation π' hh)).pow_const 2).aestronglyMeasurable).symm.trans
      (by rw [hf.map_eq]; rfl)
  constructor <;> rintro ⟨h, hh, hbd, rfl⟩ <;> exact ⟨h, hh, hbd, by rw [hint hh]⟩
end RandomProbMetric

/-! ### Prediction, Analysis, and Sampling Operators -/

section Operators
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- Prediction operator $(\mathcal{P}\pi)(\omega) = K \circ_m \pi(\omega)$. -/
def predictionOp (K : Kernel E E) (π : Kernel Ω E) : Kernel Ω E := K ∘ₖ π
/-- `predictionOp` preserves the Markov kernel property. -/
instance isMarkovKernel_predictionOp (K : Kernel E E) (π : Kernel Ω E)
    [IsMarkovKernel K] [IsMarkovKernel π] : IsMarkovKernel (predictionOp K π) :=
  inferInstanceAs (IsMarkovKernel (K ∘ₖ π))
/-- On a deterministic measure `Kernel.const Ω μ`, `predictionOp` applies `K ∘ₘ μ`. -/
@[simp] theorem predictionOp_const (K : Kernel E E) (μ : Measure E) :
    predictionOp K (Kernel.const Ω μ) = Kernel.const Ω (K ∘ₘ μ) := Kernel.comp_const K μ
/-- Adjoint identity $\mathbb{E}_{\mathcal{P}\pi}[h] = \mathbb{E}_\pi[h^\dagger]$. -/
theorem randomProbExpectation_predictionOp (K : Kernel E E) (π : Kernel Ω E)
    [IsMarkovKernel K] [IsMarkovKernel π] {h : E → ℝ} (hh : Measurable h)
    (hbd : ∀ x, |h x| ≤ 1) (ω : Ω) :
    randomProbExpectation (predictionOp K π) h ω =
      randomProbExpectation π (fun x ↦ ∫ y, h y ∂(K x)) ω :=
  Kernel.integral_comp <| Integrable.of_bound hh.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hbd x)

section GaussianModel
variable {d k : ℕ}
/-- Gaussian dynamics kernel $X_{j+1} = a(X_j) + \xi_{j+1}$ with
$\xi_{j+1} \sim \mathcal{N}(0, \Sigma)$. -/
def gaussianDynamicsKernel (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (SigmaMat : Matrix (Fin d) (Fin d) ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun x := multivariateGaussian (a x) SigmaMat
  measurable' := measurable_multivariateGaussian.comp (ha.prodMk measurable_const)
/-- `gaussianDynamicsKernel` is a Markov kernel. -/
instance isMarkovKernel_gaussianDynamicsKernel
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ha : Measurable a)
    (SigmaMat : Matrix (Fin d) (Fin d) ℝ) :
    IsMarkovKernel (gaussianDynamicsKernel a ha SigmaMat) :=
  ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian _ _))⟩
/-- Density presentation of `gaussianDynamicsKernel` for positive-definite $\Sigma$. -/
theorem gaussianDynamicsKernel_eq_withDensity
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ha : Measurable a)
    {SigmaMat : Matrix (Fin d) (Fin d) ℝ} (hSigma : SigmaMat.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianDynamicsKernel a ha SigmaMat x =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF (a x) SigmaMat) :=
  TauCeti.Probability.multivariateGaussian_eq_withDensity hSigma (a x)
private lemma mahalanobisForm_eq_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : mahalanobisForm A v = v.ofLp ⬝ᵥ A⁻¹ *ᵥ v.ofLp := by
  rw [mahalanobisForm_def, EuclideanSpace.inner_eq_star_dotProduct]
  change star (A⁻¹ *ᵥ v.ofLp) ⬝ᵥ v.ofLp = v.ofLp ⬝ᵥ A⁻¹ *ᵥ v.ofLp
  rw [star_trivial, dotProduct_comm]
private lemma mahalanobisForm_nonneg_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ mahalanobisForm A v := by
  rw [mahalanobisForm_eq_matrixQuadForm_inv]
  exact matrixQuadForm_nonneg_of_posSemidef (Matrix.posDef_inv_iff.mpr hA).posSemidef v
/-- Gaussian likelihood weight $w(x) = \exp(-\tfrac{1}{2}|y - b(x)|_\Gamma^2)$. -/
def likelihoodWeight (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (Gamma : Matrix (Fin k) (Fin k) ℝ) (y : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * mahalanobisForm Gamma (y - b x))
/-- Strict positivity of `likelihoodWeight`. -/
theorem likelihoodWeight_pos (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (Gamma : Matrix (Fin k) (Fin k) ℝ) (y : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) : 0 < likelihoodWeight b Gamma y x := Real.exp_pos _
/-- Upper bound `likelihoodWeight b Gamma y x ≤ 1` for positive-definite $\Gamma$. -/
theorem likelihoodWeight_le_one (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    {Gamma : Matrix (Fin k) (Fin k) ℝ} (hGamma : Gamma.PosDef)
    (y : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin d)) :
    likelihoodWeight b Gamma y x ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith [mahalanobisForm_nonneg_of_posDef hGamma (y - b x)])
/-- Measurability of `likelihoodWeight` for measurable $b$. -/
theorem measurable_likelihoodWeight
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)} (hb : Measurable b)
    (Gamma : Matrix (Fin k) (Fin k) ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    Measurable (likelihoodWeight b Gamma y) := by
  have hfn : likelihoodWeight b Gamma y =
      fun x ↦ Real.exp (-(1 / 2 : ℝ) * ⟪y - b x, Gamma⁻¹.toEuclideanLin (y - b x)⟫) :=
    funext fun x ↦ by simp only [likelihoodWeight, mahalanobisForm_def]
  rw [hfn]
  exact (measurable_const.mul (continuous_inner.measurable.comp ((measurable_const.sub hb).prodMk
    (Gamma⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
      (measurable_const.sub hb))))).exp
end GaussianModel

/-- Analysis measure $(\mathcal{A}\mu)(dx) = \frac{w(x)}{\int w \, d\mu}\mu(dx)$. -/
def analysisMeasure (w : E → ℝ) (μ : Measure E) : Measure E :=
  (ENNReal.ofReal (∫ x, w x ∂μ))⁻¹ • μ.withDensity (fun x ↦ ENNReal.ofReal (w x))
/-- Analysis operator $\mathcal{A}$ on random probability measures. -/
def analysisOp (w : E → ℝ) (hw : Measurable w) (π : Kernel Ω E) : Kernel Ω E where
  toFun ω := analysisMeasure w (π ω)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    have h1 := (hw.stronglyMeasurable.integral_kernel (κ := π)).measurable.ennreal_ofReal.inv
    have h2 : Measurable (fun ω ↦ (π ω).withDensity (fun x ↦ ENNReal.ofReal (w x)) s) := by
      rw [show (fun ω ↦ (π ω).withDensity (fun x ↦ ENNReal.ofReal (w x)) s) =
          fun ω ↦ ∫⁻ x, s.indicator (fun y ↦ ENNReal.ofReal (w y)) x ∂(π ω) from
        funext fun ω ↦ by rw [withDensity_apply _ hs, lintegral_indicator hs]]
      exact (hw.ennreal_ofReal.indicator hs).lintegral_kernel
    exact h1.mul h2
/-- Evaluation formula for `analysisOp`. -/
@[simp] theorem analysisOp_apply (w : E → ℝ) (hw : Measurable w) (π : Kernel Ω E) (ω : Ω) :
    analysisOp w hw π ω = analysisMeasure w (π ω) := rfl
/-- `analysisMeasure w μ` is a probability measure under bounds $\kappa \le w \le \kappa^{-1}$. -/
theorem isProbabilityMeasure_analysisMeasure {μ : Measure E} [IsProbabilityMeasure μ]
    {w : E → ℝ} (hw : Measurable w) {κ : ℝ} (hκ : 0 < κ) (hw_bd : ∀ x, κ ≤ w x ∧ w x ≤ κ⁻¹) :
    IsProbabilityMeasure (analysisMeasure w μ) := by
  have hw_pos : ∀ x, 0 < w x := fun x ↦ lt_of_lt_of_le hκ (hw_bd x).1
  have hw_int : Integrable w μ := Integrable.of_bound hw.aestronglyMeasurable κ⁻¹
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hw_pos x)]; exact (hw_bd x).2)
  have hpos : 0 < ∫ x, w x ∂μ := lt_of_lt_of_le hκ <| (by simp : κ = ∫ _x, κ ∂μ).trans_le
    (integral_mono (integrable_const κ) hw_int fun x ↦ (hw_bd x).1)
  refine ⟨?_⟩
  rw [analysisMeasure, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hw_int
      (Filter.Eventually.of_forall fun x ↦ (hw_pos x).le)]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top
/-- `analysisOp w hw π` is a Markov kernel under bounds $\kappa \le w \le \kappa^{-1}$. -/
theorem isMarkovKernel_analysisOp {w : E → ℝ} (hw : Measurable w) (π : Kernel Ω E)
    [IsMarkovKernel π] {κ : ℝ} (hκ : 0 < κ) (hw_bd : ∀ x, κ ≤ w x ∧ w x ≤ κ⁻¹) :
    IsMarkovKernel (analysisOp w hw π) := ⟨fun _ ↦ isProbabilityMeasure_analysisMeasure hw hκ hw_bd⟩
/-- Expectation formula $\int h \, d(\mathcal{A}\mu) = \int h w \, d\mu / \int w \, d\mu$. -/
theorem integral_analysisMeasure {μ : Measure E} {w : E → ℝ} (hw : Measurable w)
    (hw_nonneg : ∀ x, 0 ≤ w x) (h : E → ℝ) :
    ∫ x, h x ∂(analysisMeasure w μ) = (∫ x, h x * w x ∂μ) / (∫ x, w x ∂μ) := by
  rw [analysisMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (integral_nonneg hw_nonneg),
    integral_withDensity_eq_integral_toReal_smul₀ hw.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), smul_eq_mul, div_eq_inv_mul]
  exact congrArg ((∫ x, w x ∂μ)⁻¹ * ·) (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hw_nonneg x), smul_eq_mul, mul_comm]))
/-- Expectation formula for `analysisOp`: $\mathbb{E}_{\mathcal{A}\pi}[h] =
\mathbb{E}_\pi[hw] / \mathbb{E}_\pi[w]$. -/
theorem randomProbExpectation_analysisOp {w : E → ℝ} (hw : Measurable w) (π : Kernel Ω E)
    (hw_nonneg : ∀ x, 0 ≤ w x) (h : E → ℝ) (ω : Ω) :
    randomProbExpectation (analysisOp w hw π) h ω =
      (∫ x, h x * w x ∂(π ω)) / (∫ x, w x ∂(π ω)) := integral_analysisMeasure hw hw_nonneg h

/-- Weighted empirical measure $\sum_{n=1}^N w^{(n)} \delta_{X^{(n)}}$. -/
def weightedEmpiricalMeasure {N : ℕ} (wt : Fin N → ℝ) (x : Fin N → E) : Measure E :=
  ∑ n : Fin N, ENNReal.ofReal (wt n) • Measure.dirac (x n)
/-- Expectation under `weightedEmpiricalMeasure`: $\sum w^{(n)} h(X^{(n)})$. -/
theorem integral_weightedEmpiricalMeasure {N : ℕ} {wt : Fin N → ℝ} (hwt : ∀ n, 0 ≤ wt n)
    (x : Fin N → E) {h : E → ℝ} (hh : Measurable h) :
    ∫ y, h y ∂(weightedEmpiricalMeasure wt x) = ∑ n : Fin N, wt n * h (x n) := by
  rw [weightedEmpiricalMeasure, integral_finsetSum_measure fun n _ ↦
    (integrable_dirac' hh.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hwt n), smul_eq_mul,
      integral_dirac' h (x n) hh.stronglyMeasurable]
/-- Applying `analysisMeasure` to the canonical empirical measure yields a weighted empirical
measure with normalized weights $w(X^{(n)}) / \sum_\ell w(X^{(\ell)})$. -/
theorem analysisMeasure_empiricalMeasure {N : ℕ} (hN : 0 < N) {w : E → ℝ} (hw : Measurable w)
    (hw_pos : ∀ y, 0 < w y) (x : Fin N → E) :
    analysisMeasure w (TauCeti.Probability.empiricalFiniteMeasure x : Measure E) =
      weightedEmpiricalMeasure (fun n ↦ w (x n) / ∑ l : Fin N, w (x l)) x := by
  have hS : 0 < ∑ l : Fin N, w (x l) :=
    Finset.sum_pos (fun l _ ↦ hw_pos (x l)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  ext s hs
  rw [analysisMeasure, smul_apply, smul_eq_mul,
    TauCeti.Probability.integral_empiricalFiniteMeasure hw.stronglyMeasurable,
    Fintype.card_fin, smul_eq_mul, withDensity_apply _ hs, ← lintegral_indicator hs,
    TauCeti.Probability.lintegral_empiricalFiniteMeasure (hw.ennreal_ofReal.indicator hs),
    Fintype.card_fin]
  have hd : ∀ n : Fin N, s.indicator (fun z ↦ ENNReal.ofReal (w z)) (x n) =
      ENNReal.ofReal (w (x n)) * Measure.dirac (x n) s := fun n ↦ by
    rw [Measure.dirac_apply' _ hs]; by_cases hx : x n ∈ s <;> simp [hx]
  simp_rw [hd]
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hN'.le), ENNReal.ofReal_inv_of_pos hN',
    ENNReal.ofReal_natCast, ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr
      (ENNReal.natCast_ne_top N))) (Or.inl (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hN.ne'))),
    inv_inv, ← mul_assoc, mul_right_comm (N : ℝ≥0∞),
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N), one_mul,
    Finset.mul_sum]
  simp only [weightedEmpiricalMeasure, sum_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [← mul_assoc, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hS.le),
      ENNReal.ofReal_inv_of_pos hS]

/-- Lift a random probability measure $\pi$ from $\Omega$ to $\Omega \times \Omega'$. -/
def liftRandomProb {Ω' : Type*} [MeasurableSpace Ω'] (π : Kernel Ω E) : Kernel (Ω × Ω') E :=
  π.comap Prod.fst measurable_fst
/-- Lifting preserves the Markov kernel property. -/
instance isMarkovKernel_liftRandomProb {Ω' : Type*} [MeasurableSpace Ω'] (π : Kernel Ω E)
    [IsMarkovKernel π] : IsMarkovKernel (liftRandomProb (Ω' := Ω') π) :=
  inferInstanceAs (IsMarkovKernel (π.comap Prod.fst measurable_fst))
/-- The $N$-fold i.i.d. sampling kernel $\omega \mapsto \pi(\omega)^{\otimes N}$. -/
def iidSampleKernel (π : Kernel Ω E) : (N : ℕ) → Kernel Ω (Fin N → E)
  | 0 => Kernel.deterministic (fun _ ↦ Fin.elim0) measurable_const
  | N + 1 => (π ×ₖ iidSampleKernel π N).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ E) 0).symm
/-- `iidSampleKernel π N` is a Markov kernel whenever `π` is. -/
instance isMarkovKernel_iidSampleKernel (π : Kernel Ω E) [IsMarkovKernel π] :
    (N : ℕ) → IsMarkovKernel (iidSampleKernel π N)
  | 0 => inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ measurable_const))
  | N + 1 => by
    have := isMarkovKernel_iidSampleKernel π N
    exact Kernel.IsMarkovKernel.map (π ×ₖ iidSampleKernel π N)
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ E) 0).symm.measurable
/-- At every $\omega \in \Omega$, `iidSampleKernel π N ω` equals `Measure.pi (fun _ ↦ π ω)`. -/
theorem iidSampleKernel_apply (π : Kernel Ω E) [IsMarkovKernel π] :
    ∀ (N : ℕ) (ω : Ω), iidSampleKernel π N ω = Measure.pi (fun _ : Fin N ↦ π ω)
  | 0, ω => (Measure.pi_of_empty (fun _ : Fin 0 ↦ π ω) Fin.elim0).symm
  | N + 1, ω => by
    have := isMarkovKernel_iidSampleKernel π N
    simp only [iidSampleKernel, Kernel.map_apply _
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ E) 0).symm.measurable,
      Kernel.prod_apply, iidSampleKernel_apply π N ω]
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ π ω) 0).symm.map_eq
/-- Joint sampling law $P \otimes \pi^{\otimes N}$ on $\Omega \times E^N$. -/
def samplingLaw (P : Measure Ω) (π : Kernel Ω E) (N : ℕ) : Measure (Ω × (Fin N → E)) :=
  P ⊗ₘ iidSampleKernel π N
/-- `samplingLaw P π N` is a probability measure. -/
instance isProbabilityMeasure_samplingLaw (P : Measure Ω) [IsProbabilityMeasure P]
    (π : Kernel Ω E) [IsMarkovKernel π] (N : ℕ) : IsProbabilityMeasure (samplingLaw P π N) :=
  inferInstanceAs (IsProbabilityMeasure (P ⊗ₘ iidSampleKernel π N))
/-- The first marginal of `samplingLaw P π N` is $P$. -/
theorem measurePreserving_fst_samplingLaw (P : Measure Ω) [IsProbabilityMeasure P]
    (π : Kernel Ω E) [IsMarkovKernel π] (N : ℕ) :
    MeasurePreserving Prod.fst (samplingLaw P π N) P :=
  ⟨measurable_fst, Measure.fst_compProd P (iidSampleKernel π N)⟩
end Operators

section EmpiricalKernelSection
variable (Ω : Type*) [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
/-- Empirical sampling kernel $\mathcal{S}^N$ on $\Omega \times E^N$. -/
def empiricalKernel (N : ℕ) : Kernel (Ω × (Fin N → E)) E where
  toFun p := (TauCeti.Probability.empiricalFiniteMeasure p.2 : Measure E)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    rw [show (fun p : Ω × (Fin N → E) ↦
          (TauCeti.Probability.empiricalFiniteMeasure p.2 : Measure E) s) =
        fun p ↦ (N : ℝ≥0∞)⁻¹ * ∑ n : Fin N, s.indicator (1 : E → ℝ≥0∞) (p.2 n) from
      funext fun p ↦ by
        rw [TauCeti.Probability.empiricalFiniteMeasure_apply hs, Fintype.card_fin]]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun n _ ↦
      (measurable_const.indicator hs).comp ((measurable_pi_apply n).comp measurable_snd))
/-- `empiricalKernel Ω N` is a Markov kernel whenever $N > 0$. -/
theorem isMarkovKernel_empiricalKernel {N : ℕ} (hN : 0 < N) :
    IsMarkovKernel (empiricalKernel (E := E) Ω N) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact ⟨fun p ↦ TauCeti.Probability.isProbabilityMeasure_empiricalFiniteMeasure p.2⟩
end EmpiricalKernelSection

/-! ### Bounds for Prediction, Analysis, and Sampling -/

section OperatorBounds
/-- Uniform two-sided likelihood bounds $\kappa \le w_j(x) \le \kappa^{-1}$ for $\kappa \in (0,1)$
across time steps $j < J$. -/
def HasLikelihoodBounds {E : Type*} {J : ℕ} (κ : ℝ) (w : Fin J → E → ℝ) : Prop :=
  0 < κ ∧ κ < 1 ∧ ∀ j x, κ ≤ w j x ∧ w j x ≤ κ⁻¹
/-- Instantiation of `HasLikelihoodBounds` for Gaussian likelihoods with bounded residuals. -/
theorem exists_hasLikelihoodBounds_likelihoodWeight {d k J : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    {Gamma : Matrix (Fin k) (Fin k) ℝ} (hGamma : Gamma.PosDef)
    (y : Fin J → EuclideanSpace ℝ (Fin k)) {R : ℝ} (hR : ∀ j x, ‖y j - b x‖ ≤ R) :
    ∃ κ : ℝ, HasLikelihoodBounds κ (fun j ↦ likelihoodWeight b Gamma (y j)) := by
  let L : ℝ := ‖Gamma⁻¹.toEuclideanLin.toContinuousLinearMap‖
  let M : ℝ := (1 / 2 : ℝ) * L * (max R 0) ^ 2 + 1
  have hL : 0 ≤ L := norm_nonneg _; have hM : 0 < M := by positivity
  refine ⟨Real.exp (-M), Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith), fun j x ↦ ?_⟩
  have hq : mahalanobisForm Gamma (y j - b x) ≤ L * (max R 0) ^ 2 := by
    rw [mahalanobisForm_def]
    exact (real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans <|
      (by ring : ‖y j - b x‖ * (L * ‖y j - b x‖) = L * ‖y j - b x‖ ^ 2).trans_le <|
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ((hR j x).trans (le_max_left R 0)) 2) hL
  exact ⟨Real.exp_le_exp.mpr (by dsimp only [M]; linarith),
    (likelihoodWeight_le_one b hGamma (y j) x).trans
      (by rw [← Real.exp_neg, neg_neg]; exact Real.one_le_exp hM.le)⟩

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- Contraction of the prediction operator in `randomProbDist`:
$d(\mathcal{P}\pi, \mathcal{P}\pi') \le d(\pi, \pi')$. -/
theorem prediction_contraction (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Kernel E E) [IsMarkovKernel K] (π π' : Kernel Ω E) [IsMarkovKernel π]
    [IsMarkovKernel π'] :
    randomProbDist P (predictionOp K π) (predictionOp K π') ≤ randomProbDist P π π' := by
  rw [randomProbDist_le_iff]; intro h hh hbd
  rw [show (fun ω ↦ (randomProbExpectation (predictionOp K π) h ω -
      randomProbExpectation (predictionOp K π') h ω) ^ 2) =
      fun ω ↦ (randomProbExpectation π (fun x ↦ ∫ y, h y ∂(K x)) ω -
        randomProbExpectation π' (fun x ↦ ∫ y, h y ∂(K x)) ω) ^ 2 from
    funext fun ω ↦ by rw [randomProbExpectation_predictionOp K π hh hbd ω,
      randomProbExpectation_predictionOp K π' hh hbd ω]]
  exact sqrt_integral_sq_sub_le_randomProbDist P π π'
    hh.stronglyMeasurable.integral_kernel.measurable
    fun x ↦ abs_randomProbExpectation_le_of_abs_le K zero_le_one hbd x

/-- Lipschitz stability of the analysis operator: under $\kappa \le w(x) \le \kappa^{-1}$ with
$\kappa > 0$, $d(\mathcal{A}\pi, \mathcal{A}\pi') \le \frac{2}{\kappa^2} d(\pi, \pi')$. -/
theorem analysis_lipschitz (P : Measure Ω) [IsProbabilityMeasure P]
    (π π' : Kernel Ω E) [IsMarkovKernel π] [IsMarkovKernel π']
    {w : E → ℝ} (hw : Measurable w) {κ : ℝ} (hκ_pos : 0 < κ)
    (hw_bd : ∀ x, κ ≤ w x ∧ w x ≤ κ⁻¹) :
    randomProbDist P (analysisOp w hw π) (analysisOp w hw π') ≤
      (2 / κ ^ 2) * randomProbDist P π π' := by
  have := isMarkovKernel_analysisOp hw π hκ_pos hw_bd
  have := isMarkovKernel_analysisOp hw π' hκ_pos hw_bd
  have hw_pos : ∀ x, 0 < w x := fun x ↦ lt_of_lt_of_le hκ_pos (hw_bd x).1
  have hκ_ne : κ ≠ 0 := hκ_pos.ne'
  rw [randomProbDist_le_iff]; intro h hh hbd
  let kw : E → ℝ := fun x ↦ κ * w x; let hkw : E → ℝ := fun x ↦ h x * (κ * w x)
  have hkw_m : Measurable kw := measurable_const.mul hw
  have hhkw_m : Measurable hkw := hh.mul hkw_m
  have hkw_bd : ∀ x, |kw x| ≤ 1 := fun x ↦ by
    rw [abs_of_pos (mul_pos hκ_pos (hw_pos x))]
    exact (mul_le_mul_of_nonneg_left (hw_bd x).2 hκ_pos.le).trans_eq (mul_inv_cancel₀ hκ_ne)
  have hhkw_bd : ∀ x, |hkw x| ≤ 1 := fun x ↦ by
    rw [abs_mul]; exact (mul_le_mul (hbd x) (hkw_bd x) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hEw : ∀ (ρ : Kernel Ω E) [IsMarkovKernel ρ] (ω : Ω), κ ≤ ∫ x, w x ∂(ρ ω) := fun ρ _ ω ↦
    (by simp : κ = ∫ _x, κ ∂(ρ ω)).trans_le (integral_mono (integrable_const κ)
      (Integrable.of_bound hw.aestronglyMeasurable κ⁻¹ (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hw_pos x)]; exact (hw_bd x).2)) fun x ↦ (hw_bd x).1)
  let f := randomProbExpectation (analysisOp w hw π) h
  let f' := randomProbExpectation (analysisOp w hw π') h
  have hpt : ∀ ω, (f ω - f' ω) ^ 2 ≤ (2 / κ ^ 4) *
      ((randomProbExpectation π hkw ω - randomProbExpectation π' hkw ω) ^ 2 +
        (randomProbExpectation π kw ω - randomProbExpectation π' kw ω) ^ 2) := fun ω ↦ by
    have hE := hEw π ω; have hEp : 0 < ∫ x, w x ∂(π ω) := lt_of_lt_of_le hκ_pos hE
    have hEp' : 0 < ∫ x, w x ∂(π' ω) := lt_of_lt_of_le hκ_pos (hEw π' ω)
    set A := randomProbExpectation π hkw ω - randomProbExpectation π' hkw ω
    set B := randomProbExpectation π kw ω - randomProbExpectation π' kw ω
    have hsp : f ω - f' ω = (1 / κ) * (A / (∫ x, w x ∂(π ω)) +
        f' ω * (-B / (∫ x, w x ∂(π ω)))) := by
      have h1 : ∀ ρ : Kernel Ω E, randomProbExpectation ρ kw ω = κ * ∫ x, w x ∂(ρ ω) :=
        fun ρ ↦ by simp only [randomProbExpectation, kw, integral_const_mul]
      have h2 : ∀ ρ : Kernel Ω E,
          randomProbExpectation ρ hkw ω = κ * ∫ x, h x * w x ∂(ρ ω) := fun ρ ↦ by
        rw [randomProbExpectation, show hkw = fun x ↦ κ * (h x * w x) from
          funext fun _ ↦ by simp only [hkw]; ring, integral_const_mul]
      simp only [f, f', A, B, h1, h2, randomProbExpectation_analysisOp hw _ (fun x ↦ (hw_pos x).le)]
      field_simp [hκ_ne, hEp.ne', hEp'.ne']; ring
    have habs : |f ω - f' ω| ≤ (1 / κ ^ 2) * (|A| + |B|) := by
      rw [hsp, abs_mul, abs_of_pos (one_div_pos.mpr hκ_pos)]
      have h1 : |A / ∫ x, w x ∂(π ω)| ≤ |A| / κ := by
        rw [abs_div, abs_of_pos hEp]; exact div_le_div_of_nonneg_left (abs_nonneg A) hκ_pos hE
      have h2 : |f' ω * (-B / ∫ x, w x ∂(π ω))| ≤ |B| / κ := by
        rw [abs_mul, abs_div, abs_neg, abs_of_pos hEp]
        exact (mul_le_mul (abs_randomProbExpectation_le_of_abs_le (analysisOp w hw π')
          zero_le_one hbd ω) (div_le_div_of_nonneg_left (abs_nonneg B) hκ_pos hE)
          (div_nonneg (abs_nonneg B) hEp.le) zero_le_one).trans_eq (one_mul _)
      exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2))
        (one_div_nonneg.mpr hκ_pos.le)).trans_eq (by field_simp [hκ_ne])
    have hsq1 : (f ω - f' ω) ^ 2 ≤ (1 / κ ^ 4) * (|A| + |B|) ^ 2 := by
      rw [← sq_abs (f ω - f' ω)]
      exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by rw [mul_pow]; field_simp [hκ_ne])
    have hsq2 : (|A| + |B|) ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) := by
      nlinarith [sq_nonneg (|A| - |B|), sq_abs A, sq_abs B]
    exact hsq1.trans <| (mul_le_mul_of_nonneg_left hsq2 (by positivity)).trans_eq (by ring)
  have hsq_d : ∀ {g : E → ℝ}, Measurable g → (∀ x, |g x| ≤ 1) →
      ∫ ω, (randomProbExpectation π g ω - randomProbExpectation π' g ω) ^ 2 ∂P ≤
        randomProbDist P π π' ^ 2 := fun hg hgb ↦ by
    rw [← Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (sqrt_integral_sq_sub_le_randomProbDist P π π' hg hgb) 2
  have ihkw := (memLp_sub_rpe P π π' hhkw_m hhkw_bd).integrable_sq
  have ikw := (memLp_sub_rpe P π π' hkw_m hkw_bd).integrable_sq
  have hint : ∫ ω, (f ω - f' ω) ^ 2 ∂P ≤ ((2 / κ ^ 2) * randomProbDist P π π') ^ 2 := by
    refine (integral_mono (memLp_sub_rpe P (analysisOp w hw π) (analysisOp w hw π')
      hh hbd).integrable_sq ((ihkw.add ikw).const_mul (2 / κ ^ 4)) hpt).trans ?_
    rw [integral_const_mul, integral_add' ihkw ikw]
    exact (mul_le_mul_of_nonneg_left (add_le_add (hsq_d hhkw_m hhkw_bd) (hsq_d hkw_m hkw_bd))
      (by positivity)).trans_eq (by field_simp [hκ_ne]; ring)
  exact (Real.sqrt_le_sqrt hint).trans_eq
    (Real.sqrt_sq (mul_nonneg (by positivity) (randomProbDist_nonneg P π π')))

/-- Monte Carlo sampling error bound in `randomProbDist`:
$d(\pi, \mathcal{S}^N \pi) \le 1 / \sqrt{N}$. -/
theorem sampling_error_le (P : Measure Ω) [IsProbabilityMeasure P]
    (π : Kernel Ω E) [IsMarkovKernel π] {N : ℕ} (hN : 0 < N) :
    randomProbDist (samplingLaw P π N) (liftRandomProb (Ω' := Fin N → E) π)
      (empiricalKernel Ω N) ≤ 1 / Real.sqrt N := by
  have := isMarkovKernel_empiricalKernel (E := E) Ω hN
  rw [randomProbDist_le_iff]; intro h hh hbd
  let F : Ω × (Fin N → E) → ℝ := fun p ↦
    (randomProbExpectation (liftRandomProb (Ω' := Fin N → E) π) h p -
      randomProbExpectation (empiricalKernel Ω N) h p) ^ 2
  have hF : Integrable F (samplingLaw P π N) := (memLp_sub_rpe (samplingLaw P π N)
    (liftRandomProb (Ω' := Fin N → E) π) (empiricalKernel Ω N) hh hbd).integrable_sq
  have hinner : ∀ ω, ∫ x, F (ω, x) ∂(iidSampleKernel π N ω) ≤ 1 / (N : ℝ) := fun ω ↦ by
    rw [iidSampleKernel_apply π N ω,
      show (fun x : Fin N → E ↦ F (ω, x)) = fun x ↦
        (classicalMCEstimator (fun n (y : Fin N → E) ↦ y n) h x - targetIntegral (π ω) h) ^ 2 from
        funext fun x ↦ by
          change (∫ y, h y ∂(π ω) -
            ∫ y, h y ∂(TauCeti.Probability.empiricalFiniteMeasure x : Measure E)) ^ 2 = _
          rw [TauCeti.Probability.integral_empiricalFiniteMeasure hh.stronglyMeasurable,
            Fintype.card_fin, smul_eq_mul, classicalMCEstimator_apply, targetIntegral_def]; ring]
    have hInd : iIndepFun (fun (n : Fin N) (y : Fin N → E) ↦ y n)
        (Measure.pi fun _ : Fin N ↦ π ω) :=
      iIndepFun_pi (X := fun _ : Fin N ↦ (id : E → E)) fun _ ↦ aemeasurable_id
    have hLaw : ∀ n : Fin N, HasLaw (fun y : Fin N → E ↦ y n) (π ω)
        (Measure.pi fun _ : Fin N ↦ π ω) := fun n ↦
      ⟨(measurable_pi_apply n).aemeasurable, (measurePreserving_eval (fun _ ↦ π ω) n).map_eq⟩
    have hlp : MemLp h 2 (π ω) := MemLp.of_bound hh.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hbd x)
    rw [classicalMC_mse hN hInd hLaw hlp]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    rw [variance_eq_sub hlp]
    have hsq : ∫ x, (h x) ^ 2 ∂(π ω) ≤ 1 :=
      (integral_mono hlp.integrable_sq (integrable_const 1) fun x ↦ by
        rw [← sq_abs]; nlinarith [hbd x, abs_nonneg (h x)]).trans_eq (by simp)
    have : ∫ x, (h ^ 2) x ∂(π ω) = ∫ x, (h x) ^ 2 ∂(π ω) := rfl
    linarith [sq_nonneg (∫ x, h x ∂(π ω))]
  have hint : ∫ p, F p ∂(samplingLaw P π N) ≤ 1 / (N : ℝ) := by
    rw [samplingLaw, Measure.integral_compProd hF]
    exact (integral_mono hF.integral_compProd (integrable_const _) hinner).trans_eq (by simp)
  exact (Real.sqrt_le_sqrt hint).trans_eq (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one])
end OperatorBounds

/-! ### Error of the Bootstrap Particle Filter -/

section BootstrapParticleFilter
/-- Explicit error constant $\lambda (\lambda^J - 1) / (\lambda - 1)$ for $\lambda = 2/\kappa^2$. -/
def bpfErrorConst (J : ℕ) (κ : ℝ) : ℝ := let lam := 2 / κ ^ 2; lam * (lam ^ J - 1) / (lam - 1)
/-- Sample space $\Omega_j$ for $j$ steps of the $N$-particle bootstrap particle filter. -/
abbrev bpfSpace (E : Type u) (N : ℕ) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | j + 1 => bpfSpace E N j × (Fin N → E)
/-- Canonical product measurable space structure on `bpfSpace E N j`. -/
instance instMeasurableSpaceBpfSpace (E : Type u) [MeasurableSpace E] (N : ℕ) :
    (j : ℕ) → MeasurableSpace (bpfSpace E N j)
  | 0 => inferInstanceAs (MeasurableSpace PUnit.{u + 1})
  | j + 1 => @Prod.instMeasurableSpace _ _ (instMeasurableSpaceBpfSpace E N j) MeasurableSpace.pi

variable {E : Type u} [MeasurableSpace E]
/-- True filtering distribution $f_j$ defined recursively by
$f_{j+1} = \mathcal{A}_j \mathcal{P} f_j$. -/
def trueFilter (f₀ : Measure E) (K : Kernel E E) {J : ℕ} (w : Fin J → E → ℝ) :
    (j : ℕ) → j ≤ J → Measure E
  | 0, _ => f₀
  | j + 1, hj => analysisMeasure (w ⟨j, hj⟩) (K ∘ₘ trueFilter f₀ K w j (Nat.le_of_succ_le hj))
/-- Bootstrap particle filter $f_j^N$ defined recursively by
$f_{j+1}^N = \mathcal{A}_j \mathcal{S}^N \mathcal{P} f_j^N$. -/
def bpfFilter (f₀ : Measure E) {J : ℕ} (w : Fin J → E → ℝ) (hw : ∀ j, Measurable (w j)) (N : ℕ) :
    (j : ℕ) → j ≤ J → Kernel (bpfSpace E N j) E
  | 0, _ => Kernel.const PUnit.{u + 1} f₀
  | j + 1, hj => analysisOp (w ⟨j, hj⟩) (hw ⟨j, hj⟩) (empiricalKernel (bpfSpace E N j) N)
/-- Joint sampling law $P_j$ on `bpfSpace E N j` drawing $N$ i.i.d. particles from
$\mathcal{P} f_j^N$ at step $j + 1$. -/
def bpfLaw (f₀ : Measure E) (K : Kernel E E) {J : ℕ} (w : Fin J → E → ℝ)
    (hw : ∀ j, Measurable (w j)) (N : ℕ) : (j : ℕ) → j ≤ J → Measure (bpfSpace E N j)
  | 0, _ => Measure.dirac PUnit.unit
  | j + 1, hj => samplingLaw (bpfLaw f₀ K w hw N j (Nat.le_of_succ_le hj))
      (predictionOp K (bpfFilter f₀ w hw N j (Nat.le_of_succ_le hj))) N

section BpfConvergence
variable (f₀ : Measure E) [IsProbabilityMeasure f₀] (K : Kernel E E) [IsMarkovKernel K]
  {J : ℕ} {w : Fin J → E → ℝ} {κ : ℝ}

/-- `trueFilter` is a probability measure at every step $j \le J$. -/
theorem isProbabilityMeasure_trueFilter (hw : ∀ j, Measurable (w j))
    (hκ : HasLikelihoodBounds κ w) :
    ∀ (j : ℕ) (hj : j ≤ J), IsProbabilityMeasure (trueFilter f₀ K w j hj)
  | 0, _ => inferInstanceAs (IsProbabilityMeasure f₀)
  | j + 1, hj => by
    have := isProbabilityMeasure_trueFilter hw hκ j (Nat.le_of_succ_le hj)
    exact isProbabilityMeasure_analysisMeasure (hw ⟨j, hj⟩) hκ.1 (hκ.2.2 ⟨j, hj⟩)

variable (hw : ∀ j, Measurable (w j))
/-- `bpfFilter` is a Markov kernel at every step $j \le J$. -/
theorem isMarkovKernel_bpfFilter {N : ℕ} (hN : 0 < N) (hκ : HasLikelihoodBounds κ w) :
    ∀ (j : ℕ) (hj : j ≤ J), IsMarkovKernel (bpfFilter f₀ w hw N j hj)
  | 0, _ => inferInstanceAs (IsMarkovKernel (Kernel.const PUnit.{u + 1} f₀))
  | j + 1, hj => by
    have := isMarkovKernel_empiricalKernel (E := E) (bpfSpace E N j) hN
    exact isMarkovKernel_analysisOp (hw ⟨j, hj⟩) _ hκ.1 (hκ.2.2 ⟨j, hj⟩)
/-- `bpfLaw` is a probability measure at every step $j \le J$. -/
theorem isProbabilityMeasure_bpfLaw {N : ℕ} (hN : 0 < N) (hκ : HasLikelihoodBounds κ w) :
    ∀ (j : ℕ) (hj : j ≤ J), IsProbabilityMeasure (bpfLaw f₀ K w hw N j hj)
  | 0, _ => inferInstanceAs (IsProbabilityMeasure (Measure.dirac PUnit.unit))
  | j + 1, hj => by
    have := isProbabilityMeasure_bpfLaw hN hκ j (Nat.le_of_succ_le hj)
    have := isMarkovKernel_bpfFilter f₀ hw hN hκ j (Nat.le_of_succ_le hj)
    exact isProbabilityMeasure_samplingLaw _ _ N

/-- One-step bootstrap particle filter error recurrence:
$e_{j+1} \le \frac{2}{\kappa^2}(e_j + 1 / \sqrt{N})$. -/
theorem bootstrapParticleFilter_error_succ_le {N : ℕ} (hN : 0 < N)
    (hκ : HasLikelihoodBounds κ w) (j : ℕ) (hj : j + 1 ≤ J) :
    randomProbDist (bpfLaw f₀ K w hw N (j + 1) hj)
      (Kernel.const _ (trueFilter f₀ K w (j + 1) hj)) (bpfFilter f₀ w hw N (j + 1) hj) ≤
    (2 / κ ^ 2) * (randomProbDist (bpfLaw f₀ K w hw N j (Nat.le_of_succ_le hj))
      (Kernel.const _ (trueFilter f₀ K w j (Nat.le_of_succ_le hj)))
      (bpfFilter f₀ w hw N j (Nat.le_of_succ_le hj)) + 1 / Real.sqrt N) := by
  have hj' : j ≤ J := Nat.le_of_succ_le hj
  have := isProbabilityMeasure_trueFilter f₀ K hw hκ j hj'
  have := isProbabilityMeasure_trueFilter f₀ K hw hκ (j + 1) hj
  have := isProbabilityMeasure_bpfLaw f₀ K hw hN hκ j hj'
  have := isMarkovKernel_bpfFilter f₀ hw hN hκ j hj'
  have := isProbabilityMeasure_bpfLaw f₀ K hw hN hκ (j + 1) hj
  have := isMarkovKernel_bpfFilter f₀ hw hN hκ (j + 1) hj
  have := isMarkovKernel_empiricalKernel (E := E) (bpfSpace E N j) hN
  let P0 := bpfLaw f₀ K w hw N j hj'; let P1 := bpfLaw f₀ K w hw N (j + 1) hj
  let πTP := predictionOp K (Kernel.const (bpfSpace E N j) (trueFilter f₀ K w j hj'))
  let πBP := predictionOp K (bpfFilter f₀ w hw N j hj')
  let mid := analysisOp (w ⟨j, hj⟩) (hw ⟨j, hj⟩) (liftRandomProb (Ω' := Fin N → E) πBP)
  have : IsMarkovKernel mid := isMarkovKernel_analysisOp (hw ⟨j, hj⟩) _ hκ.1 (hκ.2.2 ⟨j, hj⟩)
  have htrue : Kernel.const (bpfSpace E N (j + 1)) (trueFilter f₀ K w (j + 1) hj) =
      analysisOp (w ⟨j, hj⟩) (hw ⟨j, hj⟩) (liftRandomProb (Ω' := Fin N → E) πTP) := by
    ext p s; simp only [Kernel.const_apply, trueFilter, analysisOp_apply, liftRandomProb,
      Kernel.comap_apply, πTP, predictionOp_const]
  have h1 : randomProbDist P1 (Kernel.const _ (trueFilter f₀ K w (j + 1) hj)) mid ≤
      (2 / κ ^ 2) * randomProbDist P0 (Kernel.const _ (trueFilter f₀ K w j hj'))
        (bpfFilter f₀ w hw N j hj') := by
    rw [htrue]
    have ha := analysis_lipschitz P1 (liftRandomProb (Ω' := Fin N → E) πTP)
      (liftRandomProb (Ω' := Fin N → E) πBP) (hw ⟨j, hj⟩) hκ.1 (hκ.2.2 ⟨j, hj⟩)
    rw [show P1 = samplingLaw P0 πBP N from rfl, liftRandomProb, liftRandomProb,
      randomProbDist_comap (measurePreserving_fst_samplingLaw P0 πBP N) πTP πBP] at ha
    exact ha.trans <| mul_le_mul_of_nonneg_left (prediction_contraction P0 K _ _) (by positivity)
  have h2 : randomProbDist P1 mid (bpfFilter f₀ w hw N (j + 1) hj) ≤
      (2 / κ ^ 2) * (1 / Real.sqrt N) :=
    (analysis_lipschitz P1 (liftRandomProb (Ω' := Fin N → E) πBP)
      (empiricalKernel (bpfSpace E N j) N) (hw ⟨j, hj⟩) hκ.1 (hκ.2.2 ⟨j, hj⟩)).trans
      (mul_le_mul_of_nonneg_left (sampling_error_le P0 πBP hN) (by positivity))
  exact (randomProbDist_triangle P1 _ mid _).trans <| (add_le_add h1 h2).trans_eq (by ring)

/-- Step-$j$ bootstrap particle filter error bound:
$d(f_j, f_j^N) \le \mathrm{bpfErrorConst}(j, \kappa) / \sqrt{N}$. -/
theorem bootstrapParticleFilter_error_step_le {N : ℕ} (hN : 0 < N)
    (hκ : HasLikelihoodBounds κ w) :
    ∀ (j : ℕ) (hj : j ≤ J),
      randomProbDist (bpfLaw f₀ K w hw N j hj) (Kernel.const _ (trueFilter f₀ K w j hj))
        (bpfFilter f₀ w hw N j hj) ≤ bpfErrorConst j κ / Real.sqrt N
  | 0, _ => by simp [trueFilter, bpfFilter, bpfErrorConst]
  | j + 1, hj => by
    have hj' : j ≤ J := Nat.le_of_succ_le hj; set lam : ℝ := 2 / κ ^ 2
    have hlam : 1 < lam := by
      rw [show lam = 2 / κ ^ 2 from rfl, one_lt_div (pow_pos hκ.1 2)]; nlinarith [hκ.1, hκ.2.1]
    have hne : lam - 1 ≠ 0 := by linarith
    have hsne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
    refine (bootstrapParticleFilter_error_succ_le f₀ K hw hN hκ j hj).trans <|
      (mul_le_mul_of_nonneg_left (add_le_add (bootstrapParticleFilter_error_step_le hN hκ j hj')
        le_rfl) (by positivity : 0 ≤ lam)).trans_eq ?_
    change lam * (lam * (lam ^ j - 1) / (lam - 1) / Real.sqrt N + 1 / Real.sqrt N) =
      lam * (lam ^ (j + 1) - 1) / (lam - 1) / Real.sqrt N
    rw [pow_succ]; field_simp [hne, hsne]; ring

/-- Uniform $L^2$ error bound for the bootstrap particle filter: under uniform likelihood bounds
$\kappa \le w_j \le \kappa^{-1}$ with $\kappa \in (0, 1)$, there exists $c \ge 0$ depending only on
$J$ and $\kappa$ such that $d(f_j, f_j^N) \le c / \sqrt{N}$ for all $j \le J$ and $N > 0$. -/
theorem bootstrapParticleFilter_error_le (hκ : HasLikelihoodBounds κ w) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {N : ℕ}, 0 < N → ∀ (j : ℕ) (hj : j ≤ J),
      randomProbDist (bpfLaw f₀ K w hw N j hj) (Kernel.const _ (trueFilter f₀ K w j hj))
        (bpfFilter f₀ w hw N j hj) ≤ c / Real.sqrt N := by
  have hlam : 1 < 2 / κ ^ 2 := by rw [one_lt_div (pow_pos hκ.1 2)]; nlinarith [hκ.1, hκ.2.1]
  refine ⟨bpfErrorConst J κ,
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ hlam.le))) (by linarith),
    fun hN j hj ↦ (bootstrapParticleFilter_error_step_le f₀ K hw hN hκ j hj).trans
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (pow_le_pow_right₀ hlam.le hj) 1) (by positivity)) (by linarith))
        (Real.sqrt_nonneg _))⟩
end BpfConvergence
end BootstrapParticleFilter

/-! ### Optimal Particle Filter (Linear-Gaussian Identities) -/

section OptimalParticleFilter
variable {d k : ℕ} (H : Matrix (Fin k) (Fin d) ℝ)
  (SigmaMat : Matrix (Fin d) (Fin d) ℝ) (Gamma : Matrix (Fin k) (Fin k) ℝ)

/-- Innovation covariance $S = H \Sigma H^\top + \Gamma$. -/
def opfInnovationCov : Matrix (Fin k) (Fin k) ℝ := H * SigmaMat * Hᵀ + Gamma
/-- Kalman gain $K = \Sigma H^\top S^{-1}$. -/
def opfKalmanGain : Matrix (Fin d) (Fin k) ℝ :=
  SigmaMat * Hᵀ * (opfInnovationCov H SigmaMat Gamma)⁻¹
/-- Conditional posterior covariance $C = (I - K H) \Sigma$. -/
def opfPosteriorCov : Matrix (Fin d) (Fin d) ℝ :=
  (1 - opfKalmanGain H SigmaMat Gamma * H) * SigmaMat
/-- Conditional posterior mean $m = (I - K H) a + K y$. -/
def opfPosteriorMean (aVal : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 - opfKalmanGain H SigmaMat Gamma * H).toEuclideanLin aVal +
    (opfKalmanGain H SigmaMat Gamma).toEuclideanLin y

variable {SigmaMat Gamma}

private lemma posDef_transpose_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq

/-- The innovation covariance $S = H \Sigma H^\top + \Gamma$ is positive definite. -/
theorem opfInnovationCov_posDef (hSigma : SigmaMat.PosDef) (hGamma : Gamma.PosDef) :
    (opfInnovationCov H SigmaMat Gamma).PosDef := by
  rw [opfInnovationCov, add_comm]
  exact hGamma.add_posSemidef (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hSigma.posSemidef.mul_mul_conjTranspose_same H)
/-- Woodbury / information-form identity $C (\Sigma^{-1} + H^\top \Gamma^{-1} H) = I$. -/
theorem opfPosteriorCov_mul_precision (hSigma : SigmaMat.PosDef) (hGamma : Gamma.PosDef) :
    opfPosteriorCov H SigmaMat Gamma * (SigmaMat⁻¹ + Hᵀ * Gamma⁻¹ * H) = 1 := by
  set S := opfInnovationCov H SigmaMat Gamma
  have hS : S.PosDef := opfInnovationCov_posDef H hSigma hGamma
  have hmid : S⁻¹ * (H * SigmaMat * Hᵀ) * Gamma⁻¹ = Gamma⁻¹ - S⁻¹ := by
    rw [show H * SigmaMat * Hᵀ = S - Gamma from by simp [S, opfInnovationCov], Matrix.mul_sub,
      Matrix.nonsing_inv_mul _ hS.det_pos.ne'.isUnit, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hGamma.det_pos.ne'.isUnit, Matrix.mul_one]
  calc
    opfPosteriorCov H SigmaMat Gamma * (SigmaMat⁻¹ + Hᵀ * Gamma⁻¹ * H)
        = SigmaMat * SigmaMat⁻¹ + SigmaMat * Hᵀ * Gamma⁻¹ * H -
          SigmaMat * Hᵀ * S⁻¹ * H * (SigmaMat * SigmaMat⁻¹) -
          SigmaMat * Hᵀ * (S⁻¹ * (H * SigmaMat * Hᵀ) * Gamma⁻¹) * H := by
          simp only [opfPosteriorCov, opfKalmanGain, S, Matrix.sub_mul, Matrix.one_mul,
            Matrix.mul_add, Matrix.mul_assoc]; abel
    _ = 1 + SigmaMat * Hᵀ * Gamma⁻¹ * H - SigmaMat * Hᵀ * S⁻¹ * H -
          SigmaMat * Hᵀ * (Gamma⁻¹ - S⁻¹) * H := by
          rw [Matrix.mul_nonsing_inv _ hSigma.det_pos.ne'.isUnit, Matrix.mul_one, hmid]
    _ = 1 := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
/-- Precision-matrix formula $C^{-1} = \Sigma^{-1} + H^\top \Gamma^{-1} H$. -/
theorem opfPosteriorCov_inv (hSigma : SigmaMat.PosDef) (hGamma : Gamma.PosDef) :
    (opfPosteriorCov H SigmaMat Gamma)⁻¹ = SigmaMat⁻¹ + Hᵀ * Gamma⁻¹ * H :=
  Matrix.inv_eq_right_inv (opfPosteriorCov_mul_precision H hSigma hGamma)
/-- The conditional posterior covariance $C = (I - K H) \Sigma$ is positive definite. -/
theorem opfPosteriorCov_posDef (hSigma : SigmaMat.PosDef) (hGamma : Gamma.PosDef) :
    (opfPosteriorCov H SigmaMat Gamma).PosDef := by
  rw [← Matrix.posDef_inv_iff, opfPosteriorCov_inv H hSigma hGamma]
  exact (Matrix.posDef_inv_iff.mpr hSigma).add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posDef_inv_iff.mpr hGamma).posSemidef.conjTranspose_mul_mul_same H)

private lemma opfPosteriorCov_inv_mul_gain (hSigma : SigmaMat.PosDef) (hGamma : Gamma.PosDef) :
    (opfPosteriorCov H SigmaMat Gamma)⁻¹ * opfKalmanGain H SigmaMat Gamma = Hᵀ * Gamma⁻¹ := by
  set S := opfInnovationCov H SigmaMat Gamma
  have hS : S.PosDef := opfInnovationCov_posDef H hSigma hGamma
  rw [opfPosteriorCov_inv H hSigma hGamma, opfKalmanGain]
  calc
    (SigmaMat⁻¹ + Hᵀ * Gamma⁻¹ * H) * (SigmaMat * Hᵀ * S⁻¹)
        = ((SigmaMat⁻¹ * SigmaMat) * Hᵀ + Hᵀ * Gamma⁻¹ * (H * SigmaMat * Hᵀ)) * S⁻¹ := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
    _ = (Hᵀ * (Gamma⁻¹ * Gamma) + Hᵀ * Gamma⁻¹ * (H * SigmaMat * Hᵀ)) * S⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hSigma.det_pos.ne'.isUnit, Matrix.one_mul,
            Matrix.nonsing_inv_mul _ hGamma.det_pos.ne'.isUnit, Matrix.mul_one]
    _ = Hᵀ * Gamma⁻¹ * (S * S⁻¹) := by
          simp only [S, opfInnovationCov, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
    _ = Hᵀ * Gamma⁻¹ := by rw [Matrix.mul_nonsing_inv _ hS.det_pos.ne'.isUnit, Matrix.mul_one]

private lemma opfGain_transpose_mul_inv_mul_gain (hSigma : SigmaMat.PosDef)
    (hGamma : Gamma.PosDef) :
    (opfKalmanGain H SigmaMat Gamma)ᵀ * (opfPosteriorCov H SigmaMat Gamma)⁻¹ *
        opfKalmanGain H SigmaMat Gamma + (opfInnovationCov H SigmaMat Gamma)⁻¹ = Gamma⁻¹ := by
  set S := opfInnovationCov H SigmaMat Gamma
  have hS : S.PosDef := opfInnovationCov_posDef H hSigma hGamma
  have hK_tr : (opfKalmanGain H SigmaMat Gamma)ᵀ = S⁻¹ * H * SigmaMat := by
    change (SigmaMat * Hᵀ * S⁻¹)ᵀ = S⁻¹ * H * SigmaMat
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      posDef_transpose_eq (Matrix.posDef_inv_iff.mpr hS), posDef_transpose_eq hSigma,
      Matrix.mul_assoc]
  rw [Matrix.mul_assoc, opfPosteriorCov_inv_mul_gain H hSigma hGamma, hK_tr]
  calc
    S⁻¹ * H * SigmaMat * (Hᵀ * Gamma⁻¹) + S⁻¹
        = S⁻¹ * (S - Gamma) * Gamma⁻¹ + S⁻¹ := by
          simp only [S, opfInnovationCov, add_sub_cancel_right, Matrix.mul_assoc]
    _ = Gamma⁻¹ - S⁻¹ * (Gamma * Gamma⁻¹) + S⁻¹ := by
          rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hS.det_pos.ne'.isUnit,
            Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = Gamma⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hGamma.det_pos.ne'.isUnit, Matrix.mul_one, sub_add_cancel]

/-- Quadratic completion of the square for linear-Gaussian filtering:
$|y - H x|_\Gamma^2 + |x - a|_\Sigma^2 = |x - m|_C^2 + |y - H a|_S^2$. -/
theorem opf_complete_square (hSigma : SigmaMat.PosDef) (hGamma : Gamma.PosDef)
    (aVal x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin k)) :
    mahalanobisForm Gamma (y - H.toEuclideanLin x) +
      mahalanobisForm SigmaMat (x - aVal) =
    mahalanobisForm (opfPosteriorCov H SigmaMat Gamma)
        (x - opfPosteriorMean H SigmaMat Gamma aVal y) +
      mahalanobisForm (opfInnovationCov H SigmaMat Gamma) (y - H.toEuclideanLin aVal) := by
  set S := opfInnovationCov H SigmaMat Gamma; set K := opfKalmanGain H SigmaMat Gamma
  set C := opfPosteriorCov H SigmaMat Gamma
  set u : Fin d → ℝ := (x - aVal).ofLp; set r : Fin k → ℝ := (y - H.toEuclideanLin aVal).ofLp
  have hCinv : C⁻¹ᵀ = C⁻¹ := posDef_transpose_eq <|
    Matrix.posDef_inv_iff.mpr (opfPosteriorCov_posDef H hSigma hGamma)
  have hyx : (y - H.toEuclideanLin x).ofLp = r - H *ᵥ u := by
    ext i; change y.ofLp i - (H *ᵥ x.ofLp) i = (y.ofLp i - (H *ᵥ aVal.ofLp) i) -
      (H *ᵥ (x.ofLp - aVal.ofLp)) i
    rw [Matrix.mulVec_sub]; simp only [Pi.sub_apply]; ring
  have hxm : (x - opfPosteriorMean H SigmaMat Gamma aVal y).ofLp = u - K *ᵥ r := by
    ext i; change x.ofLp i - (((1 - K * H) *ᵥ aVal.ofLp) i + (K *ᵥ y.ofLp) i) =
      (x.ofLp i - aVal.ofLp i) - (K *ᵥ (y.ofLp - H *ᵥ aVal.ofLp)) i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    simp only [Pi.sub_apply]; ring
  have hq : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (_ : Mᵀ = M) (v w : Fin n → ℝ),
      (v - w) ⬝ᵥ M *ᵥ (v - w) = v ⬝ᵥ M *ᵥ v - 2 * (w ⬝ᵥ M *ᵥ v) + w ⬝ᵥ M *ᵥ w := fun M hM v w ↦ by
    have hs : v ⬝ᵥ M *ᵥ w = w ⬝ᵥ M *ᵥ v := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hM]
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hs]; ring
  have hl : ∀ {m n p : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
      (a : Fin m → ℝ) (b : Fin p → ℝ), (A *ᵥ a) ⬝ᵥ B *ᵥ b = a ⬝ᵥ (Aᵀ * B) *ᵥ b := fun A B a b ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec]
  simp_rw [mahalanobisForm_eq_dotProduct]; rw [hyx, hxm]
  change (r - H *ᵥ u) ⬝ᵥ Gamma⁻¹ *ᵥ (r - H *ᵥ u) + u ⬝ᵥ SigmaMat⁻¹ *ᵥ u =
    (u - K *ᵥ r) ⬝ᵥ C⁻¹ *ᵥ (u - K *ᵥ r) + r ⬝ᵥ S⁻¹ *ᵥ r
  rw [hq Gamma⁻¹ (posDef_transpose_eq (Matrix.posDef_inv_iff.mpr hGamma)) r (H *ᵥ u),
    hq C⁻¹ hCinv u (K *ᵥ r), hl H Gamma⁻¹ u r, hl H Gamma⁻¹ u (H *ᵥ u), Matrix.mulVec_mulVec,
    hl K C⁻¹ r (K *ᵥ r), Matrix.mulVec_mulVec,
    show (K *ᵥ r) ⬝ᵥ C⁻¹ *ᵥ u = u ⬝ᵥ (Hᵀ * Gamma⁻¹) *ᵥ r by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hCinv,
        Matrix.mulVec_mulVec, opfPosteriorCov_inv_mul_gain H hSigma hGamma],
    show r ⬝ᵥ Gamma⁻¹ *ᵥ r = r ⬝ᵥ (Kᵀ * C⁻¹ * K) *ᵥ r + r ⬝ᵥ S⁻¹ *ᵥ r by
      rw [← opfGain_transpose_mul_inv_mul_gain H hSigma hGamma, Matrix.add_mulVec, dotProduct_add],
    show u ⬝ᵥ C⁻¹ *ᵥ u = u ⬝ᵥ SigmaMat⁻¹ *ᵥ u + u ⬝ᵥ (Hᵀ * Gamma⁻¹ * H) *ᵥ u by
      rw [opfPosteriorCov_inv H hSigma hGamma, Matrix.add_mulVec, dotProduct_add]]
  simp only [Matrix.mul_assoc]; ring

/-- Marginal observation law $\mathbb{P}(Y_{j+1} \mid X_j) = \mathcal{N}(H a(X_j), S)$. -/
theorem opf_observation_marginal (hSigma : SigmaMat.PosDef) (hGamma : Gamma.PosDef)
    (aVal : EuclideanSpace ℝ (Fin d)) :
    ((multivariateGaussian aVal SigmaMat).map H.toEuclideanLin) ∗
      (multivariateGaussian 0 Gamma) =
    multivariateGaussian (H.toEuclideanLin aVal) (opfInnovationCov H SigmaMat Gamma) := by
  have hHSH : (H * SigmaMat * Hᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSigma.posSemidef.mul_mul_conjTranspose_same H
  rw [show (multivariateGaussian aVal SigmaMat).map H.toEuclideanLin =
      multivariateGaussian (H.toEuclideanLin aVal) (H * SigmaMat * Hᵀ) by
        simpa using TauCeti.Probability.map_affine_multivariateGaussian aVal hSigma.posSemidef H 0,
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _ hHSH hGamma.posSemidef,
    add_zero, opfInnovationCov]

/-- Exact Gaussian posterior update for the linear-Gaussian optimal particle filter:
$\mathcal{A}(\mathcal{N}(a, \Sigma)) = \mathcal{N}(m, C)$. -/
theorem opf_posterior_eq_analysisMeasure (hSigma : SigmaMat.PosDef) (hGamma : Gamma.PosDef)
    (aVal : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin k)) :
    analysisMeasure (likelihoodWeight H.toEuclideanLin Gamma y)
      (multivariateGaussian aVal SigmaMat) =
    multivariateGaussian (opfPosteriorMean H SigmaMat Gamma aVal y)
      (opfPosteriorCov H SigmaMat Gamma) := by
  set S := opfInnovationCov H SigmaMat Gamma; set C := opfPosteriorCov H SigmaMat Gamma
  set m := opfPosteriorMean H SigmaMat Gamma aVal y
  have hC : C.PosDef := opfPosteriorCov_posDef H hSigma hGamma
  set α : ℝ := (SigmaMat.det / C.det) ^ (-(1 : ℝ) / 2) *
    Real.exp (-(1 / 2 : ℝ) * mahalanobisForm S (y - H.toEuclideanLin aVal))
  have hα : 0 < α := by have := hSigma.det_pos; have := hC.det_pos; positivity
  let w := likelihoodWeight H.toEuclideanLin Gamma y
  have hw_m : Measurable w :=
    measurable_likelihoodWeight H.toEuclideanLin.toContinuousLinearMap.continuous.measurable Gamma y
  have hdens : ∀ x, w x * TauCeti.Probability.multivariateGaussianPDFReal aVal SigmaMat x =
      α * TauCeti.Probability.multivariateGaussianPDFReal m C x := fun x ↦ by
    dsimp only [w, α]
    rw [likelihoodWeight, TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hsq := opf_complete_square H hSigma hGamma aVal x y
    have hexp : Real.exp (-(1 / 2 : ℝ) * mahalanobisForm Gamma (y - H.toEuclideanLin x)) *
          Real.exp (-⟪x - aVal, SigmaMat⁻¹.toEuclideanLin (x - aVal)⟫ / 2) =
        Real.exp (-(1 / 2 : ℝ) * mahalanobisForm S (y - H.toEuclideanLin aVal)) *
          Real.exp (-⟪x - m, C⁻¹.toEuclideanLin (x - m)⟫ / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      simp only [mahalanobisForm_def, S, C, m] at hsq ⊢; linarith
    have hdet : (SigmaMat.det / C.det) ^ (-(1 : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2) =
        SigmaMat.det ^ (-(1 : ℝ) / 2) := by
      rw [Real.div_rpow hSigma.det_pos.le hC.det_pos.le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hC.det_pos _).ne']
    calc
      _ = (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
          ((SigmaMat.det / C.det) ^ (-(1 : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2)) *
          (Real.exp (-(1 / 2 : ℝ) * mahalanobisForm Gamma (y - H.toEuclideanLin x)) *
            Real.exp (-⟪x - aVal, SigmaMat⁻¹.toEuclideanLin (x - aVal)⟫ / 2)) := by rw [hdet]; ring
      _ = _ := by rw [hexp]; ring
  have hwd : (multivariateGaussian aVal SigmaMat).withDensity (fun x ↦ ENNReal.ofReal (w x)) =
      ENNReal.ofReal α • multivariateGaussian m C := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hSigma aVal,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hC m,
      ← withDensity_mul volume (TauCeti.Probability.measurable_multivariateGaussianPDF aVal
        SigmaMat) hw_m.ennreal_ofReal]
    ext s hs
    rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, withDensity_apply _ hs,
      ← lintegral_const_mul _ (TauCeti.Probability.measurable_multivariateGaussianPDF m C)]
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    simp only [Pi.mul_apply, TauCeti.Probability.multivariateGaussianPDF_def]
    rw [← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg aVal
        SigmaMat x), mul_comm, hdens x, ENNReal.ofReal_mul hα.le]
  have hw_int : Integrable w (multivariateGaussian aVal SigmaMat) :=
    Integrable.of_bound hw_m.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (likelihoodWeight_pos _ _ _ _)]
      exact likelihoodWeight_le_one _ hGamma _ _)
  have hZ : ∫ x, w x ∂(multivariateGaussian aVal SigmaMat) = α :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦ (likelihoodWeight_pos _ _ _ _).le)
      hα.le).mp <| by
      rw [ofReal_integral_eq_lintegral_ofReal hw_int
        (Filter.Eventually.of_forall fun x ↦ (likelihoodWeight_pos _ _ _ _).le),
        ← Measure.restrict_univ (μ := multivariateGaussian aVal SigmaMat),
        ← withDensity_apply _ MeasurableSet.univ, hwd, smul_apply, smul_eq_mul,
        measure_univ, mul_one]
  rw [analysisMeasure, hZ, hwd, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hα).ne' ENNReal.ofReal_ne_top, one_smul]
end OptimalParticleFilter

end Papers.arxiv_2405_16359

end
end
