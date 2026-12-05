module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luo Long, Coralia Cartis, Paz Fink Shustin,
   "Dimensionality Reduction Techniques for Global Bayesian Optimisation", arXiv:2412.09183 (v1),
   https://arxiv.org/abs/2412.09183. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Variational Autoencoders, Latent Expected Objectives, and Soft Triplet Losses for BO-VAE

This module formalizes the variational autoencoder (VAE), latent-space Bayesian optimisation
(BO-VAE), $\beta$-VAE annealing, and deep metric learning (soft triplet loss) theory of Long,
Cartis, and Fink Shustin (`arXiv:2412.09183v1`) under standard Lean axioms.

## Main declarations

* **Measure-theoretic VAE ELBO** (`vaeMarginalLik`, `vaeBayesPosterior`, `vaeElbo`,
  `vaeDatasetElbo`): `vaeMarginalLik_pos`, `isProbabilityMeasure_vaeBayesPosterior`,
  `klDiv_vaeBayesPosterior_ne_top`, `vaeElbo_eq_log_marginal_sub_klDiv`,
  `vaeElbo_le_log_marginal`, `vaeElbo_eq_log_marginal_iff`, `vaeDatasetElbo_le_sum_log_marginal`.
* **Diagonal-Gaussian encoders and reparameterisation** (`stdGaussianLatent`, `diagGaussianLatent`,
  `diagGaussianEuclidean`): `toReal_klDiv_diagGaussianLatent_std`, `klDiv_diagGaussianLatent_std`,
  `integral_eval_diagGaussianLatent`, `integral_id_diagGaussianEuclidean`,
  `map_affine_stdGaussianLatent`, `map_sqrt_cov_stdGaussianLatent`,
  `reparam_cov_matrix_ne_diagGaussianLatent`.
* **$\beta$-VAE modified ELBO and annealing** (`betaVaeElbo`, `betaPosteriorDiff`,
  `betaAnnealSchedule`): `betaVaeElbo_one_eq_vaeElbo`, `betaVaeElbo_eq_log_marginal_sub`,
  `betaVaeElbo_sub_betaPosteriorDiff`, `vaeBayesPosterior_gaussianReal_unit`,
  `betaVaeElbo_ne_betaPosteriorDiff_gaussian`, `betaVaeElbo_ne_betaPosteriorDiff_counterexample`,
  `monotone_betaAnnealSchedule`, `betaAnnealSchedule_mem_Icc`,
  `betaAnnealSchedule_benchmark_eq_one`.
* **BO-VAE latent expected objective** (`latentExpectedObj`): `sInf_le_latentExpectedObj`,
  `sInf_le_sInf_latentExpectedObj`, `latentExpectedObj_eq_sInf_iff`,
  `exists_pos_prob_minimizer_of_latent_attainment`.
* **Soft triplet loss and DML-ELBO** (`posTripletSet`, `negTripletSet`, `tripletSmooth`,
  `tripletWeightPos`, `tripletWeightNeg`, `softTripletLoss`, `vaeDmlDatasetElbo`):
  `posTripletSet_union_negTripletSet`, `disjoint_posTripletSet_negTripletSet`,
  `softTripletLoss_nonneg`, `continuous_softTripletLoss`, `vaeDmlDatasetElbo_le_vaeDatasetElbo`,
  `tendsto_tripletSmooth_nhdsGT_zero`, `tendsto_softTripletLoss_nhdsGT_zero`,
  `exists_boundary_softTripletLoss_eq_zero`.

## Source correspondence

* `main.tex` lines 96–106 and 131:
  VAE ELBO identity, diagonal-Gaussian KL divergence, latent mean encoding, Gaussian
  reparameterisation, and BO-VAE latent expected objective.
* `appendix.tex` lines 185–207:
  positive/negative sets $\mathcal{D}_p$, $\mathcal{D}_n$, smoothing $f_\nu(a) = \tanh(a/(2\nu))$,
  soft triplet loss $\mathcal{L}_{s\text{-trip}}$, and DML ELBO $\mathcal{L}_{\mathrm{DML}}$.
* `appendix.tex` lines 270–292: $\beta$-VAE modified ELBO and $\beta$-annealing schedule.

## Formalization Notes

1. **Reparameterisation scale vs. covariance** (`main.tex`, line 96, `arXiv:2412.09183v1`): for
   $q_\phi(z\mid x) = \mathcal{N}(\mu(x), \Sigma(x))$ and $\xi \sim \mathcal{N}(0, I)$,
   $z = \mu(x) + \Sigma(x)\xi$ has covariance $\Sigma(x)^2 \ne \Sigma(x)$ when
   $\Sigma(x) \notin \{0, I\}$ (`reparam_cov_matrix_ne_diagGaussianLatent`); the repaired map is
   $z = \mu(x) + \Sigma(x)^{1/2}\xi$ (`map_sqrt_cov_stdGaussianLatent`).
2. **$\beta$-VAE modified ELBO display** (`appendix.tex`, lines 274–276, `arXiv:2412.09183v1`):
   the two expressions differ by $(1 - \beta)(D_{\mathrm{KL}}(q_\phi\,\|\,p) -
   D_{\mathrm{KL}}(q_\phi\,\|\,p_\theta(\cdot\mid x)))$ (`betaVaeElbo_sub_betaPosteriorDiff`),
   which is nonzero in Gaussian models for $\beta \ne 1$
   (`betaVaeElbo_ne_betaPosteriorDiff_counterexample`).
3. **Soft triplet loss limit as $\nu \to 0$** (`appendix.tex`, lines 188–198,
   `arXiv:2412.09183v1`): $f_\nu(a) = \tanh(a/(2\nu)) \to 1$ holds as $\nu \to 0^+$ for $a > 0$
   (tending to $-1$ as $\nu \to 0^-$), and on the boundary $|f(x_i) - f(x_k)| = \eta$ the loss is
   identically $0$ for all $\nu > 0$ (`exists_boundary_softTripletLoss_eq_zero`); convergence holds
   as $\nu \to 0^+$ under strict separation $|f(x_i) - f(x_k)| > \eta$
   (`tendsto_softTripletLoss_nhdsGT_zero`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_09183

/-! ### Measure-theoretic VAE Evidence Lower Bound and Bayes posterior tightness -/

section VaeElbo

variable {X Z : Type*} [MeasurableSpace Z]

/-- Marginal likelihood $p_\theta(x) = \int_{\mathcal{Z}} p_\theta(x \mid z)\,dp(z)$ against
`prior`. -/
noncomputable def vaeMarginalLik (prior : Measure Z) (lik : X → Z → ℝ) (x : X) : ℝ :=
  ∫ z, lik x z ∂prior

/-- Definitional unfolding of `vaeMarginalLik`. -/
theorem vaeMarginalLik_def (prior : Measure Z) (lik : X → Z → ℝ) (x : X) :
    vaeMarginalLik prior lik x = ∫ z, lik x z ∂prior := (rfl)

/-- Exact Bayes posterior measure $p_\theta(dz \mid x) = \frac{p_\theta(x \mid z)}{p_\theta(x)}
\,p(dz)$ defined via Radon–Nikodym density with respect to `prior`. -/
noncomputable def vaeBayesPosterior (prior : Measure Z) (lik : X → Z → ℝ) (x : X) : Measure Z :=
  prior.withDensity (fun z ↦ ENNReal.ofReal (lik x z / vaeMarginalLik prior lik x))

/-- Definitional unfolding of `vaeBayesPosterior`. -/
theorem vaeBayesPosterior_def (prior : Measure Z) (lik : X → Z → ℝ) (x : X) :
    vaeBayesPosterior prior lik x =
      prior.withDensity (fun z ↦ ENNReal.ofReal (lik x z / vaeMarginalLik prior lik x)) := (rfl)

/-- Single-observation Variational Autoencoder Evidence Lower Bound
$\mathcal{L}(\theta, \phi; x) = \mathbb{E}_{q}[\ln p_\theta(x \mid z)] -
D_{\mathrm{KL}}(q \,\|\, p)$. -/
noncomputable def vaeElbo (prior : Measure Z) (lik : X → Z → ℝ) (q : Measure Z) (x : X) : ℝ :=
  (∫ z, Real.log (lik x z) ∂q) - (InformationTheory.klDiv q prior).toReal

/-- Definitional unfolding of `vaeElbo`. -/
theorem vaeElbo_def (prior : Measure Z) (lik : X → Z → ℝ) (q : Measure Z) (x : X) :
    vaeElbo prior lik q x =
      (∫ z, Real.log (lik x z) ∂q) - (InformationTheory.klDiv q prior).toReal := (rfl)

/-- Dataset Evidence Lower Bound $\sum_i \mathcal{L}(\theta, \phi; x_i)$ over `xs : ι → X`. -/
noncomputable def vaeDatasetElbo {ι : Type*} [Fintype ι] (prior : Measure Z) (lik : X → Z → ℝ)
    (qEnc : X → Measure Z) (xs : ι → X) : ℝ :=
  ∑ i, vaeElbo prior lik (qEnc (xs i)) (xs i)

/-- Definitional unfolding of `vaeDatasetElbo`. -/
theorem vaeDatasetElbo_def {ι : Type*} [Fintype ι] (prior : Measure Z) (lik : X → Z → ℝ)
    (qEnc : X → Measure Z) (xs : ι → X) :
    vaeDatasetElbo prior lik qEnc xs = ∑ i, vaeElbo prior lik (qEnc (xs i)) (xs i) := (rfl)

omit [MeasurableSpace Z] in
private lemma exp_log_lik_eq {lik : X → Z → ℝ} {x : X} (hlik_pos : ∀ z, 0 < lik x z) :
    (fun z ↦ Real.exp (Real.log (lik x z))) = lik x :=
  funext fun z ↦ Real.exp_log (hlik_pos z)

private lemma vaeBayesPosterior_eq_tilted (prior : Measure Z) {lik : X → Z → ℝ} {x : X}
    (hlik_pos : ∀ z, 0 < lik x z) :
    vaeBayesPosterior prior lik x = prior.tilted (fun z ↦ Real.log (lik x z)) := by
  simp_rw [Measure.tilted, vaeBayesPosterior_def, vaeMarginalLik_def, Real.exp_log (hlik_pos _)]

/-- Under a probability prior and a strictly positive prior-integrable likelihood `lik x`, the
marginal likelihood `vaeMarginalLik prior lik x` is strictly positive. -/
theorem vaeMarginalLik_pos (prior : Measure Z) [IsProbabilityMeasure prior] {lik : X → Z → ℝ}
    {x : X} (hlik_pos : ∀ z, 0 < lik x z) (hlik_int : Integrable (lik x) prior) :
    0 < vaeMarginalLik prior lik x := by
  have hf : Integrable (fun z ↦ Real.exp (Real.log (lik x z))) prior := by
    rwa [exp_log_lik_eq hlik_pos]
  simpa [vaeMarginalLik_def, Real.exp_log (hlik_pos _)] using integral_exp_pos hf

/-- Under a probability prior and a strictly positive prior-integrable likelihood `lik x`, the
Bayes posterior `vaeBayesPosterior prior lik x` is a probability measure. -/
theorem isProbabilityMeasure_vaeBayesPosterior (prior : Measure Z) [IsProbabilityMeasure prior]
    {lik : X → Z → ℝ} {x : X} (hlik_pos : ∀ z, 0 < lik x z) (hlik_int : Integrable (lik x) prior) :
    IsProbabilityMeasure (vaeBayesPosterior prior lik x) := by
  have hf : Integrable (fun z ↦ Real.exp (Real.log (lik x z))) prior := by
    rwa [exp_log_lik_eq hlik_pos]
  rw [vaeBayesPosterior_eq_tilted prior hlik_pos]; exact isProbabilityMeasure_tilted hf

/-- `vaeBayesPosterior prior lik x` is absolutely continuous with respect to `prior`. -/
theorem vaeBayesPosterior_absolutelyContinuous (prior : Measure Z) (lik : X → Z → ℝ) (x : X) :
    vaeBayesPosterior prior lik x ≪ prior := withDensity_absolutelyContinuous _ _

/-- When `lik x` is positive and `prior`-integrable, `prior ≪ vaeBayesPosterior prior lik x`. -/
theorem absolutelyContinuous_vaeBayesPosterior (prior : Measure Z)
    {lik : X → Z → ℝ} {x : X} (hlik_pos : ∀ z, 0 < lik x z) (hlik_int : Integrable (lik x) prior) :
    prior ≪ vaeBayesPosterior prior lik x := by
  have hf : Integrable (fun z ↦ Real.exp (Real.log (lik x z))) prior := by
    rwa [exp_log_lik_eq hlik_pos]
  rw [vaeBayesPosterior_eq_tilted prior hlik_pos]; exact absolutelyContinuous_tilted hf

/-- If `klDiv q prior ≠ ⊤` and `z ↦ log (lik x z)` is `q`-integrable, then `q` has finite KL
divergence against `vaeBayesPosterior prior lik x`. -/
theorem klDiv_vaeBayesPosterior_ne_top (prior : Measure Z) [IsProbabilityMeasure prior]
    {lik : X → Z → ℝ} {q : Measure Z} [IsProbabilityMeasure q] {x : X}
    (hlik_pos : ∀ z, 0 < lik x z) (hlik_int : Integrable (lik x) prior)
    (hkl : InformationTheory.klDiv q prior ≠ ⊤)
    (hlog_int : Integrable (fun z ↦ Real.log (lik x z)) q) :
    InformationTheory.klDiv q (vaeBayesPosterior prior lik x) ≠ ⊤ := by
  obtain ⟨hq_ac, hq_llr⟩ := InformationTheory.klDiv_ne_top_iff.mp hkl
  have hf : Integrable (fun z ↦ Real.exp (Real.log (lik x z))) prior := by
    rwa [exp_log_lik_eq hlik_pos]
  rw [vaeBayesPosterior_eq_tilted prior hlik_pos]
  exact InformationTheory.klDiv_ne_top (hq_ac.trans (absolutelyContinuous_tilted hf))
    (integrable_llr_tilted_right hq_ac hlog_int hq_llr hf)

/-- **Exact VAE ELBO Decomposition**: for any approximate posterior probability measure `q` with
`klDiv q prior ≠ ⊤` and `q`-integrable log-likelihood,
$\mathcal{L}(\theta,\phi;x) = \ln p_\theta(x) - D_{\mathrm{KL}}(q \,\|\, p_\theta(\cdot \mid x))$.
-/
theorem vaeElbo_eq_log_marginal_sub_klDiv (prior : Measure Z) [IsProbabilityMeasure prior]
    {lik : X → Z → ℝ} {q : Measure Z} [IsProbabilityMeasure q] {x : X}
    (hlik_pos : ∀ z, 0 < lik x z) (hlik_int : Integrable (lik x) prior)
    (hkl : InformationTheory.klDiv q prior ≠ ⊤)
    (hlog_int : Integrable (fun z ↦ Real.log (lik x z)) q) :
    vaeElbo prior lik q x = Real.log (vaeMarginalLik prior lik x) -
      (InformationTheory.klDiv q (vaeBayesPosterior prior lik x)).toReal := by
  have hpost_prob := isProbabilityMeasure_vaeBayesPosterior prior hlik_pos hlik_int
  obtain ⟨hq_ac, hq_llr⟩ := InformationTheory.klDiv_ne_top_iff.mp hkl
  have hf : Integrable (fun z ↦ Real.exp (Real.log (lik x z))) prior := by
    rwa [exp_log_lik_eq hlik_pos]
  have hq_post_ac : q ≪ vaeBayesPosterior prior lik x :=
    hq_ac.trans (absolutelyContinuous_vaeBayesPosterior prior hlik_pos hlik_int)
  have hpost_kl : (InformationTheory.klDiv q (vaeBayesPosterior prior lik x)).toReal =
      (InformationTheory.klDiv q prior).toReal -
        (∫ z, Real.log (lik x z) ∂q) + Real.log (vaeMarginalLik prior lik x) := by
    rw [InformationTheory.toReal_klDiv_of_measure_eq hq_post_ac
        (by rw [measure_univ, measure_univ]),
      InformationTheory.toReal_klDiv_of_measure_eq hq_ac (by rw [measure_univ, measure_univ]),
      vaeBayesPosterior_eq_tilted prior hlik_pos,
      integral_llr_tilted_right hq_ac hlog_int hf hq_llr]
    simp_rw [Real.exp_log (hlik_pos _), vaeMarginalLik_def]
  rw [vaeElbo_def, hpost_kl]; ring

/-- **Evidence Lower Bound Inequality**: `vaeElbo` never exceeds $\ln p_\theta(x)$. -/
theorem vaeElbo_le_log_marginal (prior : Measure Z) [IsProbabilityMeasure prior]
    {lik : X → Z → ℝ} {q : Measure Z} [IsProbabilityMeasure q] {x : X}
    (hlik_pos : ∀ z, 0 < lik x z) (hlik_int : Integrable (lik x) prior)
    (hkl : InformationTheory.klDiv q prior ≠ ⊤)
    (hlog_int : Integrable (fun z ↦ Real.log (lik x z)) q) :
    vaeElbo prior lik q x ≤ Real.log (vaeMarginalLik prior lik x) := by
  rw [vaeElbo_eq_log_marginal_sub_klDiv prior hlik_pos hlik_int hkl hlog_int]
  exact sub_le_self _ ENNReal.toReal_nonneg

/-- **Exact Tightness of the VAE ELBO**: under finite prior KL divergence and `q`-integrable
log-likelihood, the ELBO equals $\ln p_\theta(x)$ iff `q = vaeBayesPosterior prior lik x`. -/
theorem vaeElbo_eq_log_marginal_iff (prior : Measure Z) [IsProbabilityMeasure prior]
    {lik : X → Z → ℝ} {q : Measure Z} [IsProbabilityMeasure q] {x : X}
    (hlik_pos : ∀ z, 0 < lik x z) (hlik_int : Integrable (lik x) prior)
    (hkl : InformationTheory.klDiv q prior ≠ ⊤)
    (hlog_int : Integrable (fun z ↦ Real.log (lik x z)) q) :
    vaeElbo prior lik q x = Real.log (vaeMarginalLik prior lik x) ↔
      q = vaeBayesPosterior prior lik x := by
  have hpost_prob := isProbabilityMeasure_vaeBayesPosterior prior hlik_pos hlik_int
  have hne := klDiv_vaeBayesPosterior_ne_top prior hlik_pos hlik_int hkl hlog_int
  rw [vaeElbo_eq_log_marginal_sub_klDiv prior hlik_pos hlik_int hkl hlog_int, sub_eq_self,
    ENNReal.toReal_eq_zero_iff, or_iff_left hne, InformationTheory.klDiv_eq_zero_iff]

/-- Dataset ELBO lower bound on total marginal log-likelihood $\sum_i \ln p_\theta(x_i)$. -/
theorem vaeDatasetElbo_le_sum_log_marginal {ι : Type*} [Fintype ι] (prior : Measure Z)
    [IsProbabilityMeasure prior] {lik : X → Z → ℝ} {qEnc : X → Measure Z} {xs : ι → X}
    [∀ i, IsProbabilityMeasure (qEnc (xs i))]
    (hlik_pos : ∀ i z, 0 < lik (xs i) z) (hlik_int : ∀ i, Integrable (lik (xs i)) prior)
    (hkl : ∀ i, InformationTheory.klDiv (qEnc (xs i)) prior ≠ ⊤)
    (hlog_int : ∀ i, Integrable (fun z ↦ Real.log (lik (xs i) z)) (qEnc (xs i))) :
    vaeDatasetElbo prior lik qEnc xs ≤ ∑ i, Real.log (vaeMarginalLik prior lik (xs i)) := by
  rw [vaeDatasetElbo_def]
  exact Finset.sum_le_sum fun i _ ↦
    vaeElbo_le_log_marginal prior (hlik_pos i) (hlik_int i) (hkl i) (hlog_int i)

end VaeElbo

/-! ### Diagonal-Gaussian latent encoders, mean encoding, and reparameterisation -/

section DiagGaussianLatent

/-- Standard isotropic Gaussian prior $\mathcal{N}(0, I_d)$ on `Fin d → ℝ`. -/
noncomputable def stdGaussianLatent (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

/-- Definitional unfolding of `stdGaussianLatent`. -/
theorem stdGaussianLatent_def (d : ℕ) :
    stdGaussianLatent d = Measure.pi fun _ ↦ gaussianReal 0 1 := (rfl)

/-- Diagonal-covariance Gaussian latent distribution $\mathcal{N}(\mu, \mathrm{diag}(v))$ on
`Fin d → ℝ`. -/
noncomputable def diagGaussianLatent {d : ℕ} (μ : Fin d → ℝ) (v : Fin d → ℝ≥0) :
    Measure (Fin d → ℝ) := Measure.pi fun j ↦ gaussianReal (μ j) (v j)

/-- Definitional unfolding of `diagGaussianLatent`. -/
theorem diagGaussianLatent_def {d : ℕ} (μ : Fin d → ℝ) (v : Fin d → ℝ≥0) :
    diagGaussianLatent μ v = Measure.pi fun j ↦ gaussianReal (μ j) (v j) := (rfl)

/-- Diagonal-covariance Gaussian latent distribution on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def diagGaussianEuclidean {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℝ≥0) :
    Measure (EuclideanSpace ℝ (Fin d)) := Measure.map (WithLp.toLp 2) (diagGaussianLatent μ.ofLp v)

/-- Definitional unfolding of `diagGaussianEuclidean`. -/
theorem diagGaussianEuclidean_def {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℝ≥0) :
    diagGaussianEuclidean μ v = Measure.map (WithLp.toLp 2) (diagGaussianLatent μ.ofLp v) := (rfl)

/-- `stdGaussianLatent d` is a Borel probability measure on `Fin d → ℝ`. -/
instance instIsProbabilityMeasureStdGaussianLatent (d : ℕ) :
    IsProbabilityMeasure (stdGaussianLatent d) := by rw [stdGaussianLatent_def]; infer_instance

/-- `diagGaussianLatent μ v` is a Borel probability measure on `Fin d → ℝ`. -/
instance instIsProbabilityMeasureDiagGaussianLatent {d : ℕ} (μ : Fin d → ℝ) (v : Fin d → ℝ≥0) :
    IsProbabilityMeasure (diagGaussianLatent μ v) := by rw [diagGaussianLatent_def]; infer_instance

/-- `diagGaussianEuclidean μ v` is a Borel probability measure on `EuclideanSpace ℝ (Fin d)`. -/
instance instIsProbabilityMeasureDiagGaussianEuclidean {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ≥0) : IsProbabilityMeasure (diagGaussianEuclidean μ v) := by
  rw [diagGaussianEuclidean_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable).mpr inferInstance

/-- Zero mean and unit variances recover `stdGaussianLatent d`. -/
@[simp, grind =]
theorem diagGaussianLatent_zero_one (d : ℕ) :
    diagGaussianLatent (fun _ : Fin d ↦ 0) (fun _ ↦ 1) = stdGaussianLatent d := (rfl)

/-- Nonzero diagonal variances yield finite KL divergence against `stdGaussianLatent d`. -/
theorem klDiv_diagGaussianLatent_std_ne_top {d : ℕ} (μ : Fin d → ℝ) {v : Fin d → ℝ≥0}
    (hv : ∀ j, v j ≠ 0) :
    InformationTheory.klDiv (diagGaussianLatent μ v) (stdGaussianLatent d) ≠ ⊤ :=
  InformationTheory.klDiv_pi_gaussianReal_ne_top μ (fun _ ↦ 0) hv (fun _ ↦ one_ne_zero)

/-- Closed-form real-valued KL divergence from `diagGaussianLatent μ v` to `stdGaussianLatent d`:
$\frac{1}{2} \sum_{j=1}^d (v_j + \mu_j^2 - 1 - \ln v_j)$. -/
theorem toReal_klDiv_diagGaussianLatent_std {d : ℕ} (μ : Fin d → ℝ) {v : Fin d → ℝ≥0}
    (hv : ∀ j, v j ≠ 0) :
    (InformationTheory.klDiv (diagGaussianLatent μ v) (stdGaussianLatent d)).toReal =
      2⁻¹ * ∑ j : Fin d, ((v j : ℝ) + (μ j) ^ 2 - 1 - Real.log (v j)) := by
  rw [diagGaussianLatent_def, stdGaussianLatent_def,
    InformationTheory.toReal_klDiv_pi_gaussianReal μ (fun _ ↦ 0) hv (fun _ ↦ one_ne_zero)]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [NNReal.coe_one, one_div, Real.log_inv, sub_zero, div_one]; ring

/-- Extended-nonnegative closed-form KL divergence from `diagGaussianLatent μ v` to
`stdGaussianLatent d`. -/
theorem klDiv_diagGaussianLatent_std {d : ℕ} (μ : Fin d → ℝ) {v : Fin d → ℝ≥0}
    (hv : ∀ j, v j ≠ 0) :
    InformationTheory.klDiv (diagGaussianLatent μ v) (stdGaussianLatent d) =
      ENNReal.ofReal (2⁻¹ * ∑ j : Fin d, ((v j : ℝ) + (μ j) ^ 2 - 1 - Real.log (v j))) := by
  rw [← ENNReal.ofReal_toReal (klDiv_diagGaussianLatent_std_ne_top μ hv),
    toReal_klDiv_diagGaussianLatent_std μ hv]

/-- Coordinate projections `z ↦ z j` are integrable under `diagGaussianLatent μ v`. -/
theorem integrable_eval_diagGaussianLatent {d : ℕ} (μ : Fin d → ℝ) (v : Fin d → ℝ≥0)
    (j : Fin d) : Integrable (fun z : Fin d → ℝ ↦ z j) (diagGaussianLatent μ v) := by
  rw [diagGaussianLatent_def]
  have hpres := measurePreserving_eval (fun i ↦ gaussianReal (μ i) (v i)) j
  exact hpres.integrable_comp_of_integrable ((memLp_id_gaussianReal 2).integrable one_le_two)

/-- Coordinate expectation of `diagGaussianLatent μ v`: $\mathbb{E}[z_j] = \mu_j$. -/
@[simp]
theorem integral_eval_diagGaussianLatent {d : ℕ} (μ : Fin d → ℝ) (v : Fin d → ℝ≥0) (j : Fin d) :
    ∫ z, z j ∂(diagGaussianLatent μ v) = μ j := by
  rw [diagGaussianLatent_def]
  have hpres := measurePreserving_eval (fun i ↦ gaussianReal (μ i) (v i)) j
  rw [← integral_id_gaussianReal (μ := μ j) (v := v j), ← hpres.map_eq,
    integral_map hpres.measurable.aemeasurable (f := fun x ↦ x) aestronglyMeasurable_id]

/-- `id` on `EuclideanSpace ℝ (Fin d)` is Bochner-integrable under `diagGaussianEuclidean μ v`. -/
theorem integrable_id_diagGaussianEuclidean {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ≥0) : Integrable id (diagGaussianEuclidean μ v) := by
  rw [diagGaussianEuclidean_def,
    integrable_map_measure aestronglyMeasurable_id (WithLp.measurable_toLp 2 _).aemeasurable]
  exact Integrable.of_eval_piLp fun j ↦ integrable_eval_diagGaussianLatent μ.ofLp v j

/-- Bochner expectation $\mathbb{E}_{z \sim \mathcal{N}(\mu, \mathrm{diag}(v))}[z] = \mu$,
justifying latent mean encoding $z_i = \mathbb{E}_{q_\phi(z\mid x_i)}[z] = \mu(x_i)$. -/
@[simp, grind =]
theorem integral_id_diagGaussianEuclidean {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ≥0) : ∫ z, z ∂(diagGaussianEuclidean μ v) = μ := by
  rw [diagGaussianEuclidean_def, integral_map (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable
    (f := fun z ↦ z) aestronglyMeasurable_id]
  ext j; rw [eval_integral_piLp (fun i ↦ integrable_eval_diagGaussianLatent μ.ofLp v i) j]
  exact integral_eval_diagGaussianLatent μ.ofLp v j

private lemma map_affine_gaussianReal_std (m s : ℝ) :
    (gaussianReal 0 1).map (fun ξ ↦ m + s * ξ) =
      gaussianReal m (NNReal.mk (s ^ 2) (sq_nonneg s)) := by
  have hcomp : (fun ξ : ℝ ↦ m + s * ξ) = (m + ·) ∘ (s * ·) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, mul_zero, zero_add, mul_one]

/-- **Componentwise Affine Gaussian Pushforward**: pushing `stdGaussianLatent d` forward along
`ξ ↦ (j ↦ μ j + s j * ξ j)` yields `diagGaussianLatent μ (fun j ↦ ⟨(s j) ^ 2, sq_nonneg (s j)⟩)`.
-/
theorem map_affine_stdGaussianLatent {d : ℕ} (μ s : Fin d → ℝ) :
    Measure.map (fun ξ j ↦ μ j + s j * ξ j) (stdGaussianLatent d) =
      diagGaussianLatent μ (fun j ↦ ⟨(s j) ^ 2, sq_nonneg (s j)⟩) := by
  have hprob : ∀ j : Fin d,
      IsProbabilityMeasure ((gaussianReal 0 1).map (fun ξ ↦ μ j + s j * ξ)) :=
    fun _ ↦ (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  calc
    Measure.map (fun ξ j ↦ μ j + s j * ξ j) (stdGaussianLatent d) =
        Measure.pi (fun j ↦ (gaussianReal 0 1).map (fun ξ ↦ μ j + s j * ξ)) := by
      rw [stdGaussianLatent_def]
      exact Measure.pi_map_pi (f := fun j ξ ↦ μ j + s j * ξ) (fun _ ↦ by fun_prop)
    _ = diagGaussianLatent μ (fun j ↦ ⟨(s j) ^ 2, sq_nonneg (s j)⟩) :=
      congrArg Measure.pi (funext fun j ↦ map_affine_gaussianReal_std (μ j) (s j))

/-- **Repaired Root-Covariance Reparameterisation**: setting $z_j = \mu_j + \sqrt{v_j}\,\xi_j$ for
$\xi \sim \mathcal{N}(0, I_d)$ has exact law `diagGaussianLatent μ v`. -/
theorem map_sqrt_cov_stdGaussianLatent {d : ℕ} (μ : Fin d → ℝ) (v : Fin d → ℝ≥0) :
    Measure.map (fun ξ j ↦ μ j + Real.sqrt (v j) * ξ j) (stdGaussianLatent d) =
      diagGaussianLatent μ v := by
  rw [map_affine_stdGaussianLatent]
  exact congrArg (diagGaussianLatent μ) (funext fun j ↦ NNReal.eq (Real.sq_sqrt (v j).coe_nonneg))

/-- **Covariance-Matrix Reparameterisation Counterexample** on `Fin 2 → ℝ` with zero mean and
positive diagonal covariance $v = (4, 4)$: multiplying standard Gaussian noise
$\xi \sim \mathcal{N}(0, I_2)$ by covariance $4$ instead of $\sqrt{4} = 2$ yields
$\mathcal{N}(0, 16 I_2) \ne \mathcal{N}(0, 4 I_2)$. -/
theorem reparam_cov_matrix_ne_diagGaussianLatent :
    Measure.map (fun (ξ : Fin 2 → ℝ) (j : Fin 2) ↦ (0 : Fin 2 → ℝ) j + ((4 : ℝ≥0) : ℝ) * ξ j)
        (stdGaussianLatent 2) = diagGaussianLatent 0 (fun _ ↦ 16) ∧
    Measure.map (fun (ξ : Fin 2 → ℝ) (j : Fin 2) ↦ (0 : Fin 2 → ℝ) j + ((4 : ℝ≥0) : ℝ) * ξ j)
        (stdGaussianLatent 2) ≠ diagGaussianLatent 0 (fun _ ↦ 4) := by
  have hmap : Measure.map (fun (ξ : Fin 2 → ℝ) (j : Fin 2) ↦
      (0 : Fin 2 → ℝ) j + ((4 : ℝ≥0) : ℝ) * ξ j) (stdGaussianLatent 2) =
        diagGaussianLatent 0 (fun _ ↦ 16) := by
    rw [map_affine_stdGaussianLatent]
    refine congrArg (diagGaussianLatent 0) (funext fun _ ↦ NNReal.eq ?_)
    change (((4 : ℝ≥0) : ℝ) ^ 2) = (16 : ℝ); norm_num
  refine ⟨hmap, fun heq ↦ ?_⟩
  rw [hmap] at heq
  have heval := congrArg (Measure.map (Function.eval (0 : Fin 2))) heq
  simp only [diagGaussianLatent_def, Pi.zero_apply] at heval
  rw [(measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 16) 0).map_eq,
    (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 4) 0).map_eq] at heval
  have hvar := congrArg (variance id) heval
  rw [variance_id_gaussianReal, variance_id_gaussianReal] at hvar; norm_num at hvar

end DiagGaussianLatent

/-! ### $\beta$-VAE modified ELBO discrepancy, repaired identity, and $\beta$-annealing -/

section BetaVae

variable {X Z : Type*} [MeasurableSpace Z]

/-- $\beta$-weighted VAE objective
$\mathcal{L}_\beta(\theta, \phi; x) = \mathbb{E}_q[\ln p_\theta(x \mid z)] -
\beta D_{\mathrm{KL}}(q \,\|\, p)$. -/
noncomputable def betaVaeElbo (β : ℝ) (prior : Measure Z) (lik : X → Z → ℝ) (q : Measure Z)
    (x : X) : ℝ := (∫ z, Real.log (lik x z) ∂q) - β * (InformationTheory.klDiv q prior).toReal

/-- Definitional unfolding of `betaVaeElbo`. -/
theorem betaVaeElbo_def (β : ℝ) (prior : Measure Z) (lik : X → Z → ℝ) (q : Measure Z) (x : X) :
    betaVaeElbo β prior lik q x =
      (∫ z, Real.log (lik x z) ∂q) - β * (InformationTheory.klDiv q prior).toReal := (rfl)

/-- $\beta$-weighted marginal-posterior difference
$\ln p_\theta(x) - \beta D_{\mathrm{KL}}(q \,\|\, p_\theta(\cdot \mid x))$. -/
noncomputable def betaPosteriorDiff (β : ℝ) (prior : Measure Z) (lik : X → Z → ℝ) (q : Measure Z)
    (x : X) : ℝ :=
  Real.log (vaeMarginalLik prior lik x) -
    β * (InformationTheory.klDiv q (vaeBayesPosterior prior lik x)).toReal

/-- Definitional unfolding of `betaPosteriorDiff`. -/
theorem betaPosteriorDiff_def (β : ℝ) (prior : Measure Z) (lik : X → Z → ℝ) (q : Measure Z)
    (x : X) : betaPosteriorDiff β prior lik q x = Real.log (vaeMarginalLik prior lik x) -
      β * (InformationTheory.klDiv q (vaeBayesPosterior prior lik x)).toReal := (rfl)

/-- At $\beta = 1$, `betaVaeElbo` coincides with `vaeElbo`. -/
@[simp, grind =]
theorem betaVaeElbo_one_eq_vaeElbo (prior : Measure Z) (lik : X → Z → ℝ) (q : Measure Z)
    (x : X) : betaVaeElbo 1 prior lik q x = vaeElbo prior lik q x := by
  simp [betaVaeElbo_def, vaeElbo_def]

/-- At $\beta = 1$, `betaPosteriorDiff` coincides with `vaeElbo` under ELBO regularity. -/
theorem betaPosteriorDiff_one_eq_vaeElbo (prior : Measure Z) [IsProbabilityMeasure prior]
    {lik : X → Z → ℝ} {q : Measure Z} [IsProbabilityMeasure q] {x : X}
    (hlik_pos : ∀ z, 0 < lik x z) (hlik_int : Integrable (lik x) prior)
    (hkl : InformationTheory.klDiv q prior ≠ ⊤)
    (hlog_int : Integrable (fun z ↦ Real.log (lik x z)) q) :
    betaPosteriorDiff 1 prior lik q x = vaeElbo prior lik q x := by
  rw [betaPosteriorDiff_def, one_mul,
    vaeElbo_eq_log_marginal_sub_klDiv prior hlik_pos hlik_int hkl hlog_int]

/-- **Repaired $\beta$-VAE Identity**: for every $\beta \in \mathbb{R}$,
$\mathbb{E}_q[\ln p_\theta(x \mid z)] - \beta D_{\mathrm{KL}}(q \,\|\, p)
= \ln p_\theta(x) - D_{\mathrm{KL}}(q \,\|\, p_\theta(\cdot \mid x))
+ (1 - \beta) D_{\mathrm{KL}}(q \,\|\, p)$. -/
theorem betaVaeElbo_eq_log_marginal_sub (β : ℝ) (prior : Measure Z) [IsProbabilityMeasure prior]
    {lik : X → Z → ℝ} {q : Measure Z} [IsProbabilityMeasure q] {x : X}
    (hlik_pos : ∀ z, 0 < lik x z) (hlik_int : Integrable (lik x) prior)
    (hkl : InformationTheory.klDiv q prior ≠ ⊤)
    (hlog_int : Integrable (fun z ↦ Real.log (lik x z)) q) :
    betaVaeElbo β prior lik q x = Real.log (vaeMarginalLik prior lik x) -
      (InformationTheory.klDiv q (vaeBayesPosterior prior lik x)).toReal +
      (1 - β) * (InformationTheory.klDiv q prior).toReal := by
  have helbo := vaeElbo_eq_log_marginal_sub_klDiv prior hlik_pos hlik_int hkl hlog_int
  rw [vaeElbo_def] at helbo; rw [betaVaeElbo_def]; linarith

/-- **Exact $\beta$-VAE Discrepancy Formula**: `betaVaeElbo` minus `betaPosteriorDiff` equals
$(1 - \beta)\bigl(D_{\mathrm{KL}}(q \,\|\, p) -
D_{\mathrm{KL}}(q \,\|\, p_\theta(\cdot \mid x))\bigr)$. -/
theorem betaVaeElbo_sub_betaPosteriorDiff (β : ℝ) (prior : Measure Z) [IsProbabilityMeasure prior]
    {lik : X → Z → ℝ} {q : Measure Z} [IsProbabilityMeasure q] {x : X}
    (hlik_pos : ∀ z, 0 < lik x z) (hlik_int : Integrable (lik x) prior)
    (hkl : InformationTheory.klDiv q prior ≠ ⊤)
    (hlog_int : Integrable (fun z ↦ Real.log (lik x z)) q) :
    betaVaeElbo β prior lik q x - betaPosteriorDiff β prior lik q x =
      (1 - β) * ((InformationTheory.klDiv q prior).toReal -
        (InformationTheory.klDiv q (vaeBayesPosterior prior lik x)).toReal) := by
  rw [betaVaeElbo_eq_log_marginal_sub β prior hlik_pos hlik_int hkl hlog_int,
    betaPosteriorDiff_def]; ring

/-- When $\beta \ge 1$, `betaVaeElbo` remains a valid lower bound on $\ln p_\theta(x)$. -/
theorem betaVaeElbo_le_log_marginal_of_one_le {β : ℝ} (hβ : 1 ≤ β) (prior : Measure Z)
    [IsProbabilityMeasure prior] {lik : X → Z → ℝ} {q : Measure Z} [IsProbabilityMeasure q]
    {x : X} (hlik_pos : ∀ z, 0 < lik x z) (hlik_int : Integrable (lik x) prior)
    (hkl : InformationTheory.klDiv q prior ≠ ⊤)
    (hlog_int : Integrable (fun z ↦ Real.log (lik x z)) q) :
    betaVaeElbo β prior lik q x ≤ Real.log (vaeMarginalLik prior lik x) := by
  have h1 : betaVaeElbo β prior lik q x ≤ vaeElbo prior lik q x := by
    rw [betaVaeElbo_def, vaeElbo_def]
    have hnn : 0 ≤ (InformationTheory.klDiv q prior).toReal := ENNReal.toReal_nonneg
    nlinarith
  exact h1.trans (vaeElbo_le_log_marginal prior hlik_pos hlik_int hkl hlog_int)

private lemma gaussianPDFReal_symm (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal x v m = gaussianPDFReal m v x := by
  simp only [gaussianPDFReal]; congr 2; ring

private lemma gaussianPDFReal_zero_one_mul_at_two (z : ℝ) :
    gaussianPDFReal 0 1 z * gaussianPDFReal z 1 2 =
      ((2 * Real.sqrt π)⁻¹ * Real.exp (-1)) * gaussianPDFReal 1 (2⁻¹ : ℝ≥0) z := by
  have hsqrt : (Real.sqrt (2 * π * (1 : ℝ≥0)))⁻¹ * (Real.sqrt (2 * π * (1 : ℝ≥0)))⁻¹ =
      (2 * Real.sqrt π)⁻¹ * (Real.sqrt (2 * π * (2⁻¹ : ℝ≥0)))⁻¹ := by
    have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
    have h1 : (2 : ℝ) * π * ((1 : ℝ≥0) : ℝ) = 2 * π := by push_cast; ring
    have h2 : (2 : ℝ) * π * ((2⁻¹ : ℝ≥0) : ℝ) = π := by push_cast; ring
    rw [h1, h2, ← mul_inv, Real.mul_self_sqrt h2pi]
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [Real.sq_sqrt Real.pi_pos.le]
  have hexp :
      Real.exp (-(z - 0) ^ 2 / (2 * (1 : ℝ≥0))) * Real.exp (-(2 - z) ^ 2 / (2 * (1 : ℝ≥0))) =
        Real.exp (-1) * Real.exp (-(z - 1) ^ 2 / (2 * (2⁻¹ : ℝ≥0))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  calc
    gaussianPDFReal 0 1 z * gaussianPDFReal z 1 2 =
        ((Real.sqrt (2 * π * (1 : ℝ≥0)))⁻¹ * (Real.sqrt (2 * π * (1 : ℝ≥0)))⁻¹) *
          (Real.exp (-(z - 0) ^ 2 / (2 * (1 : ℝ≥0))) *
            Real.exp (-(2 - z) ^ 2 / (2 * (1 : ℝ≥0)))) := by simp only [gaussianPDFReal]; ring
    _ = ((2 * Real.sqrt π)⁻¹ * Real.exp (-1)) * gaussianPDFReal 1 (2⁻¹ : ℝ≥0) z := by
      rw [hsqrt, hexp]; simp only [gaussianPDFReal]; ring

private lemma integrable_unit_gaussian_lik (x : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    Integrable (fun z ↦ gaussianPDFReal z 1 x) P := by
  have hmeas : AEMeasurable (fun z ↦ gaussianPDFReal z 1 x) P := by
    simp_rw [gaussianPDFReal_symm x 1]; exact (measurable_gaussianPDFReal x 1).aemeasurable
  refine Integrable.of_mem_Icc 0 (Real.sqrt (2 * π * (1 : ℝ≥0)))⁻¹ hmeas (ae_of_all _ fun z ↦ ?_)
  refine ⟨gaussianPDFReal_nonneg z 1 x, ?_⟩
  rw [gaussianPDFReal]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (x - z))) (by positivity)))

private lemma integrable_log_unit_gaussian_lik (x m : ℝ) (v : ℝ≥0) :
    Integrable (fun z ↦ Real.log (gaussianPDFReal z 1 x)) (gaussianReal m v) := by
  have heq : (fun z ↦ Real.log (gaussianPDFReal z 1 x)) =
      fun z ↦ Real.log (Real.sqrt (2 * π * (1 : ℝ≥0)))⁻¹ - (z - x) ^ 2 / 2 := by
    ext z; rw [gaussianPDFReal, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    push_cast; ring
  rw [heq]
  exact (integrable_const _).sub
    ((InformationTheory.integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) x).div_const 2)

/-- Exact conjugate Gaussian Bayes posterior: under standard Gaussian prior `gaussianReal 0 1` and
unit-variance Gaussian decoder likelihood `fun x z ↦ gaussianPDFReal z 1 x` at `x = 2`, the Bayes
posterior equals `gaussianReal 1 (2⁻¹ : ℝ≥0)`. -/
theorem vaeBayesPosterior_gaussianReal_unit :
    vaeBayesPosterior (gaussianReal 0 1) (fun x z ↦ gaussianPDFReal z 1 x) 2 =
      gaussianReal 1 (2⁻¹ : ℝ≥0) := by
  let c : ℝ := (2 * Real.sqrt π)⁻¹ * Real.exp (-1)
  have hc_pos : 0 < c := by positivity
  have hmarg : vaeMarginalLik (gaussianReal 0 1) (fun x z ↦ gaussianPDFReal z 1 x) 2 = c := by
    rw [vaeMarginalLik_def, integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul, gaussianPDFReal_zero_one_mul_at_two]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one 1 (by norm_num), mul_one]
  have hhalf_ne : (2⁻¹ : ℝ≥0) ≠ 0 := by norm_num
  rw [vaeBayesPosterior_def, hmarg, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    gaussianReal_of_var_ne_zero 1 hhalf_ne,
    ← withDensity_mul volume (measurable_gaussianPDF 0 1) (by fun_prop)]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z)]
  congr 1
  calc
    gaussianPDFReal 0 1 z * (gaussianPDFReal z 1 2 / c) =
        (gaussianPDFReal 0 1 z * gaussianPDFReal z 1 2) / c := (mul_div_assoc _ _ _).symm
    _ = (c * gaussianPDFReal 1 (2⁻¹ : ℝ≥0) z) / c := by rw [gaussianPDFReal_zero_one_mul_at_two]
    _ = gaussianPDFReal 1 (2⁻¹ : ℝ≥0) z := mul_div_cancel_left₀ _ hc_pos.ne'

/-- For every weight $\beta \ne 1$, `betaVaeElbo ≠ betaPosteriorDiff` on the canonical Gaussian
model (`prior = gaussianReal 0 1`, `lik x z = gaussianPDFReal z 1 x`, `q = gaussianReal 1 (2⁻¹)`,
`x = 2`). -/
theorem betaVaeElbo_ne_betaPosteriorDiff_gaussian {β : ℝ} (hβ : β ≠ 1) :
    betaVaeElbo β (gaussianReal 0 1) (fun x z ↦ gaussianPDFReal z 1 x)
        (gaussianReal 1 (2⁻¹ : ℝ≥0)) 2 ≠
      betaPosteriorDiff β (gaussianReal 0 1) (fun x z ↦ gaussianPDFReal z 1 x)
        (gaussianReal 1 (2⁻¹ : ℝ≥0)) 2 := by
  have hhalf_ne : (2⁻¹ : ℝ≥0) ≠ 0 := by norm_num
  have hpos : ∀ z : ℝ, 0 < gaussianPDFReal z 1 2 := fun z ↦ gaussianPDFReal_pos z 1 2 one_ne_zero
  have hint := integrable_unit_gaussian_lik 2 (gaussianReal 0 1)
  have hkl_fin := InformationTheory.klDiv_gaussianReal_ne_top (m₁ := 1) (m₂ := 0)
    hhalf_ne one_ne_zero
  have hlog := integrable_log_unit_gaussian_lik 2 1 (2⁻¹ : ℝ≥0)
  have hsub := betaVaeElbo_sub_betaPosteriorDiff β (gaussianReal 0 1)
    (lik := fun x z ↦ gaussianPDFReal z 1 x) (x := 2) hpos hint hkl_fin hlog
  rw [vaeBayesPosterior_gaussianReal_unit, InformationTheory.klDiv_self, ENNReal.toReal_zero,
    sub_zero] at hsub
  have hne_meas : gaussianReal 1 (2⁻¹ : ℝ≥0) ≠ gaussianReal 0 1 := fun heq ↦ by
    have hm := congrArg (fun μ : Measure ℝ ↦ ∫ z, z ∂μ) heq
    rw [integral_id_gaussianReal, integral_id_gaussianReal] at hm; norm_num at hm
  have hkl_ne_zero :
      (InformationTheory.klDiv (gaussianReal 1 (2⁻¹ : ℝ≥0)) (gaussianReal 0 1)).toReal ≠ 0 := by
    rw [ne_eq, ENNReal.toReal_eq_zero_iff, not_or]
    exact ⟨InformationTheory.klDiv_eq_zero_iff.not.mpr hne_meas, hkl_fin⟩
  intro heq; rw [heq, sub_self] at hsub
  exact mul_ne_zero (sub_ne_zero.mpr hβ.symm) hkl_ne_zero hsub.symm

/-- **Gaussian Counterexample to the $\beta$-VAE Display**: there exist $\beta = 1/2 \ge 0$,
standard Gaussian prior $\mathcal{N}(0, 1)$, positive integrable Gaussian decoder likelihood
$p_\theta(x \mid z) = \mathcal{N}(x; z, 1)$, and Gaussian encoder
$q_\phi(z \mid x) = \mathcal{N}(1, 1/2)$ at $x = 2$ for which `betaVaeElbo ≠ betaPosteriorDiff`. -/
theorem betaVaeElbo_ne_betaPosteriorDiff_counterexample :
    ∃ (β : ℝ) (lik : ℝ → ℝ → ℝ) (q : Measure ℝ) (x : ℝ),
      0 ≤ β ∧ IsProbabilityMeasure q ∧ (∀ z, 0 < lik x z) ∧
        Integrable (lik x) (gaussianReal 0 1) ∧
        InformationTheory.klDiv q (gaussianReal 0 1) ≠ ⊤ ∧
        Integrable (fun z ↦ Real.log (lik x z)) q ∧
        betaVaeElbo β (gaussianReal 0 1) lik q x ≠
          betaPosteriorDiff β (gaussianReal 0 1) lik q x := by
  have hhalf_ne : (2⁻¹ : ℝ≥0) ≠ 0 := by norm_num
  exact ⟨1 / 2, fun x z ↦ gaussianPDFReal z 1 x, gaussianReal 1 (2⁻¹ : ℝ≥0), 2,
    by norm_num, inferInstance, fun z ↦ gaussianPDFReal_pos z 1 2 one_ne_zero,
    integrable_unit_gaussian_lik 2 (gaussianReal 0 1),
    InformationTheory.klDiv_gaussianReal_ne_top hhalf_ne one_ne_zero,
    integrable_log_unit_gaussian_lik 2 1 (2⁻¹ : ℝ≥0),
    betaVaeElbo_ne_betaPosteriorDiff_gaussian (by norm_num)⟩

/-- Piecewise-constant $\beta$-annealing schedule starting at `βi`, incrementing by `βa` every
`βs` epochs, and capped at `βf`. -/
def betaAnnealSchedule (βi βf βa : ℝ) (βs epoch : ℕ) : ℝ :=
  min βf (βi + βa * ((epoch / βs : ℕ) : ℝ))

/-- Definitional unfolding of `betaAnnealSchedule`. -/
theorem betaAnnealSchedule_def (βi βf βa : ℝ) (βs epoch : ℕ) :
    betaAnnealSchedule βi βf βa βs epoch = min βf (βi + βa * ((epoch / βs : ℕ) : ℝ)) := (rfl)

/-- At `epoch = 0`, `betaAnnealSchedule` evaluates to `βi` whenever `βi ≤ βf`. -/
@[simp, grind =]
theorem betaAnnealSchedule_zero {βi βf : ℝ} (hβ : βi ≤ βf) (βa : ℝ) (βs : ℕ) :
    betaAnnealSchedule βi βf βa βs 0 = βi := by simp [betaAnnealSchedule_def, min_eq_right hβ]

/-- Advancing by one full interval `βs > 0` adds `βa` prior to saturation at `βf`. -/
theorem betaAnnealSchedule_add_step (βi βf βa : ℝ) {βs : ℕ} (hβs : 0 < βs) (epoch : ℕ) :
    betaAnnealSchedule βi βf βa βs (epoch + βs) =
      min βf (βi + βa * (((epoch / βs : ℕ) : ℝ) + 1)) := by
  rw [betaAnnealSchedule_def, Nat.add_div_right epoch hβs, Nat.cast_add, Nat.cast_one]

/-- For `0 ≤ βa`, `betaAnnealSchedule βi βf βa βs` is monotone in `epoch`. -/
theorem monotone_betaAnnealSchedule (βi βf : ℝ) {βa : ℝ} (hβa : 0 ≤ βa) (βs : ℕ) :
    Monotone (betaAnnealSchedule βi βf βa βs) := by
  intro e₁ e₂ he; rw [betaAnnealSchedule_def, betaAnnealSchedule_def]
  refine min_le_min_left βf ?_
  have hdiv : ((e₁ / βs : ℕ) : ℝ) ≤ ((e₂ / βs : ℕ) : ℝ) := mod_cast Nat.div_le_div_right he
  nlinarith

/-- Whenever `βi ≤ βf` and `0 ≤ βa`, the annealed weight stays within `[βi, βf]`. -/
theorem betaAnnealSchedule_mem_Icc {βi βf βa : ℝ} (hβ : βi ≤ βf) (hβa : 0 ≤ βa)
    (βs epoch : ℕ) : betaAnnealSchedule βi βf βa βs epoch ∈ Set.Icc βi βf := by
  rw [betaAnnealSchedule_def, Set.mem_Icc]
  have hinc : 0 ≤ βa * ((epoch / βs : ℕ) : ℝ) := mul_nonneg hβa (Nat.cast_nonneg _)
  exact ⟨le_min hβ (by linarith), min_le_left _ _⟩

/-- Under `(βi, βf, βs, βa) = (0, 1, 10, 1/10)`, the schedule equals `1` for all `100 ≤ epoch`. -/
theorem betaAnnealSchedule_benchmark_eq_one {epoch : ℕ} (hepoch : 100 ≤ epoch) :
    betaAnnealSchedule 0 1 (1 / 10) 10 epoch = 1 := by
  rw [betaAnnealSchedule_def, min_eq_left_iff]
  have hdiv : (10 : ℕ) ≤ epoch / 10 := (Nat.le_div_iff_mul_le (by norm_num)).mpr hepoch
  have hcast : (10 : ℝ) ≤ ((epoch / 10 : ℕ) : ℝ) := mod_cast hdiv
  linarith

end BetaVae

/-! ### BO-VAE latent expected objective and positive-probability optimality -/

section LatentExpectedObj

variable {X Z : Type*} [MeasurableSpace X]

/-- BO-VAE latent expected objective $g(z) = \mathbb{E}_{x \sim p_\theta(\cdot \mid z)}[f(x)]$. -/
noncomputable def latentExpectedObj (dec : Z → Measure X) (f : X → ℝ) (z : Z) : ℝ :=
  ∫ x, f x ∂(dec z)

/-- Definitional unfolding of `latentExpectedObj`. -/
theorem latentExpectedObj_def (dec : Z → Measure X) (f : X → ℝ) (z : Z) :
    latentExpectedObj dec f z = ∫ x, f x ∂(dec z) := (rfl)

/-- **Latent Expected Objective Lower Bound**: if `dec z` is a probability measure supported on `S`
(`dec z Sᶜ = 0`) and `f` is bounded below on `S` and `dec z`-integrable, then
$\inf_{x \in S} f(x) \le \mathbb{E}_{x \sim \mathrm{dec}(z)}[f(x)]$. -/
theorem sInf_le_latentExpectedObj (dec : Z → Measure X) {f : X → ℝ} {S : Set X} {z : Z}
    [IsProbabilityMeasure (dec z)] (hS_bdd : BddBelow (f '' S)) (hsupp : dec z Sᶜ = 0)
    (hf_int : Integrable f (dec z)) :
    sInf (f '' S) ≤ latentExpectedObj dec f z := by
  have hae : ∀ᵐ x ∂(dec z), sInf (f '' S) ≤ f x := by
    filter_upwards [ae_iff.mpr hsupp] with x hx
    exact csInf_le hS_bdd (Set.mem_image_of_mem f hx)
  calc
    sInf (f '' S) = ∫ _, sInf (f '' S) ∂(dec z) := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ ∫ x, f x ∂(dec z) := integral_mono_ae (integrable_const _) hf_int hae

/-- **Latent-Space Infimum Lower Bound**: across any nonempty latent set `Zset` whose decoded laws
are probability measures supported on `S` with integrable `f`,
$\inf_{x \in S} f(x) \le \inf_{z \in Z_{\mathrm{set}}} \mathbb{E}_{\mathrm{dec}(z)}[f]$. -/
theorem sInf_le_sInf_latentExpectedObj (dec : Z → Measure X) {f : X → ℝ} {S : Set X}
    {Zset : Set Z} (hZ : Zset.Nonempty) (hS_bdd : BddBelow (f '' S))
    (hdec : ∀ z ∈ Zset, IsProbabilityMeasure (dec z) ∧ dec z Sᶜ = 0 ∧ Integrable f (dec z)) :
    sInf (f '' S) ≤ sInf (latentExpectedObj dec f '' Zset) := by
  refine le_csInf (hZ.image (latentExpectedObj dec f)) ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hprob, hsupp, hf_int⟩ := hdec z hz
  exact sInf_le_latentExpectedObj dec hS_bdd hsupp hf_int

/-- **Exact Attainment Characterization**: under a probability decoder law `dec z` supported on `S`,
`latentExpectedObj dec f z = sInf (f '' S)` holds iff `f = sInf (f '' S)` `dec z`-a.e. -/
theorem latentExpectedObj_eq_sInf_iff (dec : Z → Measure X) {f : X → ℝ} {S : Set X} {z : Z}
    [IsProbabilityMeasure (dec z)] (hS_bdd : BddBelow (f '' S)) (hsupp : dec z Sᶜ = 0)
    (hf_int : Integrable f (dec z)) :
    latentExpectedObj dec f z = sInf (f '' S) ↔ ∀ᵐ x ∂(dec z), f x = sInf (f '' S) := by
  have hle : (fun _ : X ↦ sInf (f '' S)) ≤ᵐ[dec z] f := by
    filter_upwards [ae_iff.mpr hsupp] with x hx
    exact csInf_le hS_bdd (Set.mem_image_of_mem f hx)
  have hconst : ∫ _, sInf (f '' S) ∂(dec z) = sInf (f '' S) := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  calc
    latentExpectedObj dec f z = sInf (f '' S) ↔
        ∫ _, sInf (f '' S) ∂(dec z) = ∫ x, f x ∂(dec z) := by
      rw [latentExpectedObj_def, hconst, eq_comm]
    _ ↔ (fun _ : X ↦ sInf (f '' S)) =ᵐ[dec z] f :=
      integral_eq_iff_of_ae_le (integrable_const _) hf_int hle
    _ ↔ ∀ᵐ x ∂(dec z), f x = sInf (f '' S) := eventually_congr (ae_of_all _ fun _ ↦ eq_comm)

/-- **Positive-Probability Minimizer Necessity**: if `xStar ∈ S` is the unique global minimizer of
`f` on `S` (`∀ x ∈ S, f x ≤ f xStar ↔ x = xStar`), `{xStar}` is measurable, and some `z ∈ Zset`
attains `latentExpectedObj dec f z = sInf (f '' S)` under a probability decoder supported on `S`,
then `dec z {xStar} = 1` and `0 < dec z {xStar}`. -/
theorem exists_pos_prob_minimizer_of_latent_attainment (dec : Z → Measure X) {f : X → ℝ}
    {S : Set X} {Zset : Set Z} {xStar : X} (hxStar_meas : MeasurableSet ({xStar} : Set X))
    (hxStar_mem : xStar ∈ S) (hxStar_min : ∀ x ∈ S, f x ≤ f xStar ↔ x = xStar)
    (hatt : ∃ z ∈ Zset, IsProbabilityMeasure (dec z) ∧ dec z Sᶜ = 0 ∧
      Integrable f (dec z) ∧ latentExpectedObj dec f z = sInf (f '' S)) :
    ∃ z ∈ Zset, dec z {xStar} = 1 ∧ 0 < dec z {xStar} := by
  have hlb : ∀ x ∈ S, f xStar ≤ f x := fun x hx ↦ by
    by_contra hlt; push Not at hlt
    have heq : x = xStar := (hxStar_min x hx).mp hlt.le
    subst heq; exact lt_irrefl _ hlt
  have hS_bdd : BddBelow (f '' S) := ⟨f xStar, by rintro _ ⟨x, hx, rfl⟩; exact hlb x hx⟩
  have hsInf : sInf (f '' S) = f xStar :=
    le_antisymm (csInf_le hS_bdd (Set.mem_image_of_mem f hxStar_mem))
      (le_csInf ⟨f xStar, Set.mem_image_of_mem f hxStar_mem⟩
        (by rintro _ ⟨x, hx, rfl⟩; exact hlb x hx))
  obtain ⟨z, hz, hprob, hsupp, hf_int, heq⟩ := hatt
  have hae_val := (latentExpectedObj_eq_sInf_iff dec hS_bdd hsupp hf_int).mp heq
  have hae_star : ∀ᵐ x ∂(dec z), x ∈ ({xStar} : Set X) := by
    filter_upwards [ae_iff.mpr hsupp, hae_val] with x hx hfx
    rw [Set.mem_singleton_iff, ← hxStar_min x hx, ← hsInf, hfx]
  have hcompl : dec z ({xStar} : Set X)ᶜ = 0 := ae_iff.mp hae_star
  have hmass : dec z {xStar} = 1 := by
    have hsum := measure_add_measure_compl (μ := dec z) hxStar_meas
    rw [hcompl, add_zero, hprob.measure_univ] at hsum; exact hsum
  exact ⟨z, hz, hmass, hmass ▸ zero_lt_one⟩

end LatentExpectedObj

/-! ### Soft and hard triplet deep metric loss and DML-ELBO -/

section TripletLoss

/-- Positive set $\mathcal{D}_p(x^{(b)}; \eta) = \{x \in D : |f(x^{(b)}) - f(x)| < \eta\}$. -/
def posTripletSet {X : Type*} (D : Set X) (f : X → ℝ) (xb : X) (η : ℝ) : Set X :=
  {x ∈ D | |f xb - f x| < η}

/-- Definitional unfolding of `posTripletSet`. -/
theorem posTripletSet_def {X : Type*} (D : Set X) (f : X → ℝ) (xb : X) (η : ℝ) :
    posTripletSet D f xb η = {x ∈ D | |f xb - f x| < η} := (rfl)

/-- Membership characterization for `posTripletSet`. -/
@[simp, grind =]
theorem mem_posTripletSet_iff {X : Type*} {D : Set X} {f : X → ℝ} {xb x : X} {η : ℝ} :
    x ∈ posTripletSet D f xb η ↔ x ∈ D ∧ |f xb - f x| < η := Iff.rfl

/-- Negative set $\mathcal{D}_n(x^{(b)}; \eta) = \{x \in D : |f(x^{(b)}) - f(x)| \ge \eta\}$. -/
def negTripletSet {X : Type*} (D : Set X) (f : X → ℝ) (xb : X) (η : ℝ) : Set X :=
  {x ∈ D | η ≤ |f xb - f x|}

/-- Definitional unfolding of `negTripletSet`. -/
theorem negTripletSet_def {X : Type*} (D : Set X) (f : X → ℝ) (xb : X) (η : ℝ) :
    negTripletSet D f xb η = {x ∈ D | η ≤ |f xb - f x|} := (rfl)

/-- Membership characterization for `negTripletSet`. -/
@[simp, grind =]
theorem mem_negTripletSet_iff {X : Type*} {D : Set X} {f : X → ℝ} {xb x : X} {η : ℝ} :
    x ∈ negTripletSet D f xb η ↔ x ∈ D ∧ η ≤ |f xb - f x| := Iff.rfl

/-- `posTripletSet` and `negTripletSet` exhaust `D`. -/
theorem posTripletSet_union_negTripletSet {X : Type*} (D : Set X) (f : X → ℝ) (xb : X) (η : ℝ) :
    posTripletSet D f xb η ∪ negTripletSet D f xb η = D := by
  ext x
  simp only [Set.mem_union, mem_posTripletSet_iff, mem_negTripletSet_iff, ← and_or_left,
    lt_or_ge, and_true]

/-- `posTripletSet` and `negTripletSet` are disjoint. -/
theorem disjoint_posTripletSet_negTripletSet {X : Type*} (D : Set X) (f : X → ℝ) (xb : X)
    (η : ℝ) : Disjoint (posTripletSet D f xb η) (negTripletSet D f xb η) :=
  Set.disjoint_left.mpr fun _ hpos hneg ↦ (not_le_of_gt hpos.2) hneg.2

/-- Hyperbolic-tangent triplet smoothing function $f_\nu(a) = \tanh(a / (2\nu))$. -/
noncomputable def tripletSmooth (ν a : ℝ) : ℝ := Real.tanh (a / (2 * ν))

/-- Definitional unfolding of `tripletSmooth`. -/
theorem tripletSmooth_def (ν a : ℝ) : tripletSmooth ν a = Real.tanh (a / (2 * ν)) := (rfl)

/-- At $a = 0$, `tripletSmooth ν 0 = 0` for every `ν`. -/
@[simp, grind =]
theorem tripletSmooth_zero (ν : ℝ) : tripletSmooth ν 0 = 0 := by simp [tripletSmooth_def]

/-- Positive-pair weight $\omega_{ij} = f_\nu(\eta - |f(x_i) - f(x_j)|) / f_\nu(\eta)$. -/
noncomputable def tripletWeightPos {X : Type*} (f : X → ℝ) (η ν : ℝ) (xi xj : X) : ℝ :=
  tripletSmooth ν (η - |f xi - f xj|) / tripletSmooth ν η

/-- Definitional unfolding of `tripletWeightPos`. -/
theorem tripletWeightPos_def {X : Type*} (f : X → ℝ) (η ν : ℝ) (xi xj : X) :
    tripletWeightPos f η ν xi xj = tripletSmooth ν (η - |f xi - f xj|) / tripletSmooth ν η :=
  (rfl)

/-- Negative-pair weight $\omega_{ik} = f_\nu(|f(x_i) - f(x_k)| - \eta) / f_\nu(1 - \eta)$. -/
noncomputable def tripletWeightNeg {X : Type*} (f : X → ℝ) (η ν : ℝ) (xi xk : X) : ℝ :=
  tripletSmooth ν (|f xi - f xk| - η) / tripletSmooth ν (1 - η)

/-- Definitional unfolding of `tripletWeightNeg`. -/
theorem tripletWeightNeg_def {X : Type*} (f : X → ℝ) (η ν : ℝ) (xi xk : X) :
    tripletWeightNeg f η ν xi xk =
      tripletSmooth ν (|f xi - f xk| - η) / tripletSmooth ν (1 - η) := (rfl)

/-- Soft triplet loss on latent $\ell_p$ space `PiLp p (fun _ : Fin d ↦ ℝ)`. -/
noncomputable def softTripletLoss {X : Type*} {d : ℕ} (p : ℝ≥0∞) (f : X → ℝ) (η ν : ℝ)
    (xi xj xk : X) (zi zj zk : PiLp p (fun _ : Fin d ↦ ℝ)) : ℝ :=
  if |f xi - f xj| < η ∧ η ≤ |f xi - f xk| then
    Real.log (1 + Real.exp (‖zi - zj‖ - ‖zi - zk‖)) *
      tripletWeightPos f η ν xi xj * tripletWeightNeg f η ν xi xk
  else 0

/-- Definitional unfolding of `softTripletLoss`. -/
theorem softTripletLoss_def {X : Type*} {d : ℕ} (p : ℝ≥0∞) (f : X → ℝ) (η ν : ℝ)
    (xi xj xk : X) (zi zj zk : PiLp p (fun _ : Fin d ↦ ℝ)) :
    softTripletLoss p f η ν xi xj xk zi zj zk =
      if |f xi - f xj| < η ∧ η ≤ |f xi - f xk| then
        Real.log (1 + Real.exp (‖zi - zj‖ - ‖zi - zk‖)) *
          tripletWeightPos f η ν xi xj * tripletWeightNeg f η ν xi xk
      else 0 := (rfl)

/-- Deep-metric-learning modified dataset ELBO subtracting expected soft triplet losses under
independent encoder product measures. -/
noncomputable def vaeDmlDatasetElbo {X ι : Type*} [Fintype ι] {d : ℕ} (p : ℝ≥0∞)
    (prior : Measure (PiLp p (fun _ : Fin d ↦ ℝ)))
    (lik : X → PiLp p (fun _ : Fin d ↦ ℝ) → ℝ)
    (qEnc : X → Measure (PiLp p (fun _ : Fin d ↦ ℝ)))
    (f : X → ℝ) (η ν : ℝ) (xs : ι → X) : ℝ :=
  vaeDatasetElbo prior lik qEnc xs -
    ∑ i, ∑ j, ∑ k,
      ∫ zt, softTripletLoss p f η ν (xs i) (xs j) (xs k) zt.1 zt.2.1 zt.2.2
        ∂((qEnc (xs i)).prod ((qEnc (xs j)).prod (qEnc (xs k))))

/-- Definitional unfolding of `vaeDmlDatasetElbo`. -/
theorem vaeDmlDatasetElbo_def {X ι : Type*} [Fintype ι] {d : ℕ} (p : ℝ≥0∞)
    (prior : Measure (PiLp p (fun _ : Fin d ↦ ℝ)))
    (lik : X → PiLp p (fun _ : Fin d ↦ ℝ) → ℝ)
    (qEnc : X → Measure (PiLp p (fun _ : Fin d ↦ ℝ)))
    (f : X → ℝ) (η ν : ℝ) (xs : ι → X) :
    vaeDmlDatasetElbo p prior lik qEnc f η ν xs = vaeDatasetElbo prior lik qEnc xs -
      ∑ i, ∑ j, ∑ k, ∫ zt, softTripletLoss p f η ν (xs i) (xs j) (xs k) zt.1 zt.2.1 zt.2.2
        ∂((qEnc (xs i)).prod ((qEnc (xs j)).prod (qEnc (xs k)))) := (rfl)

private lemma tanh_eq_one_sub_div (x : ℝ) :
    Real.tanh x = (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
  have hexp : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnum : Real.exp x - Real.exp (-x) = Real.exp x * (1 - Real.exp (-2 * x)) := by
    rw [mul_sub, mul_one, hexp]
  have hden : Real.exp x + Real.exp (-x) = Real.exp x * (1 + Real.exp (-2 * x)) := by
    rw [mul_add, mul_one, hexp]
  rw [Real.tanh_eq, hnum, hden, mul_div_mul_left _ _ (Real.exp_pos x).ne']

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [tanh_eq_one_sub_div]
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) (by positivity)

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [tanh_eq_one_sub_div]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (by positivity)

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (nhds 1) := by
  rw [funext tanh_eq_one_sub_div]
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-2 * x)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  have hlim : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)))
      atTop (nhds ((1 - 0) / (1 + 0))) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hexp) (by norm_num)
  have h1 : ((1 : ℝ) - 0) / (1 + 0) = 1 := by norm_num
  rw [h1] at hlim; exact hlim

/-- For `0 < ν` and `0 < a`, `tripletSmooth ν a` is strictly positive. -/
theorem tripletSmooth_pos {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) : 0 < tripletSmooth ν a :=
  tanh_pos_of_pos (div_pos ha (by positivity))

/-- For `0 < ν` and `0 ≤ a`, `tripletSmooth ν a` is nonnegative. -/
theorem tripletSmooth_nonneg {ν a : ℝ} (hν : 0 < ν) (ha : 0 ≤ a) : 0 ≤ tripletSmooth ν a :=
  tanh_nonneg_of_nonneg (div_nonneg ha (by positivity))

/-- On $|f(x_i) - f(x_k)| = \eta$, `tripletWeightNeg` vanishes for every `ν`. -/
@[simp, grind =]
theorem tripletWeightNeg_eq_zero_of_abs_sub_eq {X : Type*} {f : X → ℝ} {η : ℝ} (ν : ℝ)
    {xi xk : X} (hk : |f xi - f xk| = η) :
    tripletWeightNeg f η ν xi xk = 0 := by simp [tripletWeightNeg_def, hk]

/-- For `0 < η`, `η < 1`, and `0 < ν`, `softTripletLoss` is everywhere nonnegative. -/
theorem softTripletLoss_nonneg {X : Type*} {d : ℕ} (p : ℝ≥0∞) (f : X → ℝ) {η ν : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hν : 0 < ν) (xi xj xk : X)
    (zi zj zk : PiLp p (fun _ : Fin d ↦ ℝ)) :
    0 ≤ softTripletLoss p f η ν xi xj xk zi zj zk := by
  rw [softTripletLoss_def]
  split_ifs with h
  · obtain ⟨hj, hk⟩ := h
    have hlog := Real.log_pos (lt_add_of_pos_right 1 (Real.exp_pos (‖zi - zj‖ - ‖zi - zk‖)))
    have hwpos := div_pos (tripletSmooth_pos hν (sub_pos.mpr hj)) (tripletSmooth_pos hν hη0)
    have hwneg := div_nonneg (tripletSmooth_nonneg hν (sub_nonneg.mpr hk))
      (tripletSmooth_pos hν (sub_pos.mpr hη1)).le
    exact mul_nonneg (mul_nonneg hlog.le hwpos.le) hwneg
  · exact le_rfl

/-- For $1 \le p$ and fixed `(xi, xj, xk)`, `softTripletLoss` is continuous in `(zi, zj, zk)`. -/
theorem continuous_softTripletLoss {X : Type*} {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : X → ℝ)
    (η ν : ℝ) (xi xj xk : X) :
    Continuous (fun zt : PiLp p (fun _ : Fin d ↦ ℝ) × PiLp p (fun _ : Fin d ↦ ℝ) ×
      PiLp p (fun _ : Fin d ↦ ℝ) ↦ softTripletLoss p f η ν xi xj xk zt.1 zt.2.1 zt.2.2) := by
  simp_rw [softTripletLoss_def]; split_ifs
  · have hnorm₁ : Continuous (fun zt : PiLp p (fun _ : Fin d ↦ ℝ) × PiLp p (fun _ : Fin d ↦ ℝ) ×
        PiLp p (fun _ : Fin d ↦ ℝ) ↦ ‖zt.1 - zt.2.1‖) :=
      (continuous_fst.sub (continuous_fst.comp continuous_snd)).norm
    have hnorm₂ : Continuous (fun zt : PiLp p (fun _ : Fin d ↦ ℝ) × PiLp p (fun _ : Fin d ↦ ℝ) ×
        PiLp p (fun _ : Fin d ↦ ℝ) ↦ ‖zt.1 - zt.2.2‖) :=
      (continuous_fst.sub (continuous_snd.comp continuous_snd)).norm
    have hlog : Continuous (fun zt : PiLp p (fun _ : Fin d ↦ ℝ) × PiLp p (fun _ : Fin d ↦ ℝ) ×
        PiLp p (fun _ : Fin d ↦ ℝ) ↦ Real.log (1 + Real.exp (‖zt.1 - zt.2.1‖ - ‖zt.1 - zt.2.2‖))) :=
      (continuous_const.add (Real.continuous_exp.comp (hnorm₁.sub hnorm₂))).log
        (fun zt ↦ (by positivity : (0 : ℝ) < 1 + Real.exp (‖zt.1 - zt.2.1‖ - ‖zt.1 - zt.2.2‖)).ne')
    exact (hlog.mul continuous_const).mul continuous_const
  · exact continuous_const

/-- For `0 < η < 1` and `0 < ν`, `vaeDmlDatasetElbo` never exceeds `vaeDatasetElbo`. -/
theorem vaeDmlDatasetElbo_le_vaeDatasetElbo {X ι : Type*} [Fintype ι] {d : ℕ} (p : ℝ≥0∞)
    (prior : Measure (PiLp p (fun _ : Fin d ↦ ℝ))) (lik : X → PiLp p (fun _ : Fin d ↦ ℝ) → ℝ)
    (qEnc : X → Measure (PiLp p (fun _ : Fin d ↦ ℝ))) (f : X → ℝ) {η ν : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hν : 0 < ν) (xs : ι → X) :
    vaeDmlDatasetElbo p prior lik qEnc f η ν xs ≤ vaeDatasetElbo prior lik qEnc xs := by
  rw [vaeDmlDatasetElbo_def]
  refine sub_le_self _ (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun k _ ↦ integral_nonneg fun zt ↦ ?_)
  exact softTripletLoss_nonneg p f hη0 hη1 hν (xs i) (xs j) (xs k) zt.1 zt.2.1 zt.2.2

/-- **Repaired Right-Hand Smoothing Limit**: for `0 < a`, `tripletSmooth ν a → 1` as `ν → 0⁺`. -/
theorem tendsto_tripletSmooth_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ν : ℝ ↦ tripletSmooth ν a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have harg : (fun ν : ℝ ↦ a / (2 * ν)) = fun ν : ℝ ↦ (a / 2) * ν⁻¹ := funext fun _ ↦ by ring
  have htop : Tendsto (fun ν : ℝ ↦ a / (2 * ν)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    rw [harg]; exact Tendsto.const_mul_atTop (half_pos ha) tendsto_inv_nhdsGT_zero
  exact tendsto_tanh_atTop.comp htop

/-- Left-hand smoothing limit: for `0 < a`, `tripletSmooth ν a → -1` as `ν → 0⁻`. -/
theorem tendsto_tripletSmooth_nhdsLT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ν : ℝ ↦ tripletSmooth ν a) (nhdsWithin 0 (Set.Iio 0)) (nhds (-1)) := by
  have hneg : (fun ν : ℝ ↦ tripletSmooth ν a) = fun ν : ℝ ↦ -tripletSmooth (-ν) a := by
    ext ν; simp only [tripletSmooth_def]
    have hdiv : a / (2 * ν) = -(a / (2 * -ν)) := by ring
    rw [hdiv, Real.tanh_neg]
  have hmap : Tendsto (fun ν : ℝ ↦ -ν) (nhdsWithin 0 (Set.Iio 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_neg (0 : ℝ)).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with ν hν using neg_pos.mpr hν⟩
  rw [hneg]; exact (tendsto_tripletSmooth_nhdsGT_zero ha).comp hmap |>.neg

/-- **Repaired Soft-to-Hard Triplet Limit**: when `0 < η < 1`, $|f(x_i) - f(x_j)| < \eta$, and
strict negative separation $\eta < |f(x_i) - f(x_k)|$ holds, `softTripletLoss` converges as
$\nu \to 0^+$ to $\ln(1 + \exp(\|z_i - z_j\|_p - \|z_i - z_k\|_p))$. -/
theorem tendsto_softTripletLoss_nhdsGT_zero {X : Type*} {d : ℕ} (p : ℝ≥0∞) (f : X → ℝ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {xi xj xk : X} (hj : |f xi - f xj| < η)
    (hk : η < |f xi - f xk|) (zi zj zk : PiLp p (fun _ : Fin d ↦ ℝ)) :
    Tendsto (fun ν : ℝ ↦ softTripletLoss p f η ν xi xj xk zi zj zk) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.log (1 + Real.exp (‖zi - zj‖ - ‖zi - zk‖)))) := by
  have hwpos : Tendsto (fun ν : ℝ ↦ tripletWeightPos f η ν xi xj)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h := (tendsto_tripletSmooth_nhdsGT_zero (sub_pos.mpr hj)).div
      (tendsto_tripletSmooth_nhdsGT_zero hη0) one_ne_zero
    rwa [div_one] at h
  have hwneg : Tendsto (fun ν : ℝ ↦ tripletWeightNeg f η ν xi xk)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h := (tendsto_tripletSmooth_nhdsGT_zero (sub_pos.mpr hk)).div
      (tendsto_tripletSmooth_nhdsGT_zero (sub_pos.mpr hη1)) one_ne_zero
    rwa [div_one] at h
  have heq : (fun ν : ℝ ↦ softTripletLoss p f η ν xi xj xk zi zj zk) =
      fun ν : ℝ ↦ Real.log (1 + Real.exp (‖zi - zj‖ - ‖zi - zk‖)) *
        tripletWeightPos f η ν xi xj * tripletWeightNeg f η ν xi xk :=
    funext fun ν ↦ by rw [softTripletLoss_def, ite_eq_left ⟨hj, hk.le⟩]
  rw [heq]
  have hprod := ((tendsto_const_nhds
    (x := Real.log (1 + Real.exp (‖zi - zj‖ - ‖zi - zk‖)))).mul hwpos).mul hwneg
  rwa [mul_one, mul_one] at hprod

/-- **Boundary Counterexample for `softTripletLoss`** on $[-30, 30]^2 \subseteq \mathbb{R}^2$ with
continuous objective $f(x) = \|x\|_2^2$ and threshold $\eta = 1/100$: there exist points
$x_i, x_j, x_k \in [-30, 30]^2$ and latent vectors $z_i, z_j, z_k \in \mathbb{R}^2$ such that
$x_j \in \mathcal{D}_p(x_i; \eta)$, $x_k \in \mathcal{D}_n(x_i; \eta)$ with
$|f(x_i) - f(x_k)| = \eta$, and $\ln(1 + \exp(\|z_i - z_j\|_2 - \|z_i - z_k\|_2)) > 0$, yet
`softTripletLoss` vanishes identically for every $\nu > 0$. -/
theorem exists_boundary_softTripletLoss_eq_zero :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ), Continuous f ∧
      ∃ xi ∈ WithLp.ofLp ⁻¹' (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-30 : ℝ) 30),
        ∃ xj ∈ posTripletSet
            (WithLp.ofLp ⁻¹' (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-30 : ℝ) 30)) f xi (1 / 100),
          ∃ xk ∈ negTripletSet
              (WithLp.ofLp ⁻¹' (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-30 : ℝ) 30))
              f xi (1 / 100),
            ∃ zi zj zk : EuclideanSpace ℝ (Fin 2),
              |f xi - f xk| = 1 / 100 ∧
              0 < Real.log (1 + Real.exp (‖zi - zj‖ - ‖zi - zk‖)) ∧
              ∀ ν > 0, softTripletLoss 2 f (1 / 100) ν xi xj xk zi zj zk = 0 := by
  have hnorm_twenty : ‖(WithLp.toLp 2 ![1 / 20, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 / 400 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hnorm_ten : ‖(WithLp.toLp 2 ![1 / 10, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 / 100 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  refine ⟨fun x ↦ ‖x‖ ^ 2, continuous_norm.pow 2, 0, ?_, WithLp.toLp 2 ![1 / 20, 0], ?_,
    WithLp.toLp 2 ![1 / 10, 0], ?_, 0, WithLp.toLp 2 ![1, 0], 0, ?_, ?_, ?_⟩
  · intro i _; simp only [WithLp.ofLp_zero, Pi.zero_apply, Set.mem_Icc]; norm_num
  · refine ⟨fun i _ ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [Set.mem_Icc]
    · dsimp only; rw [norm_zero, hnorm_twenty]; norm_num
  · refine ⟨fun i _ ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [Set.mem_Icc]
    · dsimp only; rw [norm_zero, hnorm_ten]; norm_num
  · dsimp only; rw [norm_zero, hnorm_ten]; norm_num
  · exact Real.log_pos (lt_add_of_pos_right 1 (Real.exp_pos _))
  · intro ν _
    have hk : |‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 -
        ‖(WithLp.toLp 2 ![1 / 10, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2| = 1 / 100 := by
      rw [norm_zero, hnorm_ten]; norm_num
    rw [softTripletLoss_def, tripletWeightNeg_eq_zero_of_abs_sub_eq ν hk, mul_zero, ite_self]

end TripletLoss

end Papers.arxiv_2412_09183
