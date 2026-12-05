module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuto Miyatake, Kaoru Irie, Takeru Matsuda,
"Quantifying uncertainty in the numerical integration of evolution equations based on Bayesian
isotonic regression", arXiv:2411.08338 (v1), https://arxiv.org/abs/2411.08338. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Probability.Distributions.LogChiSquared
public import Papers.arxiv_2411_08338.ShrinkagePrior
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Basic

/-!
# Log-Chi-Squared Mixture Augmentation, Truncated-Normal Conditionals, and Gibbs Sweep

Formalization of Subsection 2.3.2, Table 1, Remark 5, Algorithm 1, and Remark 6 (lines 419–621) of
Yuto Miyatake, Kaoru Irie, and Takeru Matsuda, *"Quantifying uncertainty in the numerical
integration of evolution equations based on Bayesian isotonic regression"* (`arXiv:2411.08338v1`).

To sample the log-variance increments $\eta_1, \dots, \eta_n$ in closed form, Subsection 2.3.2
transforms the Gaussian residuals $r_i \sim \mathrm{N}(0, \sigma_i^2(\eta))$ into
$z_i = \log r_i^2 = \log \sigma_i^2(\eta) + \tilde{\varepsilon}_i$ where
$\tilde{\varepsilon}_i \stackrel{\mathrm{i.i.d.}}{\sim} \log \chi_1^2$ has density
$f(\tilde{\varepsilon}) = (2\pi)^{-1/2} \exp((\tilde{\varepsilon} - \exp(\tilde{\varepsilon})) / 2)$
(`\\eqref{pdf:double-exponential}`). Approximating $f$ by the 10-component Gaussian mixture model
$g(\tilde{\varepsilon}) = \sum_{k=1}^{10} w_k\,\mathrm{N}(\tilde{\varepsilon}; m_k, v_k^2)$ of
Omori et al. (2007) (`\\eqref{pdf:gmm}`, Table 1) and introducing component indicators
$s_i \in \{1, \dots, 10\}$ renders the full conditional distributions of $s_i$, $\eta_1$, and
$\eta_2, \dots, \eta_n$ closed categorical and truncated-normal distributions. Combining these
updates with the Gamma and GIG conditionals for $\Upsilon = (\nu, \tau, \xi, \lambda)$ yields the
full Gibbs sweep of Algorithm 1 together with the $O(n^2)$ recursive updates of Remark 6.

## Main declarations

- **Log-$\chi^2_1$ residual transformation (`\\eqref{pdf:double-exponential}`–line 441)**:
  - `logSqResidual`, `logChiSquaredLikelihood`, `hasLaw_logSqResidual_of_hasLaw_gaussianReal`,
    `logChiSquaredLikelihood_logSqResidual_eq`.
- **10-component Gaussian mixture model (`\\eqref{pdf:gmm}`, Table 1)**:
  - `omoriWeight`, `omoriMean`, `omoriVar`, `omoriSimplex`, `omoriVarNNReal`,
    `omoriMixturePDFReal`, `omoriMixtureMeasure`, `sum_omoriWeight_eq_one`,
    `isProbabilityMeasure_omoriMixtureMeasure`, `integral_id_omoriMixtureMeasure`,
    `integral_sq_omoriMixtureMeasure`.
- **Data-augmented joint posterior and component indicator conditional (Erratum 4)**:
  - `gmmResidualLikelihood`, `augmentedMixtureLikelihood`,
    `sum_augmentedMixtureLikelihood_eq_gmmResidualLikelihood`, `augmentedMixturePosteriorKernel`,
    `componentPosteriorProb`, `sum_componentPosteriorProb_eq_one`,
    `conditionalPosterior_componentIndicator`, `componentPosteriorProb_ne_prior_and_uniform`.
- **Truncated-normal full conditionals for $\eta_0$ and $\eta_j$ (`j > 0`) (Errata 5 & 6)**:
  - `etaZeroShift`, `etaZeroLikePrec`, `etaZeroLikeMean`, `etaZeroLikeVar`, `etaZeroPostMean`,
    `etaZeroPostVar`, `conditionalPosterior_eta_zero`, `displayedEtaZeroPostMean`,
    `etaZeroPostMean_ne_displayed`.
  - `etaPosShift`, `etaPosLikePrec`, `etaPosLikeMean`, `etaPosLikeVar`, `etaPosPostMean`,
    `etaPosPostVar`, `conditionalPosterior_eta_pos`, `displayedEtaPosPostVar`,
    `etaPosPostVar_ne_displayed`.
- **Remark 6 $O(n^2)$ recurrences, Algorithm 1 Gibbs sweep kernel, and invariance**:
  - Formalized in `Papers.arxiv_2411_08338.GibbsFiberBounds` and
    `Papers.arxiv_2411_08338.GibbsSampler` (`GibbsState`, `gibbsVarianceReadout`,
    `etaPosLikePrec_last`, `etaPosLikePrec_castSucc`, `etaPosShift_zero_eq`,
    `etaPosShift_succ_step`, `gibbsSweepKernel`, `isMarkovKernel_gibbsSweepKernel`,
    `invariant_gibbsSweepKernel`, `exists_mixtureGibbs_witness`).

## Source correspondence

- `Bayes_v1.tex` (`arXiv:2411.08338v1`):
  - Subsection 2.3.2, `\\eqref{pdf:double-exponential}`–line 441:
    `logSqResidual`, `logChiSquaredLikelihood`, `hasLaw_logSqResidual_of_hasLaw_gaussianReal`,
    `logChiSquaredLikelihood_logSqResidual_eq`.
  - Subsection 2.3.2, `\\eqref{pdf:gmm}` and Table 1 (lines 444–505):
    `omoriWeight`, `omoriMean`, `omoriVar`, `omoriSimplex`, `omoriVarNNReal`,
    `omoriMixturePDFReal`, `omoriMixtureMeasure`, `sum_omoriWeight_eq_one`,
    `isProbabilityMeasure_omoriMixtureMeasure`, `integral_id_omoriMixtureMeasure`,
    `integral_sq_omoriMixtureMeasure`.
  - Subsection 2.3.2, data augmentation `\eqref{eq:p_s}` and conditional for $s_i$ (lines 508–522):
    `gmmResidualLikelihood`, `augmentedMixtureLikelihood`,
    `sum_augmentedMixtureLikelihood_eq_gmmResidualLikelihood`, `augmentedMixturePosteriorKernel`,
    `componentPosteriorProb`, `sum_componentPosteriorProb_eq_one`,
    `conditionalPosterior_componentIndicator`, `componentPosteriorProb_ne_prior_and_uniform`.
  - Subsection 2.3.2, conditional posteriors for $\eta_1$ and $\eta_2, \dots, \eta_n$
    (lines 523–573): `etaZeroShift`, `etaZeroLikePrec`, `etaZeroLikeMean`, `etaZeroLikeVar`,
    `etaZeroPostMean`, `etaZeroPostVar`, `conditionalPosterior_eta_zero`,
    `displayedEtaZeroPostMean`, `etaZeroPostMean_ne_displayed`, `etaPosShift`,
    `etaPosLikePrec`, `etaPosLikeMean`, `etaPosLikeVar`, `etaPosPostMean`, `etaPosPostVar`,
    `conditionalPosterior_eta_pos`, `displayedEtaPosPostVar`, `etaPosPostVar_ne_displayed`.

## Formalization Notes

- **Full conditional distribution of the mixture indicator $s_i$ (`Bayes_v1.tex`, lines 520–521,
  `arXiv:2411.08338v1`)**: The text states that $s_i$ is independent of the other parameters and
  can be sampled from a uniform distribution with probability mass $w_k$. Once conditioned on
  $(\eta, z)$, Bayes' rule updates the prior weights $w_k$ by the Gaussian component likelihoods
  $\phi(z_i - \sum_{l \le i} \eta_l; m_k, v_k^2)$ (`conditionalPosterior_componentIndicator`),
  which differs strictly from both $w_k$ and the uniform mass $1/10$
  (`componentPosteriorProb_ne_prior_and_uniform`).
- **Numerator of the posterior mean $\mu_1$ for $\eta_1$ (`Bayes_v1.tex`, line 535,
  `arXiv:2411.08338v1`)**: The displayed formula writes
  $\mu_1 = (\tau_1 \tilde{\mu}_1 + \tilde{\mu}_1^2 \log \gamma^2) / (\tilde{w}_1^2 + \tau_1)$ with
  $\tilde{\mu}_1^2 \log \gamma^2$ instead of $\tilde{w}_1^2 \log \gamma^2$. Completing the square
  in the truncated normal prior $\mathrm{N}_{\ge \log \gamma^2}(\log \gamma^2, \tau_1)$ and normal
  likelihood $\mathrm{N}(\tilde{\mu}_1, \tilde{w}_1^2)$ yields
  `etaZeroPostMean = (τ₀ * μ̃₁ + w̃₁² * log γ²) / (w̃₁² + τ₀)` (`conditionalPosterior_eta_zero`),
  which differs strictly whenever $\tilde{\mu}_1^2 \ne \tilde{w}_1^2$ and $\log \gamma^2 \ne 0$
  (`etaZeroPostMean_ne_displayed`).
- **Numerator of the posterior variance $w_j^2$ for $\eta_j$ ($j \ge 2$) (`Bayes_v1.tex`, line 562,
  `arXiv:2411.08338v1`)**: The displayed formula writes
  $w_j^2 = \tilde{w}_j^2 \lambda \tau_1 / (\tilde{w}_j^2 + \lambda \tau_j)$ with $\tau_1$ in the
  numerator instead of $\tau_j$. Combining the prior variance $\lambda \tau_j$ with likelihood
  variance $\tilde{w}_j^2$ produces `etaPosPostVar = w̃ⱼ² * (λ * τⱼ) / (w̃ⱼ² + λ * τⱼ)`
  (`conditionalPosterior_eta_pos`), which differs strictly from the printed formula whenever
  $\tau_j \ne \tau_1$ (`etaPosPostVar_ne_displayed`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_08338

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Real Topology

/-! ### 1. Log-chi-squared transformation of Gaussian residuals -/

section LogChiSquaredTransform

/-- Log-squared residual vector $z_i = \log(r_i^2)$ transforming multiplicative scale into
additive location (`Bayes_v1.tex`, line 429). -/
def logSqResidual {n : ℕ} (r : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.log ((r i) ^ 2)

theorem logSqResidual_def {n : ℕ} (r : Fin n → ℝ) :
    logSqResidual r = fun i : Fin n ↦ Real.log ((r i) ^ 2) := rfl

@[simp, grind =]
theorem logSqResidual_apply {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    logSqResidual r i = Real.log ((r i) ^ 2) := rfl

/-- Exact log-$\chi^2_1$ likelihood $\prod_{i=1}^n f(z_i - \log \sigma_i^2(\eta))$ where
$f(\tilde{\varepsilon}) = (2\pi)^{-1/2} \exp((\tilde{\varepsilon} - \exp(\tilde{\varepsilon})) / 2)$
(`Bayes_v1.tex`, `\eqref{pdf:double-exponential}`–line 440). -/
def logChiSquaredLikelihood {n : ℕ} (η : Fin n → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, logChiSquaredPDFReal 1 (z i - Real.log (etaToVariance η i))

theorem logChiSquaredLikelihood_def {n : ℕ} (η : Fin n → ℝ) (z : Fin n → ℝ) :
    logChiSquaredLikelihood η z =
      ∏ i : Fin n, logChiSquaredPDFReal 1 (z i - Real.log (etaToVariance η i)) := rfl

@[simp, grind =]
theorem logChiSquaredLikelihood_apply {n : ℕ} (η : Fin n → ℝ) (z : Fin n → ℝ) :
    logChiSquaredLikelihood η z =
      ∏ i : Fin n, logChiSquaredPDFReal 1 (z i - Real.log (etaToVariance η i)) := rfl

/-- Explicit double-exponential form of `logChiSquaredLikelihood η z` in terms of cumulative
log-variance sums $\sum_{l \le i} \eta_l$. -/
theorem logChiSquaredLikelihood_eq_prod_exp {n : ℕ} (η : Fin n → ℝ) (z : Fin n → ℝ) :
    logChiSquaredLikelihood η z =
      ∏ i : Fin n, (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (((z i - ∑ l ∈ Finset.Iic i, η l) -
          Real.exp (z i - ∑ l ∈ Finset.Iic i, η l)) / 2) := by
  rw [logChiSquaredLikelihood_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [etaToVariance_apply, Real.log_exp]
  exact logChiSquaredPDFReal_one (z i - ∑ l ∈ Finset.Iic i, η l)

/-- Distributional location-shift identity: if a residual $R_i$ has centered Gaussian law
`gaussianReal 0 (etaToVariance η i).toNNReal` on `(Ω, P)`, then $Z_i = \log(R_i^2)$ has the
shifted $\log \chi^2_1$ law
`(logChiSquaredMeasure 1).map (fun u ↦ Real.log (etaToVariance η i) + u)`. -/
theorem hasLaw_logSqResidual_of_hasLaw_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {R : Ω → Fin n → ℝ}
    {η : Fin n → ℝ} (i : Fin n)
    (hR : HasLaw (fun ω ↦ R ω i) (gaussianReal 0 (etaToVariance η i).toNNReal) P) :
    HasLaw (fun ω ↦ logSqResidual (R ω) i)
      ((logChiSquaredMeasure 1).map (fun u ↦ Real.log (etaToVariance η i) + u)) P :=
  hasLaw_log_sq_of_hasLaw_gaussianReal_zero (etaToVariance_pos η i) hR

/-- Pointwise change-of-variables Jacobian bridge between `logChiSquaredLikelihood` at
$z_i = \log(r_i^2)$ and `univariateResidualLikelihood` for non-zero residuals:
`logChiSquaredLikelihood η (logSqResidual r) = (∏ i, |r i|) * univariateResidualLikelihood η r`. -/
theorem logChiSquaredLikelihood_logSqResidual_eq {n : ℕ} (η : Fin n → ℝ) {r : Fin n → ℝ}
    (hr : ∀ i : Fin n, r i ≠ 0) :
    logChiSquaredLikelihood η (logSqResidual r) =
      (∏ i : Fin n, |r i|) * univariateResidualLikelihood η r := by
  rw [logChiSquaredLikelihood_def, univariateResidualLikelihood_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [logSqResidual_apply, logChiSquaredPDFReal_one_log_sq_sub (etaToVariance_pos η i) (hr i)]

end LogChiSquaredTransform

/-! ### 2. Omori et al. (2007) 10-component Gaussian mixture model (Table 1) -/

section OmoriGaussianMixture

/-- Mixture weights $w_1, \dots, w_{10}$ from Omori et al. (2007), Table 1 (`Bayes_v1.tex`,
lines 458–467). -/
def omoriWeight : Fin 10 → ℝ :=
  ![0.00609, 0.04775, 0.13057, 0.20674, 0.22715, 0.18842, 0.12047, 0.05591, 0.01575, 0.00115]

/-- Component means $m_1, \dots, m_{10}$ from Omori et al. (2007), Table 1 (`Bayes_v1.tex`,
lines 458–467). -/
def omoriMean : Fin 10 → ℝ :=
  ![1.92677, 1.34744, 0.73504, 0.02266, -0.85173,
    -1.97278, -3.46788, -5.55246, -8.68384, -14.65000]

/-- Component variances $v_1^2, \dots, v_{10}^2$ from Omori et al. (2007), Table 1 (`Bayes_v1.tex`,
lines 458–467). -/
def omoriVar : Fin 10 → ℝ :=
  ![0.11265, 0.17788, 0.26768, 0.40611, 0.62699, 0.98583, 1.57469, 2.54498, 4.16591, 7.33342]

/-- Every Omori et al. (2007) mixture weight $w_k$ is strictly positive. -/
theorem omoriWeight_pos (k : Fin 10) : 0 < omoriWeight k := by
  fin_cases k <;> norm_num [omoriWeight]

/-- Every Omori et al. (2007) component variance $v_k^2$ is strictly positive. -/
theorem omoriVar_pos (k : Fin 10) : 0 < omoriVar k := by
  fin_cases k <;> norm_num [omoriVar]

/-- The 10 Omori et al. (2007) mixture weights sum exactly to $1$. -/
theorem sum_omoriWeight_eq_one : (∑ k : Fin 10, omoriWeight k) = 1 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, omoriWeight, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num

/-- Omori et al. (2007) mixture weights packaged on the canonical simplex
`Convexity.StdSimplex ℝ≥0 (Fin 10)`. -/
def omoriSimplex : Convexity.StdSimplex ℝ≥0 (Fin 10) where
  weights := Finsupp.equivFunOnFinite.symm fun k ↦ (omoriWeight k).toNNReal
  nonneg _ := NNReal.coe_nonneg _
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective
    push_cast
    simp_rw [Finsupp.equivFunOnFinite_symm_apply_apply, Real.coe_toNNReal _ (omoriWeight_pos _).le]
    exact sum_omoriWeight_eq_one

/-- Nonnegative component variances $v_1^2, \dots, v_{10}^2 : \mathbb{R}_{\ge 0}$ from Table 1. -/
def omoriVarNNReal (k : Fin 10) : ℝ≥0 :=
  (omoriVar k).toNNReal

@[simp]
theorem omoriSimplex_weights_apply (k : Fin 10) :
    omoriSimplex.weights k = (omoriWeight k).toNNReal :=
  Finsupp.equivFunOnFinite_symm_apply_apply _ k

theorem coe_omoriSimplex_weights (k : Fin 10) : (omoriSimplex.weights k : ℝ) = omoriWeight k := by
  simp [Real.coe_toNNReal _ (omoriWeight_pos k).le]

@[simp]
theorem omoriVarNNReal_eq (k : Fin 10) : omoriVarNNReal k = (omoriVar k).toNNReal := rfl

/-- The 10-component Gaussian mixture approximation $g(\tilde{\varepsilon}) =
\sum_{k=1}^{10} w_k\,\mathrm{N}(\tilde{\varepsilon}; m_k, v_k^2)$ to the $\log \chi^2_1$ density
(`Bayes_v1.tex`, `\eqref{pdf:gmm}`, line 447), instantiated from
`TauCeti.Probability.gaussianMixturePDFReal`. -/
def omoriMixturePDFReal (x : ℝ) : ℝ :=
  TauCeti.Probability.gaussianMixturePDFReal omoriSimplex omoriMean omoriVarNNReal x

theorem omoriMixturePDFReal_def (x : ℝ) :
    omoriMixturePDFReal x =
      TauCeti.Probability.gaussianMixturePDFReal omoriSimplex omoriMean omoriVarNNReal x := rfl

@[simp, grind =]
theorem omoriMixturePDFReal_apply (x : ℝ) :
    omoriMixturePDFReal x =
      ∑ k : Fin 10, omoriWeight k * gaussianPDFReal (omoriMean k) (omoriVar k).toNNReal x := by
  rw [omoriMixturePDFReal_def, TauCeti.Probability.gaussianMixturePDFReal_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coe_omoriSimplex_weights, omoriVarNNReal_eq]

/-- The 10-component Gaussian mixture probability measure on `ℝ` corresponding to Table 1,
instantiated from `TauCeti.Probability.gaussianMixtureMeasure`. -/
def omoriMixtureMeasure : Measure ℝ :=
  TauCeti.Probability.gaussianMixtureMeasure omoriSimplex omoriMean omoriVarNNReal

theorem omoriMixtureMeasure_def :
    omoriMixtureMeasure =
      TauCeti.Probability.gaussianMixtureMeasure omoriSimplex omoriMean omoriVarNNReal := rfl

/-- `omoriMixturePDFReal x` is strictly positive for every `x : ℝ`. -/
theorem omoriMixturePDFReal_pos (x : ℝ) : 0 < omoriMixturePDFReal x :=
  TauCeti.Probability.gaussianMixturePDFReal_pos
    ⟨0, by simp [Real.toNNReal_pos.mpr (omoriWeight_pos 0)],
      (Real.toNNReal_pos.mpr (omoriVar_pos 0)).ne'⟩ x

/-- `omoriMixturePDFReal` is measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_omoriMixturePDFReal : Measurable omoriMixturePDFReal :=
  TauCeti.Probability.measurable_gaussianMixturePDFReal omoriSimplex omoriMean omoriVarNNReal

/-- `omoriMixtureMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_omoriMixtureMeasure : IsProbabilityMeasure omoriMixtureMeasure :=
  TauCeti.Probability.isProbabilityMeasure_gaussianMixtureMeasure
    omoriSimplex omoriMean omoriVarNNReal

/-- `omoriMixturePDFReal` integrates to $1$ over `ℝ`. -/
theorem integral_omoriMixturePDFReal_eq_one : (∫ x, omoriMixturePDFReal x) = 1 := by
  have hmeas : omoriMixtureMeasure =
      volume.withDensity
        (TauCeti.Probability.gaussianMixturePDF omoriSimplex omoriMean omoriVarNNReal) :=
    TauCeti.Probability.gaussianMixtureMeasure_eq_withDensity fun k _ ↦
      (Real.toNNReal_pos.mpr (omoriVar_pos k)).ne'
  have huniv :
      (∫⁻ x,
        TauCeti.Probability.gaussianMixturePDF omoriSimplex omoriMean omoriVarNNReal x) = 1 := by
    have h1 := isProbabilityMeasure_omoriMixtureMeasure.measure_univ
    rwa [hmeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x ↦ (omoriMixturePDFReal_pos x).le)
    measurable_omoriMixturePDFReal.aestronglyMeasurable]
  simp_rw [omoriMixturePDFReal_def, ← TauCeti.Probability.gaussianMixturePDF_eq_ofReal, huniv,
    ENNReal.toReal_one]

/-- Exact first moment of the 10-component Omori et al. (2007) Gaussian mixture:
$\int x\,d\mu_{\mathrm{GMM}}(x) = \sum_{k=1}^{10} w_k m_k = -1.2702800088$, matching the exact
$\log \chi^2_1$ mean $-\gamma - \log 2 \approx -1.270362845$
(`integral_id_logChiSquaredMeasure_one`). -/
theorem integral_id_omoriMixtureMeasure :
    (∫ x, x ∂omoriMixtureMeasure) = -1.2702800088 := by
  rw [omoriMixtureMeasure_def, TauCeti.Probability.integral_id_gaussianMixtureMeasure]
  simp only [coe_omoriSimplex_weights, Fin.sum_univ_succ, Fin.sum_univ_zero,
    omoriWeight, omoriMean, Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

/-- Exact second moment of the 10-component Omori et al. (2007) Gaussian mixture:
$\int x^2\,d\mu_{\mathrm{GMM}}(x) = \sum_{k=1}^{10} w_k (v_k^2 + m_k^2) = 6.547342498078104$,
matching $\mathrm{Var}(\log \chi^2_1) + (\mathbb{E}[\log \chi^2_1])^2 =
\pi^2 / 2 + (\gamma + \log 2)^2$. -/
theorem integral_sq_omoriMixtureMeasure :
    (∫ x, x ^ 2 ∂omoriMixtureMeasure) = 6.547342498078104 := by
  rw [omoriMixtureMeasure_def, TauCeti.Probability.integral_sq_gaussianMixtureMeasure]
  simp only [coe_omoriSimplex_weights, omoriVarNNReal_eq,
    Fin.sum_univ_succ, Fin.sum_univ_zero, omoriWeight, omoriMean, omoriVar,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

end OmoriGaussianMixture

/-! ### 3. Data-augmented likelihood, component indicator posterior, and Erratum 4 -/

section ComponentIndicatorConditional

/-- Gaussian-mixture-approximated likelihood $\prod_{i=1}^n g(z_i - \sum_{l \le i} \eta_l)$. -/
def gmmResidualLikelihood {n : ℕ} (η : Fin n → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, omoriMixturePDFReal (z i - ∑ l ∈ Finset.Iic i, η l)

theorem gmmResidualLikelihood_def {n : ℕ} (η : Fin n → ℝ) (z : Fin n → ℝ) :
    gmmResidualLikelihood η z =
      ∏ i : Fin n, omoriMixturePDFReal (z i - ∑ l ∈ Finset.Iic i, η l) := rfl

/-- Data-augmented joint likelihood $p(z, s \mid \eta) = \prod_{i=1}^n w_{s_i}\,
\phi(z_i - \sum_{l \le i} \eta_l; m_{s_i}, v_{s_i}^2)$ with latent component indicators
`s : Fin n → Fin 10` (`Bayes_v1.tex`, lines 508–514). -/
def augmentedMixtureLikelihood {n : ℕ} (η : Fin n → ℝ) (z : Fin n → ℝ)
    (s : Fin n → Fin 10) : ℝ :=
  ∏ i : Fin n, omoriWeight (s i) *
    gaussianPDFReal (omoriMean (s i)) (omoriVar (s i)).toNNReal (z i - ∑ l ∈ Finset.Iic i, η l)

theorem augmentedMixtureLikelihood_def {n : ℕ} (η : Fin n → ℝ) (z : Fin n → ℝ)
    (s : Fin n → Fin 10) :
    augmentedMixtureLikelihood η z s =
      ∏ i : Fin n, omoriWeight (s i) *
        gaussianPDFReal (omoriMean (s i)) (omoriVar (s i)).toNNReal
          (z i - ∑ l ∈ Finset.Iic i, η l) := rfl

/-- Marginalizing `augmentedMixtureLikelihood η z s` over all $10^n$ component indicator vectors
`s : Fin n → Fin 10` recovers `gmmResidualLikelihood η z` (`Bayes_v1.tex`, line 514). -/
theorem sum_augmentedMixtureLikelihood_eq_gmmResidualLikelihood {n : ℕ} (η : Fin n → ℝ)
    (z : Fin n → ℝ) :
    (∑ s : Fin n → Fin 10, augmentedMixtureLikelihood η z s) = gmmResidualLikelihood η z := by
  simp_rw [augmentedMixtureLikelihood_def, gmmResidualLikelihood_def, omoriMixturePDFReal_apply]
  rw [← Fintype.prod_sum fun (i : Fin n) (k : Fin 10) ↦
    omoriWeight k * gaussianPDFReal (omoriMean k) (omoriVar k).toNNReal
      (z i - ∑ l ∈ Finset.Iic i, η l)]

/-- Full data-augmented unnormalized posterior kernel $\pi(s, \eta, \Upsilon \mid z) \propto
p(z, s \mid \eta)\,\pi(\eta, \Upsilon)$ (`Bayes_v1.tex`, line 515). -/
def augmentedMixturePosteriorKernel {n : ℕ} (γSq : ℝ) (z : Fin n → ℝ)
    (s : Fin n → Fin 10) (η : Fin n → ℝ) (u : ShrinkageLatent n) : ℝ :=
  augmentedMixtureLikelihood η z s * shrinkagePriorPDFReal γSq η u

theorem augmentedMixturePosteriorKernel_def {n : ℕ} (γSq : ℝ) (z : Fin n → ℝ)
    (s : Fin n → Fin 10) (η : Fin n → ℝ) (u : ShrinkageLatent n) :
    augmentedMixturePosteriorKernel γSq z s η u =
      augmentedMixtureLikelihood η z s * shrinkagePriorPDFReal γSq η u := rfl

private lemma shrinkagePriorPDFReal_pos_of_valid {n : ℕ} [NeZero n] {γSq : ℝ}
    {η : Fin n → ℝ} {u : ShrinkageLatent n}
    (hη0 : Real.log γSq ≤ η 0) (hη : ∀ j : Fin n, 0 < (j : ℕ) → 0 ≤ η j) (hu : u.IsPos) :
    0 < shrinkagePriorPDFReal γSq η u := by
  obtain ⟨hν, hτ, hξ, hlam⟩ := hu
  refine mul_pos (Finset.prod_pos fun j _ ↦ ?_) (mul_pos ?_ ?_)
  · rw [shrinkageStepPriorPDFReal_def]
    split_ifs with hj0
    · have hjEq : j = 0 := Fin.ext hj0
      subst hjEq
      have hv0 : (u.τ 0).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (hτ 0)).ne'
      rw [truncatedNormalPDFReal_Ici_self _ hv0, ite_eq_left hη0,
        TauCeti.Probability.gammaPDFReal_of_nonneg (hτ 0).le,
        TauCeti.Probability.gammaPDFReal_of_nonneg (hν 0).le]
      exact mul_pos (mul_pos (mul_pos two_pos (gaussianPDFReal_pos _ _ _ hv0))
        (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos (hν 0) _)
          (Real.Gamma_pos_of_pos one_pos)) (Real.rpow_pos_of_pos (hτ 0) _)) (Real.exp_pos _)))
        (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos one_pos _)
          (Real.Gamma_pos_of_pos (by norm_num))) (Real.rpow_pos_of_pos (hν 0) _))
          (Real.exp_pos _))
    · have hjPos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
      have hvj : (u.lam * u.τ j).toNNReal ≠ 0 :=
        (Real.toNNReal_pos.mpr (mul_pos hlam (hτ j))).ne'
      rw [truncatedNormalPDFReal_Ici_self _ hvj, ite_eq_left (hη j hjPos),
        TauCeti.Probability.gammaPDFReal_of_nonneg (hτ j).le,
        TauCeti.Probability.gammaPDFReal_of_nonneg (hν j).le]
      exact mul_pos (mul_pos (mul_pos two_pos (gaussianPDFReal_pos _ _ _ hvj))
        (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos (hν j) _)
          (Real.Gamma_pos_of_pos (by norm_num))) (Real.rpow_pos_of_pos (hτ j) _))
          (Real.exp_pos _)))
        (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos one_pos _)
          (Real.Gamma_pos_of_pos (by norm_num))) (Real.rpow_pos_of_pos (hν j) _))
          (Real.exp_pos _))
  · rw [TauCeti.Probability.gammaPDFReal_of_nonneg hlam.le]
    exact mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos hξ _)
      (Real.Gamma_pos_of_pos (by norm_num))) (Real.rpow_pos_of_pos hlam _)) (Real.exp_pos _)
  · rw [TauCeti.Probability.gammaPDFReal_of_nonneg hξ.le]
    exact mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos one_pos _)
      (Real.Gamma_pos_of_pos (by norm_num))) (Real.rpow_pos_of_pos hξ _)) (Real.exp_pos _)

/-- Exact Bayes posterior probability mass function $\mathbb{P}(s_i = k \mid \eta, z)$ for the
$i$-th mixture component indicator (`Bayes_v1.tex`, lines 518–522). -/
def componentPosteriorProb {n : ℕ} (η : Fin n → ℝ) (z : Fin n → ℝ)
    (i : Fin n) (k : Fin 10) : ℝ :=
  (omoriWeight k *
      gaussianPDFReal (omoriMean k) (omoriVar k).toNNReal (z i - ∑ l ∈ Finset.Iic i, η l)) /
    omoriMixturePDFReal (z i - ∑ l ∈ Finset.Iic i, η l)

theorem componentPosteriorProb_def {n : ℕ} (η : Fin n → ℝ) (z : Fin n → ℝ)
    (i : Fin n) (k : Fin 10) :
    componentPosteriorProb η z i k =
      (omoriWeight k *
          gaussianPDFReal (omoriMean k) (omoriVar k).toNNReal (z i - ∑ l ∈ Finset.Iic i, η l)) /
        omoriMixturePDFReal (z i - ∑ l ∈ Finset.Iic i, η l) := rfl

/-- Every component posterior probability `componentPosteriorProb η z i k` is strictly positive. -/
theorem componentPosteriorProb_pos {n : ℕ} (η : Fin n → ℝ) (z : Fin n → ℝ)
    (i : Fin n) (k : Fin 10) :
    0 < componentPosteriorProb η z i k :=
  div_pos (mul_pos (omoriWeight_pos k)
    (gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr (omoriVar_pos k)).ne'))
    (omoriMixturePDFReal_pos _)

/-- The component posterior probabilities $\mathbb{P}(s_i = k \mid \eta, z)$ sum to $1$ over
$k \in \{0, \dots, 9\}$. -/
theorem sum_componentPosteriorProb_eq_one {n : ℕ} (η : Fin n → ℝ) (z : Fin n → ℝ) (i : Fin n) :
    (∑ k : Fin 10, componentPosteriorProb η z i k) = 1 := by
  simp_rw [componentPosteriorProb_def, ← Finset.sum_div, ← omoriMixturePDFReal_apply]
  exact div_self (omoriMixturePDFReal_pos _).ne'

/-- **Full conditional for component indicators $s_i$**: normalizing
`augmentedMixturePosteriorKernel` with respect to `Function.update s i k` over `k : Fin 10`
equals `componentPosteriorProb η z i k`. -/
theorem conditionalPosterior_componentIndicator {n : ℕ} [NeZero n] {γSq : ℝ}
    {z η : Fin n → ℝ} {s : Fin n → Fin 10} {u : ShrinkageLatent n}
    (hη0 : Real.log γSq ≤ η 0) (hη : ∀ j : Fin n, 0 < (j : ℕ) → 0 ≤ η j) (hu : u.IsPos)
    (i : Fin n) (k : Fin 10) :
    augmentedMixturePosteriorKernel γSq z (Function.update s i k) η u /
        (∑ m : Fin 10, augmentedMixturePosteriorKernel γSq z (Function.update s i m) η u) =
      componentPosteriorProb η z i k := by
  let rest : ℝ :=
    (∏ j ∈ Finset.univ.erase i,
      omoriWeight (s j) * gaussianPDFReal (omoriMean (s j)) (omoriVar (s j)).toNNReal
        (z j - ∑ l ∈ Finset.Iic j, η l)) *
    shrinkagePriorPDFReal γSq η u
  have hrest_pos : 0 < rest := mul_pos
    (Finset.prod_pos fun j _ ↦ mul_pos (omoriWeight_pos (s j))
      (gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr (omoriVar_pos (s j))).ne'))
    (shrinkagePriorPDFReal_pos_of_valid hη0 hη hu)
  have hfac : ∀ m : Fin 10,
      augmentedMixturePosteriorKernel γSq z (Function.update s i m) η u =
        rest * (omoriWeight m * gaussianPDFReal (omoriMean m) (omoriVar m).toNNReal
          (z i - ∑ l ∈ Finset.Iic i, η l)) := fun m ↦ by
    rw [augmentedMixturePosteriorKernel_def, augmentedMixtureLikelihood_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have herase : (∏ j ∈ Finset.univ.erase i,
        omoriWeight (Function.update s i m j) *
          gaussianPDFReal (omoriMean (Function.update s i m j))
            (omoriVar (Function.update s i m j)).toNNReal (z j - ∑ l ∈ Finset.Iic j, η l)) =
        ∏ j ∈ Finset.univ.erase i,
          omoriWeight (s j) *
            gaussianPDFReal (omoriMean (s j)) (omoriVar (s j)).toNNReal
              (z j - ∑ l ∈ Finset.Iic j, η l) :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [herase, Function.update_self]
    dsimp only [rest]
    ring
  simp_rw [hfac, ← Finset.mul_sum, mul_div_mul_left _ _ hrest_pos.ne',
    ← omoriMixturePDFReal_apply, componentPosteriorProb_def]

/-- Counterexample (`Bayes_v1.tex`, lines 520–521, Erratum 4): at $n = 1$, $\eta_0 = 0$,
$z_0 = m_4 = 0.02266$, and $k = 0$, the exact posterior probability
`componentPosteriorProb η z 0 0` is strictly unequal to both the prior weight
`omoriWeight 0 = 0.00609` and the uniform weight `1 / 10`. -/
theorem componentPosteriorProb_ne_prior_and_uniform :
    let η : Fin 1 → ℝ := fun _ ↦ 0
    let z : Fin 1 → ℝ := fun _ ↦ omoriMean 3
    componentPosteriorProb η z 0 0 ≠ omoriWeight 0 ∧
      componentPosteriorProb η z 0 0 ≠ (1 : ℝ) / 10 := by
  intro η z
  have hdiff : z 0 - ∑ l ∈ Finset.Iic (0 : Fin 1), η l = omoriMean 3 := by simp [η, z]
  have hphi0_lt : gaussianPDFReal (omoriMean 0) (omoriVar 0).toNNReal (omoriMean 3) < 1 / 70 := by
    rw [gaussianPDFReal_def]
    dsimp only
    rw [Real.coe_toNNReal _ (omoriVar_pos 0).le]
    have hm0 : omoriMean 0 = 1.92677 := rfl
    have hm3 : omoriMean 3 = 0.02266 := rfl
    have hv0 : omoriVar 0 = 0.11265 := rfl
    rw [hm0, hm3, hv0]
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hsqrt_gt : (1 / 2 : ℝ) < Real.sqrt (2 * Real.pi * 0.11265) := by
      have harg : (1 / 2 : ℝ) ^ 2 < 2 * Real.pi * 0.11265 := by nlinarith
      calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (2 * Real.pi * 0.11265) := Real.sqrt_lt_sqrt (by norm_num) harg
    have hinv_lt : (Real.sqrt (2 * Real.pi * 0.11265))⁻¹ < 2 := by
      rw [inv_lt_comm₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]
      linarith
    have hexp_lt : Real.exp (-(0.02266 - 1.92677) ^ 2 / (2 * 0.11265)) < 1 / 145 := by
      set u : ℝ := (0.02266 - 1.92677) ^ 2 / (2 * 0.11265)
      have hu_gt : (16 : ℝ) < u := by norm_num [u]
      have hexp_gt : (145 : ℝ) < Real.exp u := by
        have hsum := Real.sum_le_exp_of_nonneg (x := u) (by linarith) 3
        have hnum_gt : (145 : ℝ) < ∑ i ∈ Finset.range 3, u ^ i / ↑i.factorial := by
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
          norm_num [u]
        exact lt_of_lt_of_le hnum_gt hsum
      rw [neg_div, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have h145 : (1 / 145 : ℝ)⁻¹ = 145 := by norm_num
      rw [h145]
      exact hexp_gt
    nlinarith [Real.exp_pos (-(0.02266 - 1.92677) ^ 2 / (2 * 0.11265)),
      inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi * 0.11265))]
  have hmix_gt : (1 / 10 : ℝ) < omoriMixturePDFReal (omoriMean 3) := by
    rw [omoriMixturePDFReal_apply]
    have hle : omoriWeight 3 * gaussianPDFReal (omoriMean 3) (omoriVar 3).toNNReal (omoriMean 3) ≤
        ∑ k : Fin 10,
          omoriWeight k * gaussianPDFReal (omoriMean k) (omoriVar k).toNNReal (omoriMean 3) :=
      Finset.single_le_sum (f := fun k : Fin 10 ↦
        omoriWeight k * gaussianPDFReal (omoriMean k) (omoriVar k).toNNReal (omoriMean 3))
        (fun k _ ↦ mul_nonneg (omoriWeight_pos k).le (gaussianPDFReal_nonneg _ _ _))
        (Finset.mem_univ 3)
    have hphi3 :
        (1 / 2 : ℝ) < gaussianPDFReal (omoriMean 3) (omoriVar 3).toNNReal (omoriMean 3) := by
      rw [gaussianPDFReal_def]
      dsimp only
      rw [sub_self, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one,
        Real.coe_toNNReal _ (omoriVar_pos 3).le]
      have hv3 : omoriVar 3 = 0.40611 := rfl
      rw [hv3]
      have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
      have hsqrt_lt : Real.sqrt (2 * Real.pi * 0.40611) < 2 := by
        have harg : 2 * Real.pi * 0.40611 < 2 ^ 2 := by nlinarith
        calc Real.sqrt (2 * Real.pi * 0.40611) < Real.sqrt (2 ^ 2) :=
              Real.sqrt_lt_sqrt (by positivity) harg
          _ = 2 := Real.sqrt_sq (by norm_num)
      rw [lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by positivity))]
      linarith
    have hw3 : omoriWeight 3 = 0.20674 := rfl
    nlinarith
  have hw0 : omoriWeight 0 = 0.00609 := rfl
  rw [componentPosteriorProb_def, hdiff]
  refine ⟨?_, ?_⟩
  · have hnum : omoriWeight 0 * gaussianPDFReal (omoriMean 0) (omoriVar 0).toNNReal (omoriMean 3) <
        omoriWeight 0 * omoriMixturePDFReal (omoriMean 3) :=
      mul_lt_mul_of_pos_left (lt_trans hphi0_lt (by linarith)) (omoriWeight_pos 0)
    exact ne_of_lt ((div_lt_iff₀ (omoriMixturePDFReal_pos _)).mpr hnum)
  · have hnum : omoriWeight 0 * gaussianPDFReal (omoriMean 0) (omoriVar 0).toNNReal (omoriMean 3) <
        (1 / 10 : ℝ) * omoriMixturePDFReal (omoriMean 3) := by
      have hprod :
          omoriWeight 0 * gaussianPDFReal (omoriMean 0) (omoriVar 0).toNNReal (omoriMean 3) <
            0.00609 * (1 / 70) := by
        rw [hw0]
        exact mul_lt_mul_of_pos_left hphi0_lt (by norm_num)
      linarith
    exact ne_of_lt ((div_lt_iff₀ (omoriMixturePDFReal_pos _)).mpr hnum)

end ComponentIndicatorConditional

/-! ### 4. Unified truncated-normal conjugacy and full conditionals for $\eta_1, \dots, \eta_n$ -/

section EtaFullConditionals

private lemma gaussianReal_real_Ici_pos {μ vReal : ℝ} (a : ℝ) (hv : 0 < vReal) :
    0 < (gaussianReal μ vReal.toNNReal).real (Set.Ici a) := by
  have hv_ne : vReal.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  rw [Measure.real_def]
  refine ENNReal.toReal_pos ?_ (measure_ne_top (gaussianReal μ vReal.toNNReal) (Set.Ici a))
  rw [gaussianReal_of_var_ne_zero μ hv_ne, withDensity_apply _ measurableSet_Ici]
  refine ((setLIntegral_pos_iff (measurable_gaussianPDF μ vReal.toNNReal)).mpr ?_).ne'
  have hsub : Set.Ici a ⊆ Function.support (gaussianPDF μ vReal.toNNReal) ∩ Set.Ici a :=
    fun y hy ↦ ⟨(gaussianPDF_pos μ hv_ne y).ne', hy⟩
  exact lt_of_lt_of_le (by simp [Real.volume_Ici]) (measure_mono hsub)

private lemma gaussianReal_real_Ici_eq_integral {μ vReal : ℝ} (a : ℝ) (hv : 0 < vReal) :
    (∫ y in Set.Ici a, gaussianPDFReal μ vReal.toNNReal y) =
      (gaussianReal μ vReal.toNNReal).real (Set.Ici a) := by
  have hv_ne : vReal.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  rw [gaussianReal_of_var_ne_zero μ hv_ne, Measure.real_def, withDensity_apply _ measurableSet_Ici]
  have hpdf : ∀ y : ℝ, gaussianPDF μ vReal.toNNReal y =
      ENNReal.ofReal (gaussianPDFReal μ vReal.toNNReal y) := fun y ↦ rfl
  simp_rw [hpdf]
  exact integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (Set.Ici a))
    (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _)
    (measurable_gaussianPDFReal μ vReal.toNNReal).aestronglyMeasurable

private lemma indicator_gaussianPDFReal_div_integral {μ vReal a x : ℝ} (hv : 0 < vReal) :
    (Set.Ici a).indicator (gaussianPDFReal μ vReal.toNNReal) x /
        (∫ y, (Set.Ici a).indicator (gaussianPDFReal μ vReal.toNNReal) y) =
      TauCeti.Probability.truncatedNormalPDFReal μ vReal.toNNReal (Set.Ici a) x := by
  rw [MeasureTheory.integral_indicator measurableSet_Ici,
    TauCeti.Probability.truncatedNormalPDFReal_def, gaussianReal_real_Ici_eq_integral a hv]

private lemma truncatedNormal_prod_gaussian_div_integral {n : ℕ} (S : Finset (Fin n))
    {μ₀ v₀ a : ℝ} {m v : Fin n → ℝ} (hv₀ : 0 < v₀) (hv : ∀ i ∈ S, 0 < v i) (x : ℝ) :
    let P : ℝ := v₀⁻¹ + ∑ i ∈ S, (v i)⁻¹
    let wSq : ℝ := P⁻¹
    let μPost : ℝ := (v₀⁻¹ * μ₀ + ∑ i ∈ S, (v i)⁻¹ * m i) / P
    (TauCeti.Probability.truncatedNormalPDFReal μ₀ v₀.toNNReal (Set.Ici a) x *
        ∏ i ∈ S, gaussianPDFReal (m i) (v i).toNNReal x) /
      (∫ y, TauCeti.Probability.truncatedNormalPDFReal μ₀ v₀.toNNReal (Set.Ici a) y *
        ∏ i ∈ S, gaussianPDFReal (m i) (v i).toNNReal y) =
      TauCeti.Probability.truncatedNormalPDFReal μPost wSq.toNNReal (Set.Ici a) x := by
  intro P wSq μPost
  have hv₀_ne : v₀.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv₀).ne'
  have hP_pos : 0 < P :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr hv₀)
      (Finset.sum_nonneg fun i hi ↦ (inv_pos.mpr (hv i hi)).le)
  have hwSq_pos : 0 < wSq := inv_pos.mpr hP_pos
  have hwSq_ne : wSq.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hwSq_pos).ne'
  have hmass_pos : 0 < (gaussianReal μ₀ v₀.toNNReal).real (Set.Ici a) :=
    gaussianReal_real_Ici_pos a hv₀
  let R₀ : ℝ :=
    -(1 / 2 : ℝ) * (v₀⁻¹ * μ₀ ^ 2 + (∑ i ∈ S, (v i)⁻¹ * (m i) ^ 2) - P * μPost ^ 2)
  let K : ℝ :=
    ((gaussianReal μ₀ v₀.toNNReal).real (Set.Ici a))⁻¹ *
      (Real.sqrt (2 * Real.pi * v₀))⁻¹ *
      (∏ i ∈ S, (Real.sqrt (2 * Real.pi * v i))⁻¹) *
      Real.exp R₀ * Real.sqrt (2 * Real.pi * wSq)
  have hK_pos : 0 < K := mul_pos (mul_pos (mul_pos (mul_pos (inv_pos.mpr hmass_pos)
    (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))))
    (Finset.prod_pos fun i hi ↦ inv_pos.mpr (Real.sqrt_pos.mpr (by have := hv i hi; positivity))))
    (Real.exp_pos R₀)) (Real.sqrt_pos.mpr (by positivity))
  have hquad : ∀ y : ℝ,
      -(y - μ₀) ^ 2 / (2 * v₀) + ∑ i ∈ S, -(y - m i) ^ 2 / (2 * v i) =
        -(y - μPost) ^ 2 / (2 * wSq) + R₀ := fun y ↦ by
    have hPμ : P * μPost = v₀⁻¹ * μ₀ + ∑ i ∈ S, (v i)⁻¹ * m i :=
      mul_div_cancel₀ _ hP_pos.ne'
    have hsum1 : (∑ i ∈ S, -(y - m i) ^ 2 / (2 * v i)) =
        -(1 / 2 : ℝ) * ((∑ i ∈ S, (v i)⁻¹) * y ^ 2 - 2 * (∑ i ∈ S, (v i)⁻¹ * m i) * y +
          ∑ i ∈ S, (v i)⁻¹ * (m i) ^ 2) := by
      have hterm : ∀ i ∈ S, -(y - m i) ^ 2 / (2 * v i) =
          -(1 / 2 : ℝ) * ((v i)⁻¹ * y ^ 2 - 2 * ((v i)⁻¹ * m i) * y + (v i)⁻¹ * (m i) ^ 2) :=
        fun i hi ↦ by have := hv i hi; field_simp; ring
      have hlin : (∑ i ∈ S, 2 * ((v i)⁻¹ * m i) * y) = 2 * (∑ i ∈ S, (v i)⁻¹ * m i) * y := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, hlin]
    have hwInv : (2 * wSq)⁻¹ = (1 / 2 : ℝ) * P := by
      rw [show wSq = P⁻¹ by rfl, mul_inv, inv_inv]; ring
    have hterm0 : -(y - μ₀) ^ 2 / (2 * v₀) =
        -(1 / 2 : ℝ) * (v₀⁻¹ * y ^ 2 - 2 * (v₀⁻¹ * μ₀) * y + v₀⁻¹ * μ₀ ^ 2) := by
      field_simp; ring
    have hrhs : -(y - μPost) ^ 2 / (2 * wSq) =
        -(1 / 2 : ℝ) * (P * y ^ 2 - 2 * (P * μPost) * y + P * μPost ^ 2) := by
      rw [div_eq_mul_inv, hwInv]; ring
    rw [hterm0, hsum1, hrhs, hPμ]
    dsimp only [P, R₀]
    ring
  have hfac : ∀ y : ℝ,
      TauCeti.Probability.truncatedNormalPDFReal μ₀ v₀.toNNReal (Set.Ici a) y *
          ∏ i ∈ S, gaussianPDFReal (m i) (v i).toNNReal y =
        K * (Set.Ici a).indicator (gaussianPDFReal μPost wSq.toNNReal) y := fun y ↦ by
    by_cases hy : y ∈ Set.Ici a
    · rw [TauCeti.Probability.truncatedNormalPDFReal_of_mem hy, indicator_of_mem hy,
        gaussianPDFReal_def, gaussianPDFReal_def]
      dsimp only
      rw [Real.coe_toNNReal _ hv₀.le, Real.coe_toNNReal _ hwSq_pos.le]
      have hprod_g : (∏ i ∈ S, gaussianPDFReal (m i) (v i).toNNReal y) =
          (∏ i ∈ S, (Real.sqrt (2 * Real.pi * v i))⁻¹) *
            Real.exp (∑ i ∈ S, -(y - m i) ^ 2 / (2 * v i)) := by
        have hterm : ∀ i ∈ S, gaussianPDFReal (m i) (v i).toNNReal y =
            (Real.sqrt (2 * Real.pi * v i))⁻¹ * Real.exp (-(y - m i) ^ 2 / (2 * v i)) :=
          fun i hi ↦ by
            rw [gaussianPDFReal_def]
            dsimp only
            rw [Real.coe_toNNReal _ (hv i hi).le]
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← Real.exp_sum]
      rw [hprod_g]
      have hexp_eq : Real.exp (-(y - μ₀) ^ 2 / (2 * v₀)) *
          Real.exp (∑ i ∈ S, -(y - m i) ^ 2 / (2 * v i)) =
          Real.exp (-(y - μPost) ^ 2 / (2 * wSq)) * Real.exp R₀ := by
        rw [← Real.exp_add, ← Real.exp_add, hquad y]
      have hcancel : (Real.sqrt (2 * Real.pi * wSq)) *
          (Real.sqrt (2 * Real.pi * wSq))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
      calc (((Real.sqrt (2 * Real.pi * v₀))⁻¹ * Real.exp (-(y - μ₀) ^ 2 / (2 * v₀))) /
              (gaussianReal μ₀ v₀.toNNReal).real (Set.Ici a)) *
            ((∏ i ∈ S, (Real.sqrt (2 * Real.pi * v i))⁻¹) *
              Real.exp (∑ i ∈ S, -(y - m i) ^ 2 / (2 * v i)))
          = ((gaussianReal μ₀ v₀.toNNReal).real (Set.Ici a))⁻¹ *
              (Real.sqrt (2 * Real.pi * v₀))⁻¹ *
              (∏ i ∈ S, (Real.sqrt (2 * Real.pi * v i))⁻¹) *
              (Real.exp (-(y - μ₀) ^ 2 / (2 * v₀)) *
                Real.exp (∑ i ∈ S, -(y - m i) ^ 2 / (2 * v i))) := by ring
        _ = ((gaussianReal μ₀ v₀.toNNReal).real (Set.Ici a))⁻¹ *
              (Real.sqrt (2 * Real.pi * v₀))⁻¹ *
              (∏ i ∈ S, (Real.sqrt (2 * Real.pi * v i))⁻¹) *
              (Real.exp (-(y - μPost) ^ 2 / (2 * wSq)) * Real.exp R₀) * 1 := by
            rw [hexp_eq, mul_one]
        _ = K * ((Real.sqrt (2 * Real.pi * wSq))⁻¹ *
              Real.exp (-(y - μPost) ^ 2 / (2 * wSq))) := by
            rw [← hcancel]
            dsimp only [K]
            ring
    · rw [TauCeti.Probability.truncatedNormalPDFReal_of_notMem hy, indicator_of_notMem hy,
        zero_mul, mul_zero]
  simp_rw [hfac, integral_const_mul, mul_div_mul_left _ _ hK_pos.ne']
  exact indicator_gaussianPDFReal_div_integral hwSq_pos

/-- Residual-shift quantity $k_i = z_i - m_{s_i} - \sum_{0 < l \le i} \eta_l$ appearing in the
full conditional of $\eta_1$ (`0`-indexed `η 0`, `Bayes_v1.tex`, line 527). -/
def etaZeroShift {n : ℕ} (z : Fin n → ℝ) (s : Fin n → Fin 10) (η : Fin n → ℝ) (i : Fin n) : ℝ :=
  z i - omoriMean (s i) - ∑ l ∈ (Finset.Iic i).filter (fun l : Fin n ↦ 0 < (l : ℕ)), η l

theorem etaZeroShift_def {n : ℕ} (z : Fin n → ℝ) (s : Fin n → Fin 10) (η : Fin n → ℝ)
    (i : Fin n) :
    etaZeroShift z s η i =
      z i - omoriMean (s i) -
        ∑ l ∈ (Finset.Iic i).filter (fun l : Fin n ↦ 0 < (l : ℕ)), η l := rfl

/-- Total mixture likelihood precision $\sum_{i=1}^n (v_{s_i}^2)^{-1}$ for $\eta_1$. -/
def etaZeroLikePrec {n : ℕ} (s : Fin n → Fin 10) : ℝ :=
  ∑ i : Fin n, (omoriVar (s i))⁻¹

theorem etaZeroLikePrec_pos {n : ℕ} [NeZero n] (s : Fin n → Fin 10) :
    0 < etaZeroLikePrec s :=
  Finset.sum_pos (fun i _ ↦ inv_pos.mpr (omoriVar_pos (s i))) Finset.univ_nonempty

/-- Precision-weighted likelihood mean $\tilde{\mu}_1 =
(\sum_{i=1}^n k_i / v_{s_i}^2) / (\sum_{i=1}^n 1 / v_{s_i}^2)$ (`Bayes_v1.tex`, line 543). -/
def etaZeroLikeMean {n : ℕ} (z : Fin n → ℝ) (s : Fin n → Fin 10) (η : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, etaZeroShift z s η i / omoriVar (s i)) / etaZeroLikePrec s

/-- Precision-weighted likelihood variance $\tilde{w}_1^2 = (\sum_{i=1}^n 1 / v_{s_i}^2)^{-1}$
(`Bayes_v1.tex`, line 546). -/
def etaZeroLikeVar {n : ℕ} (s : Fin n → Fin 10) : ℝ :=
  (etaZeroLikePrec s)⁻¹

/-- Repaired full conditional posterior mean $\mu_1 =
(\tau_1 \tilde{\mu}_1 + \tilde{w}_1^2 \log \gamma^2) / (\tilde{w}_1^2 + \tau_1)$ for $\eta_1$
(`Bayes_v1.tex`, line 535 repaired). -/
def etaZeroPostMean {n : ℕ} (γSq : ℝ) (z : Fin n → ℝ) (s : Fin n → Fin 10) (η : Fin n → ℝ)
    (τ₀ : ℝ) : ℝ :=
  (τ₀ * etaZeroLikeMean z s η + etaZeroLikeVar s * Real.log γSq) / (etaZeroLikeVar s + τ₀)

/-- Full conditional posterior variance $w_1^2 = \tilde{w}_1^2 \tau_1 / (\tilde{w}_1^2 + \tau_1)$
for $\eta_1$ (`Bayes_v1.tex`, line 537). -/
def etaZeroPostVar {n : ℕ} (s : Fin n → Fin 10) (τ₀ : ℝ) : ℝ :=
  (etaZeroLikeVar s * τ₀) / (etaZeroLikeVar s + τ₀)

/-- Uncancelled product-of-variances identity for $\tilde{\mu}_1$ (`Bayes_v1.tex`, lines 541–543):
$\tilde{\mu}_1 = (\sum_{i=1}^n (\prod_{m \ne i} v_{s_m}^2) k_i) /
(\sum_{i=1}^n \prod_{m \ne i} v_{s_m}^2)$. -/
theorem etaZeroLikeMean_eq_prodForm {n : ℕ} (z : Fin n → ℝ) (s : Fin n → Fin 10)
    (η : Fin n → ℝ) :
    etaZeroLikeMean z s η =
      (∑ i : Fin n, (∏ m ∈ Finset.univ.erase i, omoriVar (s m)) * etaZeroShift z s η i) /
        (∑ i : Fin n, ∏ m ∈ Finset.univ.erase i, omoriVar (s m)) := by
  let V : ℝ := ∏ m : Fin n, omoriVar (s m)
  have hV_pos : 0 < V := Finset.prod_pos fun m _ ↦ omoriVar_pos (s m)
  have hterm : ∀ i : Fin n,
      (∏ m ∈ Finset.univ.erase i, omoriVar (s m)) = V * (omoriVar (s i))⁻¹ := fun i ↦ by
    have hmul := Finset.mul_prod_erase Finset.univ (fun m ↦ omoriVar (s m)) (Finset.mem_univ i)
    change (∏ m ∈ Finset.univ.erase i, omoriVar (s m)) =
      (∏ m : Fin n, omoriVar (s m)) * (omoriVar (s i))⁻¹
    rw [← hmul, mul_comm (omoriVar (s i)), mul_inv_cancel_right₀ (omoriVar_pos (s i)).ne']
  have hnum : (∑ i : Fin n, (∏ m ∈ Finset.univ.erase i, omoriVar (s m)) * etaZeroShift z s η i) =
      V * ∑ i : Fin n, etaZeroShift z s η i / omoriVar (s i) := by
    simp_rw [hterm, mul_assoc, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [div_eq_inv_mul]
  have hden : (∑ i : Fin n, ∏ m ∈ Finset.univ.erase i, omoriVar (s m)) = V * etaZeroLikePrec s := by
    simp_rw [hterm, ← Finset.mul_sum, etaZeroLikePrec]
  rw [hnum, hden, mul_div_mul_left _ _ hV_pos.ne', etaZeroLikeMean]

/-- Uncancelled product-of-variances identity for $\tilde{w}_1^2$ (`Bayes_v1.tex`, lines 544–546):
$\tilde{w}_1^2 = (\prod_{m=1}^n v_{s_m}^2) / (\sum_{i=1}^n \prod_{m \ne i} v_{s_m}^2)$. -/
theorem etaZeroLikeVar_eq_prodForm {n : ℕ} (s : Fin n → Fin 10) :
    etaZeroLikeVar s =
      (∏ m : Fin n, omoriVar (s m)) /
        (∑ i : Fin n, ∏ m ∈ Finset.univ.erase i, omoriVar (s m)) := by
  let V : ℝ := ∏ m : Fin n, omoriVar (s m)
  have hV_pos : 0 < V := Finset.prod_pos fun m _ ↦ omoriVar_pos (s m)
  have hterm : ∀ i : Fin n,
      (∏ m ∈ Finset.univ.erase i, omoriVar (s m)) = V * (omoriVar (s i))⁻¹ := fun i ↦ by
    have hmul := Finset.mul_prod_erase Finset.univ (fun m ↦ omoriVar (s m)) (Finset.mem_univ i)
    change (∏ m ∈ Finset.univ.erase i, omoriVar (s m)) =
      (∏ m : Fin n, omoriVar (s m)) * (omoriVar (s i))⁻¹
    rw [← hmul, mul_comm (omoriVar (s i)), mul_inv_cancel_right₀ (omoriVar_pos (s i)).ne']
  have hden : (∑ i : Fin n, ∏ m ∈ Finset.univ.erase i, omoriVar (s m)) = V * etaZeroLikePrec s := by
    simp_rw [hterm, ← Finset.mul_sum, etaZeroLikePrec]
  rw [hden, div_mul_eq_div_div, div_self hV_pos.ne', etaZeroLikeVar, inv_eq_one_div]

private lemma fin_ne_zero_iff_pos {n : ℕ} [NeZero n] (l : Fin n) : l ≠ 0 ↔ 0 < (l : ℕ) :=
  ⟨fun h ↦ Nat.pos_of_ne_zero (fun hv ↦ h (Fin.ext hv)), fun h h0 ↦ by simp [h0] at h⟩

private lemma sum_Iic_update_zero {n : ℕ} [NeZero n] (η : Fin n → ℝ) (y : ℝ) (i : Fin n) :
    (∑ l ∈ Finset.Iic i, Function.update η 0 y l) =
      y + ∑ l ∈ (Finset.Iic i).filter (fun l : Fin n ↦ 0 < (l : ℕ)), η l := by
  have h0_mem : (0 : Fin n) ∈ Finset.Iic i := Finset.mem_Iic.mpr (Fin.zero_le i)
  rw [← Finset.add_sum_erase (Finset.Iic i) (Function.update η 0 y) h0_mem, Function.update_self]
  congr 1
  have herase : (Finset.Iic i).erase 0 =
      (Finset.Iic i).filter (fun l : Fin n ↦ 0 < (l : ℕ)) := by
    ext l
    simp only [Finset.mem_erase, Finset.mem_Iic, Finset.mem_filter, fin_ne_zero_iff_pos]
    tauto
  rw [herase]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl_pos : 0 < (l : ℕ) := (Finset.mem_filter.mp hl).2
  exact Function.update_of_ne (fun h0 ↦ by simp [h0] at hl_pos) _ _

/-- **Full conditional posterior for $\eta_1$ (`0`-indexed `η 0`)**: normalizing
`augmentedMixturePosteriorKernel γSq z s (Function.update η 0 x) u` over `x : ℝ` equals
`TauCeti.Probability.truncatedNormalPDFReal (etaZeroPostMean γSq z s η (u.τ 0))
(etaZeroPostVar s (u.τ 0)).toNNReal (Set.Ici (Real.log γSq)) x` for every `x : ℝ`. -/
theorem conditionalPosterior_eta_zero {n : ℕ} [NeZero n] {γSq : ℝ}
    {z η : Fin n → ℝ} {s : Fin n → Fin 10} {u : ShrinkageLatent n}
    (hη : ∀ j : Fin n, 0 < (j : ℕ) → 0 ≤ η j) (hu : u.IsPos) (x : ℝ) :
    augmentedMixturePosteriorKernel γSq z s (Function.update η 0 x) u /
        (∫ y, augmentedMixturePosteriorKernel γSq z s (Function.update η 0 y) u) =
      TauCeti.Probability.truncatedNormalPDFReal
        (etaZeroPostMean γSq z s η (u.τ 0)) (etaZeroPostVar s (u.τ 0)).toNNReal
        (Set.Ici (Real.log γSq)) x := by
  obtain ⟨hν, hτ, hξ, hlam⟩ := hu
  let C : ℝ :=
    (∏ i : Fin n, omoriWeight (s i)) *
    (gammaPDFReal 1 (u.ν 0) (u.τ 0) * gammaPDFReal (1 / 2) 1 (u.ν 0)) *
    (∏ j ∈ posFinIndexSet n, shrinkageStepPriorPDFReal γSq η u j) *
    (gammaPDFReal (1 / 2) u.ξ u.lam * gammaPDFReal (1 / 2) 1 u.ξ)
  have hC_pos : 0 < C := by
    refine mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_
    · exact Finset.prod_pos fun i _ ↦ omoriWeight_pos (s i)
    · rw [TauCeti.Probability.gammaPDFReal_of_nonneg (hτ 0).le,
        TauCeti.Probability.gammaPDFReal_of_nonneg (hν 0).le]
      exact mul_pos
        (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos (hν 0) _)
          (Real.Gamma_pos_of_pos one_pos)) (Real.rpow_pos_of_pos (hτ 0) _)) (Real.exp_pos _))
        (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos one_pos _)
          (Real.Gamma_pos_of_pos (by norm_num))) (Real.rpow_pos_of_pos (hν 0) _)) (Real.exp_pos _))
    · refine Finset.prod_pos fun j hj ↦ ?_
      have hjPos : 0 < (j : ℕ) := mem_posFinIndexSet.mp hj
      have hvj : (u.lam * u.τ j).toNNReal ≠ 0 :=
        (Real.toNNReal_pos.mpr (mul_pos hlam (hτ j))).ne'
      rw [shrinkageStepPriorPDFReal_of_pos _ _ _ hjPos, truncatedNormalPDFReal_Ici_self _ hvj,
        ite_eq_left (hη j hjPos), TauCeti.Probability.gammaPDFReal_of_nonneg (hτ j).le,
        TauCeti.Probability.gammaPDFReal_of_nonneg (hν j).le]
      exact mul_pos (mul_pos (mul_pos two_pos (gaussianPDFReal_pos _ _ _ hvj))
        (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos (hν j) _)
          (Real.Gamma_pos_of_pos (by norm_num))) (Real.rpow_pos_of_pos (hτ j) _)) (Real.exp_pos _)))
        (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos one_pos _)
          (Real.Gamma_pos_of_pos (by norm_num))) (Real.rpow_pos_of_pos (hν j) _)) (Real.exp_pos _))
    · rw [TauCeti.Probability.gammaPDFReal_of_nonneg hlam.le,
        TauCeti.Probability.gammaPDFReal_of_nonneg hξ.le]
      exact mul_pos
        (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos hξ _)
          (Real.Gamma_pos_of_pos (by norm_num))) (Real.rpow_pos_of_pos hlam _)) (Real.exp_pos _))
        (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos one_pos _)
          (Real.Gamma_pos_of_pos (by norm_num))) (Real.rpow_pos_of_pos hξ _)) (Real.exp_pos _))
  have hfac : ∀ y : ℝ,
      augmentedMixturePosteriorKernel γSq z s (Function.update η 0 y) u =
        C * (TauCeti.Probability.truncatedNormalPDFReal (Real.log γSq) (u.τ 0).toNNReal
          (Set.Ici (Real.log γSq)) y *
          ∏ i : Fin n, gaussianPDFReal (etaZeroShift z s η i) (omoriVar (s i)).toNNReal y) :=
    fun y ↦ by
      have hlike : augmentedMixtureLikelihood (Function.update η 0 y) z s =
          (∏ i : Fin n, omoriWeight (s i)) *
            ∏ i : Fin n, gaussianPDFReal (etaZeroShift z s η i) (omoriVar (s i)).toNNReal y := by
        rw [augmentedMixtureLikelihood_def, Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [gaussianPDFReal_def, gaussianPDFReal_def]
        dsimp only
        rw [sum_Iic_update_zero, etaZeroShift_def]
        have harg : (z i - (y + ∑ l ∈ (Finset.Iic i).filter (fun l : Fin n ↦ 0 < (l : ℕ)), η l) -
            omoriMean (s i)) ^ 2 =
            (y - (z i - omoriMean (s i) -
              ∑ l ∈ (Finset.Iic i).filter (fun l : Fin n ↦ 0 < (l : ℕ)), η l)) ^ 2 := by ring
        rw [harg]
      have hprior : shrinkagePriorPDFReal γSq (Function.update η 0 y) u =
          (TauCeti.Probability.truncatedNormalPDFReal (Real.log γSq) (u.τ 0).toNNReal
            (Set.Ici (Real.log γSq)) y *
            (gammaPDFReal 1 (u.ν 0) (u.τ 0) * gammaPDFReal (1 / 2) 1 (u.ν 0))) *
          (∏ j ∈ posFinIndexSet n, shrinkageStepPriorPDFReal γSq η u j) *
          (gammaPDFReal (1 / 2) u.ξ u.lam * gammaPDFReal (1 / 2) 1 u.ξ) := by
        rw [shrinkagePriorPDFReal_def,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)),
          shrinkageStepPriorPDFReal_zero, Function.update_self]
        have herase_eq : (∏ j ∈ Finset.univ.erase (0 : Fin n),
            shrinkageStepPriorPDFReal γSq (Function.update η 0 y) u j) =
            ∏ j ∈ posFinIndexSet n, shrinkageStepPriorPDFReal γSq η u j := by
          have hset : Finset.univ.erase (0 : Fin n) = posFinIndexSet n := by
            ext j
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, mem_posFinIndexSet,
              fin_ne_zero_iff_pos]
          rw [hset]
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hj_ne : j ≠ 0 := fun h0 ↦ by simp [h0] at hj
          simp [shrinkageStepPriorPDFReal_def, Function.update_of_ne hj_ne]
        rw [herase_eq]
        ring
      rw [augmentedMixturePosteriorKernel_def, hlike, hprior]
      dsimp only [C]
      ring
  simp_rw [hfac, integral_const_mul, mul_div_mul_left _ _ hC_pos.ne']
  have hconj := truncatedNormal_prod_gaussian_div_integral Finset.univ
    (μ₀ := Real.log γSq) (v₀ := u.τ 0) (a := Real.log γSq)
    (m := etaZeroShift z s η) (v := fun i ↦ omoriVar (s i))
    (hτ 0) (fun i _ ↦ omoriVar_pos (s i)) x
  dsimp only at hconj
  have hprec : (u.τ 0)⁻¹ + ∑ i : Fin n, (omoriVar (s i))⁻¹ =
      (etaZeroLikeVar s + u.τ 0) / (etaZeroLikeVar s * u.τ 0) := by
    have hw_pos : 0 < etaZeroLikeVar s := inv_pos.mpr (etaZeroLikePrec_pos s)
    change (u.τ 0)⁻¹ + etaZeroLikePrec s = (etaZeroLikeVar s + u.τ 0) / (etaZeroLikeVar s * u.τ 0)
    have hinv : etaZeroLikePrec s = (etaZeroLikeVar s)⁻¹ := (inv_inv (etaZeroLikePrec s)).symm
    rw [hinv]
    field_simp [(hτ 0).ne', hw_pos.ne']
  have hw_eq :
      ((u.τ 0)⁻¹ + ∑ i : Fin n, (omoriVar (s i))⁻¹)⁻¹ = etaZeroPostVar s (u.τ 0) := by
    rw [hprec, inv_div, etaZeroPostVar]
  have hμ_eq :
      ((u.τ 0)⁻¹ * Real.log γSq + ∑ i : Fin n, (omoriVar (s i))⁻¹ * etaZeroShift z s η i) /
        ((u.τ 0)⁻¹ + ∑ i : Fin n, (omoriVar (s i))⁻¹) =
      etaZeroPostMean γSq z s η (u.τ 0) := by
    have hw_pos : 0 < etaZeroLikeVar s := inv_pos.mpr (etaZeroLikePrec_pos s)
    have hsum_m : (∑ i : Fin n, (omoriVar (s i))⁻¹ * etaZeroShift z s η i) =
        (etaZeroLikeVar s)⁻¹ * etaZeroLikeMean z s η := by
      rw [etaZeroLikeMean, etaZeroLikeVar, inv_inv,
        mul_div_cancel₀ _ (etaZeroLikePrec_pos s).ne']
      simp_rw [div_eq_inv_mul]
    rw [hprec, hsum_m, etaZeroPostMean]
    field_simp [(hτ 0).ne', hw_pos.ne']
    ring
  rwa [hw_eq, hμ_eq] at hconj

/-- Literal displayed posterior mean formula for $\eta_1$ from `Bayes_v1.tex`, line 535, where
$\tilde{\mu}_1^2 \log \gamma^2$ appears in the numerator instead of
$\tilde{w}_1^2 \log \gamma^2$. -/
def displayedEtaZeroPostMean {n : ℕ} (γSq : ℝ) (z : Fin n → ℝ) (s : Fin n → Fin 10)
    (η : Fin n → ℝ) (τ₀ : ℝ) : ℝ :=
  (τ₀ * etaZeroLikeMean z s η + (etaZeroLikeMean z s η) ^ 2 * Real.log γSq) /
    (etaZeroLikeVar s + τ₀)

/-- Counterexample (`Bayes_v1.tex`, line 535, Erratum 5): at $n = 1$, $\gamma^2 = \exp(1) > 0$,
$s_0 = 0$, $z_0 = m_1 = 1.92677$, and $\tau_0 = 1$, we have $\tilde{\mu}_1 = 0$ and
$\tilde{w}_1^2 = v_1^2 = 0.11265 > 0$, so `etaZeroPostMean > 0` whereas
`displayedEtaZeroPostMean = 0`. -/
theorem etaZeroPostMean_ne_displayed :
    let γSq : ℝ := Real.exp 1
    let z : Fin 1 → ℝ := fun _ ↦ omoriMean 0
    let s : Fin 1 → Fin 10 := fun _ ↦ 0
    let η : Fin 1 → ℝ := fun _ ↦ 1
    let τ₀ : ℝ := 1
    0 < γSq ∧ 0 < τ₀ ∧
      etaZeroPostMean γSq z s η τ₀ ≠ displayedEtaZeroPostMean γSq z s η τ₀ := by
  intro γSq z s η τ₀
  have hshift : etaZeroShift z s η 0 = 0 := by simp [etaZeroShift, z, s]
  have hmean : etaZeroLikeMean z s η = 0 := by
    simp [etaZeroLikeMean, hshift]
  have hvar : etaZeroLikeVar s = omoriVar 0 := by
    simp [etaZeroLikeVar, etaZeroLikePrec, s]
  refine ⟨Real.exp_pos 1, one_pos, ?_⟩
  rw [etaZeroPostMean, displayedEtaZeroPostMean, hmean, hvar]
  simp only [γSq, τ₀, Real.log_exp, mul_zero, zero_add, ne_eq, zero_pow two_ne_zero]
  have hv0 : omoriVar 0 = 0.11265 := rfl
  rw [hv0]
  norm_num

/-- Residual-shift quantity $k_{i,j} = z_i - m_{s_i} - \sum_{l \le i,\, l \ne j} \eta_l$
(`Bayes_v1.tex`, line 552). -/
def etaPosShift {n : ℕ} (z : Fin n → ℝ) (s : Fin n → Fin 10) (η : Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  z i - omoriMean (s i) - ∑ l ∈ (Finset.Iic i).erase j, η l

theorem etaPosShift_def {n : ℕ} (z : Fin n → ℝ) (s : Fin n → Fin 10) (η : Fin n → ℝ)
    (i j : Fin n) :
    etaPosShift z s η i j = z i - omoriMean (s i) - ∑ l ∈ (Finset.Iic i).erase j, η l := rfl

/-- Suffix precision sum $\sum_{i=j}^n (v_{s_i}^2)^{-1}$ governing $\eta_j$ (`Bayes_v1.tex`,
line 571). -/
def etaPosLikePrec {n : ℕ} (s : Fin n → Fin 10) (j : Fin n) : ℝ :=
  ∑ i ∈ Finset.Ici j, (omoriVar (s i))⁻¹

theorem etaPosLikePrec_def {n : ℕ} (s : Fin n → Fin 10) (j : Fin n) :
    etaPosLikePrec s j = ∑ i ∈ Finset.Ici j, (omoriVar (s i))⁻¹ := rfl

theorem etaPosLikePrec_pos {n : ℕ} (s : Fin n → Fin 10) (j : Fin n) :
    0 < etaPosLikePrec s j :=
  Finset.sum_pos (fun i _ ↦ inv_pos.mpr (omoriVar_pos (s i)))
    ⟨j, Finset.mem_Ici.mpr le_rfl⟩

/-- Precision-weighted likelihood mean $\tilde{\mu}_j =
(\sum_{i=j}^n k_{i,j} / v_{s_i}^2) / (\sum_{i=j}^n 1 / v_{s_i}^2)$ (`Bayes_v1.tex`, line 568). -/
def etaPosLikeMean {n : ℕ} (z : Fin n → ℝ) (s : Fin n → Fin 10) (η : Fin n → ℝ)
    (j : Fin n) : ℝ :=
  (∑ i ∈ Finset.Ici j, etaPosShift z s η i j / omoriVar (s i)) / etaPosLikePrec s j

/-- Precision-weighted likelihood variance $\tilde{w}_j^2 = (\sum_{i=j}^n 1 / v_{s_i}^2)^{-1}$
(`Bayes_v1.tex`, line 571). -/
def etaPosLikeVar {n : ℕ} (s : Fin n → Fin 10) (j : Fin n) : ℝ :=
  (etaPosLikePrec s j)⁻¹

/-- Full conditional posterior mean $\mu_j = \lambda \tau_j \tilde{\mu}_j /
(\tilde{w}_j^2 + \lambda \tau_j)$ for $\eta_j$ ($j \ge 2$) (`Bayes_v1.tex`, line 561). -/
def etaPosPostMean {n : ℕ} (z : Fin n → ℝ) (s : Fin n → Fin 10) (η : Fin n → ℝ)
    (j : Fin n) (lam τⱼ : ℝ) : ℝ :=
  (lam * τⱼ * etaPosLikeMean z s η j) / (etaPosLikeVar s j + lam * τⱼ)

/-- Repaired full conditional posterior variance $w_j^2 = \tilde{w}_j^2 \lambda \tau_j /
(\tilde{w}_j^2 + \lambda \tau_j)$ for $\eta_j$ ($j \ge 2$) (`Bayes_v1.tex`, line 562 repaired). -/
def etaPosPostVar {n : ℕ} (s : Fin n → Fin 10) (j : Fin n) (lam τⱼ : ℝ) : ℝ :=
  (etaPosLikeVar s j * (lam * τⱼ)) / (etaPosLikeVar s j + lam * τⱼ)

private lemma sum_Iic_update_of_mem {n : ℕ} (η : Fin n → ℝ) (j : Fin n) (y : ℝ)
    {i : Fin n} (hi : j ≤ i) :
    (∑ l ∈ Finset.Iic i, Function.update η j y l) = y + ∑ l ∈ (Finset.Iic i).erase j, η l := by
  have hj_mem : j ∈ Finset.Iic i := Finset.mem_Iic.mpr hi
  rw [← Finset.add_sum_erase (Finset.Iic i) (Function.update η j y) hj_mem, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun l hl ↦ Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _

private lemma sum_Iic_update_of_not_le {n : ℕ} (η : Fin n → ℝ) (j : Fin n) (y : ℝ)
    {i : Fin n} (hi : ¬ j ≤ i) :
    (∑ l ∈ Finset.Iic i, Function.update η j y l) = ∑ l ∈ Finset.Iic i, η l :=
  Finset.sum_congr rfl fun l hl ↦
    Function.update_of_ne (fun hlj ↦ hi (by subst hlj; exact Finset.mem_Iic.mp hl)) _ _

/-- **Full conditional posterior for $\eta_j$ (`0 < (j : ℕ)`)**: normalizing
`augmentedMixturePosteriorKernel γSq z s (Function.update η j x) u` over `x : ℝ` equals
`TauCeti.Probability.truncatedNormalPDFReal (etaPosPostMean z s η j u.lam (u.τ j))
(etaPosPostVar s j u.lam (u.τ j)).toNNReal (Set.Ici 0) x` for every `x : ℝ`. -/
theorem conditionalPosterior_eta_pos {n : ℕ} [NeZero n] {γSq : ℝ}
    {z η : Fin n → ℝ} {s : Fin n → Fin 10} {u : ShrinkageLatent n}
    {j : Fin n} (hj : 0 < (j : ℕ)) (hη0 : Real.log γSq ≤ η 0)
    (hη : ∀ k : Fin n, 0 < (k : ℕ) → 0 ≤ η k) (hu : u.IsPos) (x : ℝ) :
    augmentedMixturePosteriorKernel γSq z s (Function.update η j x) u /
        (∫ y, augmentedMixturePosteriorKernel γSq z s (Function.update η j y) u) =
      TauCeti.Probability.truncatedNormalPDFReal
        (etaPosPostMean z s η j u.lam (u.τ j)) (etaPosPostVar s j u.lam (u.τ j)).toNNReal
        (Set.Ici 0) x := by
  obtain ⟨hν, hτ, hξ, hlam⟩ := hu
  have hj_ne : j ≠ 0 := fun h0 ↦ by simp [h0] at hj
  let C : ℝ :=
    (∏ i : Fin n, omoriWeight (s i)) *
    (∏ i ∈ Finset.univ \ Finset.Ici j,
      gaussianPDFReal (omoriMean (s i)) (omoriVar (s i)).toNNReal
        (z i - ∑ l ∈ Finset.Iic i, η l)) *
    (∏ k ∈ Finset.univ.erase j, shrinkageStepPriorPDFReal γSq η u k) *
    (gammaPDFReal (1 / 2) (u.ν j) (u.τ j) * gammaPDFReal (1 / 2) 1 (u.ν j)) *
    (gammaPDFReal (1 / 2) u.ξ u.lam * gammaPDFReal (1 / 2) 1 u.ξ)
  have hC_pos : 0 < C := by
    refine mul_pos (mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_) ?_
    · exact Finset.prod_pos fun i _ ↦ omoriWeight_pos (s i)
    · exact Finset.prod_pos fun i _ ↦
        gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr (omoriVar_pos (s i))).ne'
    · refine Finset.prod_pos fun k hk ↦ ?_
      rw [shrinkageStepPriorPDFReal_def]
      split_ifs with hk0
      · have hkEq : k = 0 := Fin.ext hk0
        subst hkEq
        have hv0 : (u.τ 0).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (hτ 0)).ne'
        rw [truncatedNormalPDFReal_Ici_self _ hv0, ite_eq_left hη0,
          TauCeti.Probability.gammaPDFReal_of_nonneg (hτ 0).le,
          TauCeti.Probability.gammaPDFReal_of_nonneg (hν 0).le]
        exact mul_pos (mul_pos (mul_pos two_pos (gaussianPDFReal_pos _ _ _ hv0))
          (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos (hν 0) _)
            (Real.Gamma_pos_of_pos one_pos)) (Real.rpow_pos_of_pos (hτ 0) _)) (Real.exp_pos _)))
          (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos one_pos _)
            (Real.Gamma_pos_of_pos (by norm_num))) (Real.rpow_pos_of_pos (hν 0) _))
            (Real.exp_pos _))
      · have hkPos : 0 < (k : ℕ) := Nat.pos_of_ne_zero hk0
        have hvk : (u.lam * u.τ k).toNNReal ≠ 0 :=
          (Real.toNNReal_pos.mpr (mul_pos hlam (hτ k))).ne'
        rw [truncatedNormalPDFReal_Ici_self _ hvk, ite_eq_left (hη k hkPos),
          TauCeti.Probability.gammaPDFReal_of_nonneg (hτ k).le,
          TauCeti.Probability.gammaPDFReal_of_nonneg (hν k).le]
        exact mul_pos (mul_pos (mul_pos two_pos (gaussianPDFReal_pos _ _ _ hvk))
          (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos (hν k) _)
            (Real.Gamma_pos_of_pos (by norm_num))) (Real.rpow_pos_of_pos (hτ k) _))
            (Real.exp_pos _)))
          (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos one_pos _)
            (Real.Gamma_pos_of_pos (by norm_num))) (Real.rpow_pos_of_pos (hν k) _))
            (Real.exp_pos _))
    · rw [TauCeti.Probability.gammaPDFReal_of_nonneg (hτ j).le,
        TauCeti.Probability.gammaPDFReal_of_nonneg (hν j).le]
      exact mul_pos
        (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos (hν j) _)
          (Real.Gamma_pos_of_pos (by norm_num))) (Real.rpow_pos_of_pos (hτ j) _)) (Real.exp_pos _))
        (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos one_pos _)
          (Real.Gamma_pos_of_pos (by norm_num))) (Real.rpow_pos_of_pos (hν j) _)) (Real.exp_pos _))
    · rw [TauCeti.Probability.gammaPDFReal_of_nonneg hlam.le,
        TauCeti.Probability.gammaPDFReal_of_nonneg hξ.le]
      exact mul_pos
        (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos hξ _)
          (Real.Gamma_pos_of_pos (by norm_num))) (Real.rpow_pos_of_pos hlam _)) (Real.exp_pos _))
        (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos one_pos _)
          (Real.Gamma_pos_of_pos (by norm_num))) (Real.rpow_pos_of_pos hξ _)) (Real.exp_pos _))
  have hfac : ∀ y : ℝ,
      augmentedMixturePosteriorKernel γSq z s (Function.update η j y) u =
        C * (TauCeti.Probability.truncatedNormalPDFReal 0 (u.lam * u.τ j).toNNReal (Set.Ici 0) y *
          ∏ i ∈ Finset.Ici j,
            gaussianPDFReal (etaPosShift z s η i j) (omoriVar (s i)).toNNReal y) := fun y ↦ by
    have hlike : augmentedMixtureLikelihood (Function.update η j y) z s =
        (∏ i : Fin n, omoriWeight (s i)) *
          (∏ i ∈ Finset.univ \ Finset.Ici j,
            gaussianPDFReal (omoriMean (s i)) (omoriVar (s i)).toNNReal
              (z i - ∑ l ∈ Finset.Iic i, η l)) *
          ∏ i ∈ Finset.Ici j,
            gaussianPDFReal (etaPosShift z s η i j) (omoriVar (s i)).toNNReal y := by
      calc augmentedMixtureLikelihood (Function.update η j y) z s
        _ = ∏ i : Fin n, omoriWeight (s i) *
              gaussianPDFReal (omoriMean (s i)) (omoriVar (s i)).toNNReal
                (z i - ∑ l ∈ Finset.Iic i, Function.update η j y l) := rfl
        _ = (∏ i : Fin n, omoriWeight (s i)) *
              ∏ i : Fin n, gaussianPDFReal (omoriMean (s i)) (omoriVar (s i)).toNNReal
                (z i - ∑ l ∈ Finset.Iic i, Function.update η j y l) :=
              Finset.prod_mul_distrib
        _ = (∏ i : Fin n, omoriWeight (s i)) *
              ((∏ i ∈ Finset.univ \ Finset.Ici j,
                gaussianPDFReal (omoriMean (s i)) (omoriVar (s i)).toNNReal
                  (z i - ∑ l ∈ Finset.Iic i, Function.update η j y l)) *
               ∏ i ∈ Finset.Ici j,
                 gaussianPDFReal (omoriMean (s i)) (omoriVar (s i)).toNNReal
                   (z i - ∑ l ∈ Finset.Iic i, Function.update η j y l)) := by
              congr 1
              rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.Ici j))]
        _ = (∏ i : Fin n, omoriWeight (s i)) *
              (∏ i ∈ Finset.univ \ Finset.Ici j,
                gaussianPDFReal (omoriMean (s i)) (omoriVar (s i)).toNNReal
                  (z i - ∑ l ∈ Finset.Iic i, η l)) *
              ∏ i ∈ Finset.Ici j,
                gaussianPDFReal (etaPosShift z s η i j) (omoriVar (s i)).toNNReal y := by
              rw [← mul_assoc]
              refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_
              · refine Finset.prod_congr rfl fun i hi ↦ ?_
                have hnot : ¬ j ≤ i := by
                  simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_Ici] using hi
                rw [sum_Iic_update_of_not_le η j y hnot]
              · refine Finset.prod_congr rfl fun i hi ↦ ?_
                simp only [gaussianPDFReal_def]
                rw [sum_Iic_update_of_mem η j y (Finset.mem_Ici.mp hi), etaPosShift_def]
                have harg : (z i - (y + ∑ l ∈ (Finset.Iic i).erase j, η l) - omoriMean (s i)) ^ 2 =
                    (y - (z i - omoriMean (s i) - ∑ l ∈ (Finset.Iic i).erase j, η l)) ^ 2 := by
                  ring
                rw [harg]
    have hprior : shrinkagePriorPDFReal γSq (Function.update η j y) u =
        (∏ k ∈ Finset.univ.erase j, shrinkageStepPriorPDFReal γSq η u k) *
          (TauCeti.Probability.truncatedNormalPDFReal 0 (u.lam * u.τ j).toNNReal (Set.Ici 0) y *
            (gammaPDFReal (1 / 2) (u.ν j) (u.τ j) * gammaPDFReal (1 / 2) 1 (u.ν j))) *
          (gammaPDFReal (1 / 2) u.ξ u.lam * gammaPDFReal (1 / 2) 1 u.ξ) := by
      rw [shrinkagePriorPDFReal_def,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        shrinkageStepPriorPDFReal_of_pos _ _ _ hj, Function.update_self]
      have herase_eq : (∏ k ∈ Finset.univ.erase j,
          shrinkageStepPriorPDFReal γSq (Function.update η j y) u k) =
          ∏ k ∈ Finset.univ.erase j, shrinkageStepPriorPDFReal γSq η u k :=
        Finset.prod_congr rfl fun k hk ↦ by
          simp [shrinkageStepPriorPDFReal_def, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [herase_eq]
      ring
    rw [augmentedMixturePosteriorKernel_def, hlike, hprior]
    dsimp only [C]
    ring
  simp_rw [hfac, integral_const_mul, mul_div_mul_left _ _ hC_pos.ne']
  have hconj := truncatedNormal_prod_gaussian_div_integral (Finset.Ici j)
    (μ₀ := 0) (v₀ := u.lam * u.τ j) (a := 0)
    (m := fun i ↦ etaPosShift z s η i j) (v := fun i ↦ omoriVar (s i))
    (mul_pos hlam (hτ j)) (fun i _ ↦ omoriVar_pos (s i)) x
  dsimp only at hconj
  have hv₀_pos : 0 < u.lam * u.τ j := mul_pos hlam (hτ j)
  have hw_pos : 0 < etaPosLikeVar s j := inv_pos.mpr (etaPosLikePrec_pos s j)
  have hprec : (u.lam * u.τ j)⁻¹ + ∑ i ∈ Finset.Ici j, (omoriVar (s i))⁻¹ =
      (etaPosLikeVar s j + u.lam * u.τ j) / (etaPosLikeVar s j * (u.lam * u.τ j)) := by
    change (u.lam * u.τ j)⁻¹ + etaPosLikePrec s j =
      (etaPosLikeVar s j + u.lam * u.τ j) / (etaPosLikeVar s j * (u.lam * u.τ j))
    have hinv : etaPosLikePrec s j = (etaPosLikeVar s j)⁻¹ := (inv_inv (etaPosLikePrec s j)).symm
    rw [hinv]
    field_simp [hv₀_pos.ne', hw_pos.ne']
    rw [add_div, mul_div_cancel_right₀ _ (hτ j).ne']
  have hw_eq : ((u.lam * u.τ j)⁻¹ + ∑ i ∈ Finset.Ici j, (omoriVar (s i))⁻¹)⁻¹ =
      etaPosPostVar s j u.lam (u.τ j) := by
    rw [hprec, inv_div, etaPosPostVar]
  have hμ_eq : ((u.lam * u.τ j)⁻¹ * 0 +
      ∑ i ∈ Finset.Ici j, (omoriVar (s i))⁻¹ * etaPosShift z s η i j) /
      ((u.lam * u.τ j)⁻¹ + ∑ i ∈ Finset.Ici j, (omoriVar (s i))⁻¹) =
      etaPosPostMean z s η j u.lam (u.τ j) := by
    have hsum_m : (∑ i ∈ Finset.Ici j, (omoriVar (s i))⁻¹ * etaPosShift z s η i j) =
        (etaPosLikeVar s j)⁻¹ * etaPosLikeMean z s η j := by
      rw [etaPosLikeMean, etaPosLikeVar, inv_inv,
        mul_div_cancel₀ _ (etaPosLikePrec_pos s j).ne']
      simp_rw [div_eq_inv_mul]
    rw [hprec, hsum_m, etaPosPostMean]
    field_simp [hv₀_pos.ne', hw_pos.ne']
    ring
  rwa [hw_eq, hμ_eq] at hconj

/-- Literal displayed posterior variance formula for $\eta_j$ ($j \ge 2$) from `Bayes_v1.tex`,
line 562, where $\tau_1$ (`τ₀`) appears in the numerator instead of $\tau_j$. -/
def displayedEtaPosPostVar {n : ℕ} (s : Fin n → Fin 10) (j : Fin n) (lam τ₀ τⱼ : ℝ) : ℝ :=
  (etaPosLikeVar s j * (lam * τ₀)) / (etaPosLikeVar s j + lam * τⱼ)

/-- Counterexample (`Bayes_v1.tex`, line 562, Erratum 6): at $n = 2$, $j = 1$, $s = (0, 0)$,
$\lambda = 1$, $\tau_0 = 2 \ne \tau_1 = 1$, `etaPosPostVar` differs strictly from
`displayedEtaPosPostVar`. -/
theorem etaPosPostVar_ne_displayed :
    let s : Fin 2 → Fin 10 := fun _ ↦ 0
    let lam : ℝ := 1
    let τ₀ : ℝ := 2
    let τ₁ : ℝ := 1
    0 < lam ∧ 0 < τ₀ ∧ 0 < τ₁ ∧
      etaPosPostVar s 1 lam τ₁ ≠ displayedEtaPosPostVar s 1 lam τ₀ τ₁ := by
  intro s lam τ₀ τ₁
  refine ⟨one_pos, two_pos, one_pos, ?_⟩
  rw [etaPosPostVar, displayedEtaPosPostVar]
  have hw_pos : 0 < etaPosLikeVar s 1 := inv_pos.mpr (etaPosLikePrec_pos s 1)
  have hden_pos : 0 < etaPosLikeVar s 1 + lam * τ₁ := by positivity
  intro heq
  have hnum := (div_left_inj₀ hden_pos.ne').mp heq
  dsimp only [lam, τ₀, τ₁] at hnum
  linarith

end EtaFullConditionals

end Papers.arxiv_2411_08338

end
