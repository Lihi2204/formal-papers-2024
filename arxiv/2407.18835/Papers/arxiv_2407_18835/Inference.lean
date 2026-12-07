module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Welz, Patrick Mair, Andreas Alfons,
   "Robust Estimation of Polychoric Correlation", arXiv:2407.18835 (v5),
   https://arxiv.org/abs/2407.18835, DOI: https://doi.org/10.1017/psy.2025.10066. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18835.Asymptotics

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Plug-in Sandwich Covariance Estimation, Standard Errors, and Wald Confidence Intervals

Formalizes the statistical inference layer of the robust polychoric correlation estimator
(`arXiv:2407.18835v5`):

1. **Continuous mapping in probability and pointwise plug-in matrix consistency**: replacing the
   unknown population cell probabilities $f_\varepsilon$ by empirical relative frequencies
   $\hat{f}_N$ yields observable estimators $\hat{\Omega}_N$, $\hat{W}_N(\theta)$,
   $\hat{M}_N(\theta)$, $\hat{U}_N(\theta)$, and
   $\hat{\Sigma}_N(\theta) = \hat{M}_N(\theta)^{-1}\hat{U}_N(\theta)\hat{M}_N(\theta)^{-1}$ that
   converge in probability entrywise to their population counterparts at every interior parameter
   $\theta \in \Theta$ avoiding the discrepancy cutoff knots.
2. **Joint plug-in sandwich covariance consistency**: for any consistent parameter estimator
   $\hat{\theta}_N \xrightarrow{P} \theta_0$ (and in particular `polychoricSampleEstimator` under
   general i.i.d. sampling, Huber-contaminated latent polychoric data, and zero-contamination
   correct specification with $c > 0$), the observable sandwich covariance
   $\hat{\Sigma}_N(\hat{\theta}_N)$ converges in probability entrywise and in Euclidean operator
   norm to $\Sigma(\theta_0)$.
3. **Coordinate standard errors, studentized pivots, and asymptotic $(1 - \alpha)$ Wald confidence
   intervals**: defines `polychoricAsymptoticSE`, `polychoricSampleSE`, and `polychoricWaldCI`
   (together with its exact Lebesgue length $2 z_{1 - \alpha / 2} \cdot \widehat{\mathrm{SE}}_N$),
   establishes consistency in probability and Borel measurability of the asymptotic coordinate scale
   estimator, proves standard normal convergence in distribution of studentized coordinate pivots,
   and proves end-to-end asymptotic $(1 - \alpha)$ coverage of two-sided Wald confidence intervals
   for every coordinate of $\theta_0$ directly on `polychoricSampleEstimator` (under general i.i.d.
   contingency-table sampling, Huber-contaminated latent polychoric sampling, and zero-contamination
   correct specification with $c > 0$).

## Main declarations

- `Papers.«arxiv-2407.18835».tendsto_measureReal_dist_comp_of_continuousAt`,
  `Papers.«arxiv-2407.18835».tendsto_measureReal_dist_comp_prod_of_continuousAt`.
- `Papers.«arxiv-2407.18835».tendsto_measureReal_empirical_multinomialCovMatrix`,
  `Papers.«arxiv-2407.18835».tendsto_measureReal_empirical_polychoricWeightMatrix`,
  `Papers.«arxiv-2407.18835».tendsto_measureReal_empirical_polychoricLossHessian`,
  `Papers.«arxiv-2407.18835».tendsto_measureReal_empirical_polychoricScoreCovMatrix`,
  `Papers.«arxiv-2407.18835».tendsto_measureReal_empirical_polychoricSandwichCov_pointwise`.
- `Papers.«arxiv-2407.18835».tendsto_measureReal_polychoricSandwichCov_of_tendsto`,
  `Papers.«arxiv-2407.18835».tendsto_measureReal_opNorm_polychoricSandwichCov_of_tendsto`,
  `Papers.«arxiv-2407.18835».tendsto_measureReal_polychoricSandwichCov_plugin`,
  `Papers.«arxiv-2407.18835».tendsto_measureReal_polychoricSandwichCov_sampleEstimator`,
  `Papers.«arxiv-2407.18835».tendsto_measureReal_polychoricSandwichCov_contaminated`,
  `Papers.«arxiv-2407.18835».tendsto_measureReal_polychoricSandwichCov_sampleEstimator_true`.
- `Papers.«arxiv-2407.18835».polychoricSandwichCov_diag_pos_of_posDef`,
  `Papers.«arxiv-2407.18835».polychoricAsymptoticSE`,
  `Papers.«arxiv-2407.18835».polychoricSampleSE`,
  `Papers.«arxiv-2407.18835».polychoricWaldCI`,
  `Papers.«arxiv-2407.18835».volumeReal_polychoricWaldCI`,
  `Papers.«arxiv-2407.18835».tendsto_measureReal_polychoricAsymptoticSE_plugin`,
  `Papers.«arxiv-2407.18835».tendstoInDistribution_polychoricStudentizedPivot`,
  `Papers.«arxiv-2407.18835».tendstoInDistribution_polychoricStudentizedPivot_sampleEstimator`,
  `Papers.«arxiv-2407.18835».tendsto_measureReal_mem_polychoricWaldCI`,
  `Papers.«arxiv-2407.18835».tendsto_measureReal_mem_polychoricWaldCI_of_posDef`,
  `Papers.«arxiv-2407.18835».tendsto_measureReal_mem_polychoricWaldCI_plugin`,
  `Papers.«arxiv-2407.18835».tendsto_measureReal_mem_polychoricWaldCI_sampleEstimator`,
  `Papers.«arxiv-2407.18835».tendsto_measureReal_mem_polychoricWaldCI_contaminated`,
  `Papers.«arxiv-2407.18835».tendsto_measureReal_mem_polychoricWaldCI_true`.

## Source correspondence

Formalizes `robpolycor.tex` (`arXiv:2407.18835v5`) under standard
Lean axioms: Section 5.2.2 (`\subsubsection{Asymptotic analysis}`, lines 585–589), Section 6.1
(Wald confidence interval and interval length, lines 622–623), and Appendix A.1
(`\label{sec:asymptotics}`, lines 1134–1144).
-/

public section

namespace Papers.arxiv_2407_18835

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-! ### 1. Continuous mapping in probability and pointwise plug-in matrix consistency -/

private lemma measureReal_union_le_of_isFiniteMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s t : Set Ω) :
    μ.real (s ∪ t) ≤ μ.real s + μ.real t := by
  simp only [Measure.real]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ s, measure_ne_top μ t⟩)
    (measure_union_le s t)).trans_eq
    (ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ t))

private lemma dist_le_norm_toCellEuclidean {K_X K_Y : ℕ}
    (f₁ f₂ : Fin K_X × Fin K_Y → ℝ) :
    dist f₁ f₂ ≤ ‖toCellEuclidean f₁ - toCellEuclidean f₂‖ := by
  rw [dist_pi_le_iff (norm_nonneg _)]
  intro cell
  have h := PiLp.norm_apply_le (toCellEuclidean f₁ - toCellEuclidean f₂) cell
  simpa [Real.dist_eq, Real.norm_eq_abs] using h

/-- Continuous mapping theorem in `(P i).real`-probability across varying finite measure spaces: if
`Y i →ᵖ x₀` along `l` and `g` is continuous at `x₀`, then `g (Y i) →ᵖ g x₀` along `l`. -/
theorem tendsto_measureReal_dist_comp_of_continuousAt {ι E F : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    [PseudoMetricSpace E] [PseudoMetricSpace F] {l : Filter ι}
    {Y : (i : ι) → Ω i → E} {x₀ : E} {g : E → F} (hg : ContinuousAt g x₀)
    (hY : ∀ δ : ℝ, 0 < δ → Tendsto (fun i ↦ (P i).real {ω | δ ≤ dist (Y i ω) x₀}) l (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun i ↦ (P i).real {ω | η ≤ dist (g (Y i ω)) (g x₀)}) l (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg η hη
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono fun ω hω ↦ ?_)
    (hY δ hδ_pos)
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  exact not_le_of_gt (hδ hlt) hω

/-- Joint continuous mapping theorem in `(P i).real`-probability: if `Y₁ i →ᵖ x₁` and
`Y₂ i →ᵖ x₂` along `l` and `g : E₁ × E₂ → F` is continuous at `(x₁, x₂)`, then
`g (Y₁ i, Y₂ i) →ᵖ g (x₁, x₂)` along `l`. -/
theorem tendsto_measureReal_dist_comp_prod_of_continuousAt {ι E₁ E₂ F : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsFiniteMeasure (P i)] [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    [PseudoMetricSpace F] {l : Filter ι} {Y₁ : (i : ι) → Ω i → E₁}
    {Y₂ : (i : ι) → Ω i → E₂} {x₁ : E₁} {x₂ : E₂} {g : E₁ × E₂ → F}
    (hg : ContinuousAt g (x₁, x₂))
    (hY₁ : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i ↦ (P i).real {ω | δ ≤ dist (Y₁ i ω) x₁}) l (𝓝 0))
    (hY₂ : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i ↦ (P i).real {ω | δ ≤ dist (Y₂ i ω) x₂}) l (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun i ↦ (P i).real {ω | η ≤ dist (g (Y₁ i ω, Y₂ i ω)) (g (x₁, x₂))})
      l (𝓝 0) := by
  refine tendsto_measureReal_dist_comp_of_continuousAt (Y := fun i ω ↦ (Y₁ i ω, Y₂ i ω)) hg
    (fun δ hδ ↦ ?_) hη
  have hsum : Tendsto (fun i ↦ (P i).real {ω | δ ≤ dist (Y₁ i ω) x₁} +
      (P i).real {ω | δ ≤ dist (Y₂ i ω) x₂}) l (𝓝 0) := by
    simpa using (hY₁ δ hδ).add (hY₂ δ hδ)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_) hsum
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_union_le_of_isFiniteMeasure (P i) _ _)
  simp only [mem_ofPred_eq, Prod.dist_eq, le_max_iff] at hω
  exact hω

private lemma tendsto_measureReal_dist_empiricalFreq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K_X K_Y : ℕ}
    {X : ℕ → Ω → Fin K_X × Fin K_Y} {f : Fin K_X × Fin K_Y → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N ↦ P.real {ω | δ ≤ dist (empiricalFreq (fun k : Fin N ↦ X k ω)) f})
      atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun N ↦ measureReal_mono fun ω (hω : δ ≤ _) ↦ by
      simpa only [mem_ofPred_eq, empiricalFreqEuclidean_def] using
        hω.trans (dist_le_norm_toCellEuclidean (empiricalFreq (fun k : Fin N ↦ X k ω)) f))
    (tendsto_measureReal_empiricalFreqEuclidean hindep hident hf hδ)

/-- Pointwise consistency in probability of the empirical multinomial covariance matrix
$\hat{\Omega}_N = \mathrm{diag}(\hat{f}_N) - \hat{f}_N \hat{f}_N^\top$ toward
$\Omega(f) = \mathrm{diag}(f) - f f^\top$ under i.i.d. contingency-table sampling. -/
theorem tendsto_measureReal_empirical_multinomialCovMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K_X K_Y : ℕ}
    {X : ℕ → Ω → Fin K_X × Fin K_Y} {f : Fin K_X × Fin K_Y → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell)
    (c₁ c₂ : Fin K_X × Fin K_Y) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ P.real {ω | η ≤
      |multinomialCovMatrix (empiricalFreq (fun k : Fin N ↦ X k ω)) c₁ c₂ -
        multinomialCovMatrix f c₁ c₂|}) atTop (𝓝 0) := by
  have hcont : Continuous fun g : Fin K_X × Fin K_Y → ℝ ↦ multinomialCovMatrix g c₁ c₂ := by
    simp only [multinomialCovMatrix_apply]
    by_cases h12 : c₁ = c₂
    · simp only [h12, ↓reduceIte]
      exact (continuous_apply c₂).sub ((continuous_apply c₂).mul (continuous_apply c₂))
    · simp only [h12, ↓reduceIte]
      exact continuous_const.sub ((continuous_apply c₁).mul (continuous_apply c₂))
  simpa only [Real.dist_eq] using
    tendsto_measureReal_dist_comp_of_continuousAt (P := fun _ ↦ P) hcont.continuousAt
      (fun _ hδ ↦ tendsto_measureReal_dist_empiricalFreq hindep hident hf hδ) hη

private lemma tendsto_measureReal_empirical_matrix_entry {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K_X K_Y : ℕ}
    {θ : PolychoricParam K_X K_Y} {f : Fin K_X × Fin K_Y → ℝ}
    {M : PolychoricParam K_X K_Y → (Fin K_X × Fin K_Y → ℝ) → Matrix ι κ ℝ}
    (hM_cont : ContinuousAt
      (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦ M q.1 q.2) (θ, f))
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell)
    (i : ι) (j : κ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ P.real {ω | η ≤
      |M θ (empiricalFreq (fun k : Fin N ↦ X k ω)) i j - M θ f i j|}) atTop (𝓝 0) := by
  have hcont : ContinuousAt (fun g : Fin K_X × Fin K_Y → ℝ ↦ M θ g i j) f :=
    ContinuousAt.comp (g := fun A : Matrix ι κ ℝ ↦ A i j)
      ((continuous_apply j).comp (continuous_apply i)).continuousAt
      (hM_cont.comp (continuousAt_const.prodMk continuousAt_id))
  simpa only [Real.dist_eq] using
    tendsto_measureReal_dist_comp_of_continuousAt (P := fun _ ↦ P) hcont
      (fun _ hδ ↦ tendsto_measureReal_dist_empiricalFreq hindep hident hf hδ) hη

/-- Pointwise consistency in probability $\hat{W}_N(\theta) \xrightarrow{P} W(\theta)$ of the
observable weighted score matrix `polychoricWeightMatrix c θ (empiricalFreq ...)` at any interior
parameter `θ ∈ polychoricParamSet K_X K_Y` avoiding the discrepancy cutoff knots. -/
theorem tendsto_measureReal_empirical_polychoricWeightMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (f cell) (polychoricProb θ cell) : EReal) ≠ c.toEReal)
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell)
    (idx : PolychoricParamIdx K_X K_Y) (cell : Fin K_X × Fin K_Y) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ P.real {ω | η ≤
      |polychoricWeightMatrix c θ (empiricalFreq (fun k : Fin N ↦ X k ω)) idx cell -
        polychoricWeightMatrix c θ f idx cell|}) atTop (𝓝 0) :=
  tendsto_measureReal_empirical_matrix_entry
    (continuousAt_polychoricWeightMatrix c hθ
      (fun cell' ↦ pearsonResidual_coe_ne_toEReal_iff.mp (hknot cell')))
    hindep hident hf idx cell hη

/-- Pointwise consistency in probability $\hat{M}_N(\theta) \xrightarrow{P} M(\theta)$ of the
observable loss Hessian `polychoricLossHessian c θ (empiricalFreq ...)` at any interior parameter
`θ ∈ polychoricParamSet K_X K_Y` avoiding the discrepancy cutoff knots. -/
theorem tendsto_measureReal_empirical_polychoricLossHessian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (f cell) (polychoricProb θ cell) : EReal) ≠ c.toEReal)
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell)
    (i j : PolychoricParamIdx K_X K_Y) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ P.real {ω | η ≤
      |polychoricLossHessian c θ (empiricalFreq (fun k : Fin N ↦ X k ω)) i j -
        polychoricLossHessian c θ f i j|}) atTop (𝓝 0) :=
  tendsto_measureReal_empirical_matrix_entry
    (continuousAt_polychoricLossHessian c hθ
      (fun cell' ↦ pearsonResidual_coe_ne_toEReal_iff.mp (hknot cell')))
    hindep hident hf i j hη

/-- Pointwise consistency in probability $\hat{U}_N(\theta) \xrightarrow{P} U(\theta)$ of the
observable score covariance matrix `polychoricScoreCovMatrix c θ (empiricalFreq ...)` at any
interior parameter `θ ∈ polychoricParamSet K_X K_Y` avoiding the discrepancy cutoff knots. -/
theorem tendsto_measureReal_empirical_polychoricScoreCovMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (f cell) (polychoricProb θ cell) : EReal) ≠ c.toEReal)
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell)
    (i j : PolychoricParamIdx K_X K_Y) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ P.real {ω | η ≤
      |polychoricScoreCovMatrix c θ (empiricalFreq (fun k : Fin N ↦ X k ω)) i j -
        polychoricScoreCovMatrix c θ f i j|}) atTop (𝓝 0) :=
  tendsto_measureReal_empirical_matrix_entry
    (continuousAt_polychoricScoreCovMatrix c hθ
      (fun cell' ↦ pearsonResidual_coe_ne_toEReal_iff.mp (hknot cell')))
    hindep hident hf i j hη

/-- Pointwise consistency in probability $\hat{\Sigma}_N(\theta) \xrightarrow{P} \Sigma(\theta)$ of
the observable sandwich covariance matrix `polychoricSandwichCov c θ (empiricalFreq ...)` at any
fixed interior parameter `θ ∈ polychoricParamSet K_X K_Y` avoiding the discrepancy cutoff knots
with nonsingular population Hessian `IsUnit (polychoricLossHessian c θ f).det`. -/
theorem tendsto_measureReal_empirical_polychoricSandwichCov_pointwise {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (f cell) (polychoricProb θ cell) : EReal) ≠ c.toEReal)
    (hM : IsUnit (polychoricLossHessian c θ f).det)
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell)
    (i j : PolychoricParamIdx K_X K_Y) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ P.real {ω | η ≤
      |polychoricSandwichCov c θ (empiricalFreq (fun k : Fin N ↦ X k ω)) i j -
        polychoricSandwichCov c θ f i j|}) atTop (𝓝 0) :=
  tendsto_measureReal_empirical_matrix_entry
    (continuousAt_polychoricSandwichCov c hθ
      (fun cell' ↦ pearsonResidual_coe_ne_toEReal_iff.mp (hknot cell')) hM)
    hindep hident hf i j hη

/-! ### 2. Joint plug-in consistency of the sandwich covariance estimator -/

/-- General joint plug-in consistency in probability
`polychoricSandwichCov c (θ_hat N ω) (f_hat N ω) i j →ᵖ polychoricSandwichCov c θ₀ f i j` for any
consistent parameter sequence `θ_hat` and frequency sequence `f_hat`. -/
theorem tendsto_measureReal_polychoricSandwichCov_of_tendsto {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsFiniteMeasure (P N)]
    {K_X K_Y : ℕ} (c : ℝ≥0∞) {θ₀ : PolychoricParam K_X K_Y}
    (hθ₀ : θ₀ ∈ polychoricParamSet K_X K_Y) {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (f cell) (polychoricProb θ₀ cell) : EReal) ≠ c.toEReal)
    (hM : IsUnit (polychoricLossHessian c θ₀ f).det)
    {θ_hat : (N : ℕ) → Ω N → PolychoricParam K_X K_Y}
    {f_hat : (N : ℕ) → Ω N → Fin K_X × Fin K_Y → ℝ}
    (hθ_tend : ∀ γ : ℝ, 0 < γ →
      Tendsto (fun N ↦ (P N).real {ω | γ ≤ ‖θ_hat N ω - θ₀‖}) atTop (𝓝 0))
    (hf_tend : ∀ γ : ℝ, 0 < γ → Tendsto (fun N ↦ (P N).real
      {ω | γ ≤ ‖toCellEuclidean (f_hat N ω) - toCellEuclidean f‖}) atTop (𝓝 0))
    (i j : PolychoricParamIdx K_X K_Y) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ (P N).real {ω | η ≤
      |polychoricSandwichCov c (θ_hat N ω) (f_hat N ω) i j -
        polychoricSandwichCov c θ₀ f i j|}) atTop (𝓝 0) := by
  have hcont : ContinuousAt
      (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
        polychoricSandwichCov c q.1 q.2 i j) (θ₀, f) :=
    ContinuousAt.comp
      (g := fun A : Matrix (PolychoricParamIdx K_X K_Y) (PolychoricParamIdx K_X K_Y) ℝ ↦ A i j)
      ((continuous_apply j).comp (continuous_apply i)).continuousAt
      (continuousAt_polychoricSandwichCov c hθ₀
        (fun cell' ↦ pearsonResidual_coe_ne_toEReal_iff.mp (hknot cell')) hM)
  simpa only [Real.dist_eq] using
    tendsto_measureReal_dist_comp_prod_of_continuousAt hcont
      (fun γ hγ ↦ by simpa only [dist_eq_norm] using hθ_tend γ hγ)
      (fun γ hγ ↦ squeeze_zero (fun _ ↦ measureReal_nonneg)
        (fun N ↦ measureReal_mono fun ω (hω : γ ≤ _) ↦
          hω.trans (dist_le_norm_toCellEuclidean (f_hat N ω) f))
        (hf_tend γ hγ)) hη

/-- Euclidean operator-norm joint plug-in consistency in probability of `polychoricSandwichCov` for
any consistent parameter sequence `θ_hat` and frequency sequence `f_hat`. -/
theorem tendsto_measureReal_opNorm_polychoricSandwichCov_of_tendsto {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsFiniteMeasure (P N)]
    {K_X K_Y : ℕ} (c : ℝ≥0∞) {θ₀ : PolychoricParam K_X K_Y}
    (hθ₀ : θ₀ ∈ polychoricParamSet K_X K_Y) {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (f cell) (polychoricProb θ₀ cell) : EReal) ≠ c.toEReal)
    (hM : IsUnit (polychoricLossHessian c θ₀ f).det)
    {θ_hat : (N : ℕ) → Ω N → PolychoricParam K_X K_Y}
    {f_hat : (N : ℕ) → Ω N → Fin K_X × Fin K_Y → ℝ}
    (hθ_tend : ∀ γ : ℝ, 0 < γ →
      Tendsto (fun N ↦ (P N).real {ω | γ ≤ ‖θ_hat N ω - θ₀‖}) atTop (𝓝 0))
    (hf_tend : ∀ γ : ℝ, 0 < γ → Tendsto (fun N ↦ (P N).real
      {ω | γ ≤ ‖toCellEuclidean (f_hat N ω) - toCellEuclidean f‖}) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ (P N).real {ω | η ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (polychoricSandwichCov c (θ_hat N ω) (f_hat N ω) - polychoricSandwichCov c θ₀ f)‖})
      atTop (𝓝 0) := by
  have hcont : ContinuousAt
      (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (polychoricSandwichCov c q.1 q.2)) (θ₀, f) :=
    (Matrix.continuous_toEuclideanCLM (ι := PolychoricParamIdx K_X K_Y)
      (𝕜 := ℝ)).continuousAt.comp
      (continuousAt_polychoricSandwichCov c hθ₀
        (fun cell' ↦ pearsonResidual_coe_ne_toEReal_iff.mp (hknot cell')) hM)
  simpa only [dist_eq_norm, map_sub] using
    tendsto_measureReal_dist_comp_prod_of_continuousAt hcont
      (fun γ hγ ↦ by simpa only [dist_eq_norm] using hθ_tend γ hγ)
      (fun γ hγ ↦ squeeze_zero (fun _ ↦ measureReal_nonneg)
        (fun N ↦ measureReal_mono fun ω (hω : γ ≤ _) ↦
          hω.trans (dist_le_norm_toCellEuclidean (f_hat N ω) f))
        (hf_tend γ hγ)) hη

/-- Joint plug-in consistency in probability $\hat{\Sigma}_N(\hat{\theta}_N) \xrightarrow{P}
\Sigma(\theta_0)$ for any consistent estimator sequence `θ_hat` under i.i.d. contingency-table
sampling. -/
theorem tendsto_measureReal_polychoricSandwichCov_plugin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀ : θ₀ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (f cell) (polychoricProb θ₀ cell) : EReal) ≠ c.toEReal)
    (hM : IsUnit (polychoricLossHessian c θ₀ f).det)
    {θ_hat : (N : ℕ) → Ω → PolychoricParam K_X K_Y}
    (hθ_tend : ∀ γ : ℝ, 0 < γ →
      Tendsto (fun N ↦ P.real {ω | γ ≤ ‖θ_hat N ω - θ₀‖}) atTop (𝓝 0))
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell)
    (i j : PolychoricParamIdx K_X K_Y) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ P.real {ω | η ≤
      |polychoricSandwichCov c (θ_hat N ω) (empiricalFreq (fun k : Fin N ↦ X k ω)) i j -
        polychoricSandwichCov c θ₀ f i j|}) atTop (𝓝 0) :=
  tendsto_measureReal_polychoricSandwichCov_of_tendsto (P := fun _ ↦ P) c hθ₀ hknot hM hθ_tend
    (fun _ hγ ↦ by
      simpa only [← empiricalFreqEuclidean_def] using
        tendsto_measureReal_empiricalFreqEuclidean hindep hident hf hγ) i j hη

/-- End-to-end plug-in sandwich covariance consistency for the finite-sample robust estimator
`polychoricSampleEstimator` under i.i.d. contingency-table sampling toward a unique population
minimizer `θ₀ ∈ Θ₀`. -/
theorem tendsto_measureReal_polychoricSandwichCov_sampleEstimator {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) (hΘ₀_ne : Θ₀.Nonempty)
    {f : Fin K_X × Fin K_Y → ℝ} {θ₀ : PolychoricParam K_X K_Y} (hθ₀_mem : θ₀ ∈ Θ₀)
    (huniq : ∀ θ ∈ Θ₀, θ ≠ θ₀ → polychoricLoss c θ₀ f < polychoricLoss c θ f)
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (f cell) (polychoricProb θ₀ cell) : EReal) ≠ c.toEReal)
    (hM : IsUnit (polychoricLossHessian c θ₀ f).det)
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hX_meas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell)
    (i j : PolychoricParamIdx K_X K_Y) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ P.real {ω | η ≤
      |polychoricSandwichCov c
          (polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact hΘ₀_ne (fun k : Fin N ↦ X k ω))
          (empiricalFreq (fun k : Fin N ↦ X k ω)) i j -
        polychoricSandwichCov c θ₀ f i j|}) atTop (𝓝 0) :=
  tendsto_measureReal_polychoricSandwichCov_plugin c (hΘ₀_sub hθ₀_mem) hknot hM
    (fun _ hγ ↦ tendsto_measureReal_polychoricSampleEstimator c hΘ₀_sub hΘ₀_compact hΘ₀_ne
      hθ₀_mem huniq hX_meas hindep hident hf hγ)
    hindep hident hf i j hη

/-- Plug-in sandwich covariance consistency under Huber-contaminated latent polychoric sampling
`contaminatedLatentMeasure (θ_star .corr) ε H` with contamination fraction `ε ∈ [0, 1 / 2)`, where
every contaminated cell probability `contaminatedCellProb θ_star ε H cell` is strictly positive. -/
theorem tendsto_measureReal_polychoricSandwichCov_contaminated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    (c : ℝ≥0∞) {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) (hΘ₀_ne : Θ₀.Nonempty)
    {θ_star : PolychoricParam K_X K_Y} (hθ_star : θ_star ∈ polychoricParamSet K_X K_Y)
    {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) (1 / 2)) (H : Measure (ℝ × ℝ)) [IsProbabilityMeasure H]
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀_mem : θ₀ ∈ Θ₀)
    (huniq : ∀ θ ∈ Θ₀, θ ≠ θ₀ →
      polychoricLoss c θ₀ (contaminatedCellProb θ_star ε H) <
        polychoricLoss c θ (contaminatedCellProb θ_star ε H))
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (contaminatedCellProb θ_star ε H cell) (polychoricProb θ₀ cell) : EReal) ≠
        c.toEReal)
    (hM : IsUnit (polychoricLossHessian c θ₀ (contaminatedCellProb θ_star ε H)).det)
    {ξ η_lat : ℕ → Ω → ℝ} (hlat_meas : ∀ k, Measurable fun ω ↦ (ξ k ω, η_lat k ω))
    (hindep : iIndepFun (fun k ω ↦ (ξ k ω, η_lat k ω)) P)
    (hlaw : ∀ k, HasLaw (fun ω ↦ (ξ k ω, η_lat k ω))
      (contaminatedLatentMeasure (θ_star .corr) ε H) P) :
    let X : ℕ → Ω → Fin K_X × Fin K_Y := fun k ω ↦
      bivariateDiscretize (rowThreshVec θ_star) (colThreshVec θ_star) (ξ k ω, η_lat k ω)
    (∀ cell : Fin K_X × Fin K_Y, 0 < contaminatedCellProb θ_star ε H cell) ∧
      ∀ (i j : PolychoricParamIdx K_X K_Y) {η : ℝ}, 0 < η →
        Tendsto (fun N ↦ P.real {ω | η ≤
          |polychoricSandwichCov c
              (polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact hΘ₀_ne
                (fun k : Fin N ↦ X k ω))
              (empiricalFreq (fun k : Fin N ↦ X k ω)) i j -
            polychoricSandwichCov c θ₀ (contaminatedCellProb θ_star ε H) i j|})
          atTop (𝓝 0) := by
  intro X
  have hε_Ico1 : ε ∈ Ico (0 : ℝ) 1 := ⟨hε.1, by linarith [hε.2]⟩
  have hε_Icc1 : ε ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hε_Ico1
  obtain ⟨hX_indep, hX_ident, hX_prob⟩ :=
    iid_bivariateDiscretize_contaminatedLatentMeasure hθ_star hε_Icc1 H hindep hlaw
  have hX_meas (k : ℕ) : Measurable (X k) :=
    (measurable_bivariateDiscretize (rowThreshVec θ_star) (colThreshVec θ_star)).comp
      (hlat_meas k)
  exact ⟨contaminatedCellProb_pos hθ_star hε_Ico1 H, fun i j {_} hη ↦
    tendsto_measureReal_polychoricSandwichCov_sampleEstimator c hΘ₀_sub hΘ₀_compact hΘ₀_ne
      hθ₀_mem huniq hknot hM hX_meas hX_indep hX_ident (hX_prob 0) i j hη⟩

/-- Zero-contamination Fisher-efficiency plug-in consistency: when `2 ≤ K_X`, `2 ≤ K_Y`, and the
tuning constant satisfies `c ≠ 0`, under the correctly specified polychoric model `polychoricProb
θ_star` every regularity condition (unique minimizer, knot avoidance, and positive-definite Fisher
Hessian) holds automatically and `polychoricSandwichCov` at `polychoricSampleEstimator` converges
in probability to `(polychoricFisherInfo θ_star)⁻¹`. -/
theorem tendsto_measureReal_polychoricSandwichCov_sampleEstimator_true {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {K_X K_Y : ℕ}
    (hX : 2 ≤ K_X) (hY : 2 ≤ K_Y) {c : ℝ≥0∞} (hc : c ≠ 0)
    {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) (hΘ₀_ne : Θ₀.Nonempty)
    {θ_star : PolychoricParam K_X K_Y} (hθ_star : θ_star ∈ Θ₀)
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hX_meas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = polychoricProb θ_star cell)
    (i j : PolychoricParamIdx K_X K_Y) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ P.real {ω | η ≤
      |polychoricSandwichCov c
          (polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact hΘ₀_ne (fun k : Fin N ↦ X k ω))
          (empiricalFreq (fun k : Fin N ↦ X k ω)) i j -
        (polychoricFisherInfo θ_star)⁻¹ i j|}) atTop (𝓝 0) := by
  have : NeZero K_X := ⟨by omega⟩
  have : NeZero K_Y := ⟨by omega⟩
  have hθ_in : θ_star ∈ polychoricParamSet K_X K_Y := hΘ₀_sub hθ_star
  have huniq (θ : PolychoricParam K_X K_Y) (hθ : θ ∈ Θ₀) (hne : θ ≠ θ_star) :
      polychoricLoss c θ_star (polychoricProb θ_star) <
        polychoricLoss c θ (polychoricProb θ_star) := by
    rw [polychoricLoss_self c hθ_in]
    exact lt_of_le_of_ne
      (polychoricLoss_nonneg c (hΘ₀_sub hθ)
        (fun cell ↦ (polychoricProb_pos hθ_in cell).le) (sum_polychoricProb θ_star))
      (Ne.symm <| (polychoricLoss_eq_zero_iff_eq hX hY c (hΘ₀_sub hθ) hθ_in).not.mpr hne)
  have hknot (cell : Fin K_X × Fin K_Y) :
      (pearsonResidual (polychoricProb θ_star cell) (polychoricProb θ_star cell) : EReal) ≠
        c.toEReal := by
    rw [pearsonResidual_coe_ne_toEReal_iff, pearsonResidual_self (polychoricProb_pos hθ_in cell)]
    by_cases htop : c = ⊤
    · exact Or.inl htop
    · exact Or.inr (ENNReal.toReal_pos hc htop).ne
  have hM : IsUnit (polychoricLossHessian c θ_star (polychoricProb θ_star)).det := by
    rw [polychoricLossHessian_self c hθ_in]
    exact isUnit_det_polychoricFisherInfo hX hY hθ_in
  simpa only [polychoricSandwichCov_self c hθ_in] using
    tendsto_measureReal_polychoricSandwichCov_sampleEstimator c hΘ₀_sub hΘ₀_compact hΘ₀_ne
      hθ_star huniq hknot hM hX_meas hindep hident hf i j hη

/-! ### 3. Coordinate standard errors, studentized pivots, and asymptotic Wald intervals -/

/-- Every diagonal entry `polychoricSandwichCov c θ f idx idx` of a positive-definite sandwich
covariance matrix is strictly positive. -/
theorem polychoricSandwichCov_diag_pos_of_posDef {K_X K_Y : ℕ} {c : ℝ≥0∞}
    {θ : PolychoricParam K_X K_Y} {f : Fin K_X × Fin K_Y → ℝ}
    (hS : (polychoricSandwichCov c θ f).PosDef) (idx : PolychoricParamIdx K_X K_Y) :
    0 < polychoricSandwichCov c θ f idx idx := by
  classical
  let e : PolychoricParamIdx K_X K_Y → ℝ := Pi.single idx 1
  have he : e ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [e] using congrFun h0 idx)
  have hpos := hS.dotProduct_mulVec_pos he
  simpa [e, star_trivial, Matrix.mulVec_single, mul_one] using hpos

/-- Asymptotic coordinate standard deviation scale $\sigma_{\mathrm{idx}}(\theta, f) =
\sqrt{\Sigma(\theta, f)_{\mathrm{idx},\mathrm{idx}}}$. -/
noncomputable def polychoricAsymptoticSE {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (idx : PolychoricParamIdx K_X K_Y) : ℝ :=
  Real.sqrt (polychoricSandwichCov c θ f idx idx)

theorem polychoricAsymptoticSE_def {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (idx : PolychoricParamIdx K_X K_Y) :
    polychoricAsymptoticSE c θ f idx = Real.sqrt (polychoricSandwichCov c θ f idx idx) := by
  rfl

@[simp] theorem polychoricAsymptoticSE_nonneg {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (idx : PolychoricParamIdx K_X K_Y) :
    0 ≤ polychoricAsymptoticSE c θ f idx :=
  Real.sqrt_nonneg _

@[simp] theorem polychoricAsymptoticSE_pos_iff {K_X K_Y : ℕ} {c : ℝ≥0∞}
    {θ : PolychoricParam K_X K_Y} {f : Fin K_X × Fin K_Y → ℝ}
    {idx : PolychoricParamIdx K_X K_Y} :
    0 < polychoricAsymptoticSE c θ f idx ↔ 0 < polychoricSandwichCov c θ f idx idx :=
  Real.sqrt_pos

theorem polychoricAsymptoticSE_pos_of_posDef {K_X K_Y : ℕ} {c : ℝ≥0∞}
    {θ : PolychoricParam K_X K_Y} {f : Fin K_X × Fin K_Y → ℝ}
    (hS : (polychoricSandwichCov c θ f).PosDef) (idx : PolychoricParamIdx K_X K_Y) :
    0 < polychoricAsymptoticSE c θ f idx :=
  polychoricAsymptoticSE_pos_iff.mpr (polychoricSandwichCov_diag_pos_of_posDef hS idx)

theorem sq_polychoricAsymptoticSE {K_X K_Y : ℕ} {c : ℝ≥0∞}
    {θ : PolychoricParam K_X K_Y} {f : Fin K_X × Fin K_Y → ℝ}
    {idx : PolychoricParamIdx K_X K_Y} (hnn : 0 ≤ polychoricSandwichCov c θ f idx idx) :
    polychoricAsymptoticSE c θ f idx ^ 2 = polychoricSandwichCov c θ f idx idx :=
  Real.sq_sqrt hnn

@[simp] theorem polychoricAsymptoticSE_self {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    (c : ℝ≥0∞) {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y)
    (idx : PolychoricParamIdx K_X K_Y) :
    polychoricAsymptoticSE c θ (polychoricProb θ) idx =
      Real.sqrt ((polychoricFisherInfo θ)⁻¹ idx idx) := by
  rw [polychoricAsymptoticSE_def, polychoricSandwichCov_self c hθ]

/-- Finite-sample coordinate standard error $\mathrm{SE}_N(\theta, f)_{\mathrm{idx}} =
\sqrt{\Sigma(\theta, f)_{\mathrm{idx},\mathrm{idx}} / N}$. -/
noncomputable def polychoricSampleSE {K_X K_Y : ℕ} (N : ℕ) (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (idx : PolychoricParamIdx K_X K_Y) : ℝ :=
  Real.sqrt (polychoricSandwichCov c θ f idx idx / (N : ℝ))

theorem polychoricSampleSE_def {K_X K_Y : ℕ} (N : ℕ) (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (idx : PolychoricParamIdx K_X K_Y) :
    polychoricSampleSE N c θ f idx =
      Real.sqrt (polychoricSandwichCov c θ f idx idx / (N : ℝ)) := by
  rfl

/-- Exact scaling relation `polychoricSampleSE N c θ f idx = polychoricAsymptoticSE c θ f idx / √N`
for all `N : ℕ` and all `θ`, `f`. -/
theorem polychoricSampleSE_eq_div_sqrt {K_X K_Y : ℕ} (N : ℕ) (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (idx : PolychoricParamIdx K_X K_Y) :
    polychoricSampleSE N c θ f idx = polychoricAsymptoticSE c θ f idx / Real.sqrt (N : ℝ) := by
  rw [polychoricSampleSE_def, polychoricAsymptoticSE_def]
  by_cases hnn : 0 ≤ polychoricSandwichCov c θ f idx idx
  · exact Real.sqrt_div hnn (N : ℝ)
  · push Not at hnn
    rw [Real.sqrt_eq_zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg hnn.le (Nat.cast_nonneg N)),
      Real.sqrt_eq_zero_of_nonpos hnn.le, zero_div]

@[simp] theorem polychoricSampleSE_nonneg {K_X K_Y : ℕ} (N : ℕ) (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (idx : PolychoricParamIdx K_X K_Y) :
    0 ≤ polychoricSampleSE N c θ f idx :=
  Real.sqrt_nonneg _

@[simp] theorem polychoricSampleSE_zero {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (idx : PolychoricParamIdx K_X K_Y) :
    polychoricSampleSE 0 c θ f idx = 0 := by
  simp [polychoricSampleSE_def]

@[simp] theorem polychoricSampleSE_one {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (idx : PolychoricParamIdx K_X K_Y) :
    polychoricSampleSE 1 c θ f idx = polychoricAsymptoticSE c θ f idx := by
  simp [polychoricSampleSE_def, polychoricAsymptoticSE_def]

/-- Two-sided nominal `(1 - α)` Wald confidence interval
`[θ idx - z_{1 - α/2} * SE_N, θ idx + z_{1 - α/2} * SE_N]` for coordinate `idx`, where
`z_{1 - α/2} = (gaussianReal 0 1).quantile (1 - α / 2)`. -/
noncomputable def polychoricWaldCI {K_X K_Y : ℕ} (α : ℝ) (N : ℕ) (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (idx : PolychoricParamIdx K_X K_Y) : Set ℝ :=
  Set.Icc
    (θ idx - (gaussianReal 0 1).quantile (1 - α / 2) * polychoricSampleSE N c θ f idx)
    (θ idx + (gaussianReal 0 1).quantile (1 - α / 2) * polychoricSampleSE N c θ f idx)

theorem polychoricWaldCI_def {K_X K_Y : ℕ} (α : ℝ) (N : ℕ) (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (idx : PolychoricParamIdx K_X K_Y) :
    polychoricWaldCI α N c θ f idx =
      Set.Icc
        (θ idx - (gaussianReal 0 1).quantile (1 - α / 2) * polychoricSampleSE N c θ f idx)
        (θ idx + (gaussianReal 0 1).quantile (1 - α / 2) * polychoricSampleSE N c θ f idx) := by
  rfl

@[simp] theorem mem_polychoricWaldCI_iff {K_X K_Y : ℕ} {α : ℝ} {N : ℕ} {c : ℝ≥0∞}
    {θ : PolychoricParam K_X K_Y} {f : Fin K_X × Fin K_Y → ℝ}
    {idx : PolychoricParamIdx K_X K_Y} {t : ℝ} :
    t ∈ polychoricWaldCI α N c θ f idx ↔
      θ idx - (gaussianReal 0 1).quantile (1 - α / 2) * polychoricSampleSE N c θ f idx ≤ t ∧
        t ≤ θ idx +
          (gaussianReal 0 1).quantile (1 - α / 2) * polychoricSampleSE N c θ f idx := by
  rfl

/-- Symmetric deviation characterization of membership in `polychoricWaldCI`. -/
theorem mem_polychoricWaldCI_iff_abs_sub_le {K_X K_Y : ℕ} {α : ℝ} {N : ℕ} {c : ℝ≥0∞}
    {θ : PolychoricParam K_X K_Y} {f : Fin K_X × Fin K_Y → ℝ}
    {idx : PolychoricParamIdx K_X K_Y} {t : ℝ} :
    t ∈ polychoricWaldCI α N c θ f idx ↔
      |θ idx - t| ≤
        (gaussianReal 0 1).quantile (1 - α / 2) * polychoricSampleSE N c θ f idx := by
  rw [mem_polychoricWaldCI_iff, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma measurable_matrix_apply {Ω ι κ R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace R] {A : Ω → Matrix ι κ R} (hA : Measurable A) (i : ι) (j : κ) :
    Measurable fun ω ↦ A ω i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)

/-- Borel measurability of `ω ↦ polychoricSandwichCov c (θ_hat ω) (f_hat ω)` for any measurable
`θ_hat` valued in `polychoricParamSet K_X K_Y` and measurable `f_hat`. -/
@[fun_prop] theorem measurable_polychoricSandwichCov_comp {Ω : Type*} [MeasurableSpace Ω]
    {K_X K_Y : ℕ} (c : ℝ≥0∞) {θ_hat : Ω → PolychoricParam K_X K_Y}
    (hθ_meas : Measurable θ_hat) (hθ_mem : ∀ ω, θ_hat ω ∈ polychoricParamSet K_X K_Y)
    {f_hat : Ω → Fin K_X × Fin K_Y → ℝ} (hf_meas : Measurable f_hat) :
    Measurable fun ω ↦ polychoricSandwichCov c (θ_hat ω) (f_hat ω) := by
  let θ_sub : Ω → polychoricParamSet K_X K_Y := fun ω ↦ ⟨θ_hat ω, hθ_mem ω⟩
  have hsub_meas : Measurable θ_sub := hθ_meas.subtype_mk
  have hp_meas (cell : Fin K_X × Fin K_Y) :
      Measurable fun ω ↦ polychoricProb (θ_hat ω) cell :=
    (((continuousOn_polychoricProb cell).mono fun _ h ↦
      (mem_polychoricParamSet_iff.mp h).1).comp_continuous
      continuous_subtype_val fun u ↦ u.2).measurable.comp hsub_meas
  have hsc_meas (cell : Fin K_X × Fin K_Y) :
      Measurable fun ω ↦ polychoricScore (θ_hat ω) cell :=
    ((continuousOn_polychoricScore cell).comp_continuous
      continuous_subtype_val fun u ↦ u.2).measurable.comp hsub_meas
  have hh_meas (cell : Fin K_X × Fin K_Y) :
      Measurable fun ω ↦ polychoricProbHessian (θ_hat ω) cell :=
    (((continuousOn_polychoricProbHessian cell).mono fun _ h ↦
      (mem_polychoricParamSet_iff.mp h).1).comp_continuous
      continuous_subtype_val fun u ↦ u.2).measurable.comp hsub_meas
  have hf_cell (cell : Fin K_X × Fin K_Y) : Measurable fun ω ↦ f_hat ω cell :=
    (measurable_pi_apply cell).comp hf_meas
  have hbr_set (cell : Fin K_X × Fin K_Y) :
      MeasurableSet {ω |
        ENNReal.ofReal (pearsonResidual (f_hat ω cell) (polychoricProb (θ_hat ω) cell)) ≤ c} := by
    have hpr : Measurable fun ω ↦
        pearsonResidual (f_hat ω cell) (polychoricProb (θ_hat ω) cell) := by
      simp_rw [pearsonResidual_def]
      exact ((hf_cell cell).div (hp_meas cell)).sub measurable_const
    exact measurableSet_Iic.preimage (ENNReal.measurable_ofReal.comp hpr)
  have hW_meas : Measurable fun ω ↦ polychoricWeightMatrix c (θ_hat ω) (f_hat ω) := by
    refine measurable_pi_iff.mpr fun idx ↦ measurable_pi_iff.mpr fun cell ↦ ?_
    simp only [polychoricWeightMatrix_apply, weightedPolychoricScore_apply]
    exact Measurable.ite (hbr_set cell)
      ((PiLp.continuous_apply 2 (fun _ : PolychoricParamIdx K_X K_Y ↦ ℝ)
        idx).measurable.comp (hsc_meas cell))
      measurable_const
  have hOmega_meas : Measurable fun ω ↦ multinomialCovMatrix (f_hat ω) := by
    refine measurable_pi_iff.mpr fun c₁ ↦ measurable_pi_iff.mpr fun c₂ ↦ ?_
    simp only [multinomialCovMatrix_apply]
    by_cases h12 : c₁ = c₂
    · simp only [h12, ↓reduceIte]
      exact (hf_cell c₂).sub ((hf_cell c₂).mul (hf_cell c₂))
    · simp only [h12, ↓reduceIte]
      exact measurable_const.sub ((hf_cell c₁).mul (hf_cell c₂))
  have hU_meas : Measurable fun ω ↦ polychoricScoreCovMatrix c (θ_hat ω) (f_hat ω) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp only [polychoricScoreCovMatrix_def, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.measurable_sum Finset.univ fun c₂ _ ↦ ?_
    refine (Finset.measurable_sum Finset.univ fun c₁ _ ↦ ?_).mul
      (measurable_matrix_apply hW_meas j c₂)
    exact (measurable_matrix_apply hW_meas i c₁).mul
      (measurable_matrix_apply hOmega_meas c₁ c₂)
  have hM_meas : Measurable fun ω ↦ polychoricLossHessian c (θ_hat ω) (f_hat ω) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp only [polychoricLossHessian_def, Matrix.sum_apply, Matrix.sub_apply,
      polychoricQMatrix_apply, polychoricCellWeight_def]
    refine Finset.measurable_sum Finset.univ fun cell _ ↦ ?_
    have hsc_i := (PiLp.continuous_apply 2 (fun _ : PolychoricParamIdx K_X K_Y ↦ ℝ)
      i).measurable.comp (hsc_meas cell)
    have hsc_j := (PiLp.continuous_apply 2 (fun _ : PolychoricParamIdx K_X K_Y ↦ ℝ)
      j).measurable.comp (hsc_meas cell)
    have hh_ij := measurable_matrix_apply (hh_meas cell) i j
    have h1 : Measurable fun ω ↦
        (if ENNReal.ofReal (pearsonResidual (f_hat ω cell) (polychoricProb (θ_hat ω) cell)) ≤ c
          then f_hat ω cell •
            Matrix.vecMulVec (polychoricScore (θ_hat ω) cell) (polychoricScore (θ_hat ω) cell)
          else 0) i j := by
      have hite : ∀ ω,
          (if ENNReal.ofReal (pearsonResidual (f_hat ω cell) (polychoricProb (θ_hat ω) cell)) ≤ c
            then f_hat ω cell •
              Matrix.vecMulVec (polychoricScore (θ_hat ω) cell) (polychoricScore (θ_hat ω) cell)
            else 0) i j =
          if ENNReal.ofReal (pearsonResidual (f_hat ω cell) (polychoricProb (θ_hat ω) cell)) ≤ c
            then f_hat ω cell * (polychoricScore (θ_hat ω) cell i *
              polychoricScore (θ_hat ω) cell j)
            else 0 := fun ω ↦ by
        by_cases h : ENNReal.ofReal
          (pearsonResidual (f_hat ω cell) (polychoricProb (θ_hat ω) cell)) ≤ c <;>
          simp [h, Matrix.vecMulVec_apply]
      simp_rw [hite]
      exact Measurable.ite (hbr_set cell) ((hf_cell cell).mul (hsc_i.mul hsc_j)) measurable_const
    have h2 : Measurable fun ω ↦
        (if ENNReal.ofReal (pearsonResidual (f_hat ω cell) (polychoricProb (θ_hat ω) cell)) ≤ c
          then f_hat ω cell / polychoricProb (θ_hat ω) cell
          else c.toReal + 1) * polychoricProbHessian (θ_hat ω) cell i j :=
      (Measurable.ite (hbr_set cell) ((hf_cell cell).div (hp_meas cell)) measurable_const).mul
        hh_ij
    exact h1.sub h2
  have hMinv_meas : Measurable fun ω ↦ (polychoricLossHessian c (θ_hat ω) (f_hat ω))⁻¹ := by
    have hdet : Measurable fun ω ↦ (polychoricLossHessian c (θ_hat ω) (f_hat ω)).det :=
      (Continuous.matrix_det (n := PolychoricParamIdx K_X K_Y)
        (continuous_id : Continuous (fun A : Matrix (PolychoricParamIdx K_X K_Y)
          (PolychoricParamIdx K_X K_Y) ℝ ↦ A))).measurable.comp hM_meas
    have hadj : Measurable fun ω ↦ (polychoricLossHessian c (θ_hat ω) (f_hat ω)).adjugate :=
      (Continuous.matrix_adjugate (n := PolychoricParamIdx K_X K_Y)
        (continuous_id : Continuous (fun A : Matrix (PolychoricParamIdx K_X K_Y)
          (PolychoricParamIdx K_X K_Y) ℝ ↦ A))).measurable.comp hM_meas
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact hdet.inv.mul (measurable_matrix_apply hadj i j)
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [polychoricSandwichCov_def, Matrix.mul_apply]
  refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
  refine (Finset.measurable_sum Finset.univ fun k _ ↦ ?_).mul
    (measurable_matrix_apply hMinv_meas l j)
  exact (measurable_matrix_apply hMinv_meas i k).mul (measurable_matrix_apply hU_meas k l)

/-- Borel measurability of `ω ↦ polychoricAsymptoticSE c (θ_hat ω) (f_hat ω) idx` for any
measurable `θ_hat` valued in `polychoricParamSet K_X K_Y` and measurable `f_hat`. -/
@[fun_prop] theorem measurable_polychoricAsymptoticSE_comp {Ω : Type*} [MeasurableSpace Ω]
    {K_X K_Y : ℕ} (c : ℝ≥0∞) {θ_hat : Ω → PolychoricParam K_X K_Y}
    (hθ_meas : Measurable θ_hat) (hθ_mem : ∀ ω, θ_hat ω ∈ polychoricParamSet K_X K_Y)
    {f_hat : Ω → Fin K_X × Fin K_Y → ℝ} (hf_meas : Measurable f_hat)
    (idx : PolychoricParamIdx K_X K_Y) :
    Measurable fun ω ↦ polychoricAsymptoticSE c (θ_hat ω) (f_hat ω) idx := by
  simp_rw [polychoricAsymptoticSE_def]
  exact Real.continuous_sqrt.measurable.comp
    (measurable_matrix_apply (measurable_polychoricSandwichCov_comp c hθ_meas hθ_mem hf_meas)
      idx idx)

/-- Consistency in probability of the coordinate asymptotic standard error estimator
`polychoricAsymptoticSE c (θ_hat N ω) (f_hat N ω) idx →ᵖ polychoricAsymptoticSE c θ₀ f idx` for
any consistent parameter sequence `θ_hat` and frequency sequence `f_hat`. -/
theorem tendsto_measureReal_polychoricAsymptoticSE_of_tendsto {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsFiniteMeasure (P N)]
    {K_X K_Y : ℕ} (c : ℝ≥0∞) {θ₀ : PolychoricParam K_X K_Y}
    (hθ₀ : θ₀ ∈ polychoricParamSet K_X K_Y) {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (f cell) (polychoricProb θ₀ cell) : EReal) ≠ c.toEReal)
    (hM : IsUnit (polychoricLossHessian c θ₀ f).det)
    {θ_hat : (N : ℕ) → Ω N → PolychoricParam K_X K_Y}
    {f_hat : (N : ℕ) → Ω N → Fin K_X × Fin K_Y → ℝ}
    (hθ_tend : ∀ γ : ℝ, 0 < γ →
      Tendsto (fun N ↦ (P N).real {ω | γ ≤ ‖θ_hat N ω - θ₀‖}) atTop (𝓝 0))
    (hf_tend : ∀ γ : ℝ, 0 < γ → Tendsto (fun N ↦ (P N).real
      {ω | γ ≤ ‖toCellEuclidean (f_hat N ω) - toCellEuclidean f‖}) atTop (𝓝 0))
    (idx : PolychoricParamIdx K_X K_Y) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ (P N).real {ω | η ≤
      |polychoricAsymptoticSE c (θ_hat N ω) (f_hat N ω) idx -
        polychoricAsymptoticSE c θ₀ f idx|}) atTop (𝓝 0) := by
  simp_rw [polychoricAsymptoticSE_def, ← Real.dist_eq]
  exact tendsto_measureReal_dist_comp_of_continuousAt
    (Y := fun N ω ↦ polychoricSandwichCov c (θ_hat N ω) (f_hat N ω) idx idx)
    Real.continuous_sqrt.continuousAt
    (fun δ hδ ↦ by
      simpa only [Real.dist_eq] using
        tendsto_measureReal_polychoricSandwichCov_of_tendsto c hθ₀ hknot hM hθ_tend hf_tend
          idx idx hδ)
    hη

/-- Plug-in consistency in probability of `polychoricAsymptoticSE` for any consistent estimator
sequence `θ_hat` under i.i.d. contingency-table sampling. -/
theorem tendsto_measureReal_polychoricAsymptoticSE_plugin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀ : θ₀ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (f cell) (polychoricProb θ₀ cell) : EReal) ≠ c.toEReal)
    (hM : IsUnit (polychoricLossHessian c θ₀ f).det)
    {θ_hat : (N : ℕ) → Ω → PolychoricParam K_X K_Y}
    (hθ_tend : ∀ γ : ℝ, 0 < γ →
      Tendsto (fun N ↦ P.real {ω | γ ≤ ‖θ_hat N ω - θ₀‖}) atTop (𝓝 0))
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell)
    (idx : PolychoricParamIdx K_X K_Y) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ P.real {ω | η ≤
      |polychoricAsymptoticSE c (θ_hat N ω) (empiricalFreq (fun k : Fin N ↦ X k ω)) idx -
        polychoricAsymptoticSE c θ₀ f idx|}) atTop (𝓝 0) :=
  tendsto_measureReal_polychoricAsymptoticSE_of_tendsto (P := fun _ ↦ P) c hθ₀ hknot hM hθ_tend
    (fun _ hγ ↦ by
      simpa only [← empiricalFreqEuclidean_def] using
        tendsto_measureReal_empiricalFreqEuclidean hindep hident hf hγ) idx hη

/-- Plug-in consistency in probability of `polychoricAsymptoticSE` evaluated at
`polychoricSampleEstimator` under i.i.d. contingency-table sampling. -/
theorem tendsto_measureReal_polychoricAsymptoticSE_sampleEstimator {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) (hΘ₀_ne : Θ₀.Nonempty)
    {f : Fin K_X × Fin K_Y → ℝ} {θ₀ : PolychoricParam K_X K_Y} (hθ₀_mem : θ₀ ∈ Θ₀)
    (huniq : ∀ θ ∈ Θ₀, θ ≠ θ₀ → polychoricLoss c θ₀ f < polychoricLoss c θ f)
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (f cell) (polychoricProb θ₀ cell) : EReal) ≠ c.toEReal)
    (hM : IsUnit (polychoricLossHessian c θ₀ f).det)
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hX_meas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell)
    (idx : PolychoricParamIdx K_X K_Y) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ P.real {ω | η ≤
      |polychoricAsymptoticSE c
          (polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact hΘ₀_ne (fun k : Fin N ↦ X k ω))
          (empiricalFreq (fun k : Fin N ↦ X k ω)) idx -
        polychoricAsymptoticSE c θ₀ f idx|}) atTop (𝓝 0) :=
  tendsto_measureReal_polychoricAsymptoticSE_plugin c (hΘ₀_sub hθ₀_mem) hknot hM
    (fun _ hγ ↦ tendsto_measureReal_polychoricSampleEstimator c hΘ₀_sub hΘ₀_compact hΘ₀_ne
      hθ₀_mem huniq hX_meas hindep hident hf hγ)
    hindep hident hf idx hη

/-- Coordinatewise projection of multivariate sandwich asymptotic normality: if
`√N • (θ_hat N - θ₀) →ᵈ W` with `HasLaw W (multivariateGaussian 0 (polychoricSandwichCov c θ₀ f))
P'` and `(polychoricSandwichCov c θ₀ f).PosSemidef`, then for every coordinate `idx` the scalar
projection `√N * (θ_hat N ω idx - θ₀ idx)` converges in distribution to a centered normal law
with variance `polychoricAsymptoticSE c θ₀ f idx ^ 2`. -/
theorem tendstoInDistribution_polychoricCoord {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ₀ : PolychoricParam K_X K_Y} {f : Fin K_X × Fin K_Y → ℝ}
    (hS_psd : (polychoricSandwichCov c θ₀ f).PosSemidef)
    {θ_hat : (N : ℕ) → Ω → PolychoricParam K_X K_Y}
    {W : Ω' → PolychoricParam K_X K_Y}
    (h_clt : TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) • (θ_hat N ω - θ₀)) atTop W (fun _ ↦ P) P')
    (hW : HasLaw W (multivariateGaussian 0 (polychoricSandwichCov c θ₀ f)) P')
    (idx : PolychoricParamIdx K_X K_Y) :
    let e : PolychoricParam K_X K_Y := EuclideanSpace.single idx 1
    HasLaw (fun ω' ↦ ⟪W ω', e⟫)
      (gaussianReal 0 ⟨polychoricAsymptoticSE c θ₀ f idx ^ 2, sq_nonneg _⟩) P' ∧
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) * (θ_hat N ω idx - θ₀ idx))
      atTop (fun ω' ↦ ⟪W ω', e⟫) (fun _ ↦ P) P' := by
  classical
  intro e
  have hdiag_nn : 0 ≤ polychoricSandwichCov c θ₀ f idx idx := by
    have h := hS_psd.dotProduct_mulVec_nonneg e.ofLp
    simpa [e, PiLp.single_apply, Matrix.mulVec_single, mul_one] using h
  have hlaw_raw := hasLaw_inner_right_multivariateGaussian hS_psd hW e
  have hv_eq : (⟨e.ofLp ⬝ᵥ (polychoricSandwichCov c θ₀ f).mulVec e.ofLp,
      hS_psd.dotProduct_mulVec_nonneg e.ofLp⟩ : ℝ≥0) =
      ⟨polychoricAsymptoticSE c θ₀ f idx ^ 2, sq_nonneg _⟩ := by
    ext
    simp [e, Matrix.mulVec_single, sq_polychoricAsymptoticSE hdiag_nn]
  have hm_eq : ⟪(0 : PolychoricParam K_X K_Y), e⟫ = 0 := inner_zero_left e
  have hlaw : HasLaw (fun ω' ↦ ⟪W ω', e⟫)
      (gaussianReal 0 ⟨polychoricAsymptoticSE c θ₀ f idx ^ 2, sq_nonneg _⟩) P' := by
    rwa [hm_eq, hv_eq] at hlaw_raw
  have hproj := (tendstoInDistribution_iff_forall_inner h_clt.forall_aemeasurable
    hW.aemeasurable).mp h_clt e
  have hcoord_eq : (fun (N : ℕ) ω ↦ ⟪Real.sqrt (N : ℝ) • (θ_hat N ω - θ₀), e⟫) =
      fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) * (θ_hat N ω idx - θ₀ idx) := by
    ext N ω
    simp [e, EuclideanSpace.inner_single_right]
  exact ⟨hlaw, hcoord_eq ▸ hproj⟩

/-- Studentized coordinate pivot convergence: under multivariate sandwich asymptotic normality and
consistent, `P`-almost-everywhere measurable scale estimation, the studentized statistic
`√N * (θ_hat N ω idx - θ₀ idx) / polychoricAsymptoticSE c (θ_hat N ω) (f_hat N ω) idx` converges
in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_polychoricStudentizedPivot {Ω Ω' Ω'' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {K_X K_Y : ℕ} (c : ℝ≥0∞) {θ₀ : PolychoricParam K_X K_Y} {f : Fin K_X × Fin K_Y → ℝ}
    {idx : PolychoricParamIdx K_X K_Y}
    (hS_psd : (polychoricSandwichCov c θ₀ f).PosSemidef)
    (hS_diag : 0 < polychoricSandwichCov c θ₀ f idx idx)
    {θ_hat : (N : ℕ) → Ω → PolychoricParam K_X K_Y}
    {f_hat : (N : ℕ) → Ω → Fin K_X × Fin K_Y → ℝ}
    {W : Ω' → PolychoricParam K_X K_Y} {Z : Ω'' → ℝ}
    (h_clt : TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) • (θ_hat N ω - θ₀)) atTop W (fun _ ↦ P) P')
    (hW : HasLaw W (multivariateGaussian 0 (polychoricSandwichCov c θ₀ f)) P')
    (hZ : HasLaw Z (gaussianReal 0 1) P'')
    (hSE_meas : ∀ N, AEMeasurable
      (fun ω ↦ polychoricAsymptoticSE c (θ_hat N ω) (f_hat N ω) idx) P)
    (hSE_tend : ∀ η : ℝ, 0 < η → Tendsto (fun N ↦ P.real {ω | η ≤
      |polychoricAsymptoticSE c (θ_hat N ω) (f_hat N ω) idx -
        polychoricAsymptoticSE c θ₀ f idx|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun (N : ℕ) ω ↦
      (Real.sqrt (N : ℝ) * (θ_hat N ω idx - θ₀ idx)) /
        polychoricAsymptoticSE c (θ_hat N ω) (f_hat N ω) idx)
      atTop Z (fun _ ↦ P) P'' := by
  obtain ⟨hlaw_coord, hclt_coord⟩ :=
    tendstoInDistribution_polychoricCoord c hS_psd h_clt hW idx
  exact tendstoInDistribution_div_gaussianReal_std
    (polychoricAsymptoticSE_pos_iff.mpr hS_diag) hclt_coord hlaw_coord hZ hSE_meas hSE_tend

private lemma tendsto_measureReal_Icc_of_tendstoInDistribution_gaussianReal_std
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι}
    (hYZ : TendstoInDistribution Y l Z P P')
    (hZ : HasLaw Z (gaussianReal 0 1) P') {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun i ↦ (P i).real {ω | Y i ω ∈ Icc (-r) r}) l
      (𝓝 (cdf (gaussianReal 0 1) r - cdf (gaussianReal 0 1) (-r))) := by
  have hstd_noAtoms : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hnoAtoms : NullSingletonClass (P'.map Z) := hZ.map_eq.symm ▸ hstd_noAtoms
  have hcdf_tend (x : ℝ) :
      Tendsto (fun i ↦ cdf ((P i).map (Y i)) x) l (𝓝 (cdf (gaussianReal 0 1) x)) :=
    hZ.map_eq ▸ hYZ.tendsto_cdf x
  have hΦ_cont : Continuous (cdf (gaussianReal 0 1)) :=
    Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hΦ_cont.continuousAt (x := -r)) (ε / 2) (half_pos hε)
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hΦ_close : |cdf (gaussianReal 0 1) (-r - δ') - cdf (gaussianReal 0 1) (-r)| < ε / 2 := by
    have hd : dist (-r - δ') (-r) < δ := by
      rw [Real.dist_eq, show (-r - δ') - (-r) = -δ' by ring, abs_neg, abs_of_pos hδ'_pos]
      exact half_lt_self hδ_pos
    simpa only [Real.dist_eq] using hδ hd
  have hε4 : 0 < ε / 4 := by positivity
  filter_upwards [(hcdf_tend r).eventually (Metric.ball_mem_nhds _ hε4),
    (hcdf_tend (-r)).eventually (Metric.ball_mem_nhds _ hε4),
    (hcdf_tend (-r - δ')).eventually (Metric.ball_mem_nhds _ hε4)] with i hir hirm hirmd
  have hYi : AEMeasurable (Y i) (P i) := hYZ.forall_aemeasurable i
  let ν : Measure ℝ := (P i).map (Y i)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hYi).mpr inferInstance
  have hmap_eq : (P i).real {ω | Y i ω ∈ Icc (-r) r} = ν.real (Icc (-r) r) := by
    rw [Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hYi measurableSet_Icc]
    rfl
  have hlo : cdf ν r - cdf ν (-r) ≤ ν.real (Icc (-r) r) := by
    rw [← Measure.measureReal_Ioc_eq_cdf_sub ν (by linarith : -r ≤ r)]
    exact measureReal_mono Ioc_subset_Icc_self
  have hhi : ν.real (Icc (-r) r) ≤ cdf ν r - cdf ν (-r - δ') := by
    rw [← Measure.measureReal_Ioc_eq_cdf_sub ν (by linarith : -r - δ' ≤ r)]
    exact measureReal_mono fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
  simp only [Real.dist_eq, abs_lt] at hir hirm hirmd hΦ_close
  rw [Real.dist_eq, hmap_eq, abs_lt]
  exact ⟨by linarith [hir.1, hirm.2], by linarith [hir.2, hirmd.1, hΦ_close.1]⟩

private lemma gaussianReal_std_quantile_pos_and_cdf {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    let z := (gaussianReal 0 1).quantile (1 - α / 2)
    0 < z ∧ cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z) = 1 - α := by
  intro z
  have hu0 : 0 < 1 - α / 2 := by linarith [hα.2]
  have hu1 : 1 - α / 2 < 1 := by linarith [hα.1]
  have hhalf_lt : (1 : ℝ) / 2 < 1 - α / 2 := by linarith [hα.2]
  have hz_eq : z = stdNormalQuantile (1 - α / 2) := (stdNormalQuantile_eq_quantile _).symm
  have hz_pos : 0 < z := by
    rw [hz_eq, ← stdNormalQuantile_one_half]
    exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ ⟨hu0, hu1⟩ hhalf_lt
  have hcdf_pos : cdf (gaussianReal 0 1) z = 1 - α / 2 := by
    rw [hz_eq]
    exact cdf_gaussianReal_stdNormalQuantile hu0 hu1
  have hcdf_neg : cdf (gaussianReal 0 1) (-z) = α / 2 := by
    rw [cdf_gaussianReal_zero_one_neg, hcdf_pos]; ring
  exact ⟨hz_pos, by rw [hcdf_pos, hcdf_neg]; ring⟩

/-- Asymptotic `(1 - α)` coverage of the two-sided Wald confidence interval `polychoricWaldCI` for
coordinate `idx`: whenever `α ∈ (0, 1)`, `(polychoricSandwichCov c θ₀ f).PosSemidef`,
`0 < polychoricSandwichCov c θ₀ f idx idx`, `√N • (θ_hat N - θ₀) →ᵈ N(0, Σ(θ₀))`, and
`polychoricAsymptoticSE c (θ_hat N ω) (f_hat N ω) idx →ᵖ polychoricAsymptoticSE c θ₀ f idx`, the
coverage probability `P {ω | θ₀ idx ∈ polychoricWaldCI α N c (θ_hat N ω) (f_hat N ω) idx}`
converges to `1 - α` as `N → ∞`. -/
theorem tendsto_measureReal_mem_polychoricWaldCI {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {K_X K_Y : ℕ} {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (c : ℝ≥0∞)
    {θ₀ : PolychoricParam K_X K_Y} {f : Fin K_X × Fin K_Y → ℝ}
    {idx : PolychoricParamIdx K_X K_Y}
    (hS_psd : (polychoricSandwichCov c θ₀ f).PosSemidef)
    (hS_diag : 0 < polychoricSandwichCov c θ₀ f idx idx)
    {θ_hat : (N : ℕ) → Ω → PolychoricParam K_X K_Y}
    {f_hat : (N : ℕ) → Ω → Fin K_X × Fin K_Y → ℝ}
    {W : Ω' → PolychoricParam K_X K_Y}
    (h_clt : TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) • (θ_hat N ω - θ₀)) atTop W (fun _ ↦ P) P')
    (hW : HasLaw W (multivariateGaussian 0 (polychoricSandwichCov c θ₀ f)) P')
    (hSE_tend : ∀ η : ℝ, 0 < η → Tendsto (fun N ↦ P.real {ω | η ≤
      |polychoricAsymptoticSE c (θ_hat N ω) (f_hat N ω) idx -
        polychoricAsymptoticSE c θ₀ f idx|}) atTop (𝓝 0)) :
    Tendsto (fun N ↦ P.real {ω | θ₀ idx ∈ polychoricWaldCI α N c (θ_hat N ω) (f_hat N ω) idx})
      atTop (𝓝 (1 - α)) := by
  let σ : ℝ := polychoricAsymptoticSE c θ₀ f idx
  have hσ_pos : 0 < σ := polychoricAsymptoticSE_pos_iff.mpr hS_diag
  let z : ℝ := (gaussianReal 0 1).quantile (1 - α / 2)
  obtain ⟨hz_pos, hcov_z⟩ := gaussianReal_std_quantile_pos_and_cdf hα
  obtain ⟨hlaw_coord, hclt_coord⟩ :=
    tendstoInDistribution_polychoricCoord c hS_psd h_clt hW idx
  let Y : ℕ → Ω → ℝ := fun N ω ↦ (Real.sqrt (N : ℝ) * (θ_hat N ω idx - θ₀ idx)) / σ
  have hY_std : TendstoInDistribution Y atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) :=
    tendstoInDistribution_div_gaussianReal_std hσ_pos hclt_coord hlaw_coord
      (HasLaw.id (μ := gaussianReal 0 1)) (fun _ ↦ aemeasurable_const)
      (fun ε hε ↦ by simp [not_le_of_gt hε])
  have hstd_noAtoms : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  let g (r : ℝ) : ℝ := cdf (gaussianReal 0 1) r - cdf (gaussianReal 0 1) (-r)
  have hg_cont : Continuous g :=
    (Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)).sub
      ((Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)).comp continuous_neg)
  have hg_scale_cont : Continuous fun u : ℝ ↦ g (z * u) :=
    hg_cont.comp (continuous_const.mul continuous_id)
  have hg_one : g (z * 1) = 1 - α := by simpa only [g, mul_one] using hcov_z
  rw [Metric.tendsto_nhds]
  intro τ hτ
  have hτ3 : 0 < τ / 3 := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.continuousAt_iff.mp (hg_scale_cont.continuousAt (x := 1)) (τ / 3) hτ3
  let δ : ℝ := min (1 / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hδ₀_pos)
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
  let r_lo : ℝ := z * (1 - δ)
  let r_hi : ℝ := z * (1 + δ)
  have hr_lo_nn : 0 ≤ r_lo := mul_nonneg hz_pos.le (by linarith)
  have hr_hi_nn : 0 ≤ r_hi := mul_nonneg hz_pos.le (by linarith)
  have hg_lo : |g r_lo - (1 - α)| < τ / 3 := by
    have hd : dist (1 - δ) 1 < δ₀ := by
      rw [Real.dist_eq, show (1 - δ) - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      exact hδ_lt_δ₀
    simpa only [Real.dist_eq, r_lo, hg_one] using hδ₀ hd
  have hg_hi : |g r_hi - (1 - α)| < τ / 3 := by
    have hd : dist (1 + δ) 1 < δ₀ := by
      rw [Real.dist_eq, show (1 + δ) - 1 = δ by ring, abs_of_pos hδ_pos]
      exact hδ_lt_δ₀
    simpa only [Real.dist_eq, r_hi, hg_one] using hδ₀ hd
  have htend_lo := tendsto_measureReal_Icc_of_tendstoInDistribution_gaussianReal_std
    hY_std (HasLaw.id (μ := gaussianReal 0 1)) hr_lo_nn
  have htend_hi := tendsto_measureReal_Icc_of_tendstoInDistribution_gaussianReal_std
    hY_std (HasLaw.id (μ := gaussianReal 0 1)) hr_hi_nn
  have hη_pos : 0 < σ * δ := mul_pos hσ_pos hδ_pos
  have htend_bad := hSE_tend (σ * δ) hη_pos
  filter_upwards [eventually_ge_atTop 1,
    htend_lo.eventually (Metric.ball_mem_nhds _ hτ3),
    htend_hi.eventually (Metric.ball_mem_nhds _ hτ3),
    htend_bad.eventually (Metric.ball_mem_nhds 0 hτ3)] with N hN hlo_N hhi_N hbad_N
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  let s_N : Ω → ℝ := fun ω ↦ polychoricAsymptoticSE c (θ_hat N ω) (f_hat N ω) idx
  let E : Set Ω := {ω | θ₀ idx ∈ polychoricWaldCI α N c (θ_hat N ω) (f_hat N ω) idx}
  let B : Set Ω := {ω | σ * δ ≤ |s_N ω - σ|}
  let A_lo : Set Ω := {ω | Y N ω ∈ Icc (-r_lo) r_lo}
  let A_hi : Set Ω := {ω | Y N ω ∈ Icc (-r_hi) r_hi}
  have hmem_E (ω : Ω) :
      ω ∈ E ↔ -(z * s_N ω) ≤ Real.sqrt (N : ℝ) * (θ_hat N ω idx - θ₀ idx) ∧
        Real.sqrt (N : ℝ) * (θ_hat N ω idx - θ₀ idx) ≤ z * s_N ω := by
    simp only [E, mem_ofPred_eq, mem_polychoricWaldCI_iff, polychoricSampleSE_eq_div_sqrt, z, s_N]
    rw [show z * (s_N ω / Real.sqrt (N : ℝ)) = (z * s_N ω) / Real.sqrt (N : ℝ) from
      mul_div_assoc' z (s_N ω) (Real.sqrt (N : ℝ))]
    constructor
    · rintro ⟨h1, h2⟩
      have hd1 : θ_hat N ω idx - θ₀ idx ≤ (z * s_N ω) / Real.sqrt (N : ℝ) := by linarith
      have hd2 : (-(z * s_N ω)) / Real.sqrt (N : ℝ) ≤ θ_hat N ω idx - θ₀ idx := by
        rw [neg_div]; linarith
      rw [le_div_iff₀ hsqrtN_pos] at hd1
      rw [div_le_iff₀ hsqrtN_pos] at hd2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      have hd1 : θ_hat N ω idx - θ₀ idx ≤ (z * s_N ω) / Real.sqrt (N : ℝ) :=
        (le_div_iff₀ hsqrtN_pos).mpr (by linarith)
      have hd2 : -(z * s_N ω) / Real.sqrt (N : ℝ) ≤ θ_hat N ω idx - θ₀ idx :=
        (div_le_iff₀ hsqrtN_pos).mpr (by linarith)
      rw [neg_div] at hd2
      exact ⟨by linarith, by linarith⟩
  have hsub_upper : E ⊆ A_hi ∪ B := fun ω hω ↦ by
    by_cases hB : ω ∈ B
    · exact Or.inr hB
    · refine Or.inl ?_
      have hlt : |s_N ω - σ| < σ * δ := not_le.mp hB
      have hs_upper : s_N ω ≤ σ * (1 + δ) := by
        rw [abs_lt] at hlt; linarith [hlt.2]
      obtain ⟨hx1, hx2⟩ := (hmem_E ω).mp hω
      have hb2 : Real.sqrt (N : ℝ) * (θ_hat N ω idx - θ₀ idx) ≤ (z * (1 + δ)) * σ := by
        nlinarith [hz_pos]
      have hb1 : -(z * (1 + δ)) * σ ≤ Real.sqrt (N : ℝ) * (θ_hat N ω idx - θ₀ idx) := by
        nlinarith [hz_pos]
      simp only [A_hi, Y, r_hi, mem_ofPred_eq, mem_Icc]
      exact ⟨(le_div_iff₀ hσ_pos).mpr (by linarith), (div_le_iff₀ hσ_pos).mpr hb2⟩
  have hsub_lower : A_lo ⊆ E ∪ B := fun ω hω ↦ by
    by_cases hB : ω ∈ B
    · exact Or.inr hB
    · refine Or.inl ((hmem_E ω).mpr ?_)
      have hlt : |s_N ω - σ| < σ * δ := not_le.mp hB
      have hs_lower : σ * (1 - δ) ≤ s_N ω := by
        rw [abs_lt] at hlt; linarith [hlt.1]
      simp only [A_lo, Y, r_lo, mem_ofPred_eq, mem_Icc] at hω
      have hy1 : (-(z * (1 - δ))) * σ ≤ Real.sqrt (N : ℝ) * (θ_hat N ω idx - θ₀ idx) :=
        (le_div_iff₀ hσ_pos).mp hω.1
      have hy2 : Real.sqrt (N : ℝ) * (θ_hat N ω idx - θ₀ idx) ≤ (z * (1 - δ)) * σ :=
        (div_le_iff₀ hσ_pos).mp hω.2
      exact ⟨by nlinarith [hz_pos], by nlinarith [hz_pos]⟩
  have hP_upper : P.real E ≤ P.real A_hi + P.real B :=
    (measureReal_mono hsub_upper).trans (measureReal_union_le_of_isFiniteMeasure P A_hi B)
  have hP_lower : P.real A_lo ≤ P.real E + P.real B :=
    (measureReal_mono hsub_lower).trans (measureReal_union_le_of_isFiniteMeasure P E B)
  have hlo_b : |P.real A_lo - g r_lo| < τ / 3 := by
    simpa only [Real.dist_eq] using hlo_N
  have hhi_b : |P.real A_hi - g r_hi| < τ / 3 := by
    simpa only [Real.dist_eq] using hhi_N
  have hbad_b : P.real B < τ / 3 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hbad_N
  rw [abs_lt] at hlo_b hhi_b hg_lo hg_hi
  change dist (P.real E) (1 - α) < τ
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hlo_b.1, hg_lo.1], by linarith [hhi_b.2, hg_hi.2]⟩

/-- Asymptotic `(1 - α)` coverage of `polychoricWaldCI` under positive definiteness
`(polychoricSandwichCov c θ₀ f).PosDef` of the sandwich covariance matrix. -/
theorem tendsto_measureReal_mem_polychoricWaldCI_of_posDef {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {K_X K_Y : ℕ} {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (c : ℝ≥0∞)
    {θ₀ : PolychoricParam K_X K_Y} {f : Fin K_X × Fin K_Y → ℝ}
    {idx : PolychoricParamIdx K_X K_Y}
    (hS : (polychoricSandwichCov c θ₀ f).PosDef)
    {θ_hat : (N : ℕ) → Ω → PolychoricParam K_X K_Y}
    {f_hat : (N : ℕ) → Ω → Fin K_X × Fin K_Y → ℝ}
    {W : Ω' → PolychoricParam K_X K_Y}
    (h_clt : TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) • (θ_hat N ω - θ₀)) atTop W (fun _ ↦ P) P')
    (hW : HasLaw W (multivariateGaussian 0 (polychoricSandwichCov c θ₀ f)) P')
    (hSE_tend : ∀ η : ℝ, 0 < η → Tendsto (fun N ↦ P.real {ω | η ≤
      |polychoricAsymptoticSE c (θ_hat N ω) (f_hat N ω) idx -
        polychoricAsymptoticSE c θ₀ f idx|}) atTop (𝓝 0)) :
    Tendsto (fun N ↦ P.real {ω | θ₀ idx ∈ polychoricWaldCI α N c (θ_hat N ω) (f_hat N ω) idx})
      atTop (𝓝 (1 - α)) :=
  tendsto_measureReal_mem_polychoricWaldCI hα c hS.posSemidef
    (polychoricSandwichCov_diag_pos_of_posDef hS idx) h_clt hW hSE_tend

private lemma nonneg_and_sum_eq_one_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K_X K_Y : ℕ}
    {Y : Ω → Fin K_X × Fin K_Y} (hY : AEMeasurable Y P) {f : Fin K_X × Fin K_Y → ℝ}
    (hf : ∀ cell, P.real {ω | Y ω = cell} = f cell) :
    (∀ cell, 0 ≤ f cell) ∧ ∑ cell : Fin K_X × Fin K_Y, f cell = 1 := by
  let ν : Measure (Fin K_X × Fin K_Y) := P.map Y
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hν (cell : Fin K_X × Fin K_Y) : ν.real {cell} = f cell := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hY (measurableSet_singleton cell),
      ← Measure.real]
    exact hf cell
  refine ⟨fun cell ↦ hf cell ▸ measureReal_nonneg, ?_⟩
  simp_rw [← hν]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin K_X × Fin K_Y)))
      (fun cell : Fin K_X × Fin K_Y ↦ ({cell} : Set (Fin K_X × Fin K_Y))) :=
    fun c₁ _ c₂ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [← measureReal_biUnion_finset hdisj (fun cell _ ↦ measurableSet_singleton cell),
    show (⋃ cell ∈ (Finset.univ : Finset (Fin K_X × Fin K_Y)),
      ({cell} : Set (Fin K_X × Fin K_Y))) = Set.univ by ext x; simp,
    probReal_univ]

private lemma tendsto_sqrt_natCast_atTop_inf :
    Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  obtain ⟨M, hM⟩ := exists_nat_gt (max b 0 ^ 2)
  filter_upwards [eventually_ge_atTop M] with N hN
  exact (le_max_left b 0).trans <| (Real.sqrt_sq (le_max_right b 0)).symm.trans_le <|
    Real.sqrt_le_sqrt (hM.le.trans (Nat.cast_le.mpr hN))

/-- End-to-end plug-in asymptotic `(1 - α)` coverage of `polychoricWaldCI` under i.i.d.
contingency-table sampling: given `α ∈ (0, 1)`, an interior target `θ₀ ∈ polychoricParamSet K_X
K_Y` avoiding the discrepancy cutoff knots with nonsingular Hessian `polychoricLossHessian c θ₀ f`
and positive coordinate variance `0 < polychoricSandwichCov c θ₀ f idx idx`, and any estimator
sequence `θ_hat` satisfying `√N • (θ_hat N - θ₀) →ᵈ N(0, Σ(θ₀))`, both consistency of `θ_hat` and
consistency of the empirical plug-in scale estimator hold automatically and
`P {ω | θ₀ idx ∈ polychoricWaldCI α N c (θ_hat N ω) (empiricalFreq ...) idx} → 1 - α`. -/
theorem tendsto_measureReal_mem_polychoricWaldCI_plugin {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {K_X K_Y : ℕ} {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (c : ℝ≥0∞)
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀ : θ₀ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (f cell) (polychoricProb θ₀ cell) : EReal) ≠ c.toEReal)
    (hM : IsUnit (polychoricLossHessian c θ₀ f).det)
    {idx : PolychoricParamIdx K_X K_Y}
    (hS_diag : 0 < polychoricSandwichCov c θ₀ f idx idx)
    {θ_hat : (N : ℕ) → Ω → PolychoricParam K_X K_Y}
    {W : Ω' → PolychoricParam K_X K_Y}
    (h_clt : TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) • (θ_hat N ω - θ₀)) atTop W (fun _ ↦ P) P')
    (hW : HasLaw W (multivariateGaussian 0 (polychoricSandwichCov c θ₀ f)) P')
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell) :
    Tendsto (fun N ↦ P.real {ω |
      θ₀ idx ∈ polychoricWaldCI α N c (θ_hat N ω)
        (empiricalFreq (fun k : Fin N ↦ X k ω)) idx}) atTop (𝓝 (1 - α)) := by
  obtain ⟨hf_nn, hf_sum⟩ :=
    nonneg_and_sum_eq_one_of_aemeasurable (hident 0).aemeasurable_fst hf
  have hS_psd : (polychoricSandwichCov c θ₀ f).PosSemidef :=
    posSemidef_polychoricSandwichCov c θ₀ hf_nn hf_sum
  have hθ_tend (γ : ℝ) (hγ : 0 < γ) :
      Tendsto (fun N ↦ P.real {ω | γ ≤ ‖θ_hat N ω - θ₀‖}) atTop (𝓝 0) :=
    tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
      tendsto_sqrt_natCast_atTop_inf h_clt hγ
  exact tendsto_measureReal_mem_polychoricWaldCI hα c hS_psd hS_diag h_clt hW
    (fun _ hη ↦ tendsto_measureReal_polychoricAsymptoticSE_plugin c hθ₀ hknot hM hθ_tend
      hindep hident hf idx hη)

/-- Exact Lebesgue length of the two-sided `(1 - α)` Wald confidence interval `polychoricWaldCI`
for `α ∈ (0, 1)`: `volume.real (polychoricWaldCI α N c θ f idx) = 2 * z_{1 - α/2} * SE_N`. -/
theorem volumeReal_polychoricWaldCI {K_X K_Y : ℕ} {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (N : ℕ) (c : ℝ≥0∞) (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (idx : PolychoricParamIdx K_X K_Y) :
    (volume : Measure ℝ).real (polychoricWaldCI α N c θ f idx) =
      2 * (gaussianReal 0 1).quantile (1 - α / 2) * polychoricSampleSE N c θ f idx := by
  let w := (gaussianReal 0 1).quantile (1 - α / 2) * polychoricSampleSE N c θ f idx
  have hw_nn : 0 ≤ w :=
    mul_nonneg (gaussianReal_std_quantile_pos_and_cdf hα).1.le (polychoricSampleSE_nonneg _ _ _ _ _)
  rw [polychoricWaldCI_def, Real.volume_real_Icc_of_le (by linarith : θ idx - w ≤ θ idx + w)]
  dsimp only [w]
  ring

/-- End-to-end standard normal convergence in distribution of the studentized coordinate pivot
`√N * (θ̂_N idx - θ₀ idx) / polychoricAsymptoticSE c θ̂_N f̂_N idx` directly for
`polychoricSampleEstimator` under i.i.d. contingency-table sampling. -/
theorem tendstoInDistribution_polychoricStudentizedPivot_sampleEstimator {Ω Ω'' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {K_X K_Y : ℕ} (c : ℝ≥0∞) {Θ₀ : Set (PolychoricParam K_X K_Y)}
    (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y) (hΘ₀_compact : IsCompact Θ₀)
    {f : Fin K_X × Fin K_Y → ℝ} {θ₀ : PolychoricParam K_X K_Y}
    (hθ₀_mem : θ₀ ∈ Θ₀) (hθ₀_int : Θ₀ ∈ 𝓝 θ₀)
    (huniq : ∀ θ ∈ Θ₀, θ ≠ θ₀ → polychoricLoss c θ₀ f < polychoricLoss c θ f)
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (f cell) (polychoricProb θ₀ cell) : EReal) ≠ c.toEReal)
    (hM : IsUnit (polychoricLossHessian c θ₀ f).det)
    {idx : PolychoricParamIdx K_X K_Y}
    (hS_diag : 0 < polychoricSandwichCov c θ₀ f idx idx)
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hX_meas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell)
    {Z : Ω'' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦
      (Real.sqrt (N : ℝ) *
        (polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩
          (fun k : Fin N ↦ X k ω) idx - θ₀ idx)) /
      polychoricAsymptoticSE c
        (polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩
          (fun k : Fin N ↦ X k ω))
        (empiricalFreq (fun k : Fin N ↦ X k ω)) idx)
      atTop Z (fun _ ↦ P) P'' := by
  obtain ⟨hf_nn, hf_sum⟩ := nonneg_and_sum_eq_one_of_aemeasurable (hX_meas 0).aemeasurable hf
  have hS_psd : (polychoricSandwichCov c θ₀ f).PosSemidef :=
    posSemidef_polychoricSandwichCov c θ₀ hf_nn hf_sum
  have h_clt := tendstoInDistribution_polychoricSampleEstimator c hΘ₀_sub hΘ₀_compact hθ₀_mem
    hθ₀_int huniq hknot hM hX_meas hindep hident hf
    (HasLaw.id (μ := multivariateGaussian 0 (polychoricSandwichCov c θ₀ f)))
  have hSE_meas (N : ℕ) : AEMeasurable
      (fun ω ↦ polychoricAsymptoticSE c
        (polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩
          (fun k : Fin N ↦ X k ω))
        (empiricalFreq (fun k : Fin N ↦ X k ω)) idx) P := by
    have hsam_meas : Measurable fun ω ↦ (fun k : Fin N ↦ X k ω) :=
      measurable_pi_iff.mpr fun k ↦ hX_meas k
    have hθ_meas := measurable_polychoricSampleEstimator c hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩
      hsam_meas
    have hf_meas : Measurable fun ω ↦ empiricalFreq (fun k : Fin N ↦ X k ω) :=
      (measurable_of_countable (empiricalFreq (K_X := K_X) (K_Y := K_Y) (N := N))).comp hsam_meas
    exact (measurable_polychoricAsymptoticSE_comp c hθ_meas
      (fun ω ↦ hΘ₀_sub (polychoricSampleEstimator_mem c hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩ _))
      hf_meas idx).aemeasurable
  exact tendstoInDistribution_polychoricStudentizedPivot c hS_psd hS_diag h_clt
    (HasLaw.id (μ := multivariateGaussian 0 (polychoricSandwichCov c θ₀ f))) hZ hSE_meas
    (fun _ hη ↦ tendsto_measureReal_polychoricAsymptoticSE_sampleEstimator c hΘ₀_sub hΘ₀_compact
      ⟨θ₀, hθ₀_mem⟩ hθ₀_mem huniq hknot hM hX_meas hindep hident hf idx hη)

/-- End-to-end asymptotic `(1 - α)` coverage of `polychoricWaldCI` directly for the finite-sample
robust estimator `polychoricSampleEstimator` under general i.i.d. contingency-table sampling. -/
theorem tendsto_measureReal_mem_polychoricWaldCI_sampleEstimator {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K_X K_Y : ℕ} {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (c : ℝ≥0∞)
    {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) {f : Fin K_X × Fin K_Y → ℝ}
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀_mem : θ₀ ∈ Θ₀) (hθ₀_int : Θ₀ ∈ 𝓝 θ₀)
    (huniq : ∀ θ ∈ Θ₀, θ ≠ θ₀ → polychoricLoss c θ₀ f < polychoricLoss c θ f)
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (f cell) (polychoricProb θ₀ cell) : EReal) ≠ c.toEReal)
    (hM : IsUnit (polychoricLossHessian c θ₀ f).det)
    {idx : PolychoricParamIdx K_X K_Y}
    (hS_diag : 0 < polychoricSandwichCov c θ₀ f idx idx)
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hX_meas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell) :
    Tendsto (fun N ↦ P.real {ω |
      θ₀ idx ∈ polychoricWaldCI α N c
        (polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩
          (fun k : Fin N ↦ X k ω))
        (empiricalFreq (fun k : Fin N ↦ X k ω)) idx}) atTop (𝓝 (1 - α)) :=
  tendsto_measureReal_mem_polychoricWaldCI_plugin hα c (hΘ₀_sub hθ₀_mem) hknot hM hS_diag
    (tendstoInDistribution_polychoricSampleEstimator c hΘ₀_sub hΘ₀_compact hθ₀_mem hθ₀_int huniq
      hknot hM hX_meas hindep hident hf
      (HasLaw.id (μ := multivariateGaussian 0 (polychoricSandwichCov c θ₀ f))))
    (HasLaw.id (μ := multivariateGaussian 0 (polychoricSandwichCov c θ₀ f)))
    hindep hident hf

/-- End-to-end asymptotic `(1 - α)` coverage of `polychoricWaldCI` directly for
`polychoricSampleEstimator` on discretized latent draws under Huber partial misspecification with
contamination fraction `ε ∈ [0, 1 / 2)` and arbitrary contamination distribution `H`. -/
theorem tendsto_measureReal_mem_polychoricWaldCI_contaminated {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y] {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (c : ℝ≥0∞)
    {θ_star : PolychoricParam K_X K_Y} (hθ_star : θ_star ∈ polychoricParamSet K_X K_Y)
    {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) (1 / 2)) (H : Measure (ℝ × ℝ)) [IsProbabilityMeasure H]
    {ξ η : ℕ → Ω → ℝ} (hmeas_ξη : ∀ i, Measurable fun ω ↦ (ξ i ω, η i ω))
    (hindep : iIndepFun (fun i ω ↦ (ξ i ω, η i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (ξ i ω, η i ω))
      (contaminatedLatentMeasure (θ_star .corr) ε H) P)
    {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) {θ₀ : PolychoricParam K_X K_Y}
    (hθ₀_mem : θ₀ ∈ Θ₀) (hθ₀_int : Θ₀ ∈ 𝓝 θ₀)
    (huniq : ∀ θ ∈ Θ₀, θ ≠ θ₀ →
      polychoricLoss c θ₀ (contaminatedCellProb θ_star ε H) <
        polychoricLoss c θ (contaminatedCellProb θ_star ε H))
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (contaminatedCellProb θ_star ε H cell) (polychoricProb θ₀ cell) : EReal) ≠
        c.toEReal)
    (hM : IsUnit (polychoricLossHessian c θ₀ (contaminatedCellProb θ_star ε H)).det)
    {idx : PolychoricParamIdx K_X K_Y}
    (hS_diag : 0 < polychoricSandwichCov c θ₀ (contaminatedCellProb θ_star ε H) idx idx) :
    let X : ℕ → Ω → Fin K_X × Fin K_Y := fun i ω ↦
      bivariateDiscretize (rowThreshVec θ_star) (colThreshVec θ_star) (ξ i ω, η i ω)
    Tendsto (fun N ↦ P.real {ω |
      θ₀ idx ∈ polychoricWaldCI α N c
        (polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩
          (fun k : Fin N ↦ X k ω))
        (empiricalFreq (fun k : Fin N ↦ X k ω)) idx}) atTop (𝓝 (1 - α)) := by
  intro X
  have hε_Icc : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.1, by linarith [hε.2]⟩
  obtain ⟨hindep_X, hident_X, hf_X⟩ :=
    iid_bivariateDiscretize_contaminatedLatentMeasure hθ_star hε_Icc H hindep hlaw
  exact tendsto_measureReal_mem_polychoricWaldCI_sampleEstimator hα c hΘ₀_sub hΘ₀_compact
    hθ₀_mem hθ₀_int huniq hknot hM hS_diag
    (fun i ↦ (measurable_bivariateDiscretize _ _).comp (hmeas_ξη i))
    hindep_X hident_X (hf_X 0)

/-- Unconditional zero-contamination asymptotic `(1 - α)` coverage of `polychoricWaldCI` directly
for `polychoricSampleEstimator` under a correctly specified polychoric model (`2 ≤ K_X`, `2 ≤ K_Y`,
`0 < c`), discharging identifiability, knot avoidance, Fisher Hessian invertibility, and positive
coordinate asymptotic variance automatically. -/
theorem tendsto_measureReal_mem_polychoricWaldCI_true {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K_X K_Y : ℕ} (hX : 2 ≤ K_X) (hY : 2 ≤ K_Y) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {c : ℝ≥0∞} (hc : 0 < c) {Θ₀ : Set (PolychoricParam K_X K_Y)}
    (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y) (hΘ₀_compact : IsCompact Θ₀)
    {θ_star : PolychoricParam K_X K_Y} (hθ_star : θ_star ∈ Θ₀) (hθ_int : Θ₀ ∈ 𝓝 θ_star)
    (idx : PolychoricParamIdx K_X K_Y)
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hX_meas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = polychoricProb θ_star cell) :
    Tendsto (fun N ↦ P.real {ω |
      θ_star idx ∈ polychoricWaldCI α N c
        (polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact ⟨θ_star, hθ_star⟩
          (fun k : Fin N ↦ X k ω))
        (empiricalFreq (fun k : Fin N ↦ X k ω)) idx}) atTop (𝓝 (1 - α)) := by
  have : NeZero K_X := ⟨by omega⟩
  have : NeZero K_Y := ⟨by omega⟩
  have hθ_adm : θ_star ∈ polychoricParamSet K_X K_Y := hΘ₀_sub hθ_star
  have huniq : ∀ θ ∈ Θ₀, θ ≠ θ_star →
      polychoricLoss c θ_star (polychoricProb θ_star) <
        polychoricLoss c θ (polychoricProb θ_star) := fun θ hθ hne ↦ by
    rw [polychoricLoss_self c hθ_adm]
    exact lt_of_le_of_ne
      (polychoricLoss_nonneg c (hΘ₀_sub hθ)
        (fun cell ↦ (polychoricProb_pos hθ_adm cell).le) (sum_polychoricProb θ_star))
      (Ne.symm <| (polychoricLoss_eq_zero_iff_eq hX hY c (hΘ₀_sub hθ) hθ_adm).not.mpr hne)
  have hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (polychoricProb θ_star cell) (polychoricProb θ_star cell) : EReal) ≠
        c.toEReal := fun cell ↦ by
    rw [pearsonResidual_coe_ne_toEReal_iff, pearsonResidual_self (polychoricProb_pos hθ_adm cell)]
    by_cases hc_top : c = ⊤
    · exact Or.inl hc_top
    · exact Or.inr (ENNReal.toReal_pos hc.ne' hc_top).ne
  have hM : IsUnit (polychoricLossHessian c θ_star (polychoricProb θ_star)).det := by
    rw [polychoricLossHessian_self c hθ_adm]
    exact isUnit_det_polychoricFisherInfo hX hY hθ_adm
  have hS_diag : 0 < polychoricSandwichCov c θ_star (polychoricProb θ_star) idx idx :=
    polychoricSandwichCov_diag_pos_of_posDef (posDef_polychoricSandwichCov_self hX hY c hθ_adm) idx
  exact tendsto_measureReal_mem_polychoricWaldCI_sampleEstimator hα c hΘ₀_sub hΘ₀_compact
    hθ_star hθ_int huniq hknot hM hS_diag hX_meas hindep hident hf

end Papers.arxiv_2407_18835
