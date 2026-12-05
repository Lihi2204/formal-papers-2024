module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Welz, Patrick Mair, Andreas Alfons,
   "Robust Estimation of Polychoric Correlation", arXiv:2407.18835 (v1),
   https://arxiv.org/abs/2407.18835, DOI: https://doi.org/10.1017/psy.2025.10066. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18835.SandwichMatrix

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# Sandwich Asymptotic Normality, Zero-Contamination Efficiency, and `3 × 3` Non-Vacuity

Establishes the asymptotic normality and Bahadur linearization theory for the finite-sample robust
polychoric correlation estimator `polychoricSampleEstimator` (`arXiv:2407.18835v1`):

1. **Empirical loss-gradient central limit theorem and Bahadur conditions**: proves the
   multivariate Gaussian limit `√N • (∇_θ L_c(θ₀, f̂_N) - ∇_θ L_c(θ₀, f)) →ᵈ N_d(0, U(θ₀))`
   at any knot-avoiding `(θ₀, f)`, the exact interior first-order vanishing rate
   `r_N • ∇_θ L_c(θ̂_N, f̂_N) →ᵖ 0` for consistent compact-domain minimizers, and the Bahadur
   stochastic equicontinuity bound for `polychoricLossGrad`.
2. **Huber-sandwich asymptotic normality and zero-contamination Fisher efficiency**: proves the
   Bahadur linear representation and joint consistency and sandwich asymptotic normality
   `√N • (θ̂_N - θ₀) →ᵈ N_d(0, M(θ₀)⁻¹ U(θ₀) M(θ₀)⁻¹)` for general i.i.d. contingency-table
   sampling and directly for discretized latent draws under the Huber partial misspecification
   model with `ε ∈ [0, 1 / 2)`, together with unconditional first- and second-order Fisher
   efficiency `√N • (θ̂_N - θ_*) →ᵈ N_d(0, I(θ_*)⁻¹)` under zero contamination for every `c > 0`.
3. **Intended-domain `3 × 3` non-vacuity and active-downweighting witnesses**: constructs at the
   default tuning constant `c = 3 / 5` (`0.6`) both a consequentially misspecified `3 × 3`
   contaminated latent model simultaneously satisfying every hypothesis of the main asymptotic
   theorem with strictly positive-definite `M(θ₀)`, `U(θ₀)`, and `Σ(θ₀)`, and an explicit
   outlier-contaminated `3 × 3` model in which cell `(0, 0)` exceeds the cutoff `3 / 5` and is
   actively downweighted while `U(θ_*)` remains strictly positive definite.

## Main declarations

- `Papers.«arxiv-2407.18835».tendstoInDistribution_polychoricLossGrad`,
  `Papers.«arxiv-2407.18835».tendstoInDistribution_polychoricLossGrad_of_eq_zero`.
- `Papers.«arxiv-2407.18835».tendsto_measureReal_polychoricLossGrad_of_isMinOn`,
  `Papers.«arxiv-2407.18835».tendsto_measureReal_bahadur_equicontinuity_polychoricLossGrad`.
- `Papers.«arxiv-2407.18835».tendsto_bahadur_polychoricSampleEstimator`,
  `Papers.«arxiv-2407.18835».tendstoInDistribution_polychoricSampleEstimator`,
  `Papers.«arxiv-2407.18835».polychoricSampleEstimator_consistency_and_asymptotic_normality`.
- `Papers.«arxiv-2407.18835».polychoric_contaminated_consistency_and_asymptotic_normality`,
  `Papers.«arxiv-2407.18835».polychoric_true_consistency_and_asymptotic_efficiency`.
- `Papers.«arxiv-2407.18835».exists_contaminated_polychoric_main_witness_3x3`,
  `Papers.«arxiv-2407.18835».exists_active_downweighting_posDef_witness_3x3`.

## Source correspondence

Formalizes `robpolycor.tex` (`arXiv:2407.18835v1`) under standard
Lean axioms: Section 5.2.2 (`\subsubsection{Asymptotic analysis}`, lines 553–589, Footnote 6 on
line 581, and Footnote 7 on line 588), Section 5.3 (default tuning constant `c = 0.6` on line
599), and Appendix A.1 (`\label{sec:asymptotics}`, lines 1093–1138, including `\label{thm:main}`
on lines 1096–1129 and zero-misspecification first- and second-order efficiency on lines
1134–1136).
-/

public section

namespace Papers.arxiv_2407_18835

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-! ### 1. Empirical loss-gradient CLT and Bahadur conditions at knot-avoiding `(θ₀, f)` -/

private lemma tendsto_sqrt_natCast_atTop_as :
    Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  obtain ⟨M, hM⟩ := exists_nat_gt (max b 0 ^ 2)
  filter_upwards [eventually_ge_atTop M] with N hN
  exact (le_max_left b 0).trans <| (Real.sqrt_sq (le_max_right b 0)).symm.trans_le <|
    Real.sqrt_le_sqrt (hM.le.trans (Nat.cast_le.mpr hN))

private lemma prob_table_of_hasCellProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K_X K_Y : ℕ} {Y : Ω → Fin K_X × Fin K_Y} (hY : Measurable Y)
    {f : Fin K_X × Fin K_Y → ℝ} (hf : ∀ cell, P.real {ω | Y ω = cell} = f cell) :
    (∀ cell, 0 ≤ f cell) ∧ ∑ cell : Fin K_X × Fin K_Y, f cell = 1 := by
  refine ⟨fun cell ↦ hf cell ▸ measureReal_nonneg, ?_⟩
  simp_rw [← hf]
  have hdisj : PairwiseDisjoint (Finset.univ : Finset (Fin K_X × Fin K_Y))
      (fun cell ↦ {ω : Ω | Y ω = cell}) :=
    fun c₁ _ c₂ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hmeas (cell : Fin K_X × Fin K_Y) (_ : cell ∈ (Finset.univ : Finset (Fin K_X × Fin K_Y))) :
      MeasurableSet {ω : Ω | Y ω = cell} :=
    hY (measurableSet_singleton cell)
  rw [← measureReal_biUnion_finset hdisj hmeas,
    show (⋃ cell ∈ (Finset.univ : Finset (Fin K_X × Fin K_Y)), {ω : Ω | Y ω = cell}) = univ by
      ext ω; simp,
    probReal_univ]

private lemma abs_sub_le_norm_toCellEuclidean {K_X K_Y : ℕ}
    (g f : Fin K_X × Fin K_Y → ℝ) (cell : Fin K_X × Fin K_Y) :
    |g cell - f cell| ≤ ‖toCellEuclidean g - toCellEuclidean f‖ := by
  simpa [Real.norm_eq_abs] using
    PiLp.norm_apply_le (toCellEuclidean g - toCellEuclidean f) cell

/-- Multivariate central limit theorem for the empirical loss gradient at any interior parameter
`θ₀ ∈ polychoricParamSet K_X K_Y` and population cell probability table `f` avoiding the
discrepancy cutoff knots: under i.i.d. categorical sampling,
`√N • (∇_θ L_c(θ₀, f̂_N) - ∇_θ L_c(θ₀, f))` converges in distribution to a centered multivariate
Gaussian with score covariance matrix `polychoricScoreCovMatrix c θ₀ f`. -/
theorem tendstoInDistribution_polychoricLossGrad {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀ : θ₀ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (f cell) (polychoricProb θ₀ cell) : EReal) ≠ c.toEReal)
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hX_meas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell)
    {Z : Ω' → PolychoricParam K_X K_Y}
    (hZ : HasLaw Z (multivariateGaussian 0 (polychoricScoreCovMatrix c θ₀ f)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (polychoricLossGrad c θ₀ (empiricalFreq fun k : Fin N ↦ X k ω) -
        polychoricLossGrad c θ₀ f))
      atTop Z (fun _ ↦ P) P' := by
  obtain ⟨hf_nn, hf_sum⟩ := prob_table_of_hasCellProb (hX_meas 0) hf
  have hΩ_psd : (multinomialCovMatrix f).PosSemidef :=
    posSemidef_multinomialCovMatrix hf_nn hf_sum
  let D : Matrix (PolychoricParamIdx K_X K_Y) (Fin K_X × Fin K_Y) ℝ :=
    -polychoricWeightMatrix c θ₀ f
  let L : EuclideanSpace ℝ (Fin K_X × Fin K_Y) →L[ℝ] PolychoricParam K_X K_Y :=
    LinearMap.toContinuousLinearMap D.toEuclideanLin
  have hD_lin : LinearMap.toContinuousLinearMap D.toEuclideanLin = L := rfl
  have hcov : D * multinomialCovMatrix f * D.transpose = polychoricScoreCovMatrix c θ₀ f := by
    dsimp only [D]
    rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      polychoricScoreCovMatrix_def]
  have hX_emp_meas (N : ℕ) :
      Measurable fun ω ↦ empiricalFreqEuclidean fun k : Fin N ↦ X k ω :=
    (measurable_of_countable
      (empiricalFreqEuclidean (K_X := K_X) (K_Y := K_Y) (N := N))).comp
      (measurable_pi_iff.mpr fun k ↦ hX_meas k)
  have hlin_clt : TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
        (L (empiricalFreqEuclidean fun k : Fin N ↦ X k ω) - L (toCellEuclidean f)))
      atTop Z (fun _ ↦ P) P' :=
    tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
      hΩ_psd tendsto_sqrt_natCast_atTop_as
      (tendstoInDistribution_empiricalFreqEuclidean hindep hident hf
        (HasLaw.id (μ := multivariateGaussian 0 (multinomialCovMatrix f))))
      (HasLaw.id (μ := multivariateGaussian 0 (multinomialCovMatrix f)))
      (fun N ↦ (L.measurable.comp (hX_emp_meas N)).aemeasurable)
      (hD_lin ▸ L.hasFDerivAt)
      (hcov.symm ▸ hZ)
  obtain ⟨δ_θ, hδ_θ_pos, δ_f, hδ_f_pos, _, hbranch⟩ :=
    exists_ball_branch_eq_of_ne_knot c hθ₀
      (fun cell ↦ pearsonResidual_coe_ne_toEReal_iff.mp (hknot cell))
  have hY_meas (N : ℕ) : AEMeasurable
      (fun ω ↦ Real.sqrt (N : ℝ) •
        (polychoricLossGrad c θ₀ (empiricalFreq fun k : Fin N ↦ X k ω) -
          polychoricLossGrad c θ₀ f)) P := by
    have hgrad_meas : Measurable
        (fun ω ↦ polychoricLossGrad c θ₀ (empiricalFreq fun k : Fin N ↦ X k ω)) :=
      (measurable_of_countable
        (fun sample : Fin N → Fin K_X × Fin K_Y ↦
          polychoricLossGrad c θ₀ (empiricalFreq sample))).comp
        (measurable_pi_iff.mpr fun k ↦ hX_meas k)
    exact ((measurable_const_smul (Real.sqrt (N : ℝ))).comp
      (hgrad_meas.sub_const _)).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hlin_clt hY_meas fun ε hε ↦ ?_
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono fun ω hω ↦ ?_)
    (tendsto_measureReal_empiricalFreqEuclidean hindep hident hf hδ_f_pos)
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  rw [empiricalFreqEuclidean_def] at hlt
  have hcell (cell : Fin K_X × Fin K_Y) :
      |empiricalFreq (fun k : Fin N ↦ X k ω) cell - f cell| < δ_f :=
    (abs_sub_le_norm_toCellEuclidean _ f cell).trans_lt hlt
  have hid := (hbranch θ₀ (Metric.mem_ball_self hδ_θ_pos)
    (empiricalFreq fun k : Fin N ↦ X k ω) (empiricalFreq_nonneg _) hcell).2
  have hL_eq : L (empiricalFreqEuclidean fun k : Fin N ↦ X k ω) - L (toCellEuclidean f) =
      -(LinearMap.toContinuousLinearMap (polychoricWeightMatrix c θ₀ f).toEuclideanLin)
        (toCellEuclidean (empiricalFreq fun k : Fin N ↦ X k ω) - toCellEuclidean f) := by
    rw [← map_sub, empiricalFreqEuclidean_def]
    ext idx
    simp [L, D, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hid, hL_eq, dist_self] at hω
  exact not_lt_of_ge hω hε

/-- Centered empirical loss-gradient central limit theorem when the population estimating equation
`polychoricLossGrad c θ₀ f = 0` holds at `(θ₀, f)`. -/
theorem tendstoInDistribution_polychoricLossGrad_of_eq_zero {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀ : θ₀ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (f cell) (polychoricProb θ₀ cell) : EReal) ≠ c.toEReal)
    (hgrad0 : polychoricLossGrad c θ₀ f = 0)
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hX_meas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell)
    {Z : Ω' → PolychoricParam K_X K_Y}
    (hZ : HasLaw Z (multivariateGaussian 0 (polychoricScoreCovMatrix c θ₀ f)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      polychoricLossGrad c θ₀ (empiricalFreq fun k : Fin N ↦ X k ω))
      atTop Z (fun _ ↦ P) P' := by
  simpa only [hgrad0, sub_zero] using
    tendstoInDistribution_polychoricLossGrad c hθ₀ hknot hX_meas hindep hident hf hZ

/-- Approximate Z-estimator condition for constrained polychoric minimum-discrepancy estimators:
whenever `Θ₀ ⊆ polychoricParamSet K_X K_Y` is a neighborhood of `θ₀` (`Θ₀ ∈ 𝓝 θ₀`) and `θ̂_N`
minimizes `polychoricLoss c · (f̂_N ω)` on `Θ₀` while converging in probability to `θ₀`, the
rescaled empirical gradient `r N • polychoricLossGrad c (θ̂_N ω) (f̂_N ω)` converges in probability
to `0` at any rate `r`. -/
theorem tendsto_measureReal_polychoricLossGrad_of_isMinOn {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsFiniteMeasure (P N)]
    {K_X K_Y : ℕ} (c : ℝ≥0∞) {Θ₀ : Set (PolychoricParam K_X K_Y)}
    (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀_int : Θ₀ ∈ 𝓝 θ₀)
    {f_hat : (N : ℕ) → Ω N → Fin K_X × Fin K_Y → ℝ}
    (hf_nn : ∀ N ω cell, 0 ≤ f_hat N ω cell)
    {θ_hat : (N : ℕ) → Ω N → PolychoricParam K_X K_Y}
    (hmin : ∀ N ω, IsMinOn (fun θ ↦ polychoricLoss c θ (f_hat N ω)) Θ₀ (θ_hat N ω))
    (hθ_cons : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖θ_hat N ω - θ₀‖}) atTop (𝓝 0))
    (r : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real
      {ω | ε ≤ ‖r N • polychoricLossGrad c (θ_hat N ω) (f_hat N ω)‖}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hθ₀_int
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono fun ω hω ↦ ?_)
    (hθ_cons δ hδ_pos)
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  have hmem_ball : θ_hat N ω ∈ Metric.ball θ₀ δ := by rwa [Metric.mem_ball, dist_eq_norm]
  have hnhds : Θ₀ ∈ 𝓝 (θ_hat N ω) :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hmem_ball) hball
  have hzero : polychoricLossGrad c (θ_hat N ω) (f_hat N ω) = 0 :=
    polychoricLossGrad_eq_zero_of_isMinOn c (hΘ₀_sub (hball hmem_ball)) (hf_nn N ω) hnhds
      (hmin N ω)
  rw [hzero, smul_zero, norm_zero] at hω
  exact not_lt_of_ge hω hε

/-- Bahadur stochastic equicontinuity condition for `polychoricLossGrad` around any interior
parameter `θ₀ ∈ polychoricParamSet K_X K_Y` and knot-avoiding population table `f`: whenever
`r N → +∞`, `θ̂_N →ᵖ θ₀`, and `toCellEuclidean (f̂_N) →ᵖ toCellEuclidean f` with `f̂_N ≥ 0`, the
empirical gradient increment `(∇L_c(θ̂_N, f̂_N) - ∇L_c(θ̂_N, f)) - (∇L_c(θ₀, f̂_N) - ∇L_c(θ₀, f))`
is `o_P(r_N⁻¹ + ‖θ̂_N - θ₀‖)`. -/
theorem tendsto_measureReal_bahadur_equicontinuity_polychoricLossGrad {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsFiniteMeasure (P N)]
    {K_X K_Y : ℕ} (c : ℝ≥0∞) {θ₀ : PolychoricParam K_X K_Y}
    (hθ₀ : θ₀ ∈ polychoricParamSet K_X K_Y) {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (f cell) (polychoricProb θ₀ cell) : EReal) ≠ c.toEReal)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {f_hat : (N : ℕ) → Ω N → Fin K_X × Fin K_Y → ℝ}
    (hf_nn : ∀ N ω cell, 0 ≤ f_hat N ω cell)
    (hf_cons : ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ (P N).real
      {ω | δ ≤ ‖toCellEuclidean (f_hat N ω) - toCellEuclidean f‖}) atTop (𝓝 0))
    {θ_hat : (N : ℕ) → Ω N → PolychoricParam K_X K_Y}
    (hθ_cons : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖θ_hat N ω - θ₀‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real
      {ω | ε * ((r N)⁻¹ + ‖θ_hat N ω - θ₀‖) ≤
        ‖(polychoricLossGrad c (θ_hat N ω) (f_hat N ω) -
            polychoricLossGrad c (θ_hat N ω) f) -
          (polychoricLossGrad c θ₀ (f_hat N ω) - polychoricLossGrad c θ₀ f)‖})
      atTop (𝓝 0) := by
  have hknot' (cell : Fin K_X × Fin K_Y) :
      c = ⊤ ∨ pearsonResidual (f cell) (polychoricProb θ₀ cell) ≠ c.toReal :=
    pearsonResidual_coe_ne_toEReal_iff.mp (hknot cell)
  obtain ⟨δ_θ, hδ_θ_pos, δ_f, hδ_f_pos, _, hbranch⟩ :=
    exists_ball_branch_eq_of_ne_knot c hθ₀ hknot'
  obtain ⟨L_W, hL_W_nn, r_W, hr_W_pos, hlip_W⟩ :=
    exists_lipschitz_polychoricWeightMatrix c hθ₀ hknot'
  let η_θ : ℝ := min δ_θ r_W
  have hη_θ_pos : 0 < η_θ := lt_min hδ_θ_pos hr_W_pos
  let η_f : ℝ := min δ_f (ε / (L_W + 1))
  have hη_f_pos : 0 < η_f := lt_min hδ_f_pos (div_pos hε (by linarith))
  have hsum_tend : Tendsto (fun N ↦
      (P N).real {ω | η_θ ≤ ‖θ_hat N ω - θ₀‖} +
        (P N).real {ω | η_f ≤ ‖toCellEuclidean (f_hat N ω) - toCellEuclidean f‖})
      atTop (𝓝 0) := by
    simpa using (hθ_cons η_θ hη_θ_pos).add (hf_cons η_f hη_f_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with N hr_pos
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra! hgood
  obtain ⟨hθ_lt, hf_lt⟩ := hgood
  have hθ_ball_δ : θ_hat N ω ∈ Metric.ball θ₀ δ_θ := by
    rw [Metric.mem_ball, dist_eq_norm]; exact hθ_lt.trans_le (min_le_left _ _)
  have hθ_ball_r : θ_hat N ω ∈ Metric.ball θ₀ r_W := by
    rw [Metric.mem_ball, dist_eq_norm]; exact hθ_lt.trans_le (min_le_right _ _)
  have hf_cell (cell : Fin K_X × Fin K_Y) : |f_hat N ω cell - f cell| < δ_f :=
    (abs_sub_le_norm_toCellEuclidean (f_hat N ω) f cell).trans_lt
      (hf_lt.trans_le (min_le_left _ _))
  have hid₁ := (hbranch (θ_hat N ω) hθ_ball_δ (f_hat N ω) (hf_nn N ω) hf_cell).2
  have hid₀ := (hbranch θ₀ (Metric.mem_ball_self hδ_θ_pos) (f_hat N ω) (hf_nn N ω) hf_cell).2
  let Δf : EuclideanSpace ℝ (Fin K_X × Fin K_Y) :=
    toCellEuclidean (f_hat N ω) - toCellEuclidean f
  let D_op : EuclideanSpace ℝ (Fin K_X × Fin K_Y) →L[ℝ] PolychoricParam K_X K_Y :=
    LinearMap.toContinuousLinearMap
      (polychoricWeightMatrix c (θ_hat N ω) f - polychoricWeightMatrix c θ₀ f).toEuclideanLin
  have hdiff_eq :
      (polychoricLossGrad c (θ_hat N ω) (f_hat N ω) - polychoricLossGrad c (θ_hat N ω) f) -
        (polychoricLossGrad c θ₀ (f_hat N ω) - polychoricLossGrad c θ₀ f) = -D_op Δf := by
    rw [hid₁, hid₀]
    ext idx
    simp only [D_op, Δf, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.sub_mulVec, PiLp.sub_apply, PiLp.neg_apply, Pi.sub_apply]
    ring
  have hnorm_le : ‖-D_op Δf‖ ≤ L_W * ‖θ_hat N ω - θ₀‖ * ‖Δf‖ := by
    rw [norm_neg]
    exact (D_op.le_opNorm Δf).trans
      (mul_le_mul_of_nonneg_right (hlip_W (θ_hat N ω) hθ_ball_r) (norm_nonneg Δf))
  have hΔf_lt : ‖Δf‖ < ε / (L_W + 1) := hf_lt.trans_le (min_le_right _ _)
  have hLW_Δf_le : L_W * ‖Δf‖ ≤ ε := by
    have h1 : (L_W + 1) * ‖Δf‖ ≤ ε := by
      have hpos : 0 < L_W + 1 := by linarith
      exact (le_div_iff₀' hpos).mp hΔf_lt.le
    nlinarith [norm_nonneg Δf]
  have hprod_le : L_W * ‖θ_hat N ω - θ₀‖ * ‖Δf‖ ≤ ε * ‖θ_hat N ω - θ₀‖ := by
    calc L_W * ‖θ_hat N ω - θ₀‖ * ‖Δf‖
      _ = (L_W * ‖Δf‖) * ‖θ_hat N ω - θ₀‖ := by ring
      _ ≤ ε * ‖θ_hat N ω - θ₀‖ := mul_le_mul_of_nonneg_right hLW_Δf_le (norm_nonneg _)
  have hstrict : ε * ‖θ_hat N ω - θ₀‖ < ε * ((r N)⁻¹ + ‖θ_hat N ω - θ₀‖) := by
    have hinv_pos : 0 < ε * (r N)⁻¹ := mul_pos hε (inv_pos.mpr hr_pos)
    linarith
  rw [hdiff_eq] at hω
  exact not_lt_of_ge hω (hnorm_le.trans_lt (hprod_le.trans_lt hstrict))

/-! ### 2. Sandwich asymptotic normality and zero-contamination Fisher efficiency -/

/-- Bahadur asymptotically linear representation for `polychoricSampleEstimator` under general
i.i.d. contingency-table sampling: `√N • (θ̂_N - θ₀) + M(θ₀)⁻¹ (√N • ∇_θ L_c(θ₀, f̂_N)) →ᵖ 0`. -/
theorem tendsto_bahadur_polychoricSampleEstimator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) {f : Fin K_X × Fin K_Y → ℝ}
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀_mem : θ₀ ∈ Θ₀) (hθ₀_int : Θ₀ ∈ 𝓝 θ₀)
    (huniq : ∀ θ ∈ Θ₀, θ ≠ θ₀ → polychoricLoss c θ₀ f < polychoricLoss c θ f)
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (f cell) (polychoricProb θ₀ cell) : EReal) ≠ c.toEReal)
    (hM : IsUnit (polychoricLossHessian c θ₀ f).det)
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hX_meas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun (N : ℕ) ↦ P.real {ω | η ≤
      ‖Real.sqrt (N : ℝ) •
          (polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩
            (fun k : Fin N ↦ X k ω) - θ₀) +
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (polychoricLossHessian c θ₀ f)⁻¹)
          (Real.sqrt (N : ℝ) •
            polychoricLossGrad c θ₀ (empiricalFreq fun k : Fin N ↦ X k ω))‖})
      atTop (𝓝 0) := by
  obtain ⟨hf_nn, _⟩ := prob_table_of_hasCellProb (hX_meas 0) hf
  have hθ₀_adm : θ₀ ∈ polychoricParamSet K_X K_Y := hΘ₀_sub hθ₀_mem
  have hmin₀ : IsMinOn (fun θ ↦ polychoricLoss c θ f) Θ₀ θ₀ := fun θ hθ ↦ by
    by_cases h : θ = θ₀
    · subst h; exact le_rfl
    · exact (huniq θ hθ h).le
  have hΨ0 : polychoricLossGrad c θ₀ f = 0 :=
    polychoricLossGrad_eq_zero_of_isMinOn c hθ₀_adm hf_nn hθ₀_int hmin₀
  have hM_ne : (polychoricLossHessian c θ₀ f).det ≠ 0 := isUnit_iff_ne_zero.mp hM
  let V_cle := (polychoricLossHessian c θ₀ f).toEuclideanCLE hM_ne
  have hΨ_deriv : HasFDerivAt (fun θ ↦ polychoricLossGrad c θ f)
      (V_cle : PolychoricParam K_X K_Y →L[ℝ] PolychoricParam K_X K_Y) θ₀ := by
    rw [Matrix.coe_toEuclideanCLE]
    exact hasFDerivAt_polychoricLossGrad c hθ₀_adm
      (fun cell ↦ pearsonResidual_coe_ne_toEReal_iff.mp (hknot cell))
  have hθ_cons (δ : ℝ) (hδ : 0 < δ) :=
    tendsto_measureReal_polychoricSampleEstimator c hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩ hθ₀_mem
      huniq hX_meas hindep hident hf hδ
  have hZ_approx (δ : ℝ) (hδ : 0 < δ) :=
    tendsto_measureReal_polychoricLossGrad_of_isMinOn (P := fun _ ↦ P) c hΘ₀_sub hθ₀_int
      (fun _ _ ↦ empiricalFreq_nonneg _)
      (fun _ ω ↦ isMinOn_polychoricSampleEstimator c hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩
        (fun k : Fin _ ↦ X k ω))
      hθ_cons (fun N : ℕ ↦ Real.sqrt (N : ℝ)) hδ
  have hequicont (δ : ℝ) (hδ : 0 < δ) :=
    tendsto_measureReal_bahadur_equicontinuity_polychoricLossGrad (P := fun _ ↦ P) c hθ₀_adm hknot
      tendsto_sqrt_natCast_atTop_as
      (f_hat := fun (N : ℕ) ω ↦ empiricalFreq fun k : Fin N ↦ X k ω)
      (fun _ _ ↦ empiricalFreq_nonneg _)
      (fun _ hγ ↦ by
        simpa only [empiricalFreqEuclidean_def] using
          tendsto_measureReal_empiricalFreqEuclidean hindep hident hf hγ)
      hθ_cons hδ
  have hCLT := tendstoInDistribution_polychoricLossGrad_of_eq_zero c hθ₀_adm hknot hΨ0 hX_meas
    hindep hident hf
    (HasLaw.id (μ := multivariateGaussian 0 (polychoricScoreCovMatrix c θ₀ f)))
  have hbah := tendsto_bahadur_representation_of_zEstimator
    (P := fun _ : ℕ ↦ P) (r := fun N : ℕ ↦ Real.sqrt (N : ℝ))
    (Ψ := fun θ ↦ polychoricLossGrad c θ f)
    (Ψ_est := fun (N : ℕ) ω θ ↦ polychoricLossGrad c θ (empiricalFreq fun k : Fin N ↦ X k ω))
    (θ_hat := fun (N : ℕ) ω ↦ polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩
      (fun k : Fin N ↦ X k ω))
    tendsto_sqrt_natCast_atTop_as hΨ0 hΨ_deriv hθ_cons hZ_approx hequicont hCLT hη
  have hsymm_eq : (V_cle.symm : PolychoricParam K_X K_Y → PolychoricParam K_X K_Y) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (polychoricLossHessian c θ₀ f)⁻¹ := by
    ext u idx; simp [V_cle]
  simpa only [hsymm_eq] using hbah

/-- Huber-sandwich asymptotic normality `√N • (θ̂_N - θ₀) →ᵈ N_d(0, Σ(θ₀))` of
`polychoricSampleEstimator` under general i.i.d. contingency-table sampling around a unique
interior population minimizer `θ₀ ∈ Θ₀` avoiding the discrepancy cutoff knots with nonsingular
population loss Hessian `M(θ₀)`. -/
theorem tendstoInDistribution_polychoricSampleEstimator {Ω Ω'' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) {f : Fin K_X × Fin K_Y → ℝ}
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀_mem : θ₀ ∈ Θ₀) (hθ₀_int : Θ₀ ∈ 𝓝 θ₀)
    (huniq : ∀ θ ∈ Θ₀, θ ≠ θ₀ → polychoricLoss c θ₀ f < polychoricLoss c θ f)
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (f cell) (polychoricProb θ₀ cell) : EReal) ≠ c.toEReal)
    (hM : IsUnit (polychoricLossHessian c θ₀ f).det)
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hX_meas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell)
    {W : Ω'' → PolychoricParam K_X K_Y}
    (hW : HasLaw W (multivariateGaussian 0 (polychoricSandwichCov c θ₀ f)) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩
        (fun k : Fin N ↦ X k ω) - θ₀))
      atTop W (fun _ ↦ P) P'' := by
  obtain ⟨hf_nn, hf_sum⟩ := prob_table_of_hasCellProb (hX_meas 0) hf
  have hθ₀_adm : θ₀ ∈ polychoricParamSet K_X K_Y := hΘ₀_sub hθ₀_mem
  have hU_psd : (polychoricScoreCovMatrix c θ₀ f).PosSemidef :=
    posSemidef_polychoricScoreCovMatrix c θ₀ hf_nn hf_sum
  have hmin₀ : IsMinOn (fun θ ↦ polychoricLoss c θ f) Θ₀ θ₀ := fun θ hθ ↦ by
    by_cases h : θ = θ₀
    · subst h; exact le_rfl
    · exact (huniq θ hθ h).le
  have hΨ0 : polychoricLossGrad c θ₀ f = 0 :=
    polychoricLossGrad_eq_zero_of_isMinOn c hθ₀_adm hf_nn hθ₀_int hmin₀
  have hΨ_deriv := hasFDerivAt_polychoricLossGrad c hθ₀_adm
    (fun cell ↦ pearsonResidual_coe_ne_toEReal_iff.mp (hknot cell))
  have hθ_meas (N : ℕ) : AEMeasurable
      (fun ω ↦ polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩
        (fun k : Fin N ↦ X k ω)) P :=
    (measurable_polychoricSampleEstimator c hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩
      (measurable_pi_iff.mpr fun k ↦ hX_meas k)).aemeasurable
  have hθ_cons (δ : ℝ) (hδ : 0 < δ) :=
    tendsto_measureReal_polychoricSampleEstimator c hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩ hθ₀_mem
      huniq hX_meas hindep hident hf hδ
  have hZ_approx (δ : ℝ) (hδ : 0 < δ) :=
    tendsto_measureReal_polychoricLossGrad_of_isMinOn (P := fun _ ↦ P) c hΘ₀_sub hθ₀_int
      (fun _ _ ↦ empiricalFreq_nonneg _)
      (fun _ ω ↦ isMinOn_polychoricSampleEstimator c hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩
        (fun k : Fin _ ↦ X k ω))
      hθ_cons (fun N : ℕ ↦ Real.sqrt (N : ℝ)) hδ
  have hequicont (δ : ℝ) (hδ : 0 < δ) :=
    tendsto_measureReal_bahadur_equicontinuity_polychoricLossGrad (P := fun _ ↦ P) c hθ₀_adm hknot
      tendsto_sqrt_natCast_atTop_as
      (f_hat := fun (N : ℕ) ω ↦ empiricalFreq fun k : Fin N ↦ X k ω)
      (fun _ _ ↦ empiricalFreq_nonneg _)
      (fun _ hγ ↦ by
        simpa only [empiricalFreqEuclidean_def] using
          tendsto_measureReal_empiricalFreqEuclidean hindep hident hf hγ)
      hθ_cons hδ
  have hCLT := tendstoInDistribution_polychoricLossGrad_of_eq_zero c hθ₀_adm hknot hΨ0 hX_meas
    hindep hident hf
    (HasLaw.id (μ := multivariateGaussian 0 (polychoricScoreCovMatrix c θ₀ f)))
  exact tendstoInDistribution_huber_sandwich_multivariateGaussian
    (I₀ := PolychoricParamIdx K_X K_Y)
    (P := fun _ : ℕ ↦ P) (r := fun N : ℕ ↦ Real.sqrt (N : ℝ))
    (Ψ := fun θ ↦ polychoricLossGrad c θ f)
    (Ψ_est := fun (N : ℕ) ω θ ↦ polychoricLossGrad c θ (empiricalFreq fun k : Fin N ↦ X k ω))
    (θ_hat := fun (N : ℕ) ω ↦ polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩
      (fun k : Fin N ↦ X k ω))
    hM hU_psd tendsto_sqrt_natCast_atTop_as hΨ0 hΨ_deriv hθ_meas hθ_cons hZ_approx hequicont
    hCLT (HasLaw.id (μ := multivariateGaussian 0 (polychoricScoreCovMatrix c θ₀ f)))
    (polychoricSandwichCov_eq_inv_mul_inv_transpose c θ₀ f ▸ hW)

/-- Combined consistency in probability `θ̂_N →ᵖ θ₀` and sandwich asymptotic normality
`√N • (θ̂_N - θ₀) →ᵈ N_d(0, Σ(θ₀))` for `polychoricSampleEstimator` under general i.i.d.
contingency-table sampling. -/
theorem polychoricSampleEstimator_consistency_and_asymptotic_normality {Ω Ω'' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'']
    {P'' : Measure Ω''} [IsProbabilityMeasure P''] {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) {f : Fin K_X × Fin K_Y → ℝ}
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀_mem : θ₀ ∈ Θ₀) (hθ₀_int : Θ₀ ∈ 𝓝 θ₀)
    (huniq : ∀ θ ∈ Θ₀, θ ≠ θ₀ → polychoricLoss c θ₀ f < polychoricLoss c θ f)
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (f cell) (polychoricProb θ₀ cell) : EReal) ≠ c.toEReal)
    (hM : IsUnit (polychoricLossHessian c θ₀ f).det)
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hX_meas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell)
    {W : Ω'' → PolychoricParam K_X K_Y}
    (hW : HasLaw W (multivariateGaussian 0 (polychoricSandwichCov c θ₀ f)) P'') :
    (∀ η > 0, Tendsto (fun (N : ℕ) ↦ P.real {ω | η ≤
      ‖polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩
        (fun k : Fin N ↦ X k ω) - θ₀‖}) atTop (𝓝 0)) ∧
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩
        (fun k : Fin N ↦ X k ω) - θ₀))
      atTop W (fun _ ↦ P) P'' :=
  ⟨fun _ hη ↦ tendsto_measureReal_polychoricSampleEstimator c hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩
      hθ₀_mem huniq hX_meas hindep hident hf hη,
    tendstoInDistribution_polychoricSampleEstimator c hΘ₀_sub hΘ₀_compact hθ₀_mem hθ₀_int huniq
      hknot hM hX_meas hindep hident hf hW⟩

/-- Consistency in probability and Huber-sandwich asymptotic normality of
`polychoricSampleEstimator` directly for ordinal observations discretized from i.i.d. latent draws
`(ξ_i, η_i) ~ (1 - ε) N_2(0, Σ(ρ_*)) + ε H` under Huber partial misspecification with arbitrary
contamination distribution `H` and contamination fraction `ε ∈ [0, 1 / 2)`. -/
theorem polychoric_contaminated_consistency_and_asymptotic_normality {Ω Ω'' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'']
    {P'' : Measure Ω''} [IsProbabilityMeasure P''] {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    (c : ℝ≥0∞) {θ_star : PolychoricParam K_X K_Y} (hθ_star : θ_star ∈ polychoricParamSet K_X K_Y)
    {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) (1 / 2)) (H : Measure (ℝ × ℝ)) [IsProbabilityMeasure H]
    {ξ η : ℕ → Ω → ℝ} (hmeas_ξη : ∀ i, Measurable fun ω ↦ (ξ i ω, η i ω))
    (hindep : iIndepFun (fun i ω ↦ (ξ i ω, η i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (ξ i ω, η i ω))
      (contaminatedLatentMeasure (θ_star .corr) ε H) P)
    {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) {θ₀ : PolychoricParam K_X K_Y} (hθ₀_mem : θ₀ ∈ Θ₀)
    (hθ₀_int : Θ₀ ∈ 𝓝 θ₀)
    (huniq : ∀ θ ∈ Θ₀, θ ≠ θ₀ →
      polychoricLoss c θ₀ (contaminatedCellProb θ_star ε H) <
        polychoricLoss c θ (contaminatedCellProb θ_star ε H))
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      (pearsonResidual (contaminatedCellProb θ_star ε H cell) (polychoricProb θ₀ cell) : EReal) ≠
        c.toEReal)
    (hM : IsUnit (polychoricLossHessian c θ₀ (contaminatedCellProb θ_star ε H)).det)
    {W : Ω'' → PolychoricParam K_X K_Y}
    (hW : HasLaw W
      (multivariateGaussian 0 (polychoricSandwichCov c θ₀ (contaminatedCellProb θ_star ε H)))
      P'') :
    let X : ℕ → Ω → Fin K_X × Fin K_Y := fun i ω ↦
      bivariateDiscretize (rowThreshVec θ_star) (colThreshVec θ_star) (ξ i ω, η i ω)
    (∀ δ > 0, Tendsto (fun (N : ℕ) ↦ P.real {ω | δ ≤
      ‖polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩
        (fun k : Fin N ↦ X k ω) - θ₀‖}) atTop (𝓝 0)) ∧
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact ⟨θ₀, hθ₀_mem⟩
        (fun k : Fin N ↦ X k ω) - θ₀))
      atTop W (fun _ ↦ P) P'' := by
  intro X
  have hε_Icc : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.1, by linarith [hε.2]⟩
  obtain ⟨hindep_X, hident_X, hf_X⟩ :=
    iid_bivariateDiscretize_contaminatedLatentMeasure hθ_star hε_Icc H hindep hlaw
  exact polychoricSampleEstimator_consistency_and_asymptotic_normality c hΘ₀_sub hΘ₀_compact
    hθ₀_mem hθ₀_int huniq hknot hM
    (fun i ↦ (measurable_bivariateDiscretize _ _).comp (hmeas_ξη i))
    hindep_X hident_X (hf_X 0) hW

/-- Unconditional zero-contamination first- and second-order efficiency: under a correctly
specified polychoric model (`2 ≤ K_X`, `2 ≤ K_Y`) with positive tuning constant `0 < c`, the
robust estimator `polychoricSampleEstimator c` on any compact neighborhood `Θ₀` of `θ_*` inside
`polychoricParamSet K_X K_Y` is both consistent (`θ̂_N →ᵖ θ_*`) and asymptotically normal with
Cramér–Rao inverse Fisher information covariance `(polychoricFisherInfo θ_*)⁻¹` without assuming
identifiability, knot avoidance, or Hessian invertibility separately. -/
theorem polychoric_true_consistency_and_asymptotic_efficiency {Ω Ω'' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {K_X K_Y : ℕ} (hX : 2 ≤ K_X) (hY : 2 ≤ K_Y)
    {c : ℝ≥0∞} (hc : 0 < c) {Θ₀ : Set (PolychoricParam K_X K_Y)}
    (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y) (hΘ₀_compact : IsCompact Θ₀)
    {θ_star : PolychoricParam K_X K_Y} (hθ_star : θ_star ∈ Θ₀) (hθ_int : Θ₀ ∈ 𝓝 θ_star)
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hX_meas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = polychoricProb θ_star cell)
    {W : Ω'' → PolychoricParam K_X K_Y}
    (hW : HasLaw W (multivariateGaussian 0 (polychoricFisherInfo θ_star)⁻¹) P'') :
    (∀ δ > 0, Tendsto (fun (N : ℕ) ↦ P.real {ω | δ ≤
      ‖polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact ⟨θ_star, hθ_star⟩
        (fun k : Fin N ↦ X k ω) - θ_star‖}) atTop (𝓝 0)) ∧
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact ⟨θ_star, hθ_star⟩
        (fun k : Fin N ↦ X k ω) - θ_star))
      atTop W (fun _ ↦ P) P'' := by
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
  exact polychoricSampleEstimator_consistency_and_asymptotic_normality c hΘ₀_sub hΘ₀_compact
    hθ_star hθ_int huniq hknot hM hX_meas hindep hident hf
    ((polychoricSandwichCov_self c hθ_adm).symm ▸ hW)

/-! ### 3. Concrete `3 × 3` intended-domain non-vacuity and active-downweighting witnesses -/

private lemma inner_toEuclideanCLM_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A u⟫ = u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma exists_norm_perturbation_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {I₀ : Matrix ι ι ℝ} (hI₀ : I₀.PosDef) :
    ∃ η_M > 0, ∀ M : Matrix ι ι ℝ, M.IsHermitian →
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M - I₀)‖ < η_M →
      M.PosDef ∧ ∀ v : EuclideanSpace ℝ ι, v ≠ 0 →
        0 < ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) M v⟫ := by
  let S_unit : Set (EuclideanSpace ℝ ι) := Metric.sphere 0 1
  have hS_compact : IsCompact S_unit := isCompact_sphere 0 1
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hS_ne : S_unit.Nonempty := ⟨EuclideanSpace.single i₀ 1, by
    simp [S_unit, EuclideanSpace.orthonormal_single.1 i₀]⟩
  let q₀ : EuclideanSpace ℝ ι → ℝ := fun u ↦ ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) I₀ u⟫
  have hq₀_cont : Continuous q₀ :=
    continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) I₀).continuous
  obtain ⟨u_min, hu_mem, hu_min⟩ := hS_compact.exists_isMinOn hS_ne hq₀_cont.continuousOn
  have hu_norm : ‖u_min‖ = 1 := by simpa [S_unit] using hu_mem
  have hu_ne : u_min.ofLp ≠ 0 := fun h0 ↦ by
    have : u_min = 0 := WithLp.ofLp_injective 2 h0
    simp [this] at hu_norm
  have hlam_pos : 0 < q₀ u_min := by
    dsimp only [q₀]
    rw [inner_toEuclideanCLM_eq_dotProduct]
    simpa only [star_trivial] using hI₀.dotProduct_mulVec_pos hu_ne
  refine ⟨q₀ u_min / 2, half_pos hlam_pos, fun M hM_herm hnorm ↦ ?_⟩
  have hpos_vec : ∀ v : EuclideanSpace ℝ ι, v ≠ 0 →
      0 < ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) M v⟫ := fun v hv ↦ by
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : EuclideanSpace ℝ ι := ‖v‖⁻¹ • v
    have hu_unit : u ∈ S_unit := by
      simp [S_unit, u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hu_norm1 : ‖u‖ = 1 := by simpa [S_unit] using hu_unit
    have hq_ge : q₀ u_min ≤ q₀ u := hu_min hu_unit
    let D_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) (M - I₀)
    have hdiff_le : |⟪u, D_clm u⟫| ≤ q₀ u_min / 2 :=
      calc |⟪u, D_clm u⟫|
        _ ≤ ‖u‖ * ‖D_clm u‖ := abs_real_inner_le_norm u (D_clm u)
        _ ≤ 1 * (‖D_clm‖ * 1) := by
            rw [hu_norm1]
            exact mul_le_mul_of_nonneg_left
              (hu_norm1 ▸ D_clm.le_opNorm u) zero_le_one
        _ ≤ q₀ u_min / 2 := by linarith
    have hu_M_pos : 0 < ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) M u⟫ := by
      have hsplit : ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) M u⟫ = q₀ u + ⟪u, D_clm u⟫ := by
        have hM_eq : M = I₀ + (M - I₀) := (add_sub_cancel I₀ M).symm
        conv_lhs => rw [hM_eq, map_add, _root_.add_apply, inner_add_right]
      linarith [(abs_le.mp hdiff_le).1]
    have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hv_pos.ne']
    rw [hv_eq, map_smul, real_inner_smul_left, real_inner_smul_right]
    exact mul_pos hv_pos (mul_pos hv_pos hu_M_pos)
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos hM_herm fun x hx ↦ ?_, hpos_vec⟩
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hv_ne : v ≠ 0 := fun hv0 ↦ hx (congrArg WithLp.ofLp hv0)
  have hpos := hpos_vec v hv_ne
  rw [inner_toEuclideanCLM_eq_dotProduct, WithLp.ofLp_toLp] at hpos
  rwa [star_trivial]

private lemma abs_contaminatedCellProb_sub_le {K_X K_Y : ℕ}
    {θ_star : PolychoricParam K_X K_Y} (hθ_star : θ_star ∈ polychoricParamSet K_X K_Y)
    {ε : ℝ} (hε : 0 ≤ ε) (H : Measure (ℝ × ℝ)) [IsProbabilityMeasure H]
    (cell : Fin K_X × Fin K_Y) :
    |contaminatedCellProb θ_star ε H cell - polychoricProb θ_star cell| ≤ ε := by
  rw [contaminatedCellProb_def, contaminatedCellProbGen_def]
  let h_cell : ℝ := H.real
    ((Real.toEReal ⁻¹' Ico (extendedThresh (rowThreshVec θ_star) cell.1.castSucc)
        (extendedThresh (rowThreshVec θ_star) cell.1.succ)) ×ˢ
      (Real.toEReal ⁻¹' Ico (extendedThresh (colThreshVec θ_star) cell.2.castSucc)
        (extendedThresh (colThreshVec θ_star) cell.2.succ)))
  have hh_nn : 0 ≤ h_cell := measureReal_nonneg
  have hh_le : h_cell ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hp_pos : 0 < polychoricProb θ_star cell := polychoricProb_pos hθ_star cell
  have hp_le : polychoricProb θ_star cell ≤ 1 := polychoricProb_le_one hθ_star cell
  have heq : (1 - ε) * polychoricProb θ_star cell + ε * h_cell - polychoricProb θ_star cell =
      ε * (h_cell - polychoricProb θ_star cell) := by ring
  rw [heq, abs_mul, abs_of_nonneg hε]
  have habs_le : |h_cell - polychoricProb θ_star cell| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [mul_le_of_le_one_right hε habs_le]

/-- Intended-domain `3 × 3` non-vacuity witness at the default tuning constant `c = 3 / 5` (`0.6`):
exhibits an admissible true parameter `θ_* ∈ polychoricParamSet 3 3`, contamination fraction
`ε ∈ (0, 1 / 2)`, probability measure `H` on `ℝ × ℝ` inducing consequential misspecification
outside the entire `3 × 3` polychoric family, compact parameter neighborhood `Θ₀`, and unique
interior population minimizer `θ₀ ∈ Θ₀` avoiding all discrepancy knots such that `M(θ₀)`, `U(θ₀)`,
and the sandwich covariance `Σ(θ₀)` are simultaneously strictly positive definite. -/
theorem exists_contaminated_polychoric_main_witness_3x3 :
    ∃ (θ_star : PolychoricParam 3 3) (ε : ℝ) (H : Measure (ℝ × ℝ))
      (Θ₀ : Set (PolychoricParam 3 3)) (θ₀ : PolychoricParam 3 3),
      θ_star ∈ polychoricParamSet 3 3 ∧
      ε ∈ Ioo (0 : ℝ) (1 / 2) ∧
      IsProbabilityMeasure H ∧
      (∀ θ ∈ polychoricParamSet 3 3, contaminatedCellProb θ_star ε H ≠ polychoricProb θ) ∧
      Θ₀ ⊆ polychoricParamSet 3 3 ∧
      IsCompact Θ₀ ∧
      θ₀ ∈ Θ₀ ∧
      Θ₀ ∈ 𝓝 θ₀ ∧
      (∀ θ ∈ Θ₀, θ ≠ θ₀ →
        polychoricLoss ((3 / 5 : ℝ≥0) : ℝ≥0∞) θ₀ (contaminatedCellProb θ_star ε H) <
          polychoricLoss ((3 / 5 : ℝ≥0) : ℝ≥0∞) θ (contaminatedCellProb θ_star ε H)) ∧
      (∀ cell : Fin 3 × Fin 3,
        (pearsonResidual (contaminatedCellProb θ_star ε H cell) (polychoricProb θ₀ cell) :
          EReal) ≠ ((3 / 5 : ℝ≥0) : ℝ≥0∞).toEReal) ∧
      (polychoricLossHessian ((3 / 5 : ℝ≥0) : ℝ≥0∞) θ₀
        (contaminatedCellProb θ_star ε H)).PosDef ∧
      (polychoricScoreCovMatrix ((3 / 5 : ℝ≥0) : ℝ≥0∞) θ₀
        (contaminatedCellProb θ_star ε H)).PosDef ∧
      (polychoricSandwichCov ((3 / 5 : ℝ≥0) : ℝ≥0∞) θ₀
        (contaminatedCellProb θ_star ε H)).PosDef := by
  let c : ℝ≥0∞ := ((3 / 5 : ℝ≥0) : ℝ≥0∞)
  have hc_top : c ≠ ⊤ := ENNReal.coe_ne_top
  have hc_toReal : c.toReal = 3 / 5 := by norm_num [c]
  let θ_star : PolychoricParam 3 3 := mkPolychoricParam 0 ![0, 1] ![0, 1]
  have hθ_star : θ_star ∈ polychoricParamSet 3 3 := by
    rw [mem_polychoricParamSet_iff]
    refine ⟨by norm_num [θ_star], ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [θ_star] at hij ⊢
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [θ_star] at hij ⊢
  let f₀ : Fin 3 × Fin 3 → ℝ := polychoricProb θ_star
  have hknot_star (cell : Fin 3 × Fin 3) :
      c = ⊤ ∨ pearsonResidual (f₀ cell) (polychoricProb θ_star cell) ≠ c.toReal :=
    Or.inr <| by rw [pearsonResidual_self (polychoricProb_pos hθ_star cell), hc_toReal]; norm_num
  have hI_pos : (polychoricFisherInfo θ_star).PosDef :=
    posDef_polychoricFisherInfo (by norm_num) (by norm_num) hθ_star
  have : Nonempty (PolychoricParamIdx 3 3) := ⟨.corr⟩
  obtain ⟨η_M, hη_M_pos, hpert_posDef⟩ := exists_norm_perturbation_posDef hI_pos
  -- Neighborhood where `Θ₀ ⊆ polychoricParamSet 3 3`, all residuals `< 3 / 5`, and `M(θ, f') ≻ 0`
  obtain ⟨r_open, hr_open_pos, hball_open⟩ :=
    Metric.isOpen_iff.mp (isOpen_polychoricParamSet 3 3) θ_star hθ_star
  have hM_clm_cont : ContinuousAt
      (fun q : PolychoricParam 3 3 × (Fin 3 × Fin 3 → ℝ) ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (polychoricLossHessian c q.1 q.2))
      (θ_star, f₀) :=
    (Matrix.continuous_toEuclideanCLM (ι := PolychoricParamIdx 3 3) (𝕜 := ℝ)).continuousAt.comp
      (continuousAt_polychoricLossHessian c hθ_star hknot_star)
  have hpr_cont (cell : Fin 3 × Fin 3) : ContinuousAt
      (fun q : PolychoricParam 3 3 × (Fin 3 × Fin 3 → ℝ) ↦
        pearsonResidual (q.2 cell) (polychoricProb q.1 cell))
      (θ_star, f₀) := by
    have hρ : θ_star .corr ∈ Ioo (-1 : ℝ) 1 := (mem_polychoricParamSet_iff.mp hθ_star).1
    have hp_nhds : {w : PolychoricParam 3 3 | w .corr ∈ Ioo (-1 : ℝ) 1} ∈ 𝓝 θ_star :=
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ PolychoricParamIdx.corr)).mem_nhds hρ
    have hp_c : ContinuousAt (fun q : PolychoricParam 3 3 × (Fin 3 × Fin 3 → ℝ) ↦
        polychoricProb q.1 cell) (θ_star, f₀) :=
      ContinuousAt.comp (g := fun w ↦ polychoricProb w cell) (f := Prod.fst)
        ((continuousOn_polychoricProb cell).continuousAt hp_nhds) continuous_fst.continuousAt
    have hf_c : ContinuousAt (fun q : PolychoricParam 3 3 × (Fin 3 × Fin 3 → ℝ) ↦
        q.2 cell) (θ_star, f₀) :=
      ((continuous_apply cell).comp continuous_snd).continuousAt
    rw [ContinuousAt, pearsonResidual_def]
    exact ((hf_c.tendsto.div hp_c.tendsto (polychoricProb_pos hθ_star cell).ne').sub
      tendsto_const_nhds).congr fun q ↦ (pearsonResidual_def _ _).symm
  have hgood_nhds :
      {q : PolychoricParam 3 3 × (Fin 3 × Fin 3 → ℝ) |
        (∀ cell : Fin 3 × Fin 3, pearsonResidual (q.2 cell) (polychoricProb q.1 cell) < 3 / 5) ∧
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
            (polychoricLossHessian c q.1 q.2 - polychoricFisherInfo θ_star)‖ < η_M} ∈
        𝓝 (θ_star, f₀) := by
    have h1 : ∀ᶠ q : PolychoricParam 3 3 × (Fin 3 × Fin 3 → ℝ) in 𝓝 (θ_star, f₀),
        ∀ cell : Fin 3 × Fin 3, pearsonResidual (q.2 cell) (polychoricProb q.1 cell) < 3 / 5 := by
      rw [eventually_all]
      intro cell
      have h0 : pearsonResidual (f₀ cell) (polychoricProb θ_star cell) < 3 / 5 := by
        rw [pearsonResidual_self (polychoricProb_pos hθ_star cell)]; norm_num
      exact (hpr_cont cell).eventually (Iio_mem_nhds h0)
    have h2 : ∀ᶠ q : PolychoricParam 3 3 × (Fin 3 × Fin 3 → ℝ) in 𝓝 (θ_star, f₀),
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (polychoricLossHessian c q.1 q.2 - polychoricFisherInfo θ_star)‖ < η_M := by
      have hev := hM_clm_cont.eventually
        (Metric.ball_mem_nhds
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (polychoricLossHessian c θ_star f₀)) hη_M_pos)
      filter_upwards [hev] with q hq
      rw [dist_eq_norm, polychoricLossHessian_self c hθ_star, ← map_sub] at hq
      exact hq
    exact h1.and h2
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hgood_nhds
  obtain ⟨U_θ, hU_θ, V_f, hV_f, hUV⟩ := hgood_nhds
  obtain ⟨r_u, hr_u_pos, hball_u⟩ := Metric.mem_nhds_iff.mp hU_θ
  obtain ⟨δ_f, hδ_f_pos, hball_f⟩ := Metric.mem_nhds_iff.mp hV_f
  let r₀ : ℝ := min r_open r_u / 2
  have hr₀_pos : 0 < r₀ := half_pos (lt_min hr_open_pos hr_u_pos)
  let Θ₀ : Set (PolychoricParam 3 3) := Metric.closedBall θ_star r₀
  have hΘ₀_compact : IsCompact Θ₀ := isCompact_closedBall θ_star r₀
  have hΘ₀_sub_open : Θ₀ ⊆ polychoricParamSet 3 3 := fun θ hθ ↦ hball_open <| by
    rw [Metric.mem_ball]
    exact (Metric.mem_closedBall.mp hθ).trans_lt
      ((half_lt_self (lt_min hr_open_pos hr_u_pos)).trans_le (min_le_left _ _))
  have hΘ₀_sub_u : Θ₀ ⊆ U_θ := fun θ hθ ↦ hball_u <| by
    rw [Metric.mem_ball]
    exact (Metric.mem_closedBall.mp hθ).trans_lt
      ((half_lt_self (lt_min hr_open_pos hr_u_pos)).trans_le (min_le_right _ _))
  -- Annulus separation ensuring any close-`f'` minimizer lies in `Metric.ball θ_star (r₀ / 2)`
  let A : Set (PolychoricParam 3 3) := Θ₀ ∩ {θ | r₀ / 2 ≤ dist θ θ_star}
  have hA_compact : IsCompact A :=
    hΘ₀_compact.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hex_γ : ∃ γ > 0, ∀ f' : Fin 3 × Fin 3 → ℝ,
      (∀ cell, 0 ≤ f' cell ∧ f' cell ≤ 1) →
      (∀ cell, |f' cell - f₀ cell| < γ) →
      ∀ θ₀ ∈ Θ₀, IsMinOn (fun θ ↦ polychoricLoss c θ f') Θ₀ θ₀ →
        dist θ₀ θ_star < r₀ / 2 := by
    rcases A.eq_empty_or_nonempty with hA_emp | hA_ne
    · refine ⟨1, zero_lt_one, fun _ _ _ θ₀ hθ₀ _ ↦ ?_⟩
      by_contra! hge
      have : θ₀ ∈ A := ⟨hθ₀, hge⟩
      rwa [hA_emp] at this
    · obtain ⟨θ_a, hθ_a_mem, hθ_a_min⟩ := hA_compact.exists_isMinOn hA_ne
        ((continuousOn_polychoricLoss c hΘ₀_sub_open f₀).mono inter_subset_left)
      have hθ_a_ne : θ_a ≠ θ_star := fun heq ↦ by
        have hge : r₀ / 2 ≤ dist θ_a θ_star := hθ_a_mem.2
        rw [heq, dist_self] at hge
        linarith
      have hm_pos : 0 < polychoricLoss c θ_a f₀ :=
        lt_of_le_of_ne
          (polychoricLoss_nonneg c (hΘ₀_sub_open hθ_a_mem.1)
            (fun cell ↦ (polychoricProb_pos hθ_star cell).le) (sum_polychoricProb θ_star))
          (Ne.symm <| (polychoricLoss_eq_zero_iff_eq (by norm_num) (by norm_num) c
            (hΘ₀_sub_open hθ_a_mem.1) hθ_star).not.mpr hθ_a_ne)
      obtain ⟨γ, hγ_pos, hγ_mod⟩ := exists_modulus_polychoricLoss_of_isCompact c hΘ₀_sub_open
        hΘ₀_compact (by positivity : 0 < polychoricLoss c θ_a f₀ / 3)
      refine ⟨γ, hγ_pos, fun f' hf'_box hf'_close θ₀ hθ₀_mem hθ₀_min ↦ ?_⟩
      have hf₀_box (cell : Fin 3 × Fin 3) : 0 ≤ f₀ cell ∧ f₀ cell ≤ 1 :=
        ⟨(polychoricProb_pos hθ_star cell).le, polychoricProb_le_one hθ_star cell⟩
      by_contra! hge
      have hθ₀_A : θ₀ ∈ A := ⟨hθ₀_mem, hge⟩
      have h_at_star := abs_lt.mp
        (hγ_mod θ_star (Metric.mem_closedBall_self hr₀_pos.le) f' f₀ hf'_box hf₀_box hf'_close)
      have h_at_θ₀ := abs_lt.mp (hγ_mod θ₀ hθ₀_mem f' f₀ hf'_box hf₀_box hf'_close)
      have hle_star : polychoricLoss c θ₀ f' ≤ polychoricLoss c θ_star f' :=
        hθ₀_min (Metric.mem_closedBall_self hr₀_pos.le)
      have hstar_zero : polychoricLoss c θ_star f₀ = 0 := polychoricLoss_self c hθ_star
      have hA_bound : polychoricLoss c θ_a f₀ ≤ polychoricLoss c θ₀ f₀ := hθ_a_min hθ₀_A
      linarith
  obtain ⟨γ, hγ_pos, hγ_int⟩ := hex_γ
  -- Choose `ε ∈ (0, 1 / 2)` and consequentially misspecified `H`
  let ε : ℝ := min (1 / 4) (min δ_f γ / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos (lt_min hδ_f_pos hγ_pos))
  have hε : ε ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨hε_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
  obtain ⟨H, hH_prob, hH_misspec⟩ := exists_contaminatedCellProb_ne_polychoricProb hθ_star hε
  let f' : Fin 3 × Fin 3 → ℝ := contaminatedCellProb θ_star ε H
  have hf'_pos (cell : Fin 3 × Fin 3) : 0 < f' cell :=
    contaminatedCellProb_pos hθ_star ⟨hε.1.le, by linarith [hε.2]⟩ H cell
  have hf'_sum : ∑ cell : Fin 3 × Fin 3, f' cell = 1 :=
    sum_contaminatedCellProb hθ_star ε H
  have hf'_box (cell : Fin 3 × Fin 3) : 0 ≤ f' cell ∧ f' cell ≤ 1 :=
    ⟨(hf'_pos cell).le,
      hf'_sum ▸ Finset.single_le_sum (fun d _ ↦ (hf'_pos d).le) (Finset.mem_univ cell)⟩
  have hf'_lt_min (cell : Fin 3 × Fin 3) : |f' cell - f₀ cell| < min δ_f γ :=
    (abs_contaminatedCellProb_sub_le hθ_star hε.1.le H cell).trans_lt <|
      (min_le_right _ _).trans_lt (half_lt_self (lt_min hδ_f_pos hγ_pos))
  have hf'_in_Vf : f' ∈ V_f := hball_f <| by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_f_pos]
    intro cell; simpa [Real.dist_eq] using (hf'_lt_min cell).trans_le (min_le_left _ _)
  have hΘ₀_props : ∀ θ ∈ Θ₀,
      (∀ cell : Fin 3 × Fin 3, pearsonResidual (f' cell) (polychoricProb θ cell) < 3 / 5) ∧
      (polychoricLossHessian c θ f').PosDef ∧
      ∀ v : PolychoricParam 3 3, v ≠ 0 →
        0 < ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (polychoricLossHessian c θ f') v⟫ := by
    intro θ hθ
    obtain ⟨hpr_lt, hM_dist⟩ := hUV (Set.mk_mem_prod (hΘ₀_sub_u hθ) hf'_in_Vf)
    obtain ⟨hM_pd, hM_quad⟩ := hpert_posDef (polychoricLossHessian c θ f')
      (isHermitian_polychoricLossHessian c θ f') hM_dist
    exact ⟨hpr_lt, hM_pd, hM_quad⟩
  -- Minimizer `θ₀` of `polychoricLoss c · f'` on `Θ₀`
  obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ := hΘ₀_compact.exists_isMinOn
    ⟨θ_star, Metric.mem_closedBall_self hr₀_pos.le⟩
    (continuousOn_polychoricLoss c hΘ₀_sub_open f')
  have hθ₀_dist : dist θ₀ θ_star < r₀ / 2 :=
    hγ_int f' hf'_box (fun cell ↦ (hf'_lt_min cell).trans_le (min_le_right _ _)) θ₀ hθ₀_mem
      hθ₀_min
  have hθ₀_int : Θ₀ ∈ 𝓝 θ₀ :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hθ₀_dist) fun w hw ↦
      Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hw).le.trans (by linarith))
  have hgrad0 : polychoricLossGrad c θ₀ f' = 0 :=
    polychoricLossGrad_eq_zero_of_isMinOn c (hΘ₀_sub_open hθ₀_mem)
      (fun cell ↦ (hf'_pos cell).le) hθ₀_int hθ₀_min
  -- Strict global uniqueness on convex `Θ₀` from strictly positive Hessian along segments
  have huniq : ∀ θ ∈ Θ₀, θ ≠ θ₀ → polychoricLoss c θ₀ f' < polychoricLoss c θ f' := by
    intro θ hθ hne
    let h : PolychoricParam 3 3 := θ - θ₀
    have hh_ne : h ≠ 0 := sub_ne_zero.mpr hne
    let γ_seg : ℝ → PolychoricParam 3 3 := fun t ↦ θ₀ + t • h
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ_seg t ∈ Θ₀ := fun t ht ↦ by
      have hconv : γ_seg t = (1 - t) • θ₀ + t • θ := by
        dsimp only [γ_seg, h]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [hconv]
      exact (convex_closedBall θ_star r₀) hθ₀_mem hθ (by linarith [ht.2]) ht.1 (by ring)
    have hγ_deriv (t : ℝ) : HasDerivAt γ_seg h t := by
      simpa [γ_seg] using ((hasDerivAt_id t).smul_const h).const_add θ₀
    let g : ℝ → ℝ := fun t ↦ polychoricLoss c (γ_seg t) f'
    let g' : ℝ → ℝ := fun t ↦ ⟪h, polychoricLossGrad c (γ_seg t) f'⟫
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
      have hfd := hasFDerivAt_polychoricLoss c (hΘ₀_sub_open (hγ_mem t ht))
        fun cell ↦ (hf'_pos cell).le
      refine (hfd.comp_hasDerivAt t (hγ_deriv t)).congr_deriv ?_
      rw [innerSL_apply_apply, real_inner_comm]
    have hg'_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt g' ⟪h, Matrix.toEuclideanCLM (𝕜 := ℝ)
          (polychoricLossHessian c (γ_seg t) f') h⟫ t := fun t ht ↦ by
      have hknot_t (cell : Fin 3 × Fin 3) :
          c = ⊤ ∨ pearsonResidual (f' cell) (polychoricProb (γ_seg t) cell) ≠ c.toReal :=
        Or.inr <| hc_toReal ▸ ((hΘ₀_props (γ_seg t) (hγ_mem t ht)).1 cell).ne
      have hfd := ((innerSL ℝ h).hasFDerivAt.comp (γ_seg t)
        (hasFDerivAt_polychoricLossGrad c (hΘ₀_sub_open (hγ_mem t ht)) hknot_t))
      exact (hfd.comp_hasDerivAt t (hγ_deriv t)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hg'_mono : StrictMonoOn g' (Icc 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (fun t ht ↦ (hg'_deriv t ht).continuousAt.continuousWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
          rw [(hg'_deriv t ht_Icc).deriv]
          exact (hΘ₀_props (γ_seg t) (hγ_mem t ht_Icc)).2.2 h hh_ne
    have hg'_zero : g' 0 = 0 := by simp [g', γ_seg, hgrad0]
    have hg_mono : StrictMonoOn g (Icc 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
          rw [(hg_deriv t ht_Icc).deriv, ← hg'_zero]
          exact hg'_mono (left_mem_Icc.mpr zero_le_one) ht_Icc ht.1
    have h01 : g 0 < g 1 :=
      hg_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
    simpa [g, γ_seg, h] using h01
  -- Knot avoidance and positive definiteness of `M(θ₀)`, `U(θ₀)`, and `Σ(θ₀)`
  obtain ⟨hpr_θ₀, hM_pd, _⟩ := hΘ₀_props θ₀ hθ₀_mem
  have hknot_θ₀ (cell : Fin 3 × Fin 3) :
      (pearsonResidual (f' cell) (polychoricProb θ₀ cell) : EReal) ≠ c.toEReal :=
    pearsonResidual_coe_ne_toEReal_iff.mpr (Or.inr (hc_toReal ▸ (hpr_θ₀ cell).ne))
  have hle_c (cell : Fin 3 × Fin 3) :
      ENNReal.ofReal (pearsonResidual (f' cell) (polychoricProb θ₀ cell)) ≤ c := by
    rw [← ENNReal.ofReal_toReal hc_top, hc_toReal]
    exact ENNReal.ofReal_le_ofReal (hpr_θ₀ cell).le
  have hU_pd : (polychoricScoreCovMatrix c θ₀ f').PosDef :=
    posDef_polychoricScoreCovMatrix_of_atMostOne_gt (by norm_num) (by norm_num) c
      (hΘ₀_sub_open hθ₀_mem) hf'_pos hf'_sum ⟨(0, 0), fun cell _ ↦ hle_c cell⟩
  have hSig_pd : (polychoricSandwichCov c θ₀ f').PosDef :=
    posDef_polychoricSandwichCov c
      (isUnit_iff_ne_zero.mpr hM_pd.det_pos.ne') hU_pd
  exact ⟨θ_star, ε, H, Θ₀, θ₀, hθ_star, hε, hH_prob, hH_misspec, hΘ₀_sub_open, hΘ₀_compact,
    hθ₀_mem, hθ₀_int, huniq, hknot_θ₀, hM_pd, hU_pd, hSig_pd⟩

/-- Active-downweighting `3 × 3` witness at `c = 3 / 5` (`0.6`) and `ε = 1 / 4`: for
`θ_* = mkPolychoricParam 0 ![-1, 1] ![-1, 1]` and point-mass contamination `H = δ_{(-2, -2)}`,
cell `(0, 0)` has Pearson residual strictly above `3 / 5` (so its weighted score column is actively
zeroed out), all 8 remaining cells have Pearson residual `-1 / 4 < 3 / 5`, all 9 cells avoid the
discrepancy knot `3 / 5`, and the score covariance matrix `U(θ_*)` remains strictly positive
definite. -/
theorem exists_active_downweighting_posDef_witness_3x3 :
    let c : ℝ≥0∞ := ((3 / 5 : ℝ≥0) : ℝ≥0∞)
    let θ_star : PolychoricParam 3 3 := mkPolychoricParam 0 ![-1, 1] ![-1, 1]
    let H : Measure (ℝ × ℝ) := Measure.dirac ((-2 : ℝ), (-2 : ℝ))
    let f : Fin 3 × Fin 3 → ℝ := contaminatedCellProb θ_star (1 / 4) H
    θ_star ∈ polychoricParamSet 3 3 ∧
      (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) ∧
      IsProbabilityMeasure H ∧
      (3 / 5 : ℝ) < pearsonResidual (f (0, 0)) (polychoricProb θ_star (0, 0)) ∧
      weightedPolychoricScore c θ_star f (0, 0) = 0 ∧
      (∀ cell : Fin 3 × Fin 3, cell ≠ (0, 0) →
        pearsonResidual (f cell) (polychoricProb θ_star cell) = -1 / 4) ∧
      (∀ cell : Fin 3 × Fin 3,
        (pearsonResidual (f cell) (polychoricProb θ_star cell) : EReal) ≠ c.toEReal) ∧
      (polychoricScoreCovMatrix c θ_star f).PosDef := by
  intro c θ_star H f
  have hc_top : c ≠ ⊤ := ENNReal.coe_ne_top
  have hc_toReal : c.toReal = 3 / 5 := by norm_num [c]
  have hθ_star : θ_star ∈ polychoricParamSet 3 3 := by
    rw [mem_polychoricParamSet_iff]
    refine ⟨by norm_num [θ_star], ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [θ_star] at hij ⊢
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [θ_star] at hij ⊢
  have hH_prob : IsProbabilityMeasure H := inferInstance
  have hdisc_neg2 : ordinalDiscretize ![-1, (1 : ℝ)] (-2 : ℝ) = (0 : Fin 3) := by
    have hsm : StrictMono (![-1, (1 : ℝ)] : Fin 2 → ℝ) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rw [ordinalDiscretize_eq_iff hsm, show (0 : Fin 3).castSucc = 0 from rfl,
      show (0 : Fin 3).succ = ⟨(0 : Fin 2).val + 1, by omega⟩ from rfl,
      extendedThresh_zero, extendedThresh_succ_cast]
    exact ⟨bot_le, EReal.coe_lt_coe_iff.mpr (by norm_num)⟩
  have hbiv_neg2 :
      bivariateDiscretize (rowThreshVec θ_star) (colThreshVec θ_star) (-2, -2) = (0, 0) := by
    simp [bivariateDiscretize_def, θ_star, hdisc_neg2]
  have hth_mono := (mem_polychoricParamSet_iff.mp hθ_star).2
  have hrow_sm : StrictMono (rowThreshVec θ_star) := by rw [rowThreshVec_def]; exact hth_mono.1
  have hcol_sm : StrictMono (colThreshVec θ_star) := by rw [colThreshVec_def]; exact hth_mono.2
  have hf_formula (cell : Fin 3 × Fin 3) :
      f cell = (3 / 4) * polychoricProb θ_star cell +
        if cell = (0, 0) then (1 / 4 : ℝ) else 0 := by
    dsimp only [f]
    rw [contaminatedCellProb_def, contaminatedCellProbGen_def,
      ← bivariateDiscretize_preimage_singleton (a := rowThreshVec θ_star)
        (b := colThreshVec θ_star) hrow_sm hcol_sm]
    let S := bivariateDiscretize (rowThreshVec θ_star) (colThreshVec θ_star) ⁻¹' {cell}
    have hS : MeasurableSet S :=
      (measurable_bivariateDiscretize _ _) (measurableSet_singleton cell)
    have hdir : H.real S = if cell = (0, 0) then (1 : ℝ) else 0 := by
      dsimp only [H]
      rw [Measure.real, Measure.dirac_apply' _ hS]
      by_cases h00 : cell = (0, 0)
      · subst h00; simp [S, hbiv_neg2]
      · simp [S, h00, hbiv_neg2, Ne.symm h00]
    change (1 - 1 / 4) * polychoricProb θ_star cell + (1 / 4) * H.real S = _
    rw [hdir]
    split_ifs <;> ring
  -- Cell `(0, 0)` exceeds `3 / 5`
  have hp00_pos : 0 < polychoricProb θ_star (0, 0) := polychoricProb_pos hθ_star (0, 0)
  have hp00_lt : polychoricProb θ_star (0, 0) < 1 / 4 := by
    have h00_eq : ((0 : Fin 3), (0 : Fin 3)) = (⟨0, by omega⟩, ⟨0, by omega⟩) := rfl
    have hidx0 : (⟨0, by omega⟩ : Fin (3 - 1)) = (0 : Fin 2) := rfl
    rw [h00_eq, polychoricProb_zero_zero (by norm_num) (by norm_num) θ_star, hidx0]
    simp only [θ_star, mkPolychoricParam_corr, mkPolychoricParam_rowThresh,
      mkPolychoricParam_colThresh, Matrix.cons_val_zero, bivariateStdGaussianCdf_zero]
    have hlt_half : cdf (gaussianReal 0 1) (-1) < 1 / 2 := by
      have := strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num : (-1 : ℝ) < 0)
      rwa [cdf_gaussianReal_self 0 one_ne_zero] at this
    have hpos_cdf : 0 < cdf (gaussianReal 0 1) (-1) := cdf_gaussianReal_pos 0 one_ne_zero (-1)
    nlinarith
  have hpr00_gt : (3 / 5 : ℝ) < pearsonResidual (f (0, 0)) (polychoricProb θ_star (0, 0)) := by
    rw [pearsonResidual_def, hf_formula (0, 0), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hp_ne : polychoricProb θ_star (0, 0) ≠ 0 := hp00_pos.ne'
    have h1 : ((3 / 4) * polychoricProb θ_star (0, 0) + 1 / 4) /
        polychoricProb θ_star (0, 0) - 1 =
        (1 / 4) / polychoricProb θ_star (0, 0) - 1 / 4 := by field_simp [hp_ne]; ring
    rw [h1]
    have hgt1 : (1 : ℝ) < (1 / 4) / polychoricProb θ_star (0, 0) :=
      (one_lt_div hp00_pos).mpr hp00_lt
    linarith
  have hgt_enn :
      c < ENNReal.ofReal (pearsonResidual (f (0, 0)) (polychoricProb θ_star (0, 0))) := by
    rw [← ENNReal.ofReal_toReal hc_top, hc_toReal]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num) |>.mpr hpr00_gt
  have hw00_zero : weightedPolychoricScore c θ_star f (0, 0) = 0 :=
    weightedPolychoricScore_of_gt hgt_enn
  -- All 8 remaining cells have Pearson residual `-1 / 4`
  have hpr_other : ∀ cell : Fin 3 × Fin 3, cell ≠ (0, 0) →
      pearsonResidual (f cell) (polychoricProb θ_star cell) = -1 / 4 := fun cell hne ↦ by
    have hp_ne : polychoricProb θ_star cell ≠ 0 := (polychoricProb_pos hθ_star cell).ne'
    rw [pearsonResidual_def, hf_formula cell, ite_eq_right_iff.mpr fun h ↦ absurd h hne, add_zero]
    field_simp [hp_ne]; norm_num
  have hknot : ∀ cell : Fin 3 × Fin 3,
      (pearsonResidual (f cell) (polychoricProb θ_star cell) : EReal) ≠ c.toEReal := fun cell ↦ by
    rw [pearsonResidual_coe_ne_toEReal_iff, hc_toReal]
    by_cases h00 : cell = (0, 0)
    · subst h00; exact Or.inr hpr00_gt.ne'
    · rw [hpr_other cell h00]; exact Or.inr (by norm_num)
  have hf_pos (cell : Fin 3 × Fin 3) : 0 < f cell :=
    contaminatedCellProb_pos hθ_star ⟨by norm_num, by norm_num⟩ H cell
  have hf_sum : ∑ cell : Fin 3 × Fin 3, f cell = 1 :=
    sum_contaminatedCellProb hθ_star (1 / 4) H
  have hU_pd : (polychoricScoreCovMatrix c θ_star f).PosDef :=
    posDef_polychoricScoreCovMatrix_of_atMostOne_gt (by norm_num) (by norm_num) c hθ_star
      hf_pos hf_sum ⟨(0, 0), fun cell hne ↦ by
        rw [hpr_other cell hne, ENNReal.ofReal_of_nonpos (by norm_num)]; exact zero_le⟩
  exact ⟨hθ_star, ⟨by norm_num, by norm_num⟩, hH_prob, hpr00_gt, hw00_zero, hpr_other, hknot,
    hU_pd⟩

end Papers.arxiv_2407_18835
