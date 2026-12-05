module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sohail Reddy, Hillary Fairbanks,
   "Accelerating Multilevel Markov Chain Monte Carlo Using Machine Learning Models",
   arXiv:2405.11179 (v1), https://arxiv.org/abs/2405.11179. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11179.MultilevelMCMC
public import PaperLib.Probability.MonteCarlo.Ergodicity

import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Stationary-Distribution Consistency, Ergodicity, and Multilevel Hierarchy Witnesses

This module formalizes Remark 3 (`main.tex` lines 741–743), total-variation ergodicity uniqueness,
the unfiltered surrogate non-invariance witness, the counterexample refuting the literal full-vector
preconditioned Crank–Nicolson scaling in Algorithm 2 (`\label{Alg:HMCMC}`, lines 648–651 and
718–722), and the joint two-level finite-element filtered MLDA witness for Sohail Reddy and Hillary
Fairbanks, *Accelerating Multilevel Markov Chain Monte Carlo Using Machine Learning Models*
(`arXiv:2405.11179v1`), under standard Lean axioms.

## Main declarations

- **Stationary-distribution consistency and total-variation ergodicity uniqueness**:
  `Papers.arxiv_2405_11179.eq_of_invariant_of_tendsto_tvDist`,
  `Papers.arxiv_2405_11179.filtered_and_reference_hierarchy_shared_stationarity`,
  `Papers.arxiv_2405_11179.ergodic_mhKernel_stationary_unique`.
- **Unfiltered surrogate non-invariance and literal full-vector pCN counterexamples**:
  `Papers.arxiv_2405_11179.not_invariant_unfiltered_surrogate_witness`,
  `Papers.arxiv_2405_11179.literalMLDAProposalKernel`,
  `Papers.arxiv_2405_11179.literalMLDAKernel`,
  `Papers.arxiv_2405_11179.not_isReversible_literalMLDA_twoLevel_witness`.
- **Joint end-to-end two-level finite-element hierarchy witness**:
  `Papers.arxiv_2405_11179.filteredMLDA_twoLevel_witness`.

## Source correspondence

- `main.tex` (`arXiv:2405.11179v1`), `\label{subsec:MCMC:ML}`
  (Section 2.2, lines 648–651, 718–722, 731–736, and 741–743):
  - Remark 3 and stationary-distribution consistency across filtered and PDE-only hierarchies
    (lines 741–743): `eq_of_invariant_of_tendsto_tvDist`,
    `filtered_and_reference_hierarchy_shared_stationarity`,
    `ergodic_mhKernel_stationary_unique`, `not_invariant_unfiltered_surrogate_witness`,
    `filteredMLDA_twoLevel_witness`.
  - Literal full-vector pCN scaling discrepancy in Algorithm 2 (`\label{Alg:HMCMC}`, lines 648–651
    and 718–722) vs. Lemma 1 (lines 731–736): `literalMLDAProposalKernel`, `literalMLDAKernel`,
    `not_isReversible_literalMLDA_twoLevel_witness`.

## Formalization Notes

- **Section 2.2, lines 648–651, Algorithm 2 (`\label{Alg:HMCMC}`, lines 718–722), and Lemma 1
  (lines 731–736) of `arXiv:2405.11179v1`**: Applying $\vec{\zeta}_L^P =
  \sqrt{1 - \beta^2}\,\vec{\zeta}_L^C + \beta\,\widetilde{\zeta}_L$ to the entire conditioned
  vector $\widetilde{\zeta}_L$ (modeled by `literalMLDAProposalKernel` and `literalMLDAKernel`)
  scales the coarse projection to $P^T \vec{\zeta}_L^P = \sqrt{1 - \beta^2}\,\vec{\zeta}_\ell^C +
  \beta\,\vec{\zeta}_\ell^\star \neq \vec{\zeta}_\ell^\star$ for $|\beta| < 1$ and fails both
  detailed balance and invariance on a nontrivial Gaussian-observation two-level hierarchy
  (`not_isReversible_literalMLDA_twoLevel_witness`), whereas the complement-only MLDA kernel
  `mldaKernel` satisfies both (`filteredMLDA_twoLevel_witness`). See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11179

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace Matrix ProbabilityTheory

section ErgodicityAndWitnesses

/-- Uniqueness of stationary distribution under total-variation ergodicity: if a Markov kernel
$K$ leaves a probability measure $\pi$ invariant and converges in total variation distance from
$\pi$ to a probability measure $\pi'$, then $\pi = \pi'$. -/
theorem eq_of_invariant_of_tendsto_tvDist {Θ : Type*} [MeasurableSpace Θ]
    {K : Kernel Θ Θ} {π_target π' : Measure Θ}
    [IsFiniteMeasure π_target] [IsFiniteMeasure π']
    (hinv : K.Invariant π_target)
    (htend : Tendsto (fun n : ℕ ↦ tvDist ((K ^ n : Kernel Θ Θ) ∘ₘ π_target) π') atTop (𝓝 0)) :
    π_target = π' := by
  have hconst : (fun n : ℕ ↦ tvDist ((K ^ n : Kernel Θ Θ) ∘ₘ π_target) π') =
      fun _ ↦ tvDist π_target π' := by
    funext n
    rw [hinv.pow_comp n]
  rw [hconst] at htend
  have hzero : tvDist π_target π' = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  exact tvDist_eq_zero_iff.mp hzero

/-- Shared stationary posterior across filtered and reference PDE-only hierarchies: for noise
standard deviation $\sigma_\eta > 0$ on a nested two-level hierarchy, both the reference PDE-only
sampler (`stageOneMHKernel` on level 0 + `mldaKernel` on level 1) and the ML-augmented filtered
sampler (`filteredMHKernel` on level 0 + `mldaKernel` on level 1) leave the exact same coarse and
fine normalized posteriors invariant. -/
theorem filtered_and_reference_hierarchy_shared_stationarity
    {κ_c κ_f Y : Type*} [Fintype κ_c] [DecidableEq κ_c] [Fintype κ_f] [DecidableEq κ_f]
    [SeminormedAddCommGroup Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ} {P : Matrix κ_f κ_c ℝ}
    (hWc : W_c.PosDef) (hWf : W_f.PosDef) (hcompat : Pᵀ * W_f * P = W_c)
    {β_c β_f : ℝ} (hβc : |β_c| ≤ 1) (hβf : |β_f| ≤ 1)
    {F_hat_c F_c : EuclideanSpace ℝ κ_c → Y} {F_f : EuclideanSpace ℝ κ_f → Y}
    (hFhatc : Measurable F_hat_c) (hFc : Measurable F_c) (hFf : Measurable F_f)
    (y_obs : Y) {σ_η : ℝ} (hσ : 0 < σ_η) (T : ℕ) :
    let μ_c := multivariateGaussian 0 W_c
    let μ_f := multivariateGaussian 0 W_f
    let L_hat_c := gaussianObsLikelihood F_hat_c y_obs σ_η
    let L_c := gaussianObsLikelihood F_c y_obs σ_η
    let L_f := gaussianObsLikelihood F_f y_obs σ_η
    let Q_c := pcnProposalKernel μ_c β_c 0
    let K_ref_c := stageOneMHKernel Q_c L_c
    let K_filt_c := filteredMHKernel Q_c L_hat_c L_c
    let K_ref_f := mldaKernel W_c W_f P (K_ref_c ^ T) β_f L_c L_f
    let K_filt_f := mldaKernel W_c W_f P (K_filt_c ^ T) β_f L_c L_f
    let π_c := normalizedDensityMeasure μ_c L_c
    let π_f := normalizedDensityMeasure μ_f L_f
    K_ref_c.Invariant π_c ∧ K_filt_c.Invariant π_c ∧
      K_ref_f.Invariant π_f ∧ K_filt_f.Invariant π_f := by
  intro μ_c μ_f L_hat_c L_c L_f Q_c K_ref_c K_filt_c K_ref_f K_filt_f π_c π_f
  have hLc := measurable_gaussianObsLikelihood hFc y_obs σ_η
  have hLhatc := measurable_gaussianObsLikelihood hFhatc y_obs σ_η
  have hLf := measurable_gaussianObsLikelihood hFf y_obs σ_η
  have hQc := isReversible_pcnProposalKernel_multivariateGaussian W_c hβc
  have _ : IsMarkovKernel K_ref_c := isMarkovKernel_stageOneMHKernel Q_c hLc
  have _ : IsMarkovKernel K_filt_c := isMarkovKernel_filteredMHKernel Q_c hLhatc hLc
  have _ : IsMarkovKernel K_ref_f := isMarkovKernel_mldaKernel W_c W_f P (K_ref_c ^ T) β_f hLc hLf
  have _ : IsMarkovKernel K_filt_f :=
    isMarkovKernel_mldaKernel W_c W_f P (K_filt_c ^ T) β_f hLc hLf
  have href_c_unnorm : K_ref_c.IsReversible (μ_c.withDensity L_c) := by
    rw [show K_ref_c = acceptRejectKernel Q_c (targetRatioAcceptProb L_c) from
      stageOneMHKernel_def Q_c L_c]
    exact isReversible_acceptRejectKernel_withDensity hQc hLc
      (fun ζ ↦ gaussianObsLikelihood_ne_top F_c y_obs σ_η ζ)
  have href_c_rev : K_ref_c.IsReversible π_c := by
    rw [show π_c = (∫⁻ x, L_c x ∂μ_c)⁻¹ • μ_c.withDensity L_c from
      normalizedDensityMeasure_def μ_c L_c]
    exact isReversible_smul_measure href_c_unnorm _
  have hfilt_c_rev : K_filt_c.IsReversible π_c :=
    isReversible_filteredPCN_gaussianObs W_c hβc hFhatc hFc y_obs hσ
  have _ : SigmaFinite (μ_c.withDensity L_c) :=
    SigmaFinite.withDensity_of_ne_top' (fun ζ ↦ gaussianObsLikelihood_ne_top F_c y_obs σ_η ζ)
  have href_f_rev : K_ref_f.IsReversible π_f :=
    isReversible_mldaKernel_normalizedDensityMeasure hWc hWf hcompat hβf hLc hLf
      (fun ζ ↦ gaussianObsLikelihood_ne_top F_c y_obs σ_η ζ)
      (fun ζ ↦ gaussianObsLikelihood_ne_top F_f y_obs σ_η ζ)
      (isReversible_pow_kernel href_c_unnorm T)
      (ae_of_all _ fun ζ h0 ↦
        absurd h0 (gaussianObsLikelihood_pos F_c y_obs σ_η (coarseModeProj P ζ)).ne')
  have hfilt_f_rev : K_filt_f.IsReversible π_f :=
    isReversible_mldaKernel_filteredPCN_gaussianObs hWc hWf hcompat hβc hβf hFhatc hFc hFf
      y_obs hσ T
  exact ⟨href_c_rev.invariant, hfilt_c_rev.invariant, href_f_rev.invariant, hfilt_f_rev.invariant⟩

/-- Ergodic convergence to the unique posterior for everywhere-positive MH kernels: connecting to
`ProbabilityTheory.tendsto_tvDist_pow_gaussianRWMHKernel_comp_zero`, any invariant probability
measure of an everywhere-positive integrable Gaussian RWMH chain equals the normalized target
posterior. -/
theorem ergodic_mhKernel_stationary_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {πHat : EuclideanSpace ℝ ι → ℝ} (hπ_meas : Measurable πHat)
    (hπ_pos : ∀ x, 0 < πHat x) (hπ_int : Integrable πHat volume)
    {σ : ℝ} (hσ : 0 < σ)
    {π' : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure π']
    (hinv : (gaussianRWMHKernel πHat σ).Invariant π') :
    π' = normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (πHat x)) := by
  have _ : IsProbabilityMeasure
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (πHat x))) :=
    isProbabilityMeasure_normalizedDensityMeasure_ofReal
      (NeZero.ne volume) hπ_meas hπ_pos hπ_int
  exact eq_of_invariant_of_tendsto_tvDist hinv
    (tendsto_tvDist_pow_gaussianRWMHKernel_comp_zero hπ_meas hπ_pos hπ_int hσ π')

/-- Failure of target stationarity for unfiltered surrogate sampling: on the 1D Gaussian prior
$\mu_0 = \mathcal{N}(0, 1)$, comparing true forward map $F(\zeta) = \zeta$ against constant
inaccurate surrogate $\widehat{F}(\zeta) = 0$ with observation $y_{\mathrm{obs}} = 1$ and
$\sigma_\eta = 1$, the unfiltered surrogate chain `stageOneMHKernel` ($\beta = 1$) leaves $\mu_0$
invariant but does not leave the true posterior $\pi_{\mathrm{true}}$ invariant, whereas
`filteredMHKernel` is reversible and invariant with respect to $\pi_{\mathrm{true}}$. -/
theorem not_invariant_unfiltered_surrogate_witness :
    let μ₀ : Measure ℝ := gaussianReal 0 1
    let L_hat : ℝ → ℝ≥0∞ := gaussianObsLikelihood (fun _ : ℝ ↦ (0 : ℝ)) 1 1
    let L_true : ℝ → ℝ≥0∞ := gaussianObsLikelihood (id : ℝ → ℝ) 1 1
    let Q : Kernel ℝ ℝ := pcnProposalKernel μ₀ 1 0
    let π_true : Measure ℝ := normalizedDensityMeasure μ₀ L_true
    (stageOneMHKernel Q L_hat).Invariant μ₀ ∧
      π_true ≠ μ₀ ∧
      ¬ (stageOneMHKernel Q L_hat).Invariant π_true ∧
      (filteredMHKernel Q L_hat L_true).IsReversible π_true ∧
      (filteredMHKernel Q L_hat L_true).Invariant π_true := by
  intro μ₀ L_hat L_true Q π_true
  have hQ_const : Q = Kernel.const ℝ μ₀ := by
    ext x s hs
    rw [show Q = pcnProposalKernel μ₀ 1 0 from rfl, pcnProposalKernel_apply, Kernel.const_apply]
    have hfun : pcnProposalMap (1 : ℝ) (0 : ℝ) x = id := by
      funext z; exact pcnProposalMap_one_step 0 x z
    rw [hfun, Measure.map_id]
  have hLhat_const : ∀ x y : ℝ, targetRatioAcceptProb L_hat x y = 1 := fun x y ↦ by
    have hconst : L_hat x = L_hat y := by
      simp only [L_hat, gaussianObsLikelihood_apply, gaussianMisfitPotential_apply]
    rw [targetRatioAcceptProb_def, hconst]
    have hne := gaussianObsLikelihood_ne_top (fun _ : ℝ ↦ (0 : ℝ)) 1 1 y
    by_cases hy : L_hat y = 0
    · simp [hy]
    · simp [hy, ENNReal.div_self hy hne]
  have hstage1_eq : stageOneMHKernel Q L_hat = Kernel.const ℝ μ₀ := by
    have hα : targetRatioAcceptProb L_hat = 1 := funext₂ hLhat_const
    rw [stageOneMHKernel_def, hα, acceptRejectKernel_one, hQ_const]
  have hinv_prior : (stageOneMHKernel Q L_hat).Invariant μ₀ := by
    rw [hstage1_eq]
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp [Kernel.const_apply]
  have hZ_pos : 0 < ∫⁻ x, L_true x ∂μ₀ := by
    have hmeas_L : Measurable L_true := measurable_gaussianObsLikelihood measurable_id 1 1
    have hne : ∫⁻ x, L_true x ∂μ₀ ≠ 0 := by
      intro hzero
      have hae : L_true =ᵐ[μ₀] 0 := (lintegral_eq_zero_iff hmeas_L).mp hzero
      have hne_zero : μ₀ ≠ 0 := IsProbabilityMeasure.ne_zero μ₀
      have hfalse : ∀ᵐ x ∂μ₀, False :=
        hae.mono fun x hx ↦ (gaussianObsLikelihood_pos (id : ℝ → ℝ) 1 1 x).ne' hx
      exact hne_zero (ae_iff.mp hfalse |> fun h ↦ by
        rw [← Measure.measure_univ_eq_zero]
        simp at h)
    exact pos_iff_ne_zero.mpr hne
  have hZ_top : ∫⁻ x, L_true x ∂μ₀ ≠ ⊤ := by
    have hle : ∫⁻ x, L_true x ∂μ₀ ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ₀ :=
      lintegral_mono fun x ↦ gaussianObsLikelihood_le_one (id : ℝ → ℝ) 1 1 x
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (hle.trans_eq (by simp))
  have _ : IsProbabilityMeasure π_true :=
    isProbabilityMeasure_normalizedDensityMeasure hZ_pos hZ_top
  have hπ_ne : π_true ≠ μ₀ := by
    intro heq
    have hneg_lt_pos : ∀ x : ℝ, 0 < x → L_true (-x) < L_true x := fun x hx ↦ by
      rw [show L_true (-x) = ENNReal.ofReal (Real.exp (-gaussianMisfitPotential 1 1 (-x))) from
          gaussianObsLikelihood_apply id 1 1 (-x),
        show L_true x = ENNReal.ofReal (Real.exp (-gaussianMisfitPotential 1 1 x)) from
          gaussianObsLikelihood_apply id 1 1 x,
        ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp, neg_lt_neg_iff,
        gaussianMisfitPotential_apply, gaussianMisfitPotential_apply]
      have hsq : ‖x - (1 : ℝ)‖ ^ 2 < ‖-x - (1 : ℝ)‖ ^ 2 := by
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith
      linarith
    have hmean_prior : ∫ x, x ∂μ₀ = 0 := integral_id_gaussianReal
    have hL_meas : Measurable L_true := measurable_gaussianObsLikelihood measurable_id 1 1
    have hmean_post : ∫ x, x ∂π_true = (∫ x, (L_true x).toReal * x ∂μ₀) /
        (∫⁻ x, L_true x ∂μ₀).toReal :=
      integral_normalizedDensityMeasure μ₀ hL_meas hZ_top id
    have hint_neg : Integrable (fun x : ℝ ↦ (L_true x).toReal * x) μ₀ := by
      have hid_int : Integrable (id : ℝ → ℝ) μ₀ :=
        (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
      refine hid_int.norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact ((hL_meas.ennreal_toReal).mul measurable_id).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        have hle1 : (L_true x).toReal ≤ 1 := by
          exact (ENNReal.toReal_mono ENNReal.one_ne_top
            (gaussianObsLikelihood_le_one (id : ℝ → ℝ) 1 1 x)).trans_eq ENNReal.toReal_one
        calc
          (L_true x).toReal * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg x)
          _ = ‖id x‖ := by simp [Real.norm_eq_abs]
    have hsymm_prior : μ₀.map (fun x : ℝ ↦ -x) = μ₀ := by
      rw [show μ₀ = gaussianReal 0 1 from rfl, gaussianReal_map_neg, neg_zero]
    have hpair : 2 * ∫ x, (L_true x).toReal * x ∂μ₀ =
        ∫ x, ((L_true x).toReal - (L_true (-x)).toReal) * x ∂μ₀ := by
      have hneg_eq : ∫ x, (L_true (-x)).toReal * (-x) ∂μ₀ = ∫ x, (L_true x).toReal * x ∂μ₀ := by
        have h := integral_map (μ := μ₀) (φ := fun x : ℝ ↦ -x)
          (f := fun x ↦ (L_true x).toReal * x)
          measurable_neg.aemeasurable
          (by rw [hsymm_prior]; exact hint_neg.aestronglyMeasurable)
        rw [hsymm_prior] at h
        exact h.symm
      have hint_comp : Integrable (fun x : ℝ ↦ (L_true (-x)).toReal * x) μ₀ := by
        have h1 : Integrable (fun x : ℝ ↦ (L_true (-x)).toReal * (-x)) μ₀ :=
          (integrable_map_measure (μ := μ₀) (f := fun x : ℝ ↦ -x)
            (g := fun x ↦ (L_true x).toReal * x)
            (by rw [hsymm_prior]; exact hint_neg.aestronglyMeasurable)
            measurable_neg.aemeasurable).mp (by rwa [hsymm_prior])
        simpa [mul_neg] using h1.neg
      have hsub := integral_sub hint_neg hint_comp
      have hfun : (fun x : ℝ ↦ ((L_true x).toReal - (L_true (-x)).toReal) * x) =
          (fun x : ℝ ↦ (L_true x).toReal * x - (L_true (-x)).toReal * x) := by
        funext x; ring
      rw [hfun, hsub]
      have hneg_simp : ∫ x, (L_true (-x)).toReal * x ∂μ₀ = -∫ x, (L_true x).toReal * x ∂μ₀ := by
        have h2 : ∫ x, (L_true (-x)).toReal * (-x) ∂μ₀ = -∫ x, (L_true (-x)).toReal * x ∂μ₀ := by
          simp_rw [mul_neg, integral_neg]
        linarith
      linarith
    have hpos_int : 0 < ∫ x, ((L_true x).toReal - (L_true (-x)).toReal) * x ∂μ₀ := by
      have hnn : ∀ x : ℝ, 0 ≤ ((L_true x).toReal - (L_true (-x)).toReal) * x := fun x ↦ by
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · have hlt := hneg_lt_pos (-x) (neg_pos.mpr hx)
          rw [neg_neg] at hlt
          have hlt_r : (L_true x).toReal < (L_true (-x)).toReal :=
            (ENNReal.toReal_lt_toReal (gaussianObsLikelihood_ne_top _ 1 1 x)
              (gaussianObsLikelihood_ne_top _ 1 1 (-x))).mpr hlt
          nlinarith
        · simp
        · have hlt := hneg_lt_pos x hx
          have hlt_r : (L_true (-x)).toReal < (L_true x).toReal :=
            (ENNReal.toReal_lt_toReal (gaussianObsLikelihood_ne_top _ 1 1 (-x))
              (gaussianObsLikelihood_ne_top _ 1 1 x)).mpr hlt
          nlinarith
      have hpos_on : ∀ x ∈ Set.Ioi (0 : ℝ),
          0 < ((L_true x).toReal - (L_true (-x)).toReal) * x := fun x hx ↦ by
        have hlt := hneg_lt_pos x hx
        have hlt_r : (L_true (-x)).toReal < (L_true x).toReal :=
          (ENNReal.toReal_lt_toReal (gaussianObsLikelihood_ne_top _ 1 1 (-x))
            (gaussianObsLikelihood_ne_top _ 1 1 x)).mpr hlt
        exact mul_pos (sub_pos.mpr hlt_r) hx
      have hint_diff :
          Integrable (fun x : ℝ ↦ ((L_true x).toReal - (L_true (-x)).toReal) * x) μ₀ := by
        have hfun : (fun x : ℝ ↦ ((L_true x).toReal - (L_true (-x)).toReal) * x) =
            (fun x : ℝ ↦ (L_true x).toReal * x - (L_true (-x)).toReal * x) := by
          funext x; ring
        rw [hfun]
        have hint_comp : Integrable (fun x : ℝ ↦ (L_true (-x)).toReal * x) μ₀ := by
          have h1 : Integrable (fun x : ℝ ↦ (L_true (-x)).toReal * (-x)) μ₀ :=
            (integrable_map_measure (μ := μ₀) (f := fun x : ℝ ↦ -x)
              (g := fun x ↦ (L_true x).toReal * x)
              (by rw [hsymm_prior]; exact hint_neg.aestronglyMeasurable)
              measurable_neg.aemeasurable).mp (by rwa [hsymm_prior])
          simpa [mul_neg] using h1.neg
        exact hint_neg.sub hint_comp
      have hset_pos : 0 < μ₀ (Set.Ioi 0) := by
        rw [show μ₀ = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
          withDensity_apply _ measurableSet_Ioi]
        refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
        have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), gaussianPDF 0 1 x = 0 :=
          (lintegral_eq_zero_iff (measurable_gaussianPDF 0 1)).mp h0
        have hfalse : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), False :=
          hae.mono fun x hx ↦ (gaussianPDF_pos 0 one_ne_zero x).ne' hx
        have hvol0 : volume (Set.Ioi (0 : ℝ)) = 0 := by
          have h1 := ae_iff.mp hfalse
          simp at h1
        have hvol_pos : 0 < volume (Set.Ioi (0 : ℝ)) :=
          isOpen_Ioi.measure_pos volume ⟨1, zero_lt_one⟩
        exact hvol_pos.ne' hvol0
      have hle_set : ∫ x in Set.Ioi (0 : ℝ), ((L_true x).toReal - (L_true (-x)).toReal) * x ∂μ₀ ≤
          ∫ x, ((L_true x).toReal - (L_true (-x)).toReal) * x ∂μ₀ :=
        setIntegral_le_integral hint_diff (ae_of_all _ hnn)
      have hstrict : 0 < ∫ x in Set.Ioi (0 : ℝ),
          ((L_true x).toReal - (L_true (-x)).toReal) * x ∂μ₀ :=
        (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦ hnn x)
          hint_diff.integrableOn).mpr (by
            have hsub : Set.Ioi (0 : ℝ) ⊆
                Function.support (fun x ↦ ((L_true x).toReal - (L_true (-x)).toReal) * x) :=
              fun x hx ↦ (hpos_on x hx).ne'
            have hinter : Function.support
                (fun x ↦ ((L_true x).toReal - (L_true (-x)).toReal) * x) ∩ Set.Ioi 0 = Set.Ioi 0 :=
              Set.inter_eq_right.mpr hsub
            rw [hinter]
            exact hset_pos)
      exact hstrict.trans_le hle_set
    have hmean_pos : 0 < ∫ x, x ∂π_true := by
      rw [hmean_post]
      exact div_pos (by linarith) (ENNReal.toReal_pos hZ_pos.ne' hZ_top)
    rw [heq, hmean_prior] at hmean_pos
    exact lt_irrefl 0 hmean_pos
  have hnot_inv : ¬ (stageOneMHKernel Q L_hat).Invariant π_true := by
    intro hinv
    have hbind : (stageOneMHKernel Q L_hat) ∘ₘ π_true = μ₀ := by
      rw [hstage1_eq]
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
      simp [Kernel.const_apply]
    have heq : π_true = μ₀ := hinv.def.symm.trans hbind
    exact hπ_ne heq
  have hQ_rev : Q.IsReversible μ₀ :=
    isReversible_pcnProposalKernel_zero integral_id_gaussianReal (by norm_num)
  have hfilt_rev : (filteredMHKernel Q L_hat L_true).IsReversible π_true :=
    isReversible_filteredMHKernel_normalizedDensityMeasure hQ_rev
      (measurable_gaussianObsLikelihood measurable_const 1 1)
      (measurable_gaussianObsLikelihood measurable_id 1 1)
      (fun _ ↦ gaussianObsLikelihood_ne_top _ 1 1 _)
      (fun _ ↦ gaussianObsLikelihood_ne_top _ 1 1 _)
      (ae_of_all _ fun ζ h0 ↦ absurd h0 (gaussianObsLikelihood_pos _ 1 1 ζ).ne')
  have _ : IsMarkovKernel (filteredMHKernel Q L_hat L_true) :=
    isMarkovKernel_filteredMHKernel Q
      (measurable_gaussianObsLikelihood measurable_const 1 1)
      (measurable_gaussianObsLikelihood measurable_id 1 1)
  exact ⟨hinv_prior, hπ_ne, hnot_inv, hfilt_rev, hfilt_rev.invariant⟩

/-- Unrepaired full-vector pCN multilevel proposal kernel corresponding to the literal algebraic
update $\zeta_L^P = \sqrt{1 - \beta^2}\,\zeta_L^C + \beta\,\widetilde{\zeta}_L$ applied to the
entire conditioned source vector $\widetilde{\zeta}_L = \mathrm{hierarchicalMerge}(\zeta_\ell^\star,
\zeta_f)$ rather than solely to the orthogonal fine complement. -/
def literalMLDAProposalKernel {κ_c κ_f : Type*} [Fintype κ_c] [DecidableEq κ_c]
    [Fintype κ_f] [DecidableEq κ_f] (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (K_coarse : Kernel (EuclideanSpace ℝ κ_c) (EuclideanSpace ℝ κ_c))
    (β : ℝ) :
    Kernel (EuclideanSpace ℝ κ_f) (EuclideanSpace ℝ κ_f) :=
  Kernel.map
    (Kernel.comap
      (jointProductProposal (Kernel.id : Kernel (EuclideanSpace ℝ κ_f) (EuclideanSpace ℝ κ_f))
        (jointProductProposal K_coarse
          (Kernel.const (EuclideanSpace ℝ κ_f) (multivariateGaussian 0 W_f))))
      (fun ζ_C ↦ (ζ_C, (coarseModeProj P ζ_C, ζ_C)))
      (measurable_id.prodMk ((coarseModeProj P).continuous.measurable.prodMk measurable_id)))
    (fun q ↦ pcnProposalMap β 0 q.1 (hierarchicalMerge W_c W_f P q.2))

/-- Definitional expansion of `literalMLDAProposalKernel`. -/
theorem literalMLDAProposalKernel_def {κ_c κ_f : Type*} [Fintype κ_c] [DecidableEq κ_c]
    [Fintype κ_f] [DecidableEq κ_f] (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (K_coarse : Kernel (EuclideanSpace ℝ κ_c) (EuclideanSpace ℝ κ_c))
    (β : ℝ) :
    literalMLDAProposalKernel W_c W_f P K_coarse β =
      Kernel.map
        (Kernel.comap
          (jointProductProposal (Kernel.id : Kernel (EuclideanSpace ℝ κ_f) (EuclideanSpace ℝ κ_f))
            (jointProductProposal K_coarse
              (Kernel.const (EuclideanSpace ℝ κ_f) (multivariateGaussian 0 W_f))))
          (fun ζ_C ↦ (ζ_C, (coarseModeProj P ζ_C, ζ_C)))
          (measurable_id.prodMk ((coarseModeProj P).continuous.measurable.prodMk measurable_id)))
        (fun q ↦ pcnProposalMap β 0 q.1 (hierarchicalMerge W_c W_f P q.2)) := by rfl

/-- Unrepaired delayed-acceptance kernel pairing `literalMLDAProposalKernel` with coarse likelihood
$L_\ell(P^T \zeta_L)$ and fine likelihood $L_L(\zeta_L)$. -/
def literalMLDAKernel {κ_c κ_f : Type*} [Fintype κ_c] [DecidableEq κ_c]
    [Fintype κ_f] [DecidableEq κ_f] (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (K_coarse : Kernel (EuclideanSpace ℝ κ_c) (EuclideanSpace ℝ κ_c))
    (β : ℝ) (L_c : EuclideanSpace ℝ κ_c → ℝ≥0∞) (L_f : EuclideanSpace ℝ κ_f → ℝ≥0∞) :
    Kernel (EuclideanSpace ℝ κ_f) (EuclideanSpace ℝ κ_f) :=
  delayedAcceptanceKernel (literalMLDAProposalKernel W_c W_f P K_coarse β)
    (fun ζ ↦ L_c (coarseModeProj P ζ)) L_f

/-- Definitional expansion of `literalMLDAKernel`. -/
theorem literalMLDAKernel_def {κ_c κ_f : Type*} [Fintype κ_c] [DecidableEq κ_c]
    [Fintype κ_f] [DecidableEq κ_f] (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (K_coarse : Kernel (EuclideanSpace ℝ κ_c) (EuclideanSpace ℝ κ_c))
    (β : ℝ) (L_c : EuclideanSpace ℝ κ_c → ℝ≥0∞) (L_f : EuclideanSpace ℝ κ_f → ℝ≥0∞) :
    literalMLDAKernel W_c W_f P K_coarse β L_c L_f =
      delayedAcceptanceKernel (literalMLDAProposalKernel W_c W_f P K_coarse β)
        (fun ζ ↦ L_c (coarseModeProj P ζ)) L_f := by rfl

private lemma measurable_literalMLDAMap {κ_c κ_f : Type*} [Fintype κ_c] [DecidableEq κ_c]
    [Fintype κ_f] [DecidableEq κ_f] (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (β : ℝ) :
    Measurable (fun q : EuclideanSpace ℝ κ_f × EuclideanSpace ℝ κ_c × EuclideanSpace ℝ κ_f ↦
      pcnProposalMap β 0 q.1 (hierarchicalMerge W_c W_f P q.2)) := by
  have hcont : Continuous
      (fun q : EuclideanSpace ℝ κ_f × EuclideanSpace ℝ κ_c × EuclideanSpace ℝ κ_f ↦
        pcnProposalMap β 0 q.1 (hierarchicalMerge W_c W_f P q.2)) := by
    have hfun : (fun q : EuclideanSpace ℝ κ_f × EuclideanSpace ℝ κ_c × EuclideanSpace ℝ κ_f ↦
        pcnProposalMap β 0 q.1 (hierarchicalMerge W_c W_f P q.2)) =
        fun q ↦ Real.sqrt (1 - β ^ 2) • q.1 +
          β • (coarseSourceLift W_c W_f P q.2.1 + fineComplementProj W_c W_f P q.2.2) := by
      funext q
      rw [pcnProposalMap_zero_mean, hierarchicalMerge_eq_add]
    rw [hfun]
    have h1 : Continuous
        (fun q : EuclideanSpace ℝ κ_f × EuclideanSpace ℝ κ_c × EuclideanSpace ℝ κ_f ↦
          Real.sqrt (1 - β ^ 2) • q.1) :=
      continuous_fst.const_smul (Real.sqrt (1 - β ^ 2))
    have h2 : Continuous
        (fun q : EuclideanSpace ℝ κ_f × EuclideanSpace ℝ κ_c × EuclideanSpace ℝ κ_f ↦
          β • (coarseSourceLift W_c W_f P q.2.1 + fineComplementProj W_c W_f P q.2.2)) :=
      (((coarseSourceLift W_c W_f P).continuous.comp (continuous_fst.comp continuous_snd)).add
        ((fineComplementProj W_c W_f P).continuous.comp
          (continuous_snd.comp continuous_snd))).const_smul β
    exact h1.add h2
  exact hcont.measurable

/-- Counterexample on the concrete two-level finite-element hierarchy (`coarseMass1D` on `Fin 2`,
`fineMass1D` on `Fin 4`, `prolongation1D`) with nontrivial Gaussian-observation forward models
`F_hat_0 ≠ F_0` and `F_1 = F_0 ∘ P^T`, observation `y_obs = 1`, and noise standard deviation
`σ_η = 1`: even when the coarse filtered pCN chain $K_c$ (`β_c = 1` independence sampler, which is
irreducible and in detailed balance with the nontrivial coarse posterior $\pi_\ell$) is used,
applying pCN scaling with $\beta_f = 1 / 2$ to the *entire* conditioned source vector
$\widetilde{\zeta}_L$ (`literalMLDAProposalKernel` / `literalMLDAKernel`) fails both detailed
balance and invariance with respect to the fine posterior $\pi_L$, justifying the standard
complement-only MLDA proposal `mldaProposalKernel`. -/
theorem not_isReversible_literalMLDA_twoLevel_witness :
    let F_hat_0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun ζ ↦ ζ 0
    let F_0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun ζ ↦ ζ 0 + ζ 1
    let F_1 : EuclideanSpace ℝ (Fin 4) → ℝ := fun ζ ↦ ζ 0 + ζ 1 + ζ 2 + ζ 3
    let L_hat_0 := gaussianObsLikelihood F_hat_0 1 1
    let L_0 := gaussianObsLikelihood F_0 1 1
    let L_1 := gaussianObsLikelihood F_1 1 1
    let μ_c := multivariateGaussian 0 coarseMass1D
    let μ_f := multivariateGaussian 0 fineMass1D
    let K_c : Kernel (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
      filteredMHKernel (pcnProposalKernel μ_c 1 0) L_hat_0 L_0
    let π_c := normalizedDensityMeasure μ_c L_0
    let π_f := normalizedDensityMeasure μ_f L_1
    F_hat_0 ≠ F_0 ∧
      K_c.IsReversible π_c ∧
      ¬ (literalMLDAKernel coarseMass1D fineMass1D prolongation1D K_c (1 / 2)
          L_0 L_1).IsReversible π_f ∧
      ¬ (literalMLDAKernel coarseMass1D fineMass1D prolongation1D K_c (1 / 2)
          L_0 L_1).Invariant π_f := by
  intro F_hat_0 F_0 F_1 L_hat_0 L_0 L_1 μ_c μ_f K_c π_c π_f
  have hne_F : F_hat_0 ≠ F_0 := by
    intro h
    have hval := congrFun h (WithLp.toLp 2 ![0, 1])
    norm_num [F_hat_0, F_0] at hval
  have hFhat0 : Measurable F_hat_0 :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) |>.comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).continuous.measurable
  have hF0 : Measurable F_0 :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) |>.comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).continuous.measurable).add
    ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) |>.comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).continuous.measurable)
  have hF1_eq : F_1 = F_0 ∘ coarseModeProj prolongation1D := by
    funext ζ
    dsimp only [F_1, F_0, Function.comp_apply]
    have h0 : coarseModeProj prolongation1D ζ 0 = ζ 0 + ζ 1 := by
      rw [coarseModeProj_apply]
      change (Matrix.toLpLin 2 2 prolongation1Dᵀ ζ).ofLp 0 = ζ 0 + ζ 1
      rw [Matrix.toLpLin_apply, prolongation1D_def]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have h1 : coarseModeProj prolongation1D ζ 1 = ζ 2 + ζ 3 := by
      rw [coarseModeProj_apply]
      change (Matrix.toLpLin 2 2 prolongation1Dᵀ ζ).ofLp 1 = ζ 2 + ζ 3
      rw [Matrix.toLpLin_apply, prolongation1D_def]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [h0, h1]
    ring
  have hL1_eq : L_1 = fun ζ ↦ L_0 (coarseModeProj prolongation1D ζ) := by
    funext ζ
    dsimp only [L_1, L_0]
    rw [gaussianObsLikelihood_apply, gaussianObsLikelihood_apply, hF1_eq, Function.comp_apply]
  have hLhat0 : Measurable L_hat_0 := measurable_gaussianObsLikelihood hFhat0 1 1
  have hL0 : Measurable L_0 := measurable_gaussianObsLikelihood hF0 1 1
  have hσ : (0 : ℝ) < 1 := zero_lt_one
  have hβ1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hrev_c : K_c.IsReversible π_c :=
    isReversible_filteredPCN_gaussianObs coarseMass1D hβ1 hFhat0 hF0 1 hσ
  have _ : IsMarkovKernel K_c :=
    isMarkovKernel_filteredMHKernel (pcnProposalKernel μ_c 1 0) hLhat0 hL0
  set β : ℝ := 1 / 2
  have hmeas_g := measurable_literalMLDAMap coarseMass1D fineMass1D prolongation1D β
  have _ : IsMarkovKernel
      (literalMLDAProposalKernel coarseMass1D fineMass1D prolongation1D K_c β) := by
    rw [literalMLDAProposalKernel_def]
    exact Kernel.IsMarkovKernel.map _ hmeas_g
  have hK_lit_eq : literalMLDAKernel coarseMass1D fineMass1D prolongation1D K_c β L_0 L_1 =
      literalMLDAProposalKernel coarseMass1D fineMass1D prolongation1D K_c β := by
    rw [literalMLDAKernel_def, hL1_eq]
    exact delayedAcceptanceKernel_self_density _ (fun ζ ↦ gaussianObsLikelihood_ne_top F_0 1 1 _)
  have hP_meas := (coarseModeProj prolongation1D).continuous.measurable
  -- Under μ_f, coarseModeProj prolongation1D has law μ_c, so π_f pushes forward to π_c
  have hcoarse_prior : μ_f.map (coarseModeProj prolongation1D) = μ_c := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (m := (0 : EuclideanSpace ℝ (Fin 4))) posDef_fineMass1D.posSemidef prolongation1Dᵀ 0
    have hfn : (fun x : EuclideanSpace ℝ (Fin 4) ↦ prolongation1Dᵀ.toEuclideanLin x + 0) =
        coarseModeProj prolongation1D := by
      funext x; rw [add_zero, coarseModeProj_apply]
    rw [hfn, map_zero, add_zero, Matrix.transpose_transpose, compat_prolongation1D] at h
    exact h
  have hZf_eq : ∫⁻ z, L_1 z ∂μ_f = ∫⁻ y, L_0 y ∂μ_c := by
    rw [hL1_eq, ← lintegral_map hL0 hP_meas, hcoarse_prior]
  have hZc_pos : 0 < ∫⁻ y, L_0 y ∂μ_c := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have hae : L_0 =ᵐ[μ_c] 0 := (lintegral_eq_zero_iff hL0).mp h0
    have hfalse : ∀ᵐ y ∂μ_c, False :=
      hae.mono fun y hy ↦ (gaussianObsLikelihood_pos F_0 1 1 y).ne' hy
    have hne0 : μ_c ≠ 0 := IsProbabilityMeasure.ne_zero μ_c
    exact hne0 (ae_iff.mp hfalse |> fun h ↦ by rw [← Measure.measure_univ_eq_zero]; simp at h)
  have hZc_top : ∫⁻ y, L_0 y ∂μ_c ≠ ⊤ := by
    have hle : ∫⁻ y, L_0 y ∂μ_c ≤ ∫⁻ _ : EuclideanSpace ℝ (Fin 2), (1 : ℝ≥0∞) ∂μ_c :=
      lintegral_mono fun y ↦ gaussianObsLikelihood_le_one F_0 1 1 y
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (hle.trans_eq (by simp))
  have _ : IsProbabilityMeasure π_c :=
    isProbabilityMeasure_normalizedDensityMeasure hZc_pos hZc_top
  have _ : IsProbabilityMeasure π_f :=
    isProbabilityMeasure_normalizedDensityMeasure (hZf_eq ▸ hZc_pos) (hZf_eq ▸ hZc_top)
  have hcoarse_post : π_f.map (coarseModeProj prolongation1D) = π_c := by
    ext s hs
    rw [Measure.map_apply hP_meas hs,
      show π_f = (∫⁻ z, L_1 z ∂μ_f)⁻¹ • μ_f.withDensity L_1 from
        normalizedDensityMeasure_def μ_f L_1,
      show π_c = (∫⁻ y, L_0 y ∂μ_c)⁻¹ • μ_c.withDensity L_0 from
        normalizedDensityMeasure_def μ_c L_0,
      smul_apply, smul_apply, hZf_eq,
      withDensity_apply _ (hP_meas hs), withDensity_apply _ hs]
    congr 1
    have hind : ∀ z, Set.indicator (coarseModeProj prolongation1D ⁻¹' s) L_1 z =
        Set.indicator s L_0 (coarseModeProj prolongation1D z) := fun z ↦ by
      by_cases hz : coarseModeProj prolongation1D z ∈ s
      · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hz), Set.indicator_of_mem hz, hL1_eq]
      · rw [Set.indicator_of_notMem (fun h ↦ hz (Set.mem_preimage.mp h)),
          Set.indicator_of_notMem hz]
    simp_rw [← lintegral_indicator (hP_meas hs), ← lintegral_indicator hs, hind]
    rw [← lintegral_map (hL0.indicator hs) hP_meas, hcoarse_prior]
  -- Pushforward of literalMLDAProposalKernel x under coarseModeProj equals
  -- K_c(P^T x).map (fun y' ↦ √(1 - β²) • (P^T x) + β • y')
  have hcoarse_push : ∀ x : EuclideanSpace ℝ (Fin 4),
      (literalMLDAProposalKernel coarseMass1D fineMass1D prolongation1D K_c β x).map
          (coarseModeProj prolongation1D) =
        (K_c (coarseModeProj prolongation1D x)).map
          (fun y' ↦ Real.sqrt (1 - β ^ 2) • coarseModeProj prolongation1D x + β • y') := by
    intro x
    set y := coarseModeProj prolongation1D x
    have haff_meas : Measurable (fun y' : EuclideanSpace ℝ (Fin 2) ↦
        Real.sqrt (1 - β ^ 2) • y + β • y') :=
      (continuous_const.add (continuous_id.const_smul β)).measurable
    rw [literalMLDAProposalKernel_def, Kernel.map_apply _ hmeas_g, Kernel.comap_apply,
      jointProductProposal_apply, Kernel.id_apply, jointProductProposal_apply, Kernel.const_apply,
      Measure.dirac_prod]
    have h2m : Measurable
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4) ↦ (x, p)) :=
      (continuous_const.prodMk continuous_id).measurable
    rw [Measure.map_map hmeas_g h2m, Measure.map_map hP_meas (hmeas_g.comp h2m)]
    have hcomp_eq : ((coarseModeProj prolongation1D ∘
          (fun q ↦ pcnProposalMap β 0 q.1
            (hierarchicalMerge coarseMass1D fineMass1D prolongation1D q.2)) ∘
          fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4) ↦ (x, p))) =
        (fun y' : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (1 - β ^ 2) • y + β • y') ∘ Prod.fst := by
      funext p
      dsimp only [Function.comp_apply]
      rw [pcnProposalMap_zero_mean, map_add, map_smul, map_smul,
        coarseModeProj_hierarchicalMerge posDef_coarseMass1D compat_prolongation1D]
    rw [hcomp_eq, ← Measure.map_map haff_meas measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hnot_inv :
      ¬ (literalMLDAProposalKernel coarseMass1D fineMass1D prolongation1D K_c β).Invariant π_f := by
    intro hinv
    set M_one : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    have hF0_eq_M : F_0 = (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ∘ M_one.toEuclideanLin := by
      funext y
      dsimp only [F_0, Function.comp_apply]
      change y 0 + y 1 = (Matrix.toLpLin 2 2 M_one y).ofLp 0
      rw [Matrix.toLpLin_apply]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M_one]
    have hM_cov : M_one * coarseMass1D * M_oneᵀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [coarseMass1D_def]
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Fin.sum_univ_two, M_one]
      norm_num
    have hmap_F0_prior : μ_c.map F_0 = gaussianReal 0 1 := by
      have h1 := TauCeti.Probability.map_affine_multivariateGaussian
        (m := (0 : EuclideanSpace ℝ (Fin 2))) posDef_coarseMass1D.posSemidef M_one 0
      have hfn1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ M_one.toEuclideanLin x + 0) =
          M_one.toEuclideanLin := by funext x; exact add_zero _
      rw [hfn1, map_zero, add_zero, hM_cov] at h1
      have hproj_meas : Measurable (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1) |>.comp
          (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap).continuous.measurable
      have hM_meas : Measurable (M_one.toEuclideanLin :
          EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)) :=
        M_one.toEuclideanLin.toContinuousLinearMap.continuous.measurable
      rw [hF0_eq_M, ← Measure.map_map hproj_meas hM_meas,
        show μ_c = multivariateGaussian 0 coarseMass1D from rfl, h1,
        TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
        Measure.map_map hproj_meas (WithLp.measurable_toLp 2 _)]
      have hfn2 : ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ∘ WithLp.toLp 2) =
          fun f : Fin 1 → ℝ ↦ f 0 := rfl
      rw [hfn2]
      simpa using (MeasureTheory.measurePreserving_eval
        (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq
    set μ₀ : Measure ℝ := gaussianReal 0 1
    set L_true : ℝ → ℝ≥0∞ := gaussianObsLikelihood (id : ℝ → ℝ) 1 1
    set π_true : Measure ℝ := normalizedDensityMeasure μ₀ L_true
    have hL0_comp : ∀ y, L_0 y = L_true (F_0 y) := fun y ↦ by
      dsimp only [L_0, L_true]
      rw [gaussianObsLikelihood_apply, gaussianObsLikelihood_apply, id_eq]
    have hLtrue_meas : Measurable L_true := measurable_gaussianObsLikelihood measurable_id 1 1
    have hZ1_eq : ∫⁻ y, L_0 y ∂μ_c = ∫⁻ t, L_true t ∂μ₀ := by
      simp_rw [hL0_comp]
      rw [← lintegral_map hLtrue_meas hF0, hmap_F0_prior]
    have hmap_F0_post : π_c.map F_0 = π_true := by
      ext s hs
      rw [Measure.map_apply hF0 hs,
        show π_c = (∫⁻ y, L_0 y ∂μ_c)⁻¹ • μ_c.withDensity L_0 from
          normalizedDensityMeasure_def μ_c L_0,
        show π_true = (∫⁻ t, L_true t ∂μ₀)⁻¹ • μ₀.withDensity L_true from
          normalizedDensityMeasure_def μ₀ L_true,
        smul_apply, smul_apply, hZ1_eq,
        withDensity_apply _ (hF0 hs), withDensity_apply _ hs]
      congr 1
      have hind : ∀ y, Set.indicator (F_0 ⁻¹' s) L_0 y = Set.indicator s L_true (F_0 y) :=
        fun y ↦ by
          by_cases hy : F_0 y ∈ s
          · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hy), Set.indicator_of_mem hy,
              hL0_comp y]
          · rw [Set.indicator_of_notMem (fun h ↦ hy (Set.mem_preimage.mp h)),
              Set.indicator_of_notMem hy]
      simp_rw [← lintegral_indicator (hF0 hs), ← lintegral_indicator hs, hind]
      rw [← lintegral_map (hLtrue_meas.indicator hs) hF0, hmap_F0_prior]
    have hid_int_μ0 : Integrable (id : ℝ → ℝ) μ₀ :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
    have hid_int_πtrue : Integrable (id : ℝ → ℝ) π_true := by
      rw [show π_true = (∫⁻ t, L_true t ∂μ₀)⁻¹ • μ₀.withDensity L_true from
        normalizedDensityMeasure_def μ₀ L_true]
      refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr (hZ1_eq ▸ hZc_pos).ne')
      rw [integrable_withDensity_iff hLtrue_meas
        (ae_of_all _ fun t ↦ (gaussianObsLikelihood_ne_top (id : ℝ → ℝ) 1 1 t).lt_top)]
      refine hid_int_μ0.norm.mono'
        ((measurable_id.mul hLtrue_meas.ennreal_toReal).aestronglyMeasurable)
        (ae_of_all _ fun t ↦ ?_)
      simp only [id_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have hle1 : (L_true t).toReal ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top
          (gaussianObsLikelihood_le_one (id : ℝ → ℝ) 1 1 t)).trans_eq ENNReal.toReal_one
      calc
        |t| * (L_true t).toReal ≤ |t| * 1 := mul_le_mul_of_nonneg_left hle1 (abs_nonneg t)
        _ = |t| := mul_one _
    have hF0_int_πc : Integrable F_0 π_c := by
      have hcomp : Integrable ((id : ℝ → ℝ) ∘ F_0) π_c :=
        (integrable_map_measure (f := F_0) (g := (id : ℝ → ℝ))
          (by rw [hmap_F0_post]; exact hid_int_πtrue.aestronglyMeasurable) hF0.aemeasurable).mp
          (by rwa [hmap_F0_post])
      exact hcomp
    have hmean_ne_zero : ∫ y, F_0 y ∂π_c ≠ 0 := by
      have hmap_int : ∫ y, F_0 y ∂π_c = ∫ t, t ∂π_true := by
        have h := integral_map hF0.aemeasurable
          (by rw [hmap_F0_post]; exact hid_int_πtrue.aestronglyMeasurable)
        rw [hmap_F0_post] at h
        exact h.symm
      rw [hmap_int, show π_true = normalizedDensityMeasure μ₀ L_true from rfl,
        show (∫ t, t ∂normalizedDensityMeasure μ₀ L_true) =
          (∫ x, (L_true x).toReal * x ∂μ₀) / (∫⁻ x, L_true x ∂μ₀).toReal from
          integral_normalizedDensityMeasure μ₀ hLtrue_meas (hZ1_eq ▸ hZc_top) id]
      refine (div_pos ?_ (ENNReal.toReal_pos (hZ1_eq ▸ hZc_pos).ne' (hZ1_eq ▸ hZc_top))).ne'
      have hint_prod : Integrable (fun x : ℝ ↦ (L_true x).toReal * x) μ₀ := by
        refine hid_int_μ0.norm.mono'
          (((hLtrue_meas.ennreal_toReal).mul measurable_id).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        have hle1 : (L_true x).toReal ≤ 1 :=
          (ENNReal.toReal_mono ENNReal.one_ne_top
            (gaussianObsLikelihood_le_one (id : ℝ → ℝ) 1 1 x)).trans_eq ENNReal.toReal_one
        calc
          (L_true x).toReal * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg x)
          _ = ‖id x‖ := by simp [Real.norm_eq_abs]
      have hsymm_prior : μ₀.map (fun x : ℝ ↦ -x) = μ₀ := by
        rw [show μ₀ = gaussianReal 0 1 from rfl, gaussianReal_map_neg, neg_zero]
      have hint_comp : Integrable (fun x : ℝ ↦ (L_true (-x)).toReal * x) μ₀ := by
        have h1 : Integrable (fun x : ℝ ↦ (L_true (-x)).toReal * (-x)) μ₀ :=
          (integrable_map_measure (μ := μ₀) (f := fun x : ℝ ↦ -x)
            (g := fun x ↦ (L_true x).toReal * x)
            (by rw [hsymm_prior]; exact hint_prod.aestronglyMeasurable)
            measurable_neg.aemeasurable).mp (by rwa [hsymm_prior])
        simpa [mul_neg] using h1.neg
      have hpair : 2 * ∫ x, (L_true x).toReal * x ∂μ₀ =
          ∫ x, ((L_true x).toReal - (L_true (-x)).toReal) * x ∂μ₀ := by
        have hneg_eq : ∫ x, (L_true (-x)).toReal * (-x) ∂μ₀ = ∫ x, (L_true x).toReal * x ∂μ₀ := by
          have h := integral_map (μ := μ₀) (φ := fun x : ℝ ↦ -x)
            (f := fun x ↦ (L_true x).toReal * x) measurable_neg.aemeasurable
            (by rw [hsymm_prior]; exact hint_prod.aestronglyMeasurable)
          rw [hsymm_prior] at h
          exact h.symm
        have hsub := integral_sub hint_prod hint_comp
        have hfun : (fun x : ℝ ↦ ((L_true x).toReal - (L_true (-x)).toReal) * x) =
            (fun x : ℝ ↦ (L_true x).toReal * x - (L_true (-x)).toReal * x) := by funext x; ring
        rw [hfun, hsub]
        have h2 : ∫ x, (L_true (-x)).toReal * (-x) ∂μ₀ = -∫ x, (L_true (-x)).toReal * x ∂μ₀ := by
          simp_rw [mul_neg, integral_neg]
        linarith
      have hneg_lt_pos : ∀ x : ℝ, 0 < x → L_true (-x) < L_true x := fun x hx ↦ by
        rw [show L_true (-x) = ENNReal.ofReal (Real.exp (-gaussianMisfitPotential 1 1 (-x))) from
            gaussianObsLikelihood_apply id 1 1 (-x),
          show L_true x = ENNReal.ofReal (Real.exp (-gaussianMisfitPotential 1 1 x)) from
            gaussianObsLikelihood_apply id 1 1 x,
          ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp, neg_lt_neg_iff,
          gaussianMisfitPotential_apply, gaussianMisfitPotential_apply]
        have hsq : ‖x - (1 : ℝ)‖ ^ 2 < ‖-x - (1 : ℝ)‖ ^ 2 := by
          simp only [Real.norm_eq_abs, sq_abs]; nlinarith
        linarith
      have hnn : ∀ x : ℝ, 0 ≤ ((L_true x).toReal - (L_true (-x)).toReal) * x := fun x ↦ by
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · have hlt := hneg_lt_pos (-x) (neg_pos.mpr hx)
          rw [neg_neg] at hlt
          have hlt_r := (ENNReal.toReal_lt_toReal (gaussianObsLikelihood_ne_top _ 1 1 x)
            (gaussianObsLikelihood_ne_top _ 1 1 (-x))).mpr hlt
          nlinarith
        · simp
        · have hlt_r := (ENNReal.toReal_lt_toReal (gaussianObsLikelihood_ne_top _ 1 1 (-x))
            (gaussianObsLikelihood_ne_top _ 1 1 x)).mpr (hneg_lt_pos x hx)
          nlinarith
      have hint_diff : Integrable (fun x : ℝ ↦ ((L_true x).toReal - (L_true (-x)).toReal) * x) μ₀ :=
        by
          have hfn : (fun x : ℝ ↦ ((L_true x).toReal - (L_true (-x)).toReal) * x) =
              fun x ↦ (L_true x).toReal * x - (L_true (-x)).toReal * x := by funext x; ring
          rw [hfn]
          exact hint_prod.sub hint_comp
      have hset_pos : 0 < μ₀ (Set.Ioi 0) := by
        rw [show μ₀ = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
          withDensity_apply _ measurableSet_Ioi]
        refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
        have hae := (lintegral_eq_zero_iff (measurable_gaussianPDF 0 1)).mp h0
        have hfalse : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), False :=
          hae.mono fun x hx ↦ (gaussianPDF_pos 0 one_ne_zero x).ne' hx
        have hvol0 : volume (Set.Ioi (0 : ℝ)) = 0 := by
          have h1 := ae_iff.mp hfalse; simp at h1
        exact (isOpen_Ioi.measure_pos volume ⟨1, zero_lt_one⟩).ne' hvol0
      have hstrict : 0 < ∫ x in Set.Ioi (0 : ℝ),
          ((L_true x).toReal - (L_true (-x)).toReal) * x ∂μ₀ :=
        (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hnn) hint_diff.integrableOn).mpr (by
          have hsub : Set.Ioi (0 : ℝ) ⊆
              Function.support (fun x ↦ ((L_true x).toReal - (L_true (-x)).toReal) * x) :=
            fun x hx ↦ (mul_pos (sub_pos.mpr ((ENNReal.toReal_lt_toReal
              (gaussianObsLikelihood_ne_top _ 1 1 (-x))
              (gaussianObsLikelihood_ne_top _ 1 1 x)).mpr (hneg_lt_pos x hx))) hx).ne'
          rw [Set.inter_eq_right.mpr hsub]
          exact hset_pos)
      have hle_set := setIntegral_le_integral (s := Set.Ioi (0 : ℝ)) hint_diff (ae_of_all _ hnn)
      linarith
    set K_lit := literalMLDAProposalKernel coarseMass1D fineMass1D prolongation1D K_c β
    have hF0_lin : ∀ a b : ℝ, ∀ y y' : EuclideanSpace ℝ (Fin 2),
        F_0 (a • y + b • y') = a * F_0 y + b * F_0 y' := fun a b y y' ↦ by
      dsimp only [F_0]
      change (a * y 0 + b * y' 0) + (a * y 1 + b * y' 1) = a * (y 0 + y 1) + b * (y' 0 + y' 1)
      ring
    have hstep_mean : ∀ x : EuclideanSpace ℝ (Fin 4),
        Integrable (F_0 ∘ coarseModeProj prolongation1D) (K_lit x) →
        ∫ z, F_0 (coarseModeProj prolongation1D z) ∂(K_lit x) =
          Real.sqrt (1 - β ^ 2) * F_0 (coarseModeProj prolongation1D x) +
            β * ∫ y', F_0 y' ∂(K_c (coarseModeProj prolongation1D x)) := by
      intro x hint_x
      set y := coarseModeProj prolongation1D x
      have hmap_x : ∫ z, F_0 (coarseModeProj prolongation1D z) ∂(K_lit x) =
          ∫ y'', F_0 y'' ∂((K_lit x).map (coarseModeProj prolongation1D)) := by
        refine (integral_map hP_meas.aemeasurable ?_).symm
        have : Integrable F_0 ((K_lit x).map (coarseModeProj prolongation1D)) :=
          (integrable_map_measure hF0.aestronglyMeasurable hP_meas.aemeasurable).mpr hint_x
        exact this.aestronglyMeasurable
      have haff_meas : Measurable (fun y' : EuclideanSpace ℝ (Fin 2) ↦
          Real.sqrt (1 - β ^ 2) • y + β • y') :=
        (continuous_const.add (continuous_id.const_smul β)).measurable
      have hint_aff : Integrable F_0
          ((K_c y).map (fun y' ↦ Real.sqrt (1 - β ^ 2) • y + β • y')) := by
        rw [← hcoarse_push x]
        exact (integrable_map_measure hF0.aestronglyMeasurable hP_meas.aemeasurable).mpr hint_x
      rw [hmap_x, hcoarse_push x,
        integral_map haff_meas.aemeasurable hint_aff.aestronglyMeasurable]
      have hfn : (fun y' : EuclideanSpace ℝ (Fin 2) ↦
          F_0 (Real.sqrt (1 - β ^ 2) • y + β • y')) =
          fun y' ↦ Real.sqrt (1 - β ^ 2) * F_0 y + β * F_0 y' :=
        funext fun y' ↦ hF0_lin _ _ _ _
      have hint_Kcy : Integrable F_0 (K_c y) := by
        have hsub : (fun y' ↦ β * F_0 y') =
            (fun y' ↦ (Real.sqrt (1 - β ^ 2) * F_0 y + β * F_0 y') -
              Real.sqrt (1 - β ^ 2) * F_0 y) := by funext y'; ring
        have h1 : Integrable (fun y' ↦ Real.sqrt (1 - β ^ 2) * F_0 y + β * F_0 y') (K_c y) := by
          rw [← hfn]
          exact (integrable_map_measure hint_aff.aestronglyMeasurable haff_meas.aemeasurable).mp
            hint_aff
        have h2 : Integrable (fun y' ↦ β * F_0 y') (K_c y) := by
          rw [hsub]; exact h1.sub (integrable_const _)
        have hβ_ne : β ≠ 0 := by norm_num [β]
        simpa [inv_mul_cancel_left₀ hβ_ne] using h2.const_mul β⁻¹
      rw [hfn, integral_add (integrable_const _) (hint_Kcy.const_mul β),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    have hF1_int_πf : Integrable (F_0 ∘ coarseModeProj prolongation1D) π_f :=
      (integrable_map_measure (f := coarseModeProj prolongation1D) (g := F_0)
        (by rw [hcoarse_post]; exact hF0_int_πc.aestronglyMeasurable) hP_meas.aemeasurable).mp
        (by rwa [hcoarse_post])
    have hF1_int_bind : Integrable (F_0 ∘ coarseModeProj prolongation1D) (π_f.bind K_lit) := by
      rwa [show π_f.bind K_lit = K_lit ∘ₘ π_f from rfl, hinv.def]
    have hbind_eq : ∫ z, F_0 (coarseModeProj prolongation1D z) ∂(π_f.bind K_lit) =
        ∫ x, (∫ z, F_0 (coarseModeProj prolongation1D z) ∂(K_lit x)) ∂π_f :=
      Measure.integral_bind (Kernel.aemeasurable K_lit) hF1_int_bind
    have hae_int : ∀ᵐ x ∂π_f, Integrable (F_0 ∘ coarseModeProj prolongation1D) (K_lit x) :=
      ((Measure.integrable_bind_iff (Kernel.measurable K_lit)
        hF1_int_bind.aestronglyMeasurable).mp hF1_int_bind).1
    have hlhs_mean : ∫ z, F_0 (coarseModeProj prolongation1D z) ∂(π_f.bind K_lit) =
        ∫ y, F_0 y ∂π_c := by
      rw [show π_f.bind K_lit = K_lit ∘ₘ π_f from rfl, hinv.def]
      have h := integral_map hP_meas.aemeasurable
        (by rw [hcoarse_post]; exact hF0_int_πc.aestronglyMeasurable)
      rw [hcoarse_post] at h
      exact h.symm
    have hKc_inv : K_c.Invariant π_c := hrev_c.invariant
    have hF0_int_Kc_bind : Integrable F_0 (π_c.bind K_c) := by
      rwa [show π_c.bind K_c = K_c ∘ₘ π_c from rfl, hKc_inv.def]
    have hKc_mean : ∫ y, (∫ y', F_0 y' ∂(K_c y)) ∂π_c = ∫ y, F_0 y ∂π_c := by
      rw [← Measure.integral_bind (Kernel.aemeasurable K_c) hF0_int_Kc_bind,
        show π_c.bind K_c = K_c ∘ₘ π_c from rfl, hKc_inv.def]
    have hKc_fn_int : Integrable (fun y ↦ ∫ y', F_0 y' ∂(K_c y)) π_c :=
      Measure.integrable_integral_bind (Kernel.measurable K_c) hF0_int_Kc_bind
    have hrhs_mean : ∫ x, (∫ z, F_0 (coarseModeProj prolongation1D z) ∂(K_lit x)) ∂π_f =
        (Real.sqrt (1 - β ^ 2) + β) * ∫ y, F_0 y ∂π_c := by
      have hcongr : ∫ x, (∫ z, F_0 (coarseModeProj prolongation1D z) ∂(K_lit x)) ∂π_f =
          ∫ x, (Real.sqrt (1 - β ^ 2) * F_0 (coarseModeProj prolongation1D x) +
            β * ∫ y', F_0 y' ∂(K_c (coarseModeProj prolongation1D x))) ∂π_f :=
        integral_congr_ae (hae_int.mono fun x hx ↦ hstep_mean x hx)
      rw [hcongr]
      have hint1 : Integrable
          (fun x ↦ Real.sqrt (1 - β ^ 2) * F_0 (coarseModeProj prolongation1D x)) π_f :=
        hF1_int_πf.const_mul _
      have hint2 : Integrable
          (fun x ↦ β * ∫ y', F_0 y' ∂(K_c (coarseModeProj prolongation1D x))) π_f := by
        have hcomp : Integrable
            ((fun y ↦ ∫ y', F_0 y' ∂(K_c y)) ∘ coarseModeProj prolongation1D) π_f :=
          (integrable_map_measure (f := coarseModeProj prolongation1D)
            (g := fun y ↦ ∫ y', F_0 y' ∂(K_c y))
            (by rw [hcoarse_post]; exact hKc_fn_int.aestronglyMeasurable) hP_meas.aemeasurable).mp
            (by rwa [hcoarse_post])
        exact hcomp.const_mul β
      rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
      have hm1 : ∫ x, F_0 (coarseModeProj prolongation1D x) ∂π_f = ∫ y, F_0 y ∂π_c := by
        have h := integral_map hP_meas.aemeasurable
          (by rw [hcoarse_post]; exact hF0_int_πc.aestronglyMeasurable)
        rw [hcoarse_post] at h; exact h.symm
      have hm2 : ∫ x, (∫ y', F_0 y' ∂(K_c (coarseModeProj prolongation1D x))) ∂π_f =
          ∫ y, (∫ y', F_0 y' ∂(K_c y)) ∂π_c := by
        have h := integral_map hP_meas.aemeasurable
          (by rw [hcoarse_post]; exact hKc_fn_int.aestronglyMeasurable)
        rw [hcoarse_post] at h; exact h.symm
      rw [hm1, hm2, hKc_mean]
      ring
    have heq_mean : ∫ y, F_0 y ∂π_c = (Real.sqrt (1 - β ^ 2) + β) * ∫ y, F_0 y ∂π_c :=
      hlhs_mean.symm.trans (hbind_eq.trans hrhs_mean)
    have hc_ne_one : Real.sqrt (1 - β ^ 2) + β ≠ 1 := by
      have h34 : 1 - β ^ 2 = 3 / 4 := by norm_num [β]
      have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsq34 : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
        rw [Real.sqrt_div (by norm_num), hsq4]
      rw [h34, hsq34, show β = 1 / 2 from rfl]
      intro h1
      have hsq3_eq1 : Real.sqrt 3 = 1 := by linarith
      have h3_eq1 : (3 : ℝ) = 1 := by
        have hsq : Real.sqrt 3 ^ 2 = (1 : ℝ) ^ 2 := by rw [hsq3_eq1]
        rw [Real.sq_sqrt (by norm_num)] at hsq
        linarith
      norm_num at h3_eq1
    have hzero : (Real.sqrt (1 - β ^ 2) + β - 1) * ∫ y, F_0 y ∂π_c = 0 := by linarith
    rcases mul_eq_zero.mp hzero with hc0 | hm0
    · exact hc_ne_one (by linarith)
    · exact hmean_ne_zero hm0
  refine ⟨hne_F, hrev_c, ?_, ?_⟩
  · intro hrev
    rw [hK_lit_eq] at hrev
    exact hnot_inv hrev.invariant
  · rwa [hK_lit_eq]

/-- Joint End-to-End Two-Level Hierarchy Witness: instantiates the two-level finite-element
hierarchy `coarseMass1D` (on `Fin 2`), `fineMass1D` (on `Fin 4`), and `prolongation1D` from
`HierarchicalGRF` with nontrivial Gaussian-observation forward maps `F_hat_0 ≠ F_0` and `F_1` and
step size `β = 1 / 2`, proving simultaneously that Stage-1 MH, filtered MH, and coupled MLDA are
Markov kernels satisfying exact detailed balance and stationarity on both coarse and fine
posteriors. -/
theorem filteredMLDA_twoLevel_witness :
    let F_hat_0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun ζ ↦ ζ 0
    let F_0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun ζ ↦ ζ 0 + ζ 1
    let F_1 : EuclideanSpace ℝ (Fin 4) → ℝ := fun ζ ↦ (ζ 0 + ζ 1 + ζ 2 + ζ 3) / 2
    let y_obs : ℝ := 1
    let σ_η : ℝ := 1
    let β : ℝ := 1 / 2
    let μ_c := multivariateGaussian 0 coarseMass1D
    let μ_f := multivariateGaussian 0 fineMass1D
    let L_hat_0 := gaussianObsLikelihood F_hat_0 y_obs σ_η
    let L_0 := gaussianObsLikelihood F_0 y_obs σ_η
    let L_1 := gaussianObsLikelihood F_1 y_obs σ_η
    let Q_c := pcnProposalKernel μ_c β 0
    let K_stage1 := stageOneMHKernel Q_c L_hat_0
    let K_alg1 := filteredMHKernel Q_c L_hat_0 L_0
    let K_alg2 := mldaKernel coarseMass1D fineMass1D prolongation1D K_alg1 β L_0 L_1
    let π_c := normalizedDensityMeasure μ_c L_0
    let π_f := normalizedDensityMeasure μ_f L_1
    F_hat_0 ≠ F_0 ∧
      IsMarkovKernel K_stage1 ∧
      IsMarkovKernel K_alg1 ∧
      IsMarkovKernel K_alg2 ∧
      K_alg1.IsReversible π_c ∧
      K_alg1.Invariant π_c ∧
      K_alg2.IsReversible π_f ∧
      K_alg2.Invariant π_f := by
  intro F_hat_0 F_0 F_1 y_obs σ_η β μ_c μ_f L_hat_0 L_0 L_1 Q_c K_stage1 K_alg1 K_alg2 π_c π_f
  have hne : F_hat_0 ≠ F_0 := by
    intro h
    have hval := congrFun h (WithLp.toLp 2 ![0, 1])
    norm_num [F_hat_0, F_0] at hval
  have hFhat0 : Measurable F_hat_0 :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) |>.comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).continuous.measurable
  have hF0 : Measurable F_0 :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) |>.comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).continuous.measurable).add
    ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) |>.comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).continuous.measurable)
  have hF1 : Measurable F_1 := by
    have hcoord : ∀ i : Fin 4, Measurable (fun ζ : EuclideanSpace ℝ (Fin 4) ↦ ζ i) := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) i |>.comp
        (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearMap).continuous.measurable
    exact ((((hcoord 0).add (hcoord 1)).add (hcoord 2)).add (hcoord 3)).div_const 2
  have hLhat0 := measurable_gaussianObsLikelihood hFhat0 y_obs σ_η
  have hL0 := measurable_gaussianObsLikelihood hF0 y_obs σ_η
  have hL1 := measurable_gaussianObsLikelihood hF1 y_obs σ_η
  have hβ : |β| ≤ 1 := by norm_num [β]
  have hσ : 0 < σ_η := by norm_num [σ_η]
  have _ : IsMarkovKernel K_stage1 := isMarkovKernel_stageOneMHKernel Q_c hLhat0
  have _ : IsMarkovKernel K_alg1 := isMarkovKernel_filteredMHKernel Q_c hLhat0 hL0
  have _ : IsMarkovKernel K_alg2 :=
    isMarkovKernel_mldaKernel coarseMass1D fineMass1D prolongation1D K_alg1 β hL0 hL1
  have hrev_c : K_alg1.IsReversible π_c :=
    isReversible_filteredPCN_gaussianObs coarseMass1D hβ hFhat0 hF0 y_obs hσ
  have hrev_f : K_alg2.IsReversible π_f := by
    have hpow1 : K_alg1 ^ 1 = K_alg1 := pow_one K_alg1
    rw [show K_alg2 = mldaKernel coarseMass1D fineMass1D prolongation1D (K_alg1 ^ 1) β L_0 L_1 by
      rw [hpow1]]
    exact isReversible_mldaKernel_filteredPCN_gaussianObs posDef_coarseMass1D posDef_fineMass1D
      compat_prolongation1D hβ hβ hFhat0 hF0 hF1 y_obs hσ 1
  exact ⟨hne, inferInstance, inferInstance, inferInstance, hrev_c, hrev_c.invariant,
    hrev_f, hrev_f.invariant⟩

end ErgodicityAndWitnesses

end Papers.arxiv_2405_11179

end

