module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, Vitaly Volpert,
   "Existence of stationary solutions for some integro-differential equations with the double
   scale anomalous diffusion", arXiv:2411.19383, https://arxiv.org/abs/2411.19383. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_19383/README.md.
-/

public import Papers.arxiv_2411_19383.CalculusEstimates
public import Papers.arxiv_2411_19383.ConvolutionEstimates
public import Papers.arxiv_2411_19383.LinearPoisson
public import Papers.arxiv_2411_19383.NemytskiiEstimates

/-!
# Auxiliary Linear Operator `t_g` and `H²(ℝ³)` Estimates for Double-Scale Equations

This module formalizes the admissibility hypotheses (Assumptions 1.1 and 1.2), the unique
unperturbed `H²(ℝ³)` solution `u₀` of `[(-Δ)^{s₁} + (-Δ)^{s₂}] u₀ = f`, and the `H²(ℝ³)`
a priori and Lipschitz estimates for the auxiliary linear problem `(\ref{aux})`:

1. **Admissibility hypotheses (Assumptions 1.1 and 1.2)**:
   `IsAdmissibleDoubleScaleData` and `IsAdmissibleNonlinearity`, together with the `L²(ℝ³)`
   regularity consequence `IsAdmissibleDoubleScaleData.hf_memLp_two` and strict positivity
   `IsAdmissibleNonlinearity.pos_bound` (`0 < M`).
2. **Unperturbed linear solution `u₀ ∈ H²(ℝ³)`**:
   `existsUnique_unperturbedSolution` and `unperturbedSolution` construct the unique `H²(ℝ³)`
   solution of `[(-Δ)^{s₁} + (-Δ)^{s₂}] u₀ = f`, prove the lifted higher-order identity
   `[-Δ + (-Δ)^{1 + s₂ - s₁}] u₀ = (-Δ)^{1 - s₁} f` (`unperturbedSolution_higher_order_eq`,
   `hasSpectralFracLaplacianL2_unperturbedSolution`), and establish nontriviality
   `unperturbedSolution_ne_zero`.
3. **Threshold constants `H`, `σ` and auxiliary solution operator `auxSolutionMap`**:
   `thresholdH`, `contractionSigma`, and `auxSolutionMap` establish the `H²(ℝ³)` a priori bound
   `‖auxSolutionMap h hg ε hv‖ ≤ ε * H` (`norm_auxSolutionMap_le`) and Lipschitz estimate
   `‖auxSolutionMap h hg ε hv₁ - auxSolutionMap h hg ε hv₂‖ ≤ (ε * σ) * ‖v₁ - v₂‖`
   (`norm_auxSolutionMap_sub_le`).

## Main declarations

* `Papers.arxiv_2411_19383.IsAdmissibleDoubleScaleData`,
  `Papers.arxiv_2411_19383.IsAdmissibleDoubleScaleData.hf_memLp_two`,
  `Papers.arxiv_2411_19383.sourceFracLp`, `Papers.arxiv_2411_19383.kernelFracLp`.
* `Papers.arxiv_2411_19383.existsUnique_unperturbedSolution`,
  `Papers.arxiv_2411_19383.unperturbedSolution`,
  `Papers.arxiv_2411_19383.unperturbedSolutionHigher`,
  `Papers.arxiv_2411_19383.unperturbedSolution_higher_order_eq`,
  `Papers.arxiv_2411_19383.hasSpectralFracLaplacianL2_unperturbedSolution`,
  `Papers.arxiv_2411_19383.unperturbedSolution_ne_zero`.
* `Papers.arxiv_2411_19383.IsAdmissibleNonlinearity`,
  `Papers.arxiv_2411_19383.IsAdmissibleNonlinearity.pos_bound`.
* `Papers.arxiv_2411_19383.thresholdH`, `Papers.arxiv_2411_19383.contractionSigma`,
  `Papers.arxiv_2411_19383.contractionSigma_lt_thresholdH`.
* `Papers.arxiv_2411_19383.IsAuxiliaryDoubleScaleSolution`,
  `Papers.arxiv_2411_19383.IsPerturbedDoubleScaleSolution`,
  `Papers.arxiv_2411_19383.IsStationaryDoubleScaleSolution`.
* `Papers.arxiv_2411_19383.existsUnique_auxiliarySolution`,
  `Papers.arxiv_2411_19383.auxSolutionMap`,
  `Papers.arxiv_2411_19383.norm_auxSolutionMap_le`,
  `Papers.arxiv_2411_19383.norm_auxSolutionMap_sub_le`.

## Source correspondence

* `main.tex` (`arXiv:2411.19383v1`):
  * Equation `(\ref{p})` (`lines 217–220`): `IsStationaryDoubleScaleSolution`.
  * Assumption 1.1 (`lines 284–297`) & eq. `(\ref{fl2})` (`lines 320–323`):
    `IsAdmissibleDoubleScaleData`, `IsAdmissibleDoubleScaleData.hf_memLp_two`,
    `sourceFracLp`, `kernelFracLp`.
  * Unperturbed solution `u₀ ∈ H²(ℝ³)` & eq. `(\ref{s1s2u0f})` (`lines 351–371`):
    `existsUnique_unperturbedSolution`, `unperturbedSolution`, `unperturbedSolutionHigher`,
    `unperturbedSolution_higher_order_eq`, `hasSpectralFracLaplacianL2_unperturbedSolution`,
    `unperturbedSolution_ne_zero`.
  * Equations `(\ref{r})`, `(\ref{pert})`, `(\ref{b})`, `(\ref{aux})` (`lines 375–405`):
    `IsPerturbedDoubleScaleSolution`, `IsAuxiliaryDoubleScaleSolution`.
  * Assumption 1.2 (`lines 467–470`): `IsAdmissibleNonlinearity`,
    `IsAdmissibleNonlinearity.pos_bound`.
  * Theorem 1.3 constants & Section 2 auxiliary estimates (`lines 489–493`, `579–884`, eqs.
    `(\ref{ul2ub})`, `(\ref{32})`, `(\ref{uh3e})`, `(\ref{u12n})`, `(\ref{d12})`, `(\ref{contr})`,
    and `\label{sig}` at `lines 931–941`): `thresholdH`, `contractionSigma`,
    `contractionSigma_lt_thresholdH`, `existsUnique_auxiliarySolution`, `auxSolutionMap`,
    `norm_auxSolutionMap_le`, `norm_auxSolutionMap_sub_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_19383

open ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti TauCeti.RealFracSobolev
open PaperLib PaperLib.RealFracSobolev
open scoped ContDiff Convolution ENNReal FourierTransform InnerProductSpace NNReal Real Topology

section Assumption11

/-- **Assumption 1.1**: admissibility conditions on the fractional exponents `1 / 4 < s₁ < 3 / 4`,
`s₁ < s₂ < 1`, nontrivial real source `f ∈ L¹(ℝ³)` with `(-Δ)^{1 - s₁} f ∈ L²(ℝ³)`, and real
convolution kernel `K ∈ L¹(ℝ³)` with `Q := ‖(-Δ)^{1 - s₁} K‖_{L²(ℝ³)} > 0`. -/
structure IsAdmissibleDoubleScaleData (s₁ s₂ : ℝ)
    (f K : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  hs₁_low : 1 / 4 < s₁
  hs₁_high : s₁ < 3 / 4
  hs₁₂ : s₁ < s₂
  hs₂ : s₂ < 1
  hf_nontrivial : ¬ (f =ᵐ[volume] 0)
  hf_l1 : Integrable f volume
  hf_frac : ∃ g_f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))),
    HasSpectralFracLaplacianL2 (1 - s₁) f g_f
  hK_l1 : Integrable K volume
  hK_frac : ∃ g_K : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))),
    HasSpectralFracLaplacianL2 (1 - s₁) K g_K ∧ 0 < ‖g_K‖

namespace IsAdmissibleDoubleScaleData

variable {s₁ s₂ : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- Strict positivity `0 < s₁` from Assumption 1.1. -/
theorem hs₁_pos (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) : 0 < s₁ := by
  linarith [h.hs₁_low]

/-- Strict positivity `0 < s₂` from Assumption 1.1. -/
theorem hs₂_pos (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) : 0 < s₂ :=
  h.hs₁_pos.trans h.hs₁₂

/-- Strict positivity `0 < 1 - s₁` from Assumption 1.1. -/
theorem one_sub_s₁_pos (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) : 0 < 1 - s₁ := by
  linarith [h.hs₁_high]

/-- Sobolev order comparison `2 * s₂ ≤ 2` from `s₂ < 1`. -/
theorem two_mul_s₂_le_two (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) : 2 * s₂ ≤ 2 := by
  linarith [h.hs₂]

/-- Equation `(\ref{fl2})`: `f ∈ L¹(ℝ³)` and `(-Δ)^{1 - s₁} f ∈ L²(ℝ³)` imply `f ∈ L²(ℝ³)`. -/
theorem hf_memLp_two (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) : MemLp f 2 volume := by
  rcases h.hf_frac with ⟨g_f, hg_f⟩
  exact hg_f.memLp_two_of_integrable h.hf_l1

/-- Regularity `K ∈ L²(ℝ³)` from `K ∈ L¹(ℝ³)` and `(-Δ)^{1 - s₁} K ∈ L²(ℝ³)`. -/
theorem hK_memLp_two (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) : MemLp K 2 volume := by
  rcases h.hK_frac with ⟨g_K, hg_K, _⟩
  exact hg_K.memLp_two_of_integrable h.hK_l1

end IsAdmissibleDoubleScaleData

/-- The unique `L²(ℝ³)` representative of `(-Δ)^{1 - s₁} f` under Assumption 1.1. -/
def sourceFracLp {s₁ s₂ : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  Classical.choose h.hf_frac

/-- Defining spectral relation `HasSpectralFracLaplacianL2 (1 - s₁) f (sourceFracLp h)`. -/
theorem sourceFracLp_spec {s₁ s₂ : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) :
    HasSpectralFracLaplacianL2 (1 - s₁) f (sourceFracLp h) :=
  Classical.choose_spec h.hf_frac

/-- Uniqueness characterization of `sourceFracLp h`. -/
theorem sourceFracLp_eq_of_hasSpectralFracLaplacianL2
    {s₁ s₂ : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    {g_f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    (hg_f : HasSpectralFracLaplacianL2 (1 - s₁) f g_f) :
    sourceFracLp h = g_f :=
  (sourceFracLp_spec h).unique hg_f

/-- The unique `L²(ℝ³)` representative of `(-Δ)^{1 - s₁} K` under Assumption 1.1. -/
def kernelFracLp {s₁ s₂ : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  Classical.choose h.hK_frac

/-- Defining spectral relation `HasSpectralFracLaplacianL2 (1 - s₁) K (kernelFracLp h)`. -/
theorem kernelFracLp_spec {s₁ s₂ : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) :
    HasSpectralFracLaplacianL2 (1 - s₁) K (kernelFracLp h) :=
  (Classical.choose_spec h.hK_frac).1

/-- Strict positivity `Q := ‖(-Δ)^{1 - s₁} K‖_{L²(ℝ³)} > 0` from Assumption 1.1. -/
theorem kernelFracNorm_pos {s₁ s₂ : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) :
    0 < ‖kernelFracLp h‖ :=
  (Classical.choose_spec h.hK_frac).2

/-- Uniqueness characterization of `kernelFracLp h`. -/
theorem kernelFracLp_eq_of_hasSpectralFracLaplacianL2
    {s₁ s₂ : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    {g_K : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    (hg_K : HasSpectralFracLaplacianL2 (1 - s₁) K g_K) :
    kernelFracLp h = g_K :=
  (kernelFracLp_spec h).unique hg_K

end Assumption11

section UnperturbedSolution

private lemma ae_ne_zero_r3_pert : ∀ᵐ p : EuclideanSpace ℝ (Fin 3) ∂volume, p ≠ 0 :=
  compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 3)))

private lemma compLp_ofReal_injective_pert :
    Function.Injective
      (fun g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ↦
        Complex.ofRealCLM.compLp g) := by
  intro g₁ g₂ h
  have hre := congrArg Complex.reCLM.compLp h
  refine Lp.ext ?_
  filter_upwards [Lp.ext_iff.mp hre,
    Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp g₁),
    Complex.ofRealCLM.coeFn_compLp g₁,
    Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp g₂),
    Complex.ofRealCLM.coeFn_compLp g₂] with x h0 h1 h2 h3 h4
  simpa [h1, h2, h3, h4] using h0

private lemma bochnerPlancherel_ofReal_compLp_toLp_ae_pert
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) =ᵐ[volume]
      MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) := by
  have hf_ℂ : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hf
  have hf₂_ℂ : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 2 volume := by
    refine (Lp.memLp (Complex.ofRealCLM.compLp (hf₂.toLp f))).ae_eq ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hf₂.toLp f), hf₂.coeFn_toLp] with x h1 h2
    simp [h1, h2]
  have hcomp : Complex.ofRealCLM.compLp (hf₂.toLp f) =
      hf₂_ℂ.toLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) := by
    refine Lp.ext ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hf₂.toLp f), hf₂.coeFn_toLp,
      hf₂_ℂ.coeFn_toLp] with x h1 h2 h3
    simp [h1, h2, h3]
  rw [hcomp]
  exact hf_ℂ.coeFn_bochnerPlancherelEquiv_toLp hf₂_ℂ

private lemma rpow_two_mul_doubleScaleMultiplier_le_pert {s₁ s₂ : ℝ}
    (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ (2 : ℝ) * doubleScaleMultiplier s₁ s₂ p ≤ ‖p‖ ^ (2 * (1 - s₁)) := by
  by_cases hp : p = 0
  · subst hp
    simp [doubleScaleMultiplier_apply, Real.rpow_nonneg]
  · have hp_norm : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have h1_pos : 0 < ‖p‖ ^ (2 * s₁) := Real.rpow_pos_of_pos hp_norm _
    have hle : ‖p‖ ^ (2 * s₁) ≤ ‖p‖ ^ (2 * s₁) + ‖p‖ ^ (2 * s₂) := by
      linarith [Real.rpow_nonneg hp_norm.le (2 * s₂)]
    have hmult : doubleScaleMultiplier s₁ s₂ p ≤ ‖p‖ ^ (-(2 * s₁)) := by
      rw [doubleScaleMultiplier_apply, Real.rpow_neg hp_norm.le]
      exact inv_anti₀ h1_pos hle
    calc ‖p‖ ^ (2 : ℝ) * doubleScaleMultiplier s₁ s₂ p
        ≤ ‖p‖ ^ (2 : ℝ) * ‖p‖ ^ (-(2 * s₁)) :=
          mul_le_mul_of_nonneg_left hmult (Real.rpow_nonneg hp_norm.le _)
      _ = ‖p‖ ^ (2 + -(2 * s₁)) := (Real.rpow_add hp_norm _ _).symm
      _ = ‖p‖ ^ (2 * (1 - s₁)) := by congr 1; ring

/-- Existence and uniqueness in `H²(ℝ³)` of the unperturbed linear solution `u₀` solving
`[(-Δ)^{s₁} + (-Δ)^{s₂}] u₀ = f` under Assumption 1.1 (`main.tex:351–371`). -/
theorem existsUnique_unperturbedSolution
    {s₁ s₂ : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) :
    ∃! u₀ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2,
      IsLinearDoubleScaleSolution s₁ s₂ f (mono h.two_mul_s₂_le_two u₀) := by
  have hf₂ := h.hf_memLp_two
  obtain ⟨w, hw, _⟩ := linearDoubleScale_existsUnique_of_lt_three_quarters
    h.hs₁_pos h.hs₁_high h.hs₁₂ h.hs₂ h.hf_l1 hf₂
  have hm : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (doubleScaleMultiplier s₁ s₂ p : ℝ) •
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) 2 volume :=
    (exists_linearDoubleScaleSolution_iff_memLp_multiplier
      h.hs₁_pos.le h.hs₂_pos h.hs₁₂.le hf₂).mp ⟨w, hw⟩
  let F_bp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (Complex.ofRealCLM.compLp (hf₂.toLp f))
  let G_bp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (Complex.ofRealCLM.compLp (sourceFracLp h))
  have hdom : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (‖p‖ ^ (2 * (1 - s₁)) : ℝ) • F_bp p) 2 volume := by
    refine (Lp.memLp G_bp).ae_eq ?_
    filter_upwards [(sourceFracLp_spec h).bochnerPlancherel_ae_of_integrable h.hf_l1,
      bochnerPlancherel_ofReal_compLp_toLp_ae_pert h.hf_l1 hf₂] with p h1 h2
    rw [h1, h2]
  have hasm_mult : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ ^ (2 : ℝ) * doubleScaleMultiplier s₁ s₂ p)
      volume := by
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        ‖p‖ ^ (2 : ℝ) * (‖p‖ ^ (2 * s₁) + ‖p‖ ^ (2 * s₂))⁻¹) :=
      (continuous_norm.measurable.pow_const _).mul
        (((continuous_norm.measurable.pow_const _).add
          (continuous_norm.measurable.pow_const _)).inv)
    refine h1.aestronglyMeasurable.congr (.of_forall fun p ↦ ?_)
    dsimp only
    rw [doubleScaleMultiplier_apply]
  have hm2 : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (‖p‖ ^ (2 : ℝ) * doubleScaleMultiplier s₁ s₂ p : ℝ) • F_bp p) 2 volume := by
    refine hdom.of_le_mul (c := 1) (hasm_mult.smul (Lp.aestronglyMeasurable F_bp))
      (.of_forall fun p ↦ ?_)
    rw [one_mul, norm_smul, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg p) _)
        (doubleScaleMultiplier_nonneg s₁ s₂ p)),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg p) _)]
    exact mul_le_mul_of_nonneg_right (rpow_two_mul_doubleScaleMultiplier_le_pert p)
      (norm_nonneg _)
  refine ⟨ofMultiplierMemLpH2 hf₂ hm hm2,
    isLinearDoubleScaleSolution_mono_ofMultiplierMemLpH2
      h.hs₁_pos.le h.hs₂ h.hs₁₂.le hf₂ hm hm2,
    fun u' hu' ↦ ?_⟩
  have hmono_eq := hu'.unique
    (isLinearDoubleScaleSolution_mono_ofMultiplierMemLpH2
      h.hs₁_pos.le h.hs₂ h.hs₁₂.le hf₂ hm hm2)
  have hlp_eq : u'.toLp = (ofMultiplierMemLpH2 hf₂ hm hm2).toLp := by
    simpa only [mono_toLp] using congrArg RealFracSobolev.toLp hmono_eq
  exact toLp_injective hlp_eq

/-- The unique unperturbed linear solution `u₀ ∈ H²(ℝ³)` of `[(-Δ)^{s₁} + (-Δ)^{s₂}] u₀ = f`. -/
def unperturbedSolution {s₁ s₂ : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) :
    RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2 :=
  Classical.choose (existsUnique_unperturbedSolution h).exists

/-- `unperturbedSolution h` solves `[(-Δ)^{s₁} + (-Δ)^{s₂}] u₀ = f`. -/
theorem unperturbedSolution_spec {s₁ s₂ : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) :
    IsLinearDoubleScaleSolution s₁ s₂ f (mono h.two_mul_s₂_le_two (unperturbedSolution h)) :=
  Classical.choose_spec (existsUnique_unperturbedSolution h).exists

/-- Any `u' ∈ H²(ℝ³)` solving `[(-Δ)^{s₁} + (-Δ)^{s₂}] u' = f` coincides with
`unperturbedSolution h`. -/
theorem unperturbedSolution_unique {s₁ s₂ : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    {u' : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2}
    (hu' : IsLinearDoubleScaleSolution s₁ s₂ f (mono h.two_mul_s₂_le_two u')) :
    u' = unperturbedSolution h :=
  (existsUnique_unperturbedSolution h).unique hu' (unperturbedSolution_spec h)

private lemma rpow_higher_order_mul_doubleScaleMultiplier_le {s₁ s₂ : ℝ}
    (hs₁_low : 1 / 4 < s₁) (hs₁_high : s₁ < 3 / 4) (hs₁₂ : s₁ < s₂)
    (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ (2 * (1 + s₂ - s₁)) * doubleScaleMultiplier s₁ s₂ p ≤ ‖p‖ ^ (2 * (1 - s₁)) := by
  by_cases hp : p = 0
  · subst hp
    have h1 : 2 * (1 + s₂ - s₁) ≠ 0 := by linarith
    have h2 : 2 * s₁ ≠ 0 := by linarith
    have h3 : 2 * s₂ ≠ 0 := by linarith
    have h4 : 2 * (1 - s₁) ≠ 0 := by linarith
    simp [doubleScaleMultiplier_apply, Real.zero_rpow h1, Real.zero_rpow h2,
      Real.zero_rpow h3, Real.zero_rpow h4]
  · have hp_norm : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have h2_pos : 0 < ‖p‖ ^ (2 * s₂) := Real.rpow_pos_of_pos hp_norm _
    have hle : ‖p‖ ^ (2 * s₂) ≤ ‖p‖ ^ (2 * s₁) + ‖p‖ ^ (2 * s₂) := by
      linarith [Real.rpow_nonneg hp_norm.le (2 * s₁)]
    have hmult : doubleScaleMultiplier s₁ s₂ p ≤ ‖p‖ ^ (-(2 * s₂)) := by
      rw [doubleScaleMultiplier_apply, Real.rpow_neg hp_norm.le]
      exact inv_anti₀ h2_pos hle
    calc ‖p‖ ^ (2 * (1 + s₂ - s₁)) * doubleScaleMultiplier s₁ s₂ p
        ≤ ‖p‖ ^ (2 * (1 + s₂ - s₁)) * ‖p‖ ^ (-(2 * s₂)) :=
          mul_le_mul_of_nonneg_left hmult (Real.rpow_nonneg hp_norm.le _)
      _ = ‖p‖ ^ (2 * (1 + s₂ - s₁) + -(2 * s₂)) := (Real.rpow_add hp_norm _ _).symm
      _ = ‖p‖ ^ (2 * (1 - s₁)) := by congr 1; ring

private lemma abs_two_pi_rpow_three_cancel_pert :
    |2 * Real.pi| ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2) *
      |((2 * Real.pi)⁻¹ : ℝ)| ^
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2) = 1 := by
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  rw [abs_of_pos h2pi_pos, abs_of_pos (inv_pos.mpr h2pi_pos),
    ← Real.mul_rpow h2pi_pos.le (inv_nonneg.mpr h2pi_pos.le), mul_inv_cancel₀ h2pi_pos.ne',
    Real.one_rpow]

private lemma unperturbedSolutionHigher_hm_four {s₁ s₂ : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      (doubleScaleMultiplier s₁ s₂ ((2 * Real.pi) • ξ) : ℝ) •
        (𝓕 (Complex.ofRealCLM.compLp (h.hf_memLp_two.toLp f)) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) ξ) 2 volume := by
  have hf₂ := h.hf_memLp_two
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  have h2pi_inv : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 := inv_ne_zero h2pi
  have hm_bp := (exists_linearDoubleScaleSolution_iff_memLp_multiplier
    h.hs₁_pos.le h.hs₂_pos h.hs₁₂.le hf₂).mp
    ⟨mono h.two_mul_s₂_le_two (unperturbedSolution h), unperturbedSolution_spec h⟩
  have hdil := hm_bp.unitaryDilate h2pi
  have hbp_def : Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (Complex.ofRealCLM.compLp (hf₂.toLp f)) =
      Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin 3)) ℂ (2 * Real.pi)⁻¹ h2pi_inv
        (𝓕 (Complex.ofRealCLM.compLp (hf₂.toLp f))) := by
    rw [Lp.bochnerPlancherelEquiv_def]
    rfl
  refine hdil.ae_eq ?_
  have hcoe := (Measure.quasiMeasurePreserving_smul volume h2pi).ae_eq_comp
    (Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ h2pi_inv
      (𝓕 (Complex.ofRealCLM.compLp (hf₂.toLp f))))
  filter_upwards [hcoe] with ξ hξ
  dsimp only [Function.comp_apply] at hξ ⊢
  rw [hbp_def, hξ, inv_smul_smul₀ h2pi ξ,
    smul_comm _ (doubleScaleMultiplier s₁ s₂ ((2 * Real.pi) • ξ)),
    smul_smul, smul_smul, mul_assoc, abs_two_pi_rpow_three_cancel_pert, mul_one]

private lemma unperturbedSolutionHigher_hm_hi_four {s₁ s₂ : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      ((2 * Real.pi * ‖ξ‖) ^ (2 * (1 + s₂ - s₁)) *
        doubleScaleMultiplier s₁ s₂ ((2 * Real.pi) • ξ) : ℝ) •
        (𝓕 (Complex.ofRealCLM.compLp (h.hf_memLp_two.toLp f)) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) ξ) 2 volume := by
  have hf₂ := h.hf_memLp_two
  let F_bp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (Complex.ofRealCLM.compLp (hf₂.toLp f))
  let G_bp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (Complex.ofRealCLM.compLp (sourceFracLp h))
  have hdom : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (‖p‖ ^ (2 * (1 - s₁)) : ℝ) • F_bp p) 2 volume := by
    refine (Lp.memLp G_bp).ae_eq ?_
    filter_upwards [(sourceFracLp_spec h).bochnerPlancherel_ae_of_integrable h.hf_l1,
      bochnerPlancherel_ofReal_compLp_toLp_ae_pert h.hf_l1 hf₂] with p h1 h2
    rw [h1, h2]
  have hasm_mult : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) ↦
        ‖p‖ ^ (2 * (1 + s₂ - s₁)) * doubleScaleMultiplier s₁ s₂ p) volume := by
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        ‖p‖ ^ (2 * (1 + s₂ - s₁)) * (‖p‖ ^ (2 * s₁) + ‖p‖ ^ (2 * s₂))⁻¹) :=
      (continuous_norm.measurable.pow_const _).mul
        (((continuous_norm.measurable.pow_const _).add
          (continuous_norm.measurable.pow_const _)).inv)
    refine h1.aestronglyMeasurable.congr (.of_forall fun p ↦ ?_)
    dsimp only
    rw [doubleScaleMultiplier_apply]
  have hm_hi : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (‖p‖ ^ (2 * (1 + s₂ - s₁)) * doubleScaleMultiplier s₁ s₂ p : ℝ) • F_bp p) 2 volume := by
    refine hdom.of_le_mul (c := 1) (hasm_mult.smul (Lp.aestronglyMeasurable F_bp))
      (.of_forall fun p ↦ ?_)
    rw [one_mul, norm_smul, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg p) _)
        (doubleScaleMultiplier_nonneg s₁ s₂ p)),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg p) _)]
    exact mul_le_mul_of_nonneg_right
      (rpow_higher_order_mul_doubleScaleMultiplier_le h.hs₁_low h.hs₁_high h.hs₁₂ p)
      (norm_nonneg _)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  have h2pi_inv : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 := inv_ne_zero h2pi
  have hdil := hm_hi.unitaryDilate h2pi
  have hbp_def : Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (Complex.ofRealCLM.compLp (hf₂.toLp f)) =
      Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin 3)) ℂ (2 * Real.pi)⁻¹ h2pi_inv
        (𝓕 (Complex.ofRealCLM.compLp (hf₂.toLp f))) := by
    rw [Lp.bochnerPlancherelEquiv_def]
    rfl
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  refine hdil.ae_eq ?_
  have hcoe := (Measure.quasiMeasurePreserving_smul volume h2pi).ae_eq_comp
    (Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ h2pi_inv
      (𝓕 (Complex.ofRealCLM.compLp (hf₂.toLp f))))
  filter_upwards [hcoe] with ξ hξ
  dsimp only [Function.comp_apply, F_bp] at hξ ⊢
  rw [hbp_def, hξ, inv_smul_smul₀ h2pi ξ, norm_smul, Real.norm_of_nonneg h2pi_pos.le,
    smul_comm _ (((2 * Real.pi * ‖ξ‖) ^ (2 * (1 + s₂ - s₁)) *
      doubleScaleMultiplier s₁ s₂ ((2 * Real.pi) • ξ) : ℝ)),
    smul_smul, smul_smul, mul_assoc, abs_two_pi_rpow_three_cancel_pert, mul_one]

/-- Lifted higher-order Sobolev representative `u₀ ∈ H^{2(1 + s₂ - s₁)}(ℝ³)` of
`unperturbedSolution h` (`main.tex:360–364`). -/
def unperturbedSolutionHigher {s₁ s₂ : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) :
    RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * (1 + s₂ - s₁)) :=
  ofRealRadialMultiplier (by linarith [h.hs₁_low, h.hs₁₂] : 0 ≤ 2 * (1 + s₂ - s₁))
    (h.hf_memLp_two.toLp f) (fun ξ ↦ by rw [smul_neg, doubleScaleMultiplier_neg])
    (unperturbedSolutionHigher_hm_four h) (unperturbedSolutionHigher_hm_hi_four h)

/-- `unperturbedSolutionHigher h` has the same underlying `L²(ℝ³)` function as
`unperturbedSolution h`. -/
@[simp]
theorem unperturbedSolutionHigher_toLp {s₁ s₂ : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) :
    (unperturbedSolutionHigher h).toLp = (unperturbedSolution h).toLp := by
  have hbp : Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (Complex.ofRealCLM.compLp (unperturbedSolutionHigher h).toLp) =
      Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp (unperturbedSolution h).toLp) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
    have hu₀_bp : (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp (unperturbedSolution h).toLp) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) =ᵐ[volume]
        fun p : EuclideanSpace ℝ (Fin 3) ↦
          (doubleScaleMultiplier s₁ s₂ p : ℝ) •
            (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
              (Complex.ofRealCLM.compLp (h.hf_memLp_two.toLp f)) :
                Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p := by
      simpa only [mono_toLp] using
        (isLinearDoubleScaleSolution_iff_bochnerPlancherel
          h.hs₁_pos.le h.hs₁₂.le h.hf_memLp_two).mp (unperturbedSolution_spec h)
    refine Lp.ext ?_
    have hae := bochnerPlancherel_ofRealRadialMultiplier_ae
      (by linarith [h.hs₁_low, h.hs₁₂] : 0 ≤ 2 * (1 + s₂ - s₁)) (h.hf_memLp_two.toLp f)
      (fun ξ ↦ by rw [smul_neg, doubleScaleMultiplier_neg])
      (unperturbedSolutionHigher_hm_four h) (unperturbedSolutionHigher_hm_hi_four h)
    filter_upwards [hae, hu₀_bp] with p h1 h2
    rw [unperturbedSolutionHigher, h1, smul_inv_smul₀ h2pi, h2]
  exact compLp_ofReal_injective_pert
    ((Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ).injective hbp)

/-- Equation `(\ref{s1s2u0f})`: the unperturbed solution `u₀ ∈ H²(ℝ³)` satisfies
`[-Δ + (-Δ)^{1 + s₂ - s₁}] u₀ = (-Δ)^{1 - s₁} f` in `L²(ℝ³)` (`main.tex:360–364`). -/
theorem unperturbedSolution_higher_order_eq {s₁ s₂ : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) :
    -weakLaplacianLp (unperturbedSolution h) +
      fracLapLp (by linarith [h.hs₁_low, h.hs₁₂] : 0 ≤ 1 + s₂ - s₁)
        (unperturbedSolutionHigher h) =
      sourceFracLp h := by
  let u₀ := unperturbedSolution h
  let u₁ := unperturbedSolutionHigher h
  have hu₁_lp : u₁.toLp = u₀.toLp := unperturbedSolutionHigher_toLp h
  let L_lp : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    -weakLaplacianLp u₀ + fracLapLp (by linarith [h.hs₁_low, h.hs₁₂] : 0 ≤ 1 + s₂ - s₁) u₁
  have hcomp_add : Complex.ofRealCLM.compLp L_lp =
      -Complex.ofRealCLM.compLp (weakLaplacianLp u₀) +
        Complex.ofRealCLM.compLp
          (fracLapLp (by linarith [h.hs₁_low, h.hs₁₂] : 0 ≤ 1 + s₂ - s₁) u₁) := by
    change Complex.ofRealCLM.compLpL 2 volume
      (-weakLaplacianLp u₀ + fracLapLp _ u₁) = _
    rw [map_add, map_neg]
    rfl
  let U₀ := Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
    (Complex.ofRealCLM.compLp u₀.toLp)
  let F_bp := Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
    (Complex.ofRealCLM.compLp (h.hf_memLp_two.toLp f))
  have hu₀_bp : (U₀ : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun p : EuclideanSpace ℝ (Fin 3) ↦ (doubleScaleMultiplier s₁ s₂ p : ℝ) • F_bp p := by
    simpa only [mono_toLp] using
      (isLinearDoubleScaleSolution_iff_bochnerPlancherel
        h.hs₁_pos.le h.hs₁₂.le h.hf_memLp_two).mp (unperturbedSolution_spec h)
  have hfl_bp := bochnerPlancherel_fracLapLp_ae
    (by linarith [h.hs₁_low, h.hs₁₂] : 0 ≤ 1 + s₂ - s₁) u₁
  rw [hu₁_lp] at hfl_bp
  have hbp_eq : Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (Complex.ofRealCLM.compLp L_lp) =
      Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp (sourceFracLp h)) := by
    refine Lp.ext ?_
    rw [hcomp_add, map_add, map_neg]
    filter_upwards [Lp.coeFn_add
        (-(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (weakLaplacianLp u₀))))
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (fracLapLp _ u₁))),
      Lp.coeFn_neg (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp (weakLaplacianLp u₀))),
      bochnerPlancherel_weakLaplacianLp_ae u₀, hfl_bp, hu₀_bp,
      (sourceFracLp_spec h).bochnerPlancherel_ae_of_integrable h.hf_l1,
      bochnerPlancherel_ofReal_compLp_toLp_ae_pert h.hf_l1 h.hf_memLp_two,
      ae_ne_zero_r3_pert] with p hadd hneg hW hFL hU hSF hF hp0
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    have hsym_ne : ‖p‖ ^ (2 * s₁) + ‖p‖ ^ (2 * s₂) ≠ 0 := by
      simpa only [doubleScaleSymbol_apply] using
        (doubleScaleSymbol_pos (s₁ := s₁) (s₂ := s₂) hp0).ne'
    have hpow1 : ‖p‖ ^ (2 : ℕ) = ‖p‖ ^ (2 * (1 - s₁)) * ‖p‖ ^ (2 * s₁) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hp_pos]
      congr 1; push_cast; ring
    have hpow2 : ‖p‖ ^ (2 * (1 + s₂ - s₁)) = ‖p‖ ^ (2 * (1 - s₁)) * ‖p‖ ^ (2 * s₂) := by
      rw [← Real.rpow_add hp_pos]
      congr 1; ring
    have hrat : (‖p‖ ^ (2 : ℕ) + ‖p‖ ^ (2 * (1 + s₂ - s₁))) *
        doubleScaleMultiplier s₁ s₂ p = ‖p‖ ^ (2 * (1 - s₁)) := by
      rw [hpow1, hpow2, doubleScaleMultiplier_apply, ← mul_add, mul_assoc,
        mul_inv_cancel₀ hsym_ne, mul_one]
    rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, hW, hFL, neg_smul, neg_neg,
      ← add_smul, hU, smul_smul, hrat, hSF, hF]
  exact compLp_ofReal_injective_pert
    ((Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ).injective hbp_eq)

/-- Spectral fractional Laplacian relation `(-Δ)^{1 + s₂ - s₁} u₀ = (-Δ)^{1 - s₁} f + Δ u₀`
for the unperturbed solution `u₀`. -/
theorem hasSpectralFracLaplacianL2_unperturbedSolution
    {s₁ s₂ : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) :
    HasSpectralFracLaplacianL2 (1 + s₂ - s₁) (unperturbedSolution h)
      (sourceFracLp h + weakLaplacianLp (unperturbedSolution h)) := by
  have hspec := hasSpectralFracLaplacianL2
    (by linarith [h.hs₁_low, h.hs₁₂] : 0 ≤ 1 + s₂ - s₁) (unperturbedSolutionHigher h)
  have heq_lp : fracLapLp (by linarith [h.hs₁_low, h.hs₁₂] : 0 ≤ 1 + s₂ - s₁)
      (unperturbedSolutionHigher h) =
      sourceFracLp h + weakLaplacianLp (unperturbedSolution h) := by
    rw [← unperturbedSolution_higher_order_eq h]
    abel
  rw [heq_lp] at hspec
  refine hspec.congr_ae ?_
  have hae := congrArg (fun w : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ↦ ⇑w)
    (unperturbedSolutionHigher_toLp h)
  exact hae.eventuallyEq

/-- Nontriviality of the unperturbed linear solution `u₀ ≠ 0` (`main.tex:369–371`). -/
theorem unperturbedSolution_ne_zero {s₁ s₂ : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K) :
    unperturbedSolution h ≠ 0 := by
  intro hu₀
  have hspec := (isLinearDoubleScaleSolution_iff
    h.hs₁_pos.le h.hs₁₂.le h.hf_memLp_two).mp (unperturbedSolution_spec h)
  have hmono0 : mono h.two_mul_s₂_le_two (unperturbedSolution h) = 0 :=
    toLp_injective (by rw [mono_toLp, hu₀, toLp_zero, toLp_zero])
  rw [hmono0, map_zero] at hspec
  have hf0 : f =ᵐ[volume] 0 := by
    filter_upwards [h.hf_memLp_two.coeFn_toLp,
      hspec.symm ▸ Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))] with x h1 h2
    exact h1.symm.trans h2
  exact h.hf_nontrivial hf0

end UnperturbedSolution

section Assumption12

/-- **Assumption 1.2**: admissibility conditions on the nonlinearity `g : ℝ → ℝ`, requiring
`g 0 = 0`, `g' 0 = 0`, `g ∈ D_M` on the Sobolev interval `I = sobolevIntervalR3 u₀`, and
non-vanishing of `g` on `I` (`main.tex:467–470`). -/
structure IsAdmissibleNonlinearity
    (u₀ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) (M : ℝ) (g : ℝ → ℝ) : Prop where
  hg_zero : g 0 = 0
  hg_deriv_zero : deriv g 0 = 0
  hg_ball : g ∈ c2BallOn (sobolevIntervalR3 u₀) M
  hg_nontrivial : ∃ z ∈ sobolevIntervalR3 u₀, g z ≠ 0

namespace IsAdmissibleNonlinearity

variable {u₀ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2} {M : ℝ} {g : ℝ → ℝ}

/-- `C²` regularity of `g` on `sobolevIntervalR3 u₀`. -/
theorem contDiffOn (hg : IsAdmissibleNonlinearity u₀ M g) :
    ContDiffOn ℝ 2 g (sobolevIntervalR3 u₀) :=
  (mem_c2BallOn_iff.mp hg.hg_ball).1

/-- `C²(I)` norm bound `‖g‖_{C²(I)} ≤ M`. -/
theorem c2NormOn_le (hg : IsAdmissibleNonlinearity u₀ M g) :
    c2NormOn (sobolevIntervalR3 u₀) g ≤ M :=
  (mem_c2BallOn_iff.mp hg.hg_ball).2

/-- Strict positivity `0 < M` deduced from `g ∈ D_M` and non-vanishing on `I`. -/
theorem pos_bound (hg : IsAdmissibleNonlinearity u₀ M g) : 0 < M := by
  obtain ⟨z, hz, hgz⟩ := hg.hg_nontrivial
  have hI := sobolevIntervalR3_eq_neg_self u₀
  have hcont : ContinuousOn g (Icc
      (-(sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2 * ‖u₀‖ +
          sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2))
      (sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2 * ‖u₀‖ +
          sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2)) :=
    hI ▸ hg.contDiffOn.continuousOn
  have habs_le : |g z| ≤ supNormOn (sobolevIntervalR3 u₀) g := by
    rw [hI]
    exact abs_le_supNormOn_of_continuousOn hcont (hI ▸ hz)
  have hsup_le : supNormOn (sobolevIntervalR3 u₀) g ≤ c2NormOn (sobolevIntervalR3 u₀) g := by
    rw [c2NormOn_def]
    linarith [supNormOn_nonneg (sobolevIntervalR3 u₀) (derivWithin g (sobolevIntervalR3 u₀)),
      supNormOn_nonneg (sobolevIntervalR3 u₀)
        (iteratedDerivWithin 2 g (sobolevIntervalR3 u₀))]
  exact (abs_pos.mpr hgz).trans_le (habs_le.trans (hsup_le.trans hg.c2NormOn_le))

end IsAdmissibleNonlinearity

end Assumption12

section ThresholdAndEquations

/-- Ball-invariance threshold constant `H` from Theorem 1.3 (`\label{eps}`, `main.tex:489–493`). -/
def thresholdH (s₁ M A K₁ Q : ℝ) : ℝ :=
  2 * M * (A + 1) ^ 2 *
    Real.sqrt
      ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2) * 3) /
          ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
            (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) +
        Q ^ 2 / 4)

/-- Definitional formula for `thresholdH`. -/
theorem thresholdH_def (s₁ M A K₁ Q : ℝ) :
    thresholdH s₁ M A K₁ Q =
      2 * M * (A + 1) ^ 2 *
        Real.sqrt
          ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2) * 3) /
              ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
                (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) +
            Q ^ 2 / 4) := by
  rfl

@[simp, grind =]
theorem thresholdH_apply (s₁ M A K₁ Q : ℝ) :
    thresholdH s₁ M A K₁ Q =
      2 * M * (A + 1) ^ 2 *
        Real.sqrt
          ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2) * 3) /
              ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
                (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) +
            Q ^ 2 / 4) := by
  rfl

/-- Lipschitz contraction constant `σ` from Theorem 1.3 and Theorem 1.5
(`\label{sig}`, `main.tex:932–940`). -/
def contractionSigma (s₁ M A K₁ Q : ℝ) : ℝ :=
  M * (A + 1) *
    Real.sqrt
      ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2)) /
          (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁)) *
          (3 / (3 - 4 * s₁)) +
        Q ^ 2)

/-- Definitional formula for `contractionSigma`. -/
theorem contractionSigma_def (s₁ M A K₁ Q : ℝ) :
    contractionSigma s₁ M A K₁ Q =
      M * (A + 1) *
        Real.sqrt
          ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2)) /
              (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁)) *
              (3 / (3 - 4 * s₁)) +
            Q ^ 2) := by
  rfl

@[simp, grind =]
theorem contractionSigma_apply (s₁ M A K₁ Q : ℝ) :
    contractionSigma s₁ M A K₁ Q =
      M * (A + 1) *
        Real.sqrt
          ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2)) /
              (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁)) *
              (3 / (3 - 4 * s₁)) +
            Q ^ 2) := by
  rfl

/-- Strict positivity `0 < thresholdH s₁ M A K₁ Q` for `1/4 < s₁ < 3/4`, `0 < M`, `0 ≤ A`,
and `0 < Q`. -/
theorem thresholdH_pos {s₁ M A K₁ Q : ℝ}
    (hs₁_low : 1 / 4 < s₁) (hs₁_high : s₁ < 3 / 4)
    (hM : 0 < M) (hA : 0 ≤ A) (hQ : 0 < Q) :
    0 < thresholdH s₁ M A K₁ Q := by
  rw [thresholdH_def]
  have hs₁_pos : 0 < s₁ := by linarith
  have h3_pos : 0 < 3 - 4 * s₁ := by linarith
  have hA1 : 0 < A + 1 := by linarith
  have hK₁_sq : 0 ≤ K₁ ^ 2 := sq_nonneg K₁
  have hrad : 0 <
      (K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2) * 3) /
        ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
          (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) +
      Q ^ 2 / 4 := by
    have hterm1 : 0 ≤ (K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2) * 3) /
        ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
          (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) := by positivity
    have hterm2 : 0 < Q ^ 2 / 4 := by positivity
    linarith
  exact mul_pos (by positivity) (Real.sqrt_pos.mpr hrad)

/-- Nonnegativity of `contractionSigma s₁ M A K₁ Q` for `0 ≤ M` and `0 ≤ A`. -/
theorem contractionSigma_nonneg {s₁ M A K₁ Q : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) :
    0 ≤ contractionSigma s₁ M A K₁ Q := by
  rw [contractionSigma_def]
  exact mul_nonneg (mul_nonneg hM (by linarith)) (Real.sqrt_nonneg _)

/-- Strict comparison `contractionSigma s₁ M A K₁ Q < thresholdH s₁ M A K₁ Q` when `0 < A`. -/
theorem contractionSigma_lt_thresholdH {s₁ M A K₁ Q : ℝ}
    (hs₁_low : 1 / 4 < s₁) (hs₁_high : s₁ < 3 / 4)
    (hM : 0 < M) (hA : 0 < A) (hK₁ : 0 ≤ K₁) (hQ : 0 < Q) :
    contractionSigma s₁ M A K₁ Q < thresholdH s₁ M A K₁ Q := by
  rw [contractionSigma_def, thresholdH_def]
  exact sigma_lt_thresholdH_aux_of_one_lt hs₁_low hs₁_high hM (by linarith : 1 < A + 1) hK₁ hQ

/-- Solution predicate for the auxiliary linear problem `(\ref{aux})` (`main.tex:398–401`):
`[(-Δ)^{s₁} + (-Δ)^{s₂}] u = ε (K ⋆ g(u₀ + v))` for `u ∈ H²(ℝ³)`. -/
def IsAuxiliaryDoubleScaleSolution (s₁ s₂ ε : ℝ)
    (K : EuclideanSpace ℝ (Fin 3) → ℝ) (g : ℝ → ℝ)
    (u₀ v u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) : Prop :=
  ∃ hle2 : 2 * s₂ ≤ 2,
    IsLinearDoubleScaleSolution s₁ s₂
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ε * (K ⋆[lsmul ℝ ℝ, volume] fun y : EuclideanSpace ℝ (Fin 3) ↦ g (u₀ y + v y)) x)
      (mono hle2 u)

/-- Definitional formula for `IsAuxiliaryDoubleScaleSolution`. -/
theorem isAuxiliaryDoubleScaleSolution_def (s₁ s₂ ε : ℝ)
    (K : EuclideanSpace ℝ (Fin 3) → ℝ) (g : ℝ → ℝ)
    (u₀ v u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) :
    IsAuxiliaryDoubleScaleSolution s₁ s₂ ε K g u₀ v u =
      (∃ hle2 : 2 * s₂ ≤ 2,
        IsLinearDoubleScaleSolution s₁ s₂
          (fun x : EuclideanSpace ℝ (Fin 3) ↦
            ε * (K ⋆[lsmul ℝ ℝ, volume] fun y : EuclideanSpace ℝ (Fin 3) ↦ g (u₀ y + v y)) x)
          (mono hle2 u)) := by
  rfl

/-- Characterization of `IsAuxiliaryDoubleScaleSolution` when `2 * s₂ ≤ 2` is given. -/
@[simp]
theorem isAuxiliaryDoubleScaleSolution_iff {s₁ s₂ ε : ℝ} (hle2 : 2 * s₂ ≤ 2)
    {K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    {u₀ v u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2} :
    IsAuxiliaryDoubleScaleSolution s₁ s₂ ε K g u₀ v u ↔
      IsLinearDoubleScaleSolution s₁ s₂
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          ε * (K ⋆[lsmul ℝ ℝ, volume] fun y : EuclideanSpace ℝ (Fin 3) ↦ g (u₀ y + v y)) x)
        (mono hle2 u) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hle2, h⟩⟩

/-- Solution predicate for the perturbative nonlinear equation `(\ref{pert})` (`main.tex:381–384`):
`[(-Δ)^{s₁} + (-Δ)^{s₂}] u_p = ε (K ⋆ g(u₀ + u_p))` for `u_p ∈ H²(ℝ³)`. -/
def IsPerturbedDoubleScaleSolution (s₁ s₂ ε : ℝ)
    (K : EuclideanSpace ℝ (Fin 3) → ℝ) (g : ℝ → ℝ)
    (u₀ u_p : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) : Prop :=
  IsAuxiliaryDoubleScaleSolution s₁ s₂ ε K g u₀ u_p u_p

/-- Definitional formula for `IsPerturbedDoubleScaleSolution`. -/
theorem isPerturbedDoubleScaleSolution_def (s₁ s₂ ε : ℝ)
    (K : EuclideanSpace ℝ (Fin 3) → ℝ) (g : ℝ → ℝ)
    (u₀ u_p : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) :
    IsPerturbedDoubleScaleSolution s₁ s₂ ε K g u₀ u_p =
      IsAuxiliaryDoubleScaleSolution s₁ s₂ ε K g u₀ u_p u_p := by
  rfl

/-- Characterization of `IsPerturbedDoubleScaleSolution` when `2 * s₂ ≤ 2` is given. -/
@[simp]
theorem isPerturbedDoubleScaleSolution_iff {s₁ s₂ ε : ℝ} (hle2 : 2 * s₂ ≤ 2)
    {K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    {u₀ u_p : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2} :
    IsPerturbedDoubleScaleSolution s₁ s₂ ε K g u₀ u_p ↔
      IsLinearDoubleScaleSolution s₁ s₂
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          ε * (K ⋆[lsmul ℝ ℝ, volume] fun y : EuclideanSpace ℝ (Fin 3) ↦ g (u₀ y + u_p y)) x)
        (mono hle2 u_p) :=
  isAuxiliaryDoubleScaleSolution_iff hle2

/-- Solution predicate for the stationary nonlinear integro-differential equation `(\ref{p})`
(`main.tex:217–220`): `[(-Δ)^{s₁} + (-Δ)^{s₂}] u = ε (K ⋆ g(u)) + f` for `u ∈ H²(ℝ³)`. -/
def IsStationaryDoubleScaleSolution (s₁ s₂ ε : ℝ)
    (f K : EuclideanSpace ℝ (Fin 3) → ℝ) (g : ℝ → ℝ)
    (u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) : Prop :=
  ∃ hle2 : 2 * s₂ ≤ 2,
    IsLinearDoubleScaleSolution s₁ s₂
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ε * (K ⋆[lsmul ℝ ℝ, volume] fun y : EuclideanSpace ℝ (Fin 3) ↦ g (u y)) x + f x)
      (mono hle2 u)

/-- Definitional formula for `IsStationaryDoubleScaleSolution`. -/
theorem isStationaryDoubleScaleSolution_def (s₁ s₂ ε : ℝ)
    (f K : EuclideanSpace ℝ (Fin 3) → ℝ) (g : ℝ → ℝ)
    (u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) :
    IsStationaryDoubleScaleSolution s₁ s₂ ε f K g u =
      (∃ hle2 : 2 * s₂ ≤ 2,
        IsLinearDoubleScaleSolution s₁ s₂
          (fun x : EuclideanSpace ℝ (Fin 3) ↦
            ε * (K ⋆[lsmul ℝ ℝ, volume] fun y : EuclideanSpace ℝ (Fin 3) ↦ g (u y)) x + f x)
          (mono hle2 u)) := by
  rfl

/-- Characterization of `IsStationaryDoubleScaleSolution` when `2 * s₂ ≤ 2` is given. -/
@[simp]
theorem isStationaryDoubleScaleSolution_iff {s₁ s₂ ε : ℝ} (hle2 : 2 * s₂ ≤ 2)
    {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    {u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2} :
    IsStationaryDoubleScaleSolution s₁ s₂ ε f K g u ↔
      IsLinearDoubleScaleSolution s₁ s₂
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          ε * (K ⋆[lsmul ℝ ℝ, volume] fun y : EuclideanSpace ℝ (Fin 3) ↦ g (u y)) x + f x)
        (mono hle2 u) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hle2, h⟩⟩

end ThresholdAndEquations

section AuxiliaryContraction

private lemma mul_convolution_r3 (ε : ℝ) (K G : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ε * (K ⋆[lsmul ℝ ℝ, volume] G) x = (K ⋆[lsmul ℝ ℝ, volume] fun y ↦ ε * G y) x := by
  rw [convolution_lsmul, convolution_lsmul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul]
  ring

private lemma convolution_congr_right_ae
    (K : EuclideanSpace ℝ (Fin 3) → ℝ) {G₁ G₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hG : G₁ =ᵐ[volume] G₂) (x : EuclideanSpace ℝ (Fin 3)) :
    (K ⋆[lsmul ℝ ℝ, volume] G₁) x = (K ⋆[lsmul ℝ ℝ, volume] G₂) x := by
  rw [convolution_lsmul, convolution_lsmul]
  refine integral_congr_ae ?_
  have hmp :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hG
  filter_upwards [hmp] with y hy
  simp only [Function.comp_apply, smul_eq_mul] at hy ⊢
  rw [hy]

private lemma sub_convolution_r3_ae {K G₁ G₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hK : Integrable K volume) (hG₁ : Integrable G₁ volume) (hG₂ : Integrable G₂ volume) :
    (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (K ⋆[lsmul ℝ ℝ, volume] G₁) x - (K ⋆[lsmul ℝ ℝ, volume] G₂) x) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin 3) ↦
        (K ⋆[lsmul ℝ ℝ, volume] fun y ↦ G₁ y - G₂ y) x := by
  filter_upwards [(hK.convolution_integrand (lsmul ℝ ℝ) hG₁).prod_right_ae,
    (hK.convolution_integrand (lsmul ℝ ℝ) hG₂).prod_right_ae] with x hint₁ hint₂
  rw [convolution_lsmul, convolution_lsmul, convolution_lsmul]
  simp only [lsmul_apply, smul_eq_mul] at hint₁ hint₂ ⊢
  rw [← integral_sub hint₁ hint₂]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  ring

/-- Existence and uniqueness in `H²(ℝ³)` of the solution `u` to the auxiliary linear equation
`(\ref{aux})` for any `v ∈ H²(ℝ³)` with `‖v‖ ≤ 1` (`main.tex:398–405`, `731–743`). -/
theorem existsUnique_auxiliarySolution
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    (ε : ℝ) {v : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2} (hv : ‖v‖ ≤ 1) :
    ∃! u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2,
      IsAuxiliaryDoubleScaleSolution s₁ s₂ ε K g (unperturbedSolution h) v u := by
  let u₀ := unperturbedSolution h
  let G_ε : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ε * g (u₀ y + v y)
  have hGε₁ : Integrable G_ε volume :=
    (integrable_comp_add u₀ v hv hg.contDiffOn hg.hg_zero hg.hg_deriv_zero).const_mul ε
  have hGε₂ : MemLp G_ε 2 volume :=
    (memLp_two_comp_add u₀ v hv hg.contDiffOn hg.hg_zero).const_mul ε
  obtain ⟨u, hu, hu_uniq⟩ := existsUnique_doubleScale_convolution_H2
    h.hs₁_low h.hs₁_high h.hs₁₂ h.hs₂ h.hK_l1 (kernelFracLp_spec h) hGε₁ hGε₂
  have hconv_eq : (K ⋆[lsmul ℝ ℝ, volume] G_ε) =
      fun x : EuclideanSpace ℝ (Fin 3) ↦
        ε * (K ⋆[lsmul ℝ ℝ, volume] fun y : EuclideanSpace ℝ (Fin 3) ↦ g (u₀ y + v y)) x :=
    funext fun x ↦ (mul_convolution_r3 ε K (fun y ↦ g (u₀ y + v y)) x).symm
  rw [hconv_eq] at hu
  refine ⟨u, (isAuxiliaryDoubleScaleSolution_iff h.two_mul_s₂_le_two).mpr hu, fun u' hu' ↦ ?_⟩
  have hu'' := (isAuxiliaryDoubleScaleSolution_iff h.two_mul_s₂_le_two).mp hu'
  rw [← hconv_eq] at hu''
  exact hu_uniq u' hu''

/-- Solution operator `v ↦ u` for the auxiliary linear problem `(\ref{aux})` when `‖v‖ ≤ 1`. -/
def auxSolutionMap
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    (ε : ℝ) {v : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2} (hv : ‖v‖ ≤ 1) :
    RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2 :=
  Classical.choose (existsUnique_auxiliarySolution h hg ε hv).exists

/-- `auxSolutionMap h hg ε hv` solves the auxiliary linear problem `(\ref{aux})`. -/
theorem auxSolutionMap_spec
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    (ε : ℝ) {v : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2} (hv : ‖v‖ ≤ 1) :
    IsAuxiliaryDoubleScaleSolution s₁ s₂ ε K g (unperturbedSolution h) v
      (auxSolutionMap h hg ε hv) :=
  Classical.choose_spec (existsUnique_auxiliarySolution h hg ε hv).exists

/-- Uniqueness characterization of `auxSolutionMap h hg ε hv`. -/
theorem auxSolutionMap_unique
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    (ε : ℝ) {v : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2} (hv : ‖v‖ ≤ 1)
    {u' : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2}
    (hu' : IsAuxiliaryDoubleScaleSolution s₁ s₂ ε K g (unperturbedSolution h) v u') :
    u' = auxSolutionMap h hg ε hv :=
  (existsUnique_auxiliarySolution h hg ε hv).unique hu' (auxSolutionMap_spec h hg ε hv)

/-- Equation `(\ref{uh3e})`: `H²(ℝ³)` norm bound `‖u‖_{H²(ℝ³)} ≤ ε H` for the auxiliary solution
`u = auxSolutionMap h hg ε hv` when `0 ≤ ε` and `‖v‖ ≤ 1` (`main.tex:684–726`). -/
theorem norm_auxSolutionMap_le
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    {ε : ℝ} (hε : 0 ≤ ε)
    {v : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2} (hv : ‖v‖ ≤ 1) :
    ‖auxSolutionMap h hg ε hv‖ ≤
      ε * thresholdH s₁ M ‖unperturbedSolution h‖
        (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖ := by
  let u₀ := unperturbedSolution h
  let u := auxSolutionMap h hg ε hv
  let A : ℝ := ‖u₀‖
  let K₁ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 3), |K x|
  let Q : ℝ := ‖kernelFracLp h‖
  have hM_pos : 0 < M := hg.pos_bound
  have hA_nn : 0 ≤ A := norm_nonneg u₀
  have hA1_pos : 0 < A + 1 := by linarith
  have hK₁_nn : 0 ≤ K₁ := integral_nonneg fun _ ↦ abs_nonneg _
  have hQ_pos : 0 < Q := kernelFracNorm_pos h
  have hH_pos : 0 < thresholdH s₁ M A K₁ Q :=
    thresholdH_pos h.hs₁_low h.hs₁_high hM_pos hA_nn hQ_pos
  let G : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ g (u₀ y + v y)
  let G_ε : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ε * G y
  have hG₁ := integrable_comp_add u₀ v hv hg.contDiffOn hg.hg_zero hg.hg_deriv_zero
  have hG₂ := memLp_two_comp_add u₀ v hv hg.contDiffOn hg.hg_zero
  have hGε₁ : Integrable G_ε volume := hG₁.const_mul ε
  have hGε₂ : MemLp G_ε 2 volume := hG₂.const_mul ε
  have hu_conv : IsLinearDoubleScaleSolution s₁ s₂ (K ⋆[lsmul ℝ ℝ, volume] G_ε)
      (mono h.two_mul_s₂_le_two u) := by
    have h1 := (isAuxiliaryDoubleScaleSolution_iff h.two_mul_s₂_le_two).mp
      (auxSolutionMap_spec h hg ε hv)
    have hconv_eq : (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ε * (K ⋆[lsmul ℝ ℝ, volume] G) x) = (K ⋆[lsmul ℝ ℝ, volume] G_ε) :=
      funext fun x ↦ mul_convolution_r3 ε K G x
    rwa [hconv_eq] at h1
  have hGε_l1 : ∫ x : EuclideanSpace ℝ (Fin 3), |G_ε x| ≤ ε * ((M / 2) * (A + 1) ^ 2) := by
    have habs : (fun x : EuclideanSpace ℝ (Fin 3) ↦ |G_ε x|) =
        fun x ↦ ε * |G x| := by
      ext x
      simp only [G_ε, abs_mul, abs_of_nonneg hε]
    rw [habs, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hε
    refine (integral_abs_comp_add_le u₀ v hv hg.contDiffOn hg.hg_zero hg.hg_deriv_zero).trans ?_
    gcongr
    exact hg.c2NormOn_le
  have hGε_l2 : ‖hGε₂.toLp G_ε‖ ≤ ε * (M * (A + 1)) := by
    have htoLp_eq : hGε₂.toLp G_ε = ε • hG₂.toLp G := by
      refine Lp.ext ?_
      filter_upwards [hGε₂.coeFn_toLp, Lp.coeFn_smul ε (hG₂.toLp G), hG₂.coeFn_toLp] with
        x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
    rw [htoLp_eq, norm_smul, Real.norm_of_nonneg hε]
    refine mul_le_mul_of_nonneg_left ?_ hε
    refine (norm_toLp_comp_add_le u₀ v hv hg.contDiffOn hg.hg_zero).trans ?_
    gcongr
    exact hg.c2NormOn_le
  let α : ℝ := (A + 1) ^ 2 / (8 * Real.pi ^ 2 * (3 - 4 * s₁))
  have hs₁_pos : 0 < s₁ := h.hs₁_pos
  have h3_pos : 0 < 3 - 4 * s₁ := by linarith [h.hs₁_high]
  have hα : 0 < α := by positivity
  let R : ℝ := radialSplitMinimizer s₁ α
  have hR : 0 < R := radialSplitMinimizer_pos h.hs₁_low h.hs₁_high hα
  have hRpow1 : 0 ≤ R ^ (3 - 4 * s₁) / (3 - 4 * s₁) :=
    div_nonneg (Real.rpow_nonneg hR.le _) h3_pos.le
  have hRpow2 : 0 < R ^ (4 * s₁) := Real.rpow_pos_of_pos hR _
  have hu_l2_sq : ‖u.toLp‖ ^ 2 ≤
      ε ^ 2 * M ^ 2 * (A + 1) ^ 4 *
        ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2) * 3) /
          ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
            (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3))) := by
    have hsplit := norm_toLp_sq_doubleScale_convolution_le
      h.hs₁_low h.hs₁_high h.hs₁₂ h.hs₂ h.hK_l1 hGε₁ hGε₂ hu_conv (R := R) hR
    have hterm1 : (1 / (2 * Real.pi ^ 2)) * (∫ x : EuclideanSpace ℝ (Fin 3), |G_ε x|) ^ 2 *
        (R ^ (3 - 4 * s₁) / (3 - 4 * s₁)) ≤
        (1 / (2 * Real.pi ^ 2)) * (ε * ((M / 2) * (A + 1) ^ 2)) ^ 2 *
          (R ^ (3 - 4 * s₁) / (3 - 4 * s₁)) := by
      have hsq := pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hGε_l1 2
      gcongr
    have hterm2 : ‖hGε₂.toLp G_ε‖ ^ 2 / R ^ (4 * s₁) ≤
        (ε * (M * (A + 1))) ^ 2 / R ^ (4 * s₁) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hGε_l2 2
      gcongr
    have halg1 :
        K₁ ^ 2 * ((1 / (2 * Real.pi ^ 2)) * (ε * ((M / 2) * (A + 1) ^ 2)) ^ 2 *
          (R ^ (3 - 4 * s₁) / (3 - 4 * s₁)) +
          (ε * (M * (A + 1))) ^ 2 / R ^ (4 * s₁)) =
        ε ^ 2 * K₁ ^ 2 * M ^ 2 * ((A + 1) ^ 2 * radialSplitFun s₁ α R) := by
      rw [radialSplitFun_apply]
      dsimp only [α]
      field_simp [Real.pi_ne_zero, h3_pos.ne', hRpow2.ne']
      ring
    have hmin_eval : (A + 1) ^ 2 * radialSplitFun s₁ α R =
        (A + 1) ^ (2 + 8 * s₁ / 3) *
          (3 / ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
            (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3))) := by
      dsimp only [R, α]
      rw [radialSplitFun_minimizer h.hs₁_low h.hs₁_high hα]
      exact radialSplitMinVal_div_eight_pi_sq h.hs₁_low h.hs₁_high hA1_pos
    have hA_exp : (A + 1) ^ (2 + 8 * s₁ / 3) =
        (A + 1) ^ 4 * (A + 1) ^ (8 * s₁ / 3 - 2) := by
      rw [← Real.rpow_natCast (A + 1) 4, ← Real.rpow_add hA1_pos]
      congr 1; push_cast; ring
    calc ‖u.toLp‖ ^ 2
        ≤ K₁ ^ 2 * ((1 / (2 * Real.pi ^ 2)) * (∫ x : EuclideanSpace ℝ (Fin 3), |G_ε x|) ^ 2 *
            (R ^ (3 - 4 * s₁) / (3 - 4 * s₁)) +
            ‖hGε₂.toLp G_ε‖ ^ 2 / R ^ (4 * s₁)) := hsplit
      _ ≤ K₁ ^ 2 * ((1 / (2 * Real.pi ^ 2)) * (ε * ((M / 2) * (A + 1) ^ 2)) ^ 2 *
            (R ^ (3 - 4 * s₁) / (3 - 4 * s₁)) +
            (ε * (M * (A + 1))) ^ 2 / R ^ (4 * s₁)) := by gcongr
      _ = ε ^ 2 * K₁ ^ 2 * M ^ 2 * ((A + 1) ^ 2 * radialSplitFun s₁ α R) := halg1
      _ = ε ^ 2 * K₁ ^ 2 * M ^ 2 *
            ((A + 1) ^ (2 + 8 * s₁ / 3) *
              (3 / ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
                (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)))) := by rw [hmin_eval]
      _ = ε ^ 2 * M ^ 2 * (A + 1) ^ 4 *
            ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2) * 3) /
              ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
                (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3))) := by
          rw [hA_exp]; ring
  have hu_lap_sq : ‖weakLaplacianLp u‖ ^ 2 ≤ ε ^ 2 * M ^ 2 * (A + 1) ^ 4 * (Q ^ 2 / 4) := by
    have hlap := norm_weakLaplacianLp_doubleScale_convolution_le
      h.hs₁_low h.hs₁_high h.hs₁₂ h.hs₂ h.hK_l1 (kernelFracLp_spec h) hGε₁ hGε₂ hu_conv
    have hlap_le : ‖weakLaplacianLp u‖ ≤ ε * ((M / 2) * (A + 1) ^ 2) * Q :=
      hlap.trans (mul_le_mul_of_nonneg_right hGε_l1 hQ_pos.le)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlap_le 2
    refine hsq.trans_eq ?_
    ring
  have hsq_total : ‖u‖ ^ 2 ≤ (ε * thresholdH s₁ M A K₁ Q) ^ 2 := by
    rw [norm_sq_eq_add_norm_sq_weakLaplacianLp u, thresholdH_def, mul_pow, mul_pow,
      Real.sq_sqrt (by
        have h1 : 0 ≤ (K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2) * 3) /
            ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
              (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) := by positivity
        have h2 : 0 ≤ Q ^ 2 / 4 := by positivity
        linarith)]
    calc ‖u.toLp‖ ^ 2 + ‖weakLaplacianLp u‖ ^ 2
        ≤ ε ^ 2 * M ^ 2 * (A + 1) ^ 4 *
            ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2) * 3) /
              ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
                (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3))) +
            ε ^ 2 * M ^ 2 * (A + 1) ^ 4 * (Q ^ 2 / 4) := add_le_add hu_l2_sq hu_lap_sq
      _ ≤ ε ^ 2 * ((2 * M * (A + 1) ^ 2) ^ 2 *
            ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2) * 3) /
              ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
                (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) + Q ^ 2 / 4)) := by
          have hcoeff_nn : 0 ≤ ε ^ 2 * M ^ 2 * (A + 1) ^ 4 *
              ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2) * 3) /
                ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
                  (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) + Q ^ 2 / 4) := by positivity
          linarith [show ε ^ 2 * ((2 * M * (A + 1) ^ 2) ^ 2 *
              ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2) * 3) /
                ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
                  (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) + Q ^ 2 / 4)) =
            4 * (ε ^ 2 * M ^ 2 * (A + 1) ^ 4 *
              ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2) * 3) /
                ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
                  (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) + Q ^ 2 / 4)) by ring]
  exact le_of_sq_le_sq hsq_total (mul_nonneg hε hH_pos.le)

/-- Equation `(\ref{contr})`: `H²(ℝ³)` Lipschitz bound
`‖t_g v₁ - t_g v₂‖_{H²(ℝ³)} ≤ (ε σ) ‖v₁ - v₂‖_{H²(ℝ³)}` for `‖v₁‖ ≤ 1`, `‖v₂‖ ≤ 1`, and
`0 ≤ ε` (`main.tex:747–884`). -/
theorem norm_auxSolutionMap_sub_le
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    {ε : ℝ} (hε : 0 ≤ ε)
    {v₁ v₂ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2} (hv₁ : ‖v₁‖ ≤ 1) (hv₂ : ‖v₂‖ ≤ 1) :
    ‖auxSolutionMap h hg ε hv₁ - auxSolutionMap h hg ε hv₂‖ ≤
      (ε * contractionSigma s₁ M ‖unperturbedSolution h‖
        (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖) * ‖v₁ - v₂‖ := by
  let u₀ := unperturbedSolution h
  let u₁ := auxSolutionMap h hg ε hv₁
  let u₂ := auxSolutionMap h hg ε hv₂
  let A : ℝ := ‖u₀‖
  let K₁ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 3), |K x|
  let Q : ℝ := ‖kernelFracLp h‖
  have hM_pos : 0 < M := hg.pos_bound
  have hA_nn : 0 ≤ A := norm_nonneg u₀
  have hA1_pos : 0 < A + 1 := by linarith
  have hK₁_nn : 0 ≤ K₁ := integral_nonneg fun _ ↦ abs_nonneg _
  have hQ_pos : 0 < Q := kernelFracNorm_pos h
  have hσ_nn : 0 ≤ contractionSigma s₁ M A K₁ Q := contractionSigma_nonneg hM_pos.le hA_nn
  let G₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ g (u₀ y + v₁ y)
  let G₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ g (u₀ y + v₂ y)
  let dG : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ g (u₀ y + v₁ y) - g (u₀ y + v₂ y)
  let dG_ε : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ε * dG y
  have hG₁_int := integrable_comp_add u₀ v₁ hv₁ hg.contDiffOn hg.hg_zero hg.hg_deriv_zero
  have hG₂_int := integrable_comp_add u₀ v₂ hv₂ hg.contDiffOn hg.hg_zero hg.hg_deriv_zero
  have hdG₁ := integrable_comp_add_sub u₀ v₁ v₂ hv₁ hv₂ hg.contDiffOn hg.hg_deriv_zero
  have hdG₂ := memLp_two_comp_add_sub u₀ v₁ v₂ hv₁ hv₂ hg.contDiffOn
  have hdGε₁ : Integrable dG_ε volume := hdG₁.const_mul ε
  have hdGε₂ : MemLp dG_ε 2 volume := hdG₂.const_mul ε
  have hdiff_sol : IsLinearDoubleScaleSolution s₁ s₂ (K ⋆[lsmul ℝ ℝ, volume] dG_ε)
      (mono h.two_mul_s₂_le_two (u₁ - u₂)) := by
    have hsol₁ := (isAuxiliaryDoubleScaleSolution_iff h.two_mul_s₂_le_two).mp
      (auxSolutionMap_spec h hg ε hv₁)
    have hsol₂ := (isAuxiliaryDoubleScaleSolution_iff h.two_mul_s₂_le_two).mp
      (auxSolutionMap_spec h hg ε hv₂)
    have hf₁ : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ε * (K ⋆[lsmul ℝ ℝ, volume] G₁) x) 2 volume :=
      (memLp_two_convolution_r3 h.hK_l1
        (memLp_two_comp_add u₀ v₁ hv₁ hg.contDiffOn hg.hg_zero)).const_mul ε
    have hf₂ : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ε * (K ⋆[lsmul ℝ ℝ, volume] G₂) x) 2 volume :=
      (memLp_two_convolution_r3 h.hK_l1
        (memLp_two_comp_add u₀ v₂ hv₂ hg.contDiffOn hg.hg_zero)).const_mul ε
    have eq₁ := (isLinearDoubleScaleSolution_iff h.hs₁_pos.le h.hs₁₂.le hf₁).mp hsol₁
    have eq₂ := (isLinearDoubleScaleSolution_iff h.hs₁_pos.le h.hs₁₂.le hf₂).mp hsol₂
    have hmono_sub : mono h.two_mul_s₂_le_two (u₁ - u₂) =
        mono h.two_mul_s₂_le_two u₁ - mono h.two_mul_s₂_le_two u₂ :=
      toLp_injective (by simp)
    have hsub_raw : IsLinearDoubleScaleSolution s₁ s₂
        ((fun x ↦ ε * (K ⋆[lsmul ℝ ℝ, volume] G₁) x) -
          (fun x ↦ ε * (K ⋆[lsmul ℝ ℝ, volume] G₂) x))
        (mono h.two_mul_s₂_le_two (u₁ - u₂)) := by
      refine (isLinearDoubleScaleSolution_iff h.hs₁_pos.le h.hs₁₂.le (hf₁.sub hf₂)).mpr ?_
      rw [hmono_sub, map_sub, eq₁, eq₂, MemLp.toLp_sub hf₁ hf₂]
    refine hsub_raw.congr_ae ?_
    filter_upwards [sub_convolution_r3_ae h.hK_l1 hG₁_int hG₂_int] with x hx
    simp only [Pi.sub_apply, dG_ε, dG]
    rw [← mul_sub, hx, mul_convolution_r3]
  have hdGε_l1 : ∫ x : EuclideanSpace ℝ (Fin 3), |dG_ε x| ≤
      ε * (M * ‖v₁ - v₂‖ * (A + 1)) := by
    have habs : (fun x : EuclideanSpace ℝ (Fin 3) ↦ |dG_ε x|) =
        fun x ↦ ε * |dG x| := by
      ext x
      simp only [dG_ε, abs_mul, abs_of_nonneg hε]
    rw [habs, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hε
    refine (integral_abs_comp_add_sub_le u₀ v₁ v₂ hv₁ hv₂ hg.contDiffOn hg.hg_deriv_zero).trans ?_
    gcongr
    exact hg.c2NormOn_le
  have hdGε_l2 : ‖hdGε₂.toLp dG_ε‖ ≤ ε * (M * ‖v₁ - v₂‖) := by
    have htoLp_eq : hdGε₂.toLp dG_ε = ε • hdG₂.toLp dG := by
      refine Lp.ext ?_
      filter_upwards [hdGε₂.coeFn_toLp, Lp.coeFn_smul ε (hdG₂.toLp dG), hdG₂.coeFn_toLp] with
        x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
    rw [htoLp_eq, norm_smul, Real.norm_of_nonneg hε]
    refine mul_le_mul_of_nonneg_left ?_ hε
    refine (norm_toLp_comp_add_sub_le u₀ v₁ v₂ hv₁ hv₂ hg.contDiffOn).trans ?_
    gcongr
    exact hg.c2NormOn_le
  let α : ℝ := (A + 1) ^ 2 / (2 * Real.pi ^ 2 * (3 - 4 * s₁))
  have hs₁_pos : 0 < s₁ := h.hs₁_pos
  have h3_pos : 0 < 3 - 4 * s₁ := by linarith [h.hs₁_high]
  have hα : 0 < α := by positivity
  let R : ℝ := radialSplitMinimizer s₁ α
  have hR : 0 < R := radialSplitMinimizer_pos h.hs₁_low h.hs₁_high hα
  have hRpow1 : 0 ≤ R ^ (3 - 4 * s₁) / (3 - 4 * s₁) :=
    div_nonneg (Real.rpow_nonneg hR.le _) h3_pos.le
  have hRpow2 : 0 < R ^ (4 * s₁) := Real.rpow_pos_of_pos hR _
  have hdiff_l2_sq : ‖(u₁ - u₂).toLp‖ ^ 2 ≤
      ε ^ 2 * M ^ 2 * (A + 1) ^ 2 *
        ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2)) /
          (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁)) *
          (3 / (3 - 4 * s₁))) * ‖v₁ - v₂‖ ^ 2 := by
    have hsplit := norm_toLp_sq_doubleScale_convolution_le
      h.hs₁_low h.hs₁_high h.hs₁₂ h.hs₂ h.hK_l1 hdGε₁ hdGε₂ hdiff_sol (R := R) hR
    have hterm1 : (1 / (2 * Real.pi ^ 2)) * (∫ x : EuclideanSpace ℝ (Fin 3), |dG_ε x|) ^ 2 *
        (R ^ (3 - 4 * s₁) / (3 - 4 * s₁)) ≤
        (1 / (2 * Real.pi ^ 2)) * (ε * (M * ‖v₁ - v₂‖ * (A + 1))) ^ 2 *
          (R ^ (3 - 4 * s₁) / (3 - 4 * s₁)) := by
      have hsq := pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hdGε_l1 2
      gcongr
    have hterm2 : ‖hdGε₂.toLp dG_ε‖ ^ 2 / R ^ (4 * s₁) ≤
        (ε * (M * ‖v₁ - v₂‖)) ^ 2 / R ^ (4 * s₁) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hdGε_l2 2
      gcongr
    have halg1 :
        K₁ ^ 2 * ((1 / (2 * Real.pi ^ 2)) * (ε * (M * ‖v₁ - v₂‖ * (A + 1))) ^ 2 *
          (R ^ (3 - 4 * s₁) / (3 - 4 * s₁)) +
          (ε * (M * ‖v₁ - v₂‖)) ^ 2 / R ^ (4 * s₁)) =
        ε ^ 2 * K₁ ^ 2 * M ^ 2 * ‖v₁ - v₂‖ ^ 2 * radialSplitFun s₁ α R := by
      rw [radialSplitFun_apply]
      dsimp only [α]
      field_simp [Real.pi_ne_zero, h3_pos.ne', hRpow2.ne']
    have hmin_eval : radialSplitFun s₁ α R =
        (3 / (3 - 4 * s₁)) *
          ((A + 1) ^ (8 * s₁ / 3) /
            (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁))) := by
      dsimp only [R, α]
      rw [radialSplitFun_minimizer h.hs₁_low h.hs₁_high hα]
      exact radialSplitMinVal_div_two_pi_sq h.hs₁_low h.hs₁_high hA1_pos
    have hA_exp : (A + 1) ^ (8 * s₁ / 3) =
        (A + 1) ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2) := by
      rw [← Real.rpow_natCast (A + 1) 2, ← Real.rpow_add hA1_pos]
      congr 1; push_cast; ring
    calc ‖(u₁ - u₂).toLp‖ ^ 2
        ≤ K₁ ^ 2 * ((1 / (2 * Real.pi ^ 2)) * (∫ x : EuclideanSpace ℝ (Fin 3), |dG_ε x|) ^ 2 *
            (R ^ (3 - 4 * s₁) / (3 - 4 * s₁)) +
            ‖hdGε₂.toLp dG_ε‖ ^ 2 / R ^ (4 * s₁)) := hsplit
      _ ≤ K₁ ^ 2 * ((1 / (2 * Real.pi ^ 2)) * (ε * (M * ‖v₁ - v₂‖ * (A + 1))) ^ 2 *
            (R ^ (3 - 4 * s₁) / (3 - 4 * s₁)) +
            (ε * (M * ‖v₁ - v₂‖)) ^ 2 / R ^ (4 * s₁)) := by gcongr
      _ = ε ^ 2 * K₁ ^ 2 * M ^ 2 * ‖v₁ - v₂‖ ^ 2 * radialSplitFun s₁ α R := halg1
      _ = ε ^ 2 * K₁ ^ 2 * M ^ 2 * ‖v₁ - v₂‖ ^ 2 *
            ((3 / (3 - 4 * s₁)) *
              ((A + 1) ^ (8 * s₁ / 3) /
                (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁)))) := by
          rw [hmin_eval]
      _ = ε ^ 2 * M ^ 2 * (A + 1) ^ 2 *
            ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2)) /
              (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁)) *
              (3 / (3 - 4 * s₁))) * ‖v₁ - v₂‖ ^ 2 := by
          rw [hA_exp]; ring
  have hdiff_lap_sq : ‖weakLaplacianLp (u₁ - u₂)‖ ^ 2 ≤
      ε ^ 2 * M ^ 2 * (A + 1) ^ 2 * Q ^ 2 * ‖v₁ - v₂‖ ^ 2 := by
    have hlap := norm_weakLaplacianLp_doubleScale_convolution_le
      h.hs₁_low h.hs₁_high h.hs₁₂ h.hs₂ h.hK_l1 (kernelFracLp_spec h) hdGε₁ hdGε₂ hdiff_sol
    have hlap_le : ‖weakLaplacianLp (u₁ - u₂)‖ ≤ ε * (M * ‖v₁ - v₂‖ * (A + 1)) * Q :=
      hlap.trans (mul_le_mul_of_nonneg_right hdGε_l1 hQ_pos.le)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlap_le 2
    refine hsq.trans_eq ?_
    ring
  have hsq_total : ‖u₁ - u₂‖ ^ 2 ≤
      ((ε * contractionSigma s₁ M A K₁ Q) * ‖v₁ - v₂‖) ^ 2 := by
    rw [norm_sq_eq_add_norm_sq_weakLaplacianLp (u₁ - u₂), contractionSigma_def, mul_pow,
      mul_pow, mul_pow, Real.sq_sqrt (by
        have h1 : 0 ≤ (K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2)) /
            (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁)) *
            (3 / (3 - 4 * s₁)) := by positivity
        have h2 : 0 ≤ Q ^ 2 := sq_nonneg Q
        linarith)]
    calc ‖(u₁ - u₂).toLp‖ ^ 2 + ‖weakLaplacianLp (u₁ - u₂)‖ ^ 2
        ≤ ε ^ 2 * M ^ 2 * (A + 1) ^ 2 *
            ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2)) /
              (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁)) *
              (3 / (3 - 4 * s₁))) * ‖v₁ - v₂‖ ^ 2 +
            ε ^ 2 * M ^ 2 * (A + 1) ^ 2 * Q ^ 2 * ‖v₁ - v₂‖ ^ 2 :=
          add_le_add hdiff_l2_sq hdiff_lap_sq
      _ = ε ^ 2 * (M * (A + 1)) ^ 2 *
            ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2)) /
              (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁)) *
              (3 / (3 - 4 * s₁)) + Q ^ 2) * ‖v₁ - v₂‖ ^ 2 := by ring
      _ ≤ ε ^ 2 * ((M * (A + 1)) ^ 2 *
            ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2)) /
              (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁)) *
              (3 / (3 - 4 * s₁)) + Q ^ 2)) * ‖v₁ - v₂‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_right (mul_assoc (ε ^ 2) _ _).le (sq_nonneg _)
  exact le_of_sq_le_sq hsq_total (mul_nonneg (mul_nonneg hε hσ_nn) (norm_nonneg _))

end AuxiliaryContraction

end Papers.arxiv_2411_19383

