module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edwin Fong, Andrew Yiu, "Asymptotics for
   parametric martingale posteriors", arXiv:2410.17692, https://arxiv.org/abs/2410.17692, DOI:
   https://doi.org/10.1093/biomet/asag007. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.StableSlutsky
public import Papers.arxiv_2410_17692.PredictiveCLT

/-!
# Hybrid Predictive Resampling & Asymptotic Variance Approximation (`Section 3.3`)

This module formalizes Section 3.3 (*Accelerating predictive resampling*) of Edwin Fong and Andrew
Yiu, *"Asymptotics for parametric martingale posteriors"* (`arXiv:2410.17692`):

* **Asymptotic Variance Ratio (`approxPredVar_div_predCondVar_tendsto_one`)**: proves
  `V_N^2 / \widehat{V}_N^2 → 1` and `\widehat{V}_N^2 / V_N^2 → 1` `P`-almost surely as `N → ∞`,
  where `\widehat{V}_N^2 = ℐ(θ_N)⁻¹ ∑_{i=N+1}^∞ α_i^2` (`\ref{eq:pred_as_var}`).
* **Corollary 1 (`corr_approx_variance`, `\ref{corr:approx_variance}`)**: proves via stable
  Gaussian Slutsky (`ProbabilityTheory.div_gaussianReal_std_mixing`) that
  `\widehat{V}_N⁻¹ (θ_∞ - θ_N)` converges `(⨆ k, ℱ_k)`-mixing and in distribution to `N(0, 1)`.
* **Algorithm 1 (`alg_hybrid_conditional_law`, `alg_hybrid_mean_and_variance`,
  `\ref{alg:hybrid}`)**: proves that given `θ_N ∈ Θ` and an independent standard normal innovation
  `ε ~ N(0, 1)`, the hybrid posterior draw `\widehat{θ}_∞ = θ_N + \widehat{V}_N ε` has exact
  conditional distribution `N(θ_N, \widehat{V}_N^2)`, preserves the martingale mean
  `E[\widehat{θ}_∞] = θ_N`, and matches the asymptotic conditional variance `\widehat{V}_N^2`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_17692

/-! ### 1. Basic Properties of the Asymptotic Variance Estimator `\widehat{V}_N^2` -/

section ApproxPredVarProps

lemma approxPredVar_nonneg {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    (α : ℕ → ℝ) {θ_N : ℝ} (hθ : θ_N ∈ M.Θ) (N : ℕ) :
    0 ≤ approxPredVar M α θ_N N := by
  rw [approxPredVar_def, tailStepSqSum_def]
  exact mul_nonneg (inv_nonneg.mpr (hEx.fisherInfo_pos θ_N hθ).le)
    (tsum_nonneg fun _ ↦ sq_nonneg _)

lemma approxPredVar_pos {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {θ_N : ℝ} (hθ : θ_N ∈ M.Θ) (N : ℕ) :
    0 < approxPredVar M invStep θ_N N := by
  rw [approxPredVar_def, tailStepSqSum_invStep]
  exact mul_pos (inv_pos.mpr (hEx.fisherInfo_pos θ_N hθ)) (tailInvSqSum_pos N)

/-- **Asymptotic equivalence of `\widehat{V}_N^2` and `V_N^2`** (proof of Corollary 1,
line 417): under Assumptions 1 and 2 with `α_N = N⁻¹`,
`r_{n+k}^{-2} \widehat{V}_{n+k}^2 → ℐ(θ_∞)⁻¹` `P`-almost surely, and consequently
`\widehat{V}_{n+k}^2 / V_{n+k}^2 → 1` `P`-almost surely. -/
theorem approxPredVar_div_predCondVar_tendsto_one {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {proc : PredictiveResamplingProcess M (Ω := Ω)} (hUI : SatisfiesUIAssumption proc)
    (hα : proc.α = invStep)
    (hlim_mem : ∀ᵐ ω ∂proc.P, proc.thetaLimit ω ∈ M.Θ) :
    let vLim : Ω → ℝ := fun ω ↦ (M.fisherInfo (proc.thetaLimit ω))⁻¹
    (∀ᵐ ω ∂proc.P, Tendsto (fun k : ℕ ↦
      (tailInvSqSum (proc.n + k))⁻¹ *
        approxPredVar M proc.α (proc.θ (proc.n + k) ω) (proc.n + k)) atTop (𝓝 (vLim ω))) ∧
    (∀ᵐ ω ∂proc.P, Tendsto (fun k : ℕ ↦
      approxPredVar M proc.α (proc.θ (proc.n + k) ω) (proc.n + k) /
        proc.predCondVar (proc.n + k) ω) atTop (𝓝 1)) := by
  intro vLim
  obtain ⟨_, _, hVN_ae, _, _⟩ := lem_var_tendsto_ratio hEx hUI hα hlim_mem
  have hmds := lem_L2_tailSumMartingaleDiffSeq hEx hUI
  have hlim_ae := (hmds.tendsto_tail_limitProcess 0).1
  have hθ_tendsto : ∀ᵐ ω ∂proc.P, Tendsto (fun k : ℕ ↦ proc.θ (proc.n + k) ω) atTop
      (𝓝 (proc.thetaLimit ω)) := by
    filter_upwards [hlim_ae] with ω hω
    have h0 : Tendsto (fun m : ℕ ↦ proc.θ_init +
        ∑ j ∈ Finset.range m, proc.diffSeq (proc.n + 1 + j) ω) atTop
        (𝓝 (proc.thetaLimit ω)) :=
      tendsto_const_nhds.add (by simpa using hω)
    exact h0.congr fun m ↦ proc.theta_add_eq_init_add_sum m ω
  have hVhat_ae : ∀ᵐ ω ∂proc.P, Tendsto (fun k : ℕ ↦
      (tailInvSqSum (proc.n + k))⁻¹ *
        approxPredVar M proc.α (proc.θ (proc.n + k) ω) (proc.n + k)) atTop (𝓝 (vLim ω)) := by
    filter_upwards [hθ_tendsto, hlim_mem] with ω hω hmem
    have hcont := (hEx.continuousAt_inv_fisherInfo hmem).tendsto.comp hω
    refine hcont.congr fun k ↦ ?_
    have hr_ne : tailInvSqSum (proc.n + k) ≠ 0 := (tailInvSqSum_pos _).ne'
    have hsum : tailStepSqSum proc.α (proc.n + k) = tailInvSqSum (proc.n + k) := by
      rw [hα, tailStepSqSum_invStep]
    simp only [Function.comp_apply]
    rw [approxPredVar_def, hsum, mul_comm ((M.fisherInfo _)⁻¹), ← mul_assoc,
      inv_mul_cancel₀ hr_ne, one_mul]
  have hratio_one : ∀ᵐ ω ∂proc.P, Tendsto (fun k : ℕ ↦
      approxPredVar M proc.α (proc.θ (proc.n + k) ω) (proc.n + k) /
        proc.predCondVar (proc.n + k) ω) atTop (𝓝 1) := by
    filter_upwards [hVhat_ae, hVN_ae, hlim_mem] with ω hVhat hVN hmem
    have hv_pos : 0 < vLim ω := inv_pos.mpr (hEx.fisherInfo_pos _ hmem)
    have hdiv := hVhat.div hVN hv_pos.ne'
    rw [div_self hv_pos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards with k
    have hr_ne : (tailInvSqSum (proc.n + k))⁻¹ ≠ 0 := (inv_pos.mpr (tailInvSqSum_pos _)).ne'
    simp only [Pi.div_apply]
    exact mul_div_mul_left _ _ hr_ne
  exact ⟨hVhat_ae, hratio_one⟩

end ApproxPredVarProps

/-! ### 2. Corollary 1 (`\ref{corr:approx_variance}`):
    CLT with Estimated Variance `\widehat{V}_N` -/

section CorollaryApproxVariance

/-- **Corollary 1 (`\ref{corr:approx_variance}`)**: under Assumptions 1 and 2 with learning rate
`α_N = N⁻¹`, replacing the random future conditional variance `V_N^2` by its plug-in estimator
`\widehat{V}_N^2 = ℐ(θ_N)⁻¹ ∑_{i=N+1}^∞ i⁻²` preserves the asymptotic standard normal law:
`\widehat{V}_{n+k}⁻¹ (θ_∞ - θ_{n+k})` converges `(⨆ m, ℱ_{n+m})`-mixing and in distribution to
`N(0, 1)`. -/
theorem corr_approx_variance {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {proc : PredictiveResamplingProcess M (Ω := Ω)} (hUI : SatisfiesUIAssumption proc)
    (hα : proc.α = invStep)
    (hlim_mem : ∀ᵐ ω ∂proc.P, proc.thetaLimit ω ∈ M.Θ) :
    let ℱ' : Filtration ℕ ‹MeasurableSpace Ω› := tailShiftFiltration proc.ℱ proc.n
    let W : ℕ → Ω → ℝ := fun k ω ↦ (proc.thetaLimit ω - proc.θ (proc.n + k) ω) /
      Real.sqrt (approxPredVar M proc.α (proc.θ (proc.n + k) ω) (proc.n + k))
    @TendstoMixing ℕ Ω ℝ ℝ _ _ W atTop (id : ℝ → ℝ) (⨆ k, ℱ' k)
      ‹MeasurableSpace Ω› Real.measurableSpace proc.P (gaussianReal 0 1) ∧
    TendstoInDistribution W atTop (id : ℝ → ℝ) (fun _ ↦ proc.P) (gaussianReal 0 1) := by
  intro ℱ' W
  obtain ⟨_, hD_pos, _, hsN_lim, _⟩ := lem_var_tendsto_ratio hEx hUI hα hlim_mem
  obtain ⟨hVhat_ae, _⟩ := approxPredVar_div_predCondVar_tendsto_one hEx hUI hα hlim_mem
  obtain ⟨_, hst_sN, _⟩ := th_pred_CLT hEx hUI hα hlim_mem
  let vLim : Ω → ℝ := fun ω ↦ (M.fisherInfo (proc.thetaLimit ω))⁻¹
  let D : ℝ := ∫ ω', vLim ω' ∂proc.P
  let ηSq : Ω → ℝ := fun ω ↦ max 0 (vLim ω / D)
  let DLim : Ω → ℝ := fun ω ↦ Real.sqrt (ηSq ω)
  let DSeq : ℕ → Ω → ℝ := fun k ω ↦
    Real.sqrt (approxPredVar M proc.α (proc.θ (proc.n + k) ω) (proc.n + k) /
      proc.predUncondVar (proc.n + k))
  have hθlim_m : Measurable[⨆ k, ℱ' k] proc.thetaLimit :=
    measurable_const.add Filtration.stronglyMeasurable_limitProcess.measurable
  have hη_m : Measurable[⨆ k, ℱ' k] ηSq :=
    measurable_const.max (((M.measurable_fisherInfo.comp hθlim_m).inv).div_const D)
  have hDL_m : Measurable[⨆ k, ℱ' k] DLim := hη_m.sqrt
  have hη_eq_ae : ∀ᵐ ω ∂proc.P, ηSq ω = vLim ω / D := by
    filter_upwards [hlim_mem] with ω hmem
    have hnn : 0 ≤ vLim ω / D :=
      div_nonneg (inv_nonneg.mpr (hEx.fisherInfo_pos _ hmem).le) hD_pos.le
    exact max_eq_right hnn
  have hDL_pos_ae : ∀ᵐ ω ∂proc.P, 0 < DLim ω := by
    filter_upwards [hlim_mem, hη_eq_ae] with ω hmem heq
    dsimp only [DLim]
    rw [heq]
    exact Real.sqrt_pos.mpr (div_pos (inv_pos.mpr (hEx.fisherInfo_pos _ hmem)) hD_pos)
  have hDL_nz : ∀ᵐ ω ∂proc.P, DLim ω ≠ 0 := hDL_pos_ae.mono fun _ h ↦ h.ne'
  have hv_eq_DL2 : ∀ᵐ ω ∂proc.P, ηSq ω = DLim ω ^ 2 := by
    filter_upwards with ω
    exact (Real.sq_sqrt (le_max_left _ _)).symm
  have hD_aem (k : ℕ) : AEMeasurable (DSeq k) proc.P := by
    have hθ_m : Measurable (proc.θ (proc.n + k)) :=
      ((proc.stronglyMeasurable_θ (proc.n + k)).mono (proc.ℱ.le _)).measurable
    have hV_m : Measurable (fun ω ↦
        approxPredVar M proc.α (proc.θ (proc.n + k) ω) (proc.n + k)) :=
      (M.measurable_fisherInfo.inv.comp hθ_m).mul_const _
    exact (hV_m.div_const _).sqrt.aemeasurable
  have hD_ae_lim : ∀ᵐ ω ∂proc.P, Tendsto (fun k : ℕ ↦ DSeq k ω) atTop (𝓝 (DLim ω)) := by
    filter_upwards [hVhat_ae, hη_eq_ae] with ω hVhat heq
    have hratio : Tendsto (fun k : ℕ ↦
        approxPredVar M proc.α (proc.θ (proc.n + k) ω) (proc.n + k) /
          proc.predUncondVar (proc.n + k)) atTop (𝓝 (vLim ω / D)) := by
      have hdiv := hVhat.div hsN_lim hD_pos.ne'
      refine hdiv.congr' ?_
      filter_upwards with k
      have hr_ne : (tailInvSqSum (proc.n + k))⁻¹ ≠ 0 := (inv_pos.mpr (tailInvSqSum_pos _)).ne'
      simp only [Pi.div_apply]
      exact mul_div_mul_left _ _ hr_ne
    rw [← heq] at hratio
    exact (Real.continuous_sqrt.tendsto (ηSq ω)).comp hratio
  have hD_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k ↦ proc.P.real {ω | ε ≤ |DSeq k ω - DLim ω|}) atTop (𝓝 0) := by
    intro ε hε
    have hm := tendstoInMeasure_of_tendsto_ae
      (fun k ↦ (hD_aem k).aestronglyMeasurable) hD_ae_lim
    simpa only [Real.dist_eq] using (tendstoInMeasure_iff_measureReal_dist.mp hm) ε hε
  have hmix_ratio : @TendstoMixing ℕ Ω ℝ ℝ _ _
      (fun k ω ↦ ((proc.thetaLimit ω - proc.θ (proc.n + k) ω) /
        Real.sqrt (proc.predUncondVar (proc.n + k))) / DSeq k ω) atTop
      (id : ℝ → ℝ) (⨆ k, ℱ' k)
      ‹MeasurableSpace Ω› Real.measurableSpace proc.P (gaussianReal 0 1) :=
    div_gaussianReal_std_mixing hst_sN hD_aem hDL_m hDL_nz hv_eq_DL2 hD_prob
      (HasLaw.id (μ := gaussianReal 0 1))
  have hs_pos (k : ℕ) : 0 < proc.predUncondVar (proc.n + k) := by
    rw [← proc.tailUncondVar_diffSeq hEx k, tailUncondVar_def]
    refine ((isTailSumMartingaleDiffSeq_iff.mp
      (lem_L2_tailSumMartingaleDiffSeq hEx hUI)).2.comp_injective
      (add_right_injective k)).tsum_pos
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) 0 ?_
    have hidx : proc.n + 1 + (k + 0) = (proc.n + k) + 1 := by omega
    have hgt : proc.n < proc.n + 1 + (k + 0) := by omega
    obtain ⟨hZ2_int, hZ2_ce⟩ := proc.integrable_and_condExp_naturalGrad_sq hEx
      (Nat.le_add_right proc.n k)
    have hfn : (fun ω ↦ proc.diffSeq (proc.n + 1 + (k + 0)) ω ^ 2) =
        fun ω ↦ ((proc.n + k + 1 : ℕ) : ℝ)⁻¹ ^ 2 *
          proc.naturalGradSeq ((proc.n + k) + 1) ω ^ 2 := by
      ext ω
      rw [PredictiveResamplingProcess.diffSeq_def,
        ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot,
        proc.update_eq (proc.n + 1 + (k + 0)) hgt ω, add_sub_cancel_left]
      simp only [PredictiveResamplingProcess.naturalGradSeq_def, hα, invStep_def, hidx, mul_pow]
    dsimp only [Function.comp_apply]
    rw [hfn, integral_const_mul, ← integral_condExp (proc.ℱ.le (proc.n + k)),
      integral_congr_ae hZ2_ce]
    have hv_pos : ∀ᵐ ω ∂proc.P, 0 < (M.fisherInfo (proc.θ (proc.n + k) ω))⁻¹ :=
      .of_forall fun ω ↦ inv_pos.mpr (hEx.fisherInfo_pos _ (proc.θ_mem _ ω))
    have hv_int : Integrable (fun ω ↦ (M.fisherInfo (proc.θ (proc.n + k) ω))⁻¹) proc.P :=
      integrable_condExp.congr hZ2_ce
    have hint_pos : 0 < ∫ ω, (M.fisherInfo (proc.θ (proc.n + k) ω))⁻¹ ∂proc.P := by
      rw [integral_pos_iff_support_of_nonneg_ae (hv_pos.mono fun _ h ↦ h.le) hv_int]
      have hsupp : Function.support (fun ω ↦ (M.fisherInfo (proc.θ (proc.n + k) ω))⁻¹) =ᵐ[proc.P]
          Set.univ := hv_pos.mono fun ω _ ↦ by
            simp only [Function.support_inv, Function.mem_support, ne_eq, Set.mem_univ, iff_true]
            exact (hEx.fisherInfo_pos _ (proc.θ_mem _ ω)).ne'
      rw [measure_congr hsupp, measure_univ]
      exact zero_lt_one
    exact mul_pos (by positivity) hint_pos
  have hW_eq : (fun k ω ↦ ((proc.thetaLimit ω - proc.θ (proc.n + k) ω) /
        Real.sqrt (proc.predUncondVar (proc.n + k))) / DSeq k ω) = W := by
    ext k ω
    dsimp only [W, DSeq]
    have hv_nn : 0 ≤ approxPredVar M proc.α (proc.θ (proc.n + k) ω) (proc.n + k) :=
      approxPredVar_nonneg hEx proc.α (proc.θ_mem _ ω) (proc.n + k)
    have hsqrt_ne : Real.sqrt (proc.predUncondVar (proc.n + k)) ≠ 0 :=
      (Real.sqrt_pos.mpr (hs_pos k)).ne'
    rw [Real.sqrt_div hv_nn, div_div_div_cancel_right₀ hsqrt_ne]
  have hmix_W : @TendstoMixing ℕ Ω ℝ ℝ _ _ W atTop (id : ℝ → ℝ) (⨆ k, ℱ' k)
      ‹MeasurableSpace Ω› Real.measurableSpace proc.P (gaussianReal 0 1) := by
    rwa [hW_eq] at hmix_ratio
  exact ⟨hmix_W, hmix_W.tendstoInDistribution⟩

end CorollaryApproxVariance

/-! ### 3. Algorithm 1 (`\ref{alg:hybrid}`): Conditional Law & Moments of Hybrid Sampling -/

section HybridAlgorithm

/-- **Algorithm 1 (`\ref{alg:hybrid}`, Conditional Gaussian Law)**: given a terminal predictive
resampling state `θ_N ∈ M.Θ` and an independent standard normal innovation `ε ~ N(0, 1)`, the
hybrid posterior draw `\widehat{θ}_∞ = θ_N + \widehat{V}_N ε` has exact law
`N(θ_N, \widehat{V}_N^2)`. -/
theorem alg_hybrid_conditional_law {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {P : Measure Ω} {ε : Ω → ℝ}
    (hε : HasLaw ε (gaussianReal 0 1) P)
    (α : ℕ → ℝ) {θ_N : ℝ} (hθ : θ_N ∈ M.Θ) (N : ℕ) :
    HasLaw (fun ω ↦ hybridPosteriorSample M α θ_N (ε ω) N)
      (gaussianReal θ_N (NNReal.mk (approxPredVar M α θ_N N)
        (approxPredVar_nonneg hEx α hθ N))) P := by
  let σ : ℝ := Real.sqrt (approxPredVar M α θ_N N)
  have h1 : HasLaw (fun x : ℝ ↦ θ_N + σ * x)
      (gaussianReal θ_N (NNReal.mk (approxPredVar M α θ_N N)
        (approxPredVar_nonneg hEx α hθ N))) (gaussianReal 0 1) := by
    refine ⟨(measurable_const.add (measurable_const.mul measurable_id)).aemeasurable, ?_⟩
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    congr 1
    · simp
    · apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, σ]
      rw [Real.sq_sqrt (approxPredVar_nonneg hEx α hθ N), mul_one]
  exact h1.comp hε

/-- **Algorithm 1 (`\ref{alg:hybrid}`, Conditional Mean & Variance)**: given `θ_N ∈ M.Θ` and
`ε ~ N(0, 1)`, the hybrid posterior draw `\widehat{θ}_∞ = θ_N + \widehat{V}_N ε` is centered at
`θ_N` (`E[\widehat{θ}_∞] = θ_N`, matching the martingale expectation `E[θ_∞ | ℱ_N] = θ_N`) and has
variance `\widehat{V}_N^2 = ℐ(θ_N)⁻¹ ∑_{i=N+1}^∞ α_i^2`. -/
theorem alg_hybrid_mean_and_variance {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {P : Measure Ω} {ε : Ω → ℝ}
    (hε : HasLaw ε (gaussianReal 0 1) P)
    (α : ℕ → ℝ) {θ_N : ℝ} (hθ : θ_N ∈ M.Θ) (N : ℕ) :
    (∫ ω, hybridPosteriorSample M α θ_N (ε ω) N ∂P = θ_N) ∧
    (∫ ω, (hybridPosteriorSample M α θ_N (ε ω) N - θ_N) ^ 2 ∂P = approxPredVar M α θ_N N) := by
  have hlaw := alg_hybrid_conditional_law hEx hε α hθ N
  let v : ℝ≥0 := NNReal.mk (approxPredVar M α θ_N N) (approxPredVar_nonneg hEx α hθ N)
  refine ⟨?_, ?_⟩
  · rw [hlaw.integral_eq, integral_id_gaussianReal]
  · have hlaw_sq : HasLaw
        ((fun x : ℝ ↦ (x - θ_N) ^ 2) ∘ fun ω ↦ hybridPosteriorSample M α θ_N (ε ω) N)
        ((gaussianReal θ_N v).map (fun x : ℝ ↦ (x - θ_N) ^ 2)) P :=
      HasLaw.comp ⟨((measurable_id.sub measurable_const).pow_const 2).aemeasurable, rfl⟩ hlaw
    change ∫ ω, ((fun x : ℝ ↦ (x - θ_N) ^ 2) ∘
      fun ω ↦ hybridPosteriorSample M α θ_N (ε ω) N) ω ∂P = _
    rw [hlaw_sq.integral_eq, integral_map (by fun_prop) (by fun_prop)]
    have hvar : Var[fun x : ℝ ↦ x; gaussianReal θ_N v] = (v : ℝ) := variance_fun_id_gaussianReal
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
    exact hvar

end HybridAlgorithm

end Papers.arxiv_2410_17692
