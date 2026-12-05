module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Andrea Cristofari,
   Vyacheslav Kungurtsev, Francesco Rinaldi, "Probabilistic Iterative Hard Thresholding for
   Sparse Learning", arXiv:2409.01413, https://arxiv.org/abs/2409.01413. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01413.DriftTheoremSetup

/-!
# Supermartingale Summability and Single-Step Lyapunov Drift Bounds

This module proves the deterministic and probabilistic single-step Lyapunov drift bounds,
large-gradient acceptance estimate, and nonnegative supermartingale summability helper used in
Theorem 3 of Bergamaschi–Cristofari–Kungurtsev–Rinaldi
(`arXiv:2409.01413`) in Lean with standard axioms.

## Main declarations

- **Supermartingale summability**:
  `Papers.arxiv_2409_01413.ae_summable_of_nonneg_condExp_sub_le`,
  `Papers.arxiv_2409_01413.ae_tendsto_zero_of_summable_sq`,
  `Papers.arxiv_2409_01413.summable_largeGrad_of_drift_bound`.
- **Single-step subspace-clipped descent**:
  `Papers.arxiv_2409_01413.subspaceClippedTrialPoint_accepted_of_large_grad`,
  `Papers.arxiv_2409_01413.subspaceClippedTrialPoint_sub_le_of_accepted_accurate`.
- **Pointwise four-event Lyapunov drift**:
  `Papers.arxiv_2409_01413.subspacePIHT_bad_accepted_le`,
  `Papers.arxiv_2409_01413.subspacePIHT_drift_pointwise_le`.
-/

public section

open Filter MeasureTheory Topology
open scoped InnerProductSpace MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2409_01413

/-! ### 1. Supermartingale summability and single-step descent helpers -/

section DriftStep

/-- Almost-sure summability of a nonnegative integrable sequence bounded by expected drift. -/
lemma ae_summable_of_nonneg_condExp_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) {V D : ℕ → Ω → ℝ}
    (hV_int : ∀ k, Integrable (V k) μ) (hD_int : ∀ k, Integrable (D k) μ)
    (hV_nn : ∀ k ω, 0 ≤ V k ω) (hD_nn : ∀ k ω, 0 ≤ D k ω)
    (hstep : ∀ k, μ[V (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ V k ω - D k ω) :
    ∀ᵐ ω ∂μ, Summable (fun k ↦ D k ω) := by
  have hstep_int : ∀ k, ∫ ω, V (k + 1) ω ∂μ + ∫ ω, D k ω ∂μ ≤ ∫ ω, V k ω ∂μ := fun k ↦ by
    have h1 : ∫ ω, μ[V (k + 1) | ℱ k] ω ∂μ ≤ ∫ ω, (V k ω - D k ω) ∂μ :=
      integral_mono_ae integrable_condExp ((hV_int k).sub (hD_int k)) (hstep k)
    rw [integral_condExp (ℱ.le k), integral_sub (hV_int k) (hD_int k)] at h1
    linarith only [h1]
  have hsum_V : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ∫ ω, D k ω ∂μ + ∫ ω, V N ω ∂μ ≤ ∫ ω, V 0 ω ∂μ := fun N ↦ by
    induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add, le_refl]
    | succ N ih => rw [Finset.sum_range_succ]; linarith only [ih, hstep_int N]
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, ∫ ω, D k ω ∂μ ≤ ∫ ω, V 0 ω ∂μ := fun N ↦ by
    have hV_int_nn : 0 ≤ ∫ ω, V N ω ∂μ := integral_nonneg (hV_nn N)
    linarith only [hsum_V N, hV_int_nn]
  have hsum_int : Summable (fun k ↦ ∫ ω, D k ω ∂μ) :=
    summable_of_sum_range_le (fun k ↦ integral_nonneg (hD_nn k)) hsum_le
  have hlint_ne_top : ∫⁻ ω, ∑' k, ENNReal.ofReal (D k ω) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum (fun k ↦ (hD_int k).aemeasurable.ennreal_ofReal)]
    have heq : (fun k ↦ ∫⁻ ω, ENNReal.ofReal (D k ω) ∂μ) =
        fun k ↦ ENNReal.ofReal (∫ ω, D k ω ∂μ) := funext fun k ↦
      (ofReal_integral_eq_lintegral_ofReal (hD_int k) (Eventually.of_forall (hD_nn k))).symm
    rw [heq]; exact hsum_int.tsum_ofReal_ne_top
  have htsum_ae : AEMeasurable (fun ω ↦ ∑' k, ENNReal.ofReal (D k ω)) μ := by
    have hpart : ∀ N : ℕ,
        AEMeasurable (fun ω ↦ ∑ k ∈ Finset.range N, ENNReal.ofReal (D k ω)) μ := fun N ↦ by
      induction N with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact aemeasurable_const
      | succ N ih =>
        simp_rw [Finset.sum_range_succ]; exact ih.add (hD_int N).aemeasurable.ennreal_ofReal
    simp_rw [ENNReal.tsum_eq_iSup_nat]; exact AEMeasurable.iSup hpart
  filter_upwards [ae_lt_top' htsum_ae hlint_ne_top] with ω hω_lt
  refine summable_of_sum_range_le (c := (∑' k, ENNReal.ofReal (D k ω)).toReal)
    (fun k ↦ hD_nn k ω) fun N ↦ ?_
  have hof : ENNReal.ofReal (∑ k ∈ Finset.range N, D k ω) ≤ ∑' k, ENNReal.ofReal (D k ω) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hD_nn k ω)]
    exact sum_le_tsum (Finset.range N)
  exact (ENNReal.ofReal_le_iff_le_toReal hω_lt.ne).mp hof

/-- A positive sequence with summable squares converges to `0`. -/
lemma ae_tendsto_zero_of_summable_sq {Δ : ℕ → ℝ} (hΔ : ∀ k, 0 < Δ k)
    (hsum : Summable (fun k ↦ (Δ k) ^ 2)) : Tendsto Δ atTop (𝓝 0) := by
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun k ↦ Real.sqrt_sq (hΔ k).le

private lemma subspaceClippedTrialPoint_eq_on_compl {n : ℕ} {α δ : ℝ} {I : Finset (Fin n)}
    {x g : EuclideanSpace ℝ (Fin n)} (hsub : inactiveSet x ⊆ I) :
    ∀ i ∉ I, subspaceClippedTrialPoint α δ I x g i = x i := fun i hi ↦ by
  have hxi : x i = 0 := by by_contra hnz; exact hi (hsub (mem_inactiveSet_iff.mpr hnz))
  rw [subspaceClippedTrialPoint_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hi), hxi]

private lemma subspaceClippedTrialPoint_sub_self {n : ℕ} {α δ : ℝ} {I : Finset (Fin n)}
    {x g : EuclideanSpace ℝ (Fin n)} (hsub : inactiveSet x ⊆ I) :
    subspaceClippedTrialPoint α δ I x g - x =
      -(clippedStepScale α δ (subspaceProj I g) • subspaceProj I g) := by
  ext i
  rw [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    subspaceClippedTrialPoint_apply, subspaceProj_apply]
  by_cases hi : i ∈ I
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hi h), sub_sub_cancel_left]
  · have hxi : x i = 0 := by by_contra hnz; exact hi (hsub (mem_inactiveSet_iff.mpr hnz))
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hi), hxi, sub_zero, mul_zero, neg_zero]

private lemma subspaceProj_sub_self_of_eq_on_compl {n : ℕ} {I : Finset (Fin n)}
    {y x : EuclideanSpace ℝ (Fin n)} (hout : ∀ i ∉ I, y i = x i) :
    subspaceProj I (y - x) = y - x := by
  ext i; rw [subspaceProj_apply]
  by_cases hi : i ∈ I
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), PiLp.sub_apply, hout i hi, sub_self]

/-- When the projected gradient exceeds `driftZeta ... * δ` under subspace first-order accuracy
and accurate function estimates, the subspace-clipped trial point is accepted and yields at least
`(1 / 4) * ‖subspaceProj I (gradient f x)‖ * δ` objective decrease. -/
theorem subspaceClippedTrialPoint_accepted_of_large_grad {n : ℕ}
    {α δ η₁ η₂ εf κf' κg f0 fs : ℝ} {I : Finset (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x g : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hδ : 0 < δ) (hη₁_lt : η₁ < 1) (hη₂ : 0 < η₂) (hκg : 0 ≤ κg)
    (hα_ge : 1 - η₁ ≤ (2 * εf + κf') * α) (hsub : inactiveSet x ⊆ I)
    (hAcc : IsSubspaceFirstOrderAccurate κf' κg δ I f x g)
    (hF : IsFuncEstimateAccurate εf δ f x (subspaceClippedTrialPoint α δ I x g) f0 fs)
    (hLarge : driftZeta η₁ η₂ εf κf' κg * δ ≤ ‖subspaceProj I (gradient f x)‖) :
    IsAcceptedLiteral η₁ η₂ δ I g f0 fs ∧
      f (subspaceClippedTrialPoint α δ I x g) - f x ≤
        -(1 / 4 : ℝ) * ‖subspaceProj I (gradient f x)‖ * δ := by
  set ζ := driftZeta η₁ η₂ εf κf' κg
  set gradI := subspaceProj I (gradient f x)
  set gI := subspaceProj I g
  set xHat := subspaceClippedTrialPoint α δ I x g
  have h1m_pos : 0 < 1 - η₁ := sub_pos.mpr hη₁_lt
  have hgrad_err : ‖gradI - gI‖ ≤ κg * δ := by
    rw [← subspaceProj_sub]; exact (isSubspaceFirstOrderAccurate_iff.mp hAcc).1
  have htri : ‖gradI‖ - κg * δ ≤ ‖gI‖ := by
    have hnorm := norm_add_le gI (gradI - gI)
    have hid : gI + (gradI - gI) = gradI := by abel
    rw [hid] at hnorm
    linarith only [hnorm, hgrad_err]
  have hζ_κg : κg + max η₂ ((2 * εf + κf') / (1 - η₁)) ≤ ζ - κg := by
    dsimp only [ζ]; rw [driftZeta_def]
    linarith only [le_max_right (4 * κf') (max η₂ ((2 * εf + κf') / (1 - η₁)))]
  have hgI_ge_sub : (max η₂ ((2 * εf + κf') / (1 - η₁))) * δ ≤ ‖gI‖ := by
    calc (max η₂ ((2 * εf + κf') / (1 - η₁))) * δ
        ≤ (ζ - κg) * δ := mul_le_mul_of_nonneg_right (by linarith only [hζ_κg, hκg]) hδ.le
      _ = ζ * δ - κg * δ := by ring
      _ ≤ ‖gradI‖ - κg * δ := by linarith only [hLarge]
      _ ≤ ‖gI‖ := htri
  have hgI_η₂ : η₂ * δ ≤ ‖gI‖ :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le).trans hgI_ge_sub
  have hgI_pos : 0 < ‖gI‖ := lt_of_lt_of_le (mul_pos hη₂ hδ) hgI_η₂
  have hgI_ne : gI ≠ 0 := norm_pos_iff.mp hgI_pos
  have hgI_ratio : ((2 * εf + κf') / (1 - η₁)) * δ ≤ ‖gI‖ :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le).trans hgI_ge_sub
  have hlin_err : (2 * εf + κf') * δ ≤ (1 - η₁) * ‖gI‖ := by
    have hmul := mul_le_mul_of_nonneg_left hgI_ratio h1m_pos.le
    have hid : (1 - η₁) * (((2 * εf + κf') / (1 - η₁)) * δ) = (2 * εf + κf') * δ := by
      rw [← mul_assoc, mul_div_cancel₀ _ h1m_pos.ne']
    linarith only [hmul, hid]
  have hclip_le : δ ≤ α * ‖gI‖ := by
    have h1 : (1 - η₁) * δ ≤ (2 * εf + κf') * α * δ := mul_le_mul_of_nonneg_right hα_ge hδ.le
    have h2 : (2 * εf + κf') * α * δ = α * ((2 * εf + κf') * δ) := by ring
    have h3 : α * ((2 * εf + κf') * δ) ≤ α * ((1 - η₁) * ‖gI‖) :=
      mul_le_mul_of_nonneg_left hlin_err hα.le
    exact le_of_mul_le_mul_left (by linarith only [h1, h2, h3]) h1m_pos
  have hτ_eq : clippedStepScale α δ gI = δ / ‖gI‖ :=
    clippedStepScale_eq_div_of_le hα hgI_ne hclip_le
  have hxHat_diff : xHat - x = -(clippedStepScale α δ gI • gI) :=
    subspaceClippedTrialPoint_sub_self hsub
  have hout : ∀ i ∉ I, xHat i = x i := subspaceClippedTrialPoint_eq_on_compl hsub
  have hnorm_xHat : ‖xHat - x‖ = δ := by
    rw [hxHat_diff, norm_neg, norm_smul, hτ_eq,
      Real.norm_of_nonneg (div_nonneg hδ.le hgI_pos.le), div_mul_cancel₀ _ hgI_pos.ne']
  have hinner_eq : ⟪g, xHat - x⟫_ℝ = -(‖gI‖ * δ) := by
    have hproj : subspaceProj I (xHat - x) = xHat - x :=
      subspaceProj_sub_self_of_eq_on_compl hout
    calc ⟪g, xHat - x⟫_ℝ
        = ⟪g, subspaceProj I (xHat - x)⟫_ℝ := by rw [hproj]
      _ = ⟪gI, xHat - x⟫_ℝ := by rw [inner_subspaceProj_right, inner_subspaceProj_left]
      _ = ⟪gI, -(clippedStepScale α δ gI • gI)⟫_ℝ := by rw [hxHat_diff]
      _ = -(clippedStepScale α δ gI * ‖gI‖ ^ 2) := by
          rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      _ = -(‖gI‖ * δ) := by
          rw [hτ_eq, sq, ← mul_assoc, div_mul_cancel₀ _ hgI_pos.ne', mul_comm]
  have htay := (isSubspaceFirstOrderAccurate_iff.mp hAcc).2 xHat hout hnorm_xHat.le
  rw [hnorm_xHat, hinner_eq] at htay
  have hf_dec : f xHat - f x ≤ -‖gI‖ * δ + κf' * δ ^ 2 := by
    have hle := (abs_le.mp htay).2
    linarith only [hle]
  have herr_fs : |f xHat - fs| ≤ εf * δ ^ 2 := by
    rw [abs_sub_comm]; exact (isFuncEstimateAccurate_iff.mp hF).2
  have htot : (f x - f xHat) - 2 * εf * δ ^ 2 ≤ f0 - fs := by
    linarith only [(abs_le.mp (isFuncEstimateAccurate_iff.mp hF).1).1, (abs_le.mp herr_fs).1]
  have hf0_fs : η₁ * (‖gI‖ * δ) ≤ f0 - fs := by
    have hsq_err : (2 * εf + κf') * δ ^ 2 ≤ (1 - η₁) * ‖gI‖ * δ := by
      calc (2 * εf + κf') * δ ^ 2 = ((2 * εf + κf') * δ) * δ := by ring
        _ ≤ ((1 - η₁) * ‖gI‖) * δ := mul_le_mul_of_nonneg_right hlin_err hδ.le
        _ = (1 - η₁) * ‖gI‖ * δ := by ring
    linarith only [htot, hf_dec, hsq_err]
  have hLit : IsAcceptedLiteral η₁ η₂ δ I g f0 fs :=
    isAcceptedLiteral_iff.mpr ⟨(le_div_iff₀ (mul_pos hgI_pos hδ)).mpr hf0_fs, hgI_η₂⟩
  have hhalf_g : (1 / 2 : ℝ) * ‖gradI‖ ≤ ‖gI‖ := by
    have h2κg : 2 * κg ≤ ζ := by
      have hmax : 0 ≤ max (4 * κf') (max η₂ ((2 * εf + κf') / (1 - η₁))) :=
        le_max_of_le_right (le_max_of_le_left hη₂.le)
      dsimp only [ζ]; rw [driftZeta_def]; linarith only [hmax]
    have hκg_le : κg * δ ≤ (1 / 2 : ℝ) * ‖gradI‖ := by
      have h1 : 2 * (κg * δ) ≤ ζ * δ := by
        calc 2 * (κg * δ) = (2 * κg) * δ := by ring
          _ ≤ ζ * δ := mul_le_mul_of_nonneg_right h2κg hδ.le
      linarith only [h1, hLarge]
    linarith only [htri, hκg_le]
  have hκf'_le : κf' * δ ≤ (1 / 4 : ℝ) * ‖gradI‖ := by
    have h4κf : 4 * κf' ≤ ζ := by
      have h1 : 4 * κf' ≤ max (4 * κf') (max η₂ ((2 * εf + κf') / (1 - η₁))) := le_max_left _ _
      have h2κg : 0 ≤ 2 * κg := mul_nonneg zero_le_two hκg
      dsimp only [ζ]; rw [driftZeta_def]; linarith only [h1, h2κg]
    have h1 : 4 * (κf' * δ) ≤ ζ * δ := by
      calc 4 * (κf' * δ) = (4 * κf') * δ := by ring
        _ ≤ ζ * δ := mul_le_mul_of_nonneg_right h4κf hδ.le
    linarith only [h1, hLarge]
  have hdec_grad : f xHat - f x ≤ -(1 / 4 : ℝ) * ‖gradI‖ * δ := by
    have h1 : -‖gI‖ * δ ≤ -(1 / 2 : ℝ) * ‖gradI‖ * δ := by
      linarith only [mul_le_mul_of_nonneg_right hhalf_g hδ.le]
    have h2 : κf' * δ ^ 2 ≤ (1 / 4 : ℝ) * ‖gradI‖ * δ := by
      calc κf' * δ ^ 2 = (κf' * δ) * δ := by ring
        _ ≤ ((1 / 4 : ℝ) * ‖gradI‖) * δ := mul_le_mul_of_nonneg_right hκf'_le hδ.le
        _ = (1 / 4 : ℝ) * ‖gradI‖ * δ := by ring
    linarith only [hf_dec, h1, h2]
  exact ⟨hLit, hdec_grad⟩

/-- Objective decrease bound on an accepted subspace-clipped step under first-order accuracy. -/
lemma subspaceClippedTrialPoint_sub_le_of_accepted_accurate {n : ℕ}
    {α δ η₁ η₂ κf' κg f0 fs : ℝ} {I : Finset (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x g : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hδ : 0 < δ) (hη₂ : 0 < η₂) (hη₂_ge : 2 * κf' ≤ η₂)
    (hsub : inactiveSet x ⊆ I) (hAcc : IsSubspaceFirstOrderAccurate κf' κg δ I f x g)
    (hLit : IsAcceptedLiteral η₁ η₂ δ I g f0 fs) :
    f (subspaceClippedTrialPoint α δ I x g) - f x ≤ -(min 1 (α * η₂) * (η₂ / 2)) * δ ^ 2 := by
  set gI := subspaceProj I g
  set xHat := subspaceClippedTrialPoint α δ I x g
  set τ := clippedStepScale α δ gI
  have hgI_η₂ : η₂ * δ ≤ ‖gI‖ := (isAcceptedLiteral_iff.mp hLit).2
  have hgI_pos : 0 < ‖gI‖ := lt_of_lt_of_le (mul_pos hη₂ hδ) hgI_η₂
  have hgI_ne : gI ≠ 0 := norm_pos_iff.mp hgI_pos
  have hτ_nn : 0 ≤ τ := clippedStepScale_nonneg hα.le hδ.le gI
  have hxHat_diff : xHat - x = -(τ • gI) := subspaceClippedTrialPoint_sub_self hsub
  have hout : ∀ i ∉ I, xHat i = x i := subspaceClippedTrialPoint_eq_on_compl hsub
  have hnorm_eq : ‖xHat - x‖ = τ * ‖gI‖ := by
    rw [hxHat_diff, norm_neg, norm_smul, Real.norm_of_nonneg hτ_nn]
  have hnorm_le : ‖xHat - x‖ ≤ δ := by
    rw [hnorm_eq]; exact clippedStepScale_mul_norm_le hα.le hδ.le gI
  have hnorm_ge : min 1 (α * η₂) * δ ≤ ‖xHat - x‖ := by
    rw [hnorm_eq]
    dsimp only [τ]
    rw [clippedStepScale_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hα, hgI_ne⟩ h)]
    rcases le_total 1 (δ / (α * ‖gI‖)) with h1 | h1
    · rw [min_eq_left h1, mul_one]
      have hα_η₂ : min 1 (α * η₂) ≤ α * η₂ := min_le_right _ _
      calc min 1 (α * η₂) * δ ≤ (α * η₂) * δ := mul_le_mul_of_nonneg_right hα_η₂ hδ.le
        _ = α * (η₂ * δ) := by ring
        _ ≤ α * ‖gI‖ := mul_le_mul_of_nonneg_left hgI_η₂ hα.le
    · rw [min_eq_right h1]
      have hid : α * (δ / (α * ‖gI‖)) * ‖gI‖ = δ := by
        calc α * (δ / (α * ‖gI‖)) * ‖gI‖ = δ * ((α * ‖gI‖) / (α * ‖gI‖)) := by ring
          _ = δ := by rw [div_self (mul_pos hα hgI_pos).ne', mul_one]
      rw [hid]
      exact mul_le_of_le_one_left hδ.le (min_le_left _ _)
  have hinner_eq : ⟪g, xHat - x⟫_ℝ = -(‖gI‖ * ‖xHat - x‖) := by
    have hproj : subspaceProj I (xHat - x) = xHat - x :=
      subspaceProj_sub_self_of_eq_on_compl hout
    calc ⟪g, xHat - x⟫_ℝ
        = ⟪g, subspaceProj I (xHat - x)⟫_ℝ := by rw [hproj]
      _ = ⟪gI, xHat - x⟫_ℝ := by rw [inner_subspaceProj_right, inner_subspaceProj_left]
      _ = ⟪gI, -(τ • gI)⟫_ℝ := by rw [hxHat_diff]
      _ = -(τ * ‖gI‖ ^ 2) := by
          rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      _ = -(‖gI‖ * (τ * ‖gI‖)) := by ring
      _ = -(‖gI‖ * ‖xHat - x‖) := by rw [hnorm_eq]
  have htay := (isSubspaceFirstOrderAccurate_iff.mp hAcc).2 xHat hout hnorm_le
  rw [hinner_eq] at htay
  have hf_bound : f xHat - f x ≤ -(‖gI‖ - κf' * δ) * ‖xHat - x‖ := by
    have hle := (abs_le.mp htay).2
    linarith only [hle]
  have hcoef_ge : (η₂ / 2) * δ ≤ ‖gI‖ - κf' * δ := by
    have hκ_le : κf' * δ ≤ (η₂ / 2) * δ := by
      have h1 : κf' ≤ η₂ / 2 := by linarith only [hη₂_ge]
      exact mul_le_mul_of_nonneg_right h1 hδ.le
    linarith only [hgI_η₂, hκ_le]
  have hcoef_pos : 0 ≤ (η₂ / 2) * δ := mul_nonneg (div_nonneg hη₂.le zero_le_two) hδ.le
  calc f xHat - f x
      ≤ -(‖gI‖ - κf' * δ) * ‖xHat - x‖ := hf_bound
    _ ≤ -((η₂ / 2) * δ) * ‖xHat - x‖ :=
        mul_le_mul_of_nonneg_right (neg_le_neg hcoef_ge) (norm_nonneg (xHat - x))
    _ ≤ -((η₂ / 2) * δ) * (min 1 (α * η₂) * δ) := by
        rw [neg_mul, neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_left hnorm_ge hcoef_pos)
    _ = -(min 1 (α * η₂) * (η₂ / 2)) * δ ^ 2 := by ring

private lemma dBound_case_large {dG dM dB θ β : ℝ}
    (hdM : 0 ≤ dM) (hdMG : dM ≤ dG) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hβ78 : 7 / 8 ≤ β) (hβ1 : β ≤ 1) (hprob_half : 1 / 2 < θ * β)
    (hbad_term : (1 - θ) * (1 - β) * dB ≤ (1 / 16 : ℝ) * dG) :
    -(θ * β) * dG - (θ * (1 - β) + (1 - θ) * β) * dM + (1 - θ) * (1 - β) * dB ≤
      -((1 / 2 : ℝ) * dM + (1 / 16 : ℝ) * dG) := by
  have hdG : 0 ≤ dG := hdM.trans hdMG
  have hβ0 : 0 ≤ β := by linarith only [hβ78]
  have hsplit_mid : 3 / 4 ≤ (3 / 4 : ℝ) * (θ * β) + (θ * (1 - β) + (1 - θ) * β) := by
    have hid : (3 / 4 : ℝ) * (θ * β) + (θ * (1 - β) + (1 - θ) * β) - 3 / 4 =
        (1 - θ) * (5 / 4 * β - 1) + (1 - β) * (1 / 4) := by ring
    have hpos1 : 0 ≤ (1 - θ) * (5 / 4 * β - 1) :=
      mul_nonneg (sub_nonneg.mpr hθ1) (by linarith only [hβ78])
    have hpos2 : 0 ≤ (1 - β) * (1 / 4 : ℝ) := mul_nonneg (sub_nonneg.mpr hβ1) (by norm_num)
    linarith only [hid, hpos1, hpos2]
  have hgood_split : (1 / 8 : ℝ) * dG + (3 / 4 : ℝ) * (θ * β) * dM ≤ (θ * β) * dG := by
    have h1 : (1 / 8 : ℝ) * dG ≤ (1 / 4 : ℝ) * (θ * β) * dG :=
      mul_le_mul_of_nonneg_right (by linarith only [hprob_half]) hdG
    have h2 : (3 / 4 : ℝ) * (θ * β) * dM ≤ (3 / 4 : ℝ) * (θ * β) * dG :=
      mul_le_mul_of_nonneg_left hdMG (mul_nonneg (by norm_num) (mul_nonneg hθ0 hβ0))
    linarith only [h1, h2]
  have hmid_comb : (3 / 4 : ℝ) * dM ≤
      (3 / 4 : ℝ) * (θ * β) * dM + (θ * (1 - β) + (1 - θ) * β) * dM := by
    have h1 := mul_le_mul_of_nonneg_right hsplit_mid hdM
    linarith only [h1]
  linarith only [hdM, hbad_term, hgood_split, hmid_comb]

private lemma dBound_case_small {dM dB θ β : ℝ}
    (hdM : 0 ≤ dM) (hθ78 : 7 / 8 ≤ θ) (hθ1 : θ ≤ 1) (hβ78 : 7 / 8 ≤ β) (hβ1 : β ≤ 1)
    (hbad_term : (1 - θ) * (1 - β) * dB ≤ (1 / 16 : ℝ) * dM) :
    -(θ * β) * dM - (θ * (1 - β) + (1 - θ) * β) * dM + (1 - θ) * (1 - β) * dB ≤
      -((1 / 2 : ℝ) * dM) := by
  have hsum_coef : (9 / 16 : ℝ) ≤ θ * β + (θ * (1 - β) + (1 - θ) * β) := by
    have hid : θ * β + (θ * (1 - β) + (1 - θ) * β) = 1 - (1 - θ) * (1 - β) := by ring
    have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    have h2 : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
    have h3 : 1 - θ ≤ 1 / 8 := by linarith only [hθ78]
    have h4 : 1 - β ≤ 1 / 8 := by linarith only [hβ78]
    have hprod_le : (1 - θ) * (1 - β) ≤ 1 / 64 :=
      (mul_le_mul h3 h4 h2 (by norm_num)).trans (by norm_num)
    linarith only [hid, hprod_le]
  have hgood_mid : (9 / 16 : ℝ) * dM ≤ (θ * β + (θ * (1 - β) + (1 - θ) * β)) * dM :=
    mul_le_mul_of_nonneg_right hsum_coef hdM
  linarith only [hbad_term, hgood_mid]

/-- Summability of large-gradient terms bounded pointwise by a summable drift sequence. -/
lemma summable_largeGrad_of_drift_bound {c : ℝ} (hc : 0 < c)
    {P : ℕ → Prop} [DecidablePred P] {g d D : ℕ → ℝ}
    (hg : ∀ k, 0 ≤ g k) (hd : ∀ k, 0 ≤ d k)
    (hD_le : ∀ k, (if P k then c * (g k * d k) else 0) ≤ D k)
    (hsum : Summable D) :
    Summable (fun k ↦ if P k then g k * d k else 0) := by
  have hscaled : Summable (fun k ↦ c * (if P k then g k * d k else 0)) :=
    Summable.of_nonneg_of_le
      (fun k ↦ by
        split_ifs
        · exact mul_nonneg hc.le (mul_nonneg (hg k) (hd k))
        · rw [mul_zero])
      (fun k ↦ by
        have h1 := hD_le k
        by_cases hPk : P k
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hPk hn)] at h1 ⊢; exact h1
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hPk)] at h1 ⊢; rwa [mul_zero])
      hsum
  exact (summable_mul_left_iff hc.ne').mp hscaled

/-- Pointwise Lyapunov potential increase bound on an accepted step in the bad event. -/
lemma subspacePIHT_bad_accepted_le {Ω : Type*} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Δ : ℕ → Ω → ℝ}
    {I : ℕ → Ω → Finset (Fin n)} {α γ δmax L ν ζ CL : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hSmooth : HasBoundedSmoothTrajectory L f X δmax)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hζ_pos : 0 < ζ) (hCL_eq : CL = 1 + L / (2 * ζ))
    {k : ℕ} {ω : Ω} (hδ_pos : 0 < Δ k ω) (hδ_le : Δ k ω ≤ δmax)
    (hsub : inactiveSet (X k ω) ⊆ I k ω) :
    let gradI := subspaceProj (I k ω) (gradient f (X k ω))
    let xHat := subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω)
    let dM := (1 - ν) * (1 - γ⁻¹ ^ 2) * (Δ k ω) ^ 2
    let dB := (if ζ * Δ k ω ≤ ‖gradI‖ then ν * CL * ‖gradI‖ * Δ k ω
      else ν * CL * ζ * (Δ k ω) ^ 2) + γ ^ 2 * dM
    lyapunovPotential f ν (nextIterate (X k ω) xHat true) (nextRadius γ δmax (Δ k ω) true) -
      lyapunovPotential f ν (X k ω) (Δ k ω) ≤ dB := by
  intro gradI xHat dM dB
  have hpot := lyapunovPotential_sub_of_accepted f hν1 hγ.le hδ_pos.le (hδ_pos.le.trans hδ_le)
    (X k ω) xHat
  have hout : ∀ i ∉ I k ω, xHat i = X k ω i :=
    subspaceClippedTrialPoint_eq_on_compl hsub
  have hxHat_norm : ‖xHat - X k ω‖ ≤ Δ k ω := by
    rw [subspaceClippedTrialPoint_sub_self hsub, norm_neg]
    exact norm_clippedStepScale_smul_le hα.le hδ_pos.le _
  have htay := hSmooth.subspace_taylor_upper_bound hδ_pos.le hδ_le k ω (I k ω) hout hxHat_norm
  have hγ_id : (1 - ν) * (γ ^ 2 - 1) * (Δ k ω) ^ 2 = γ ^ 2 * dM := by
    have hγ2 : γ ^ 2 * (1 - γ⁻¹ ^ 2) = γ ^ 2 - 1 := by
      rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hγ.ne', one_pow]
    dsimp only [dM]; rw [← hγ2]; ring
  have hLζ : (L / (2 * ζ)) * ζ = L / 2 := by rw [← div_div, div_mul_cancel₀ _ hζ_pos.ne']
  by_cases hE : ζ * Δ k ω ≤ ‖gradI‖
  · have hL_step : (L / 2) * (Δ k ω) ^ 2 ≤ (L / (2 * ζ)) * ‖gradI‖ * Δ k ω := by
      calc (L / 2) * (Δ k ω) ^ 2 = (L / (2 * ζ)) * (ζ * Δ k ω) * Δ k ω := by rw [← hLζ]; ring
        _ ≤ (L / (2 * ζ)) * ‖gradI‖ * Δ k ω := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hE (div_pos hSmooth.L_pos (mul_pos two_pos hζ_pos)).le)
            hδ_pos.le
    have hf_step : f xHat - f (X k ω) ≤ CL * ‖gradI‖ * Δ k ω := by
      have hid : CL * ‖gradI‖ * Δ k ω =
          ‖gradI‖ * Δ k ω + (L / (2 * ζ)) * ‖gradI‖ * Δ k ω := by rw [hCL_eq]; ring
      dsimp only [gradI] at htay hid ⊢; linarith only [htay, hL_step, hid]
    have hbad_eq : dB = ν * CL * ‖gradI‖ * Δ k ω + γ ^ 2 * dM := by
      dsimp only [dB]; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hE hn)]
    have hm := mul_le_mul_of_nonneg_left hf_step hν0
    rw [hbad_eq]; linarith only [hpot, hγ_id, hm]
  · have hgrad_lt : ‖gradI‖ < ζ * Δ k ω := not_le.mp hE
    have hf_step : f xHat - f (X k ω) ≤ CL * ζ * (Δ k ω) ^ 2 := by
      have h1 : ‖gradI‖ * Δ k ω ≤ ζ * (Δ k ω) ^ 2 := by
        calc ‖gradI‖ * Δ k ω ≤ (ζ * Δ k ω) * Δ k ω :=
              mul_le_mul_of_nonneg_right hgrad_lt.le hδ_pos.le
          _ = ζ * (Δ k ω) ^ 2 := by ring
      have hid : CL * ζ * (Δ k ω) ^ 2 = ζ * (Δ k ω) ^ 2 + (L / 2) * (Δ k ω) ^ 2 := by
        rw [hCL_eq, add_mul, one_mul, hLζ]; ring
      dsimp only [gradI] at htay h1; linarith only [htay, h1, hid]
    have hbad_eq : dB = ν * CL * ζ * (Δ k ω) ^ 2 + γ ^ 2 * dM := by
      dsimp only [dB]; rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hE)]
    have hm := mul_le_mul_of_nonneg_left hf_step hν0
    rw [hbad_eq]; linarith only [hpot, hγ_id, hm]

/-- Pointwise four-event drift inequality yielding nonnegative supermartingale decrease `Dval`. -/
lemma subspacePIHT_drift_pointwise_le {gNorm δ ν ζ CL Mp γ θ β : ℝ}
    (hν0 : 0 ≤ ν) (hν1 : ν < 1) (hζ_pos : 0 < ζ) (hCL_pos : 0 < CL)
    (hγ_inv_sq_lt : γ⁻¹ ^ 2 < 1) (hδ0 : 0 ≤ δ) (hg0 : 0 ≤ gNorm)
    (hθ0 : 0 ≤ θ) (hθ78 : 7 / 8 ≤ θ) (hθ1 : θ ≤ 1)
    (hβ78 : 7 / 8 ≤ β) (hβ1 : β ≤ 1)
    (hprob_half : 1 / 2 < θ * β) (hprob_Mp : (1 - θ) * (1 - β) * Mp ≤ 1 / 16)
    (hMp_eq : Mp = 8 * CL + (ν * CL * ζ) / ((1 - ν) * (1 - γ⁻¹ ^ 2)) + γ ^ 2 + 1)
    (hdMG : (1 - ν) * (1 - γ⁻¹ ^ 2) * δ ^ 2 ≤
      if ζ * δ ≤ gNorm then (ν / 8) * gNorm * δ else (1 - ν) * (1 - γ⁻¹ ^ 2) * δ ^ 2) :
    let dM := (1 - ν) * (1 - γ⁻¹ ^ 2) * δ ^ 2
    let dG := if ζ * δ ≤ gNorm then (ν / 8) * gNorm * δ else dM
    let dB := (if ζ * δ ≤ gNorm then ν * CL * gNorm * δ else ν * CL * ζ * δ ^ 2) + γ ^ 2 * dM
    let Dval := (1 / 2 : ℝ) * dM + if ζ * δ ≤ gNorm then (ν / 128) * gNorm * δ else 0;
    -(θ * β) * dG - (θ * (1 - β) + (1 - θ) * β) * dM + (1 - θ) * (1 - β) * dB ≤ -Dval := by
  intro dM dG dB Dval
  have h1mν_pos : 0 < 1 - ν := sub_pos.mpr hν1
  have hγ_inv_diff_pos : 0 < 1 - γ⁻¹ ^ 2 := sub_pos.mpr hγ_inv_sq_lt
  have hdM_nn : 0 ≤ dM := mul_nonneg (mul_nonneg h1mν_pos.le hγ_inv_diff_pos.le) (sq_nonneg δ)
  have hdG_nn : 0 ≤ dG := by
    dsimp only [dG]; split_ifs
    · exact mul_nonneg (mul_nonneg (div_nonneg hν0 (by norm_num)) hg0) hδ0
    · exact hdM_nn
  by_cases hE : ζ * δ ≤ gNorm
  · have hdG_eq : dG = (ν / 8) * gNorm * δ := by
      dsimp only [dG]; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hE hn)]
    have hdB_eq : dB = ν * CL * gNorm * δ + γ ^ 2 * dM := by
      dsimp only [dB]; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hE hn)]
    have hdB_le : dB ≤ Mp * dG := by
      have h1 : ν * CL * gNorm * δ = (8 * CL) * dG := by rw [hdG_eq]; ring
      have h2 : γ ^ 2 * dM ≤ γ ^ 2 * dG := mul_le_mul_of_nonneg_left hdMG (sq_nonneg γ)
      have hdiv : 0 ≤ (ν * CL * ζ) / ((1 - ν) * (1 - γ⁻¹ ^ 2)) :=
        div_nonneg (mul_nonneg (mul_nonneg hν0 hCL_pos.le) hζ_pos.le)
          (mul_nonneg h1mν_pos.le hγ_inv_diff_pos.le)
      have hMp_ge : 8 * CL + γ ^ 2 ≤ Mp := by rw [hMp_eq]; linarith only [hdiv]
      calc dB = (8 * CL) * dG + γ ^ 2 * dM := by rw [hdB_eq, h1]
        _ ≤ (8 * CL + γ ^ 2) * dG := by linarith only [h2]
        _ ≤ Mp * dG := mul_le_mul_of_nonneg_right hMp_ge hdG_nn
    have hbad_term : (1 - θ) * (1 - β) * dB ≤ (1 / 16 : ℝ) * dG :=
      (mul_le_mul_of_nonneg_left hdB_le
        (mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr hβ1))).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hprob_Mp hdG_nn)
    have hD_eq : Dval = (1 / 2 : ℝ) * dM + (1 / 16 : ℝ) * dG := by
      dsimp only [Dval]; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hE hn), hdG_eq]; ring
    rw [hD_eq]; exact dBound_case_large hdM_nn hdMG hθ0 hθ1 hβ78 hβ1 hprob_half hbad_term
  · have hdG_eq : dG = dM := by
      dsimp only [dG]; rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hE)]
    have hdB_eq : dB = ν * CL * ζ * δ ^ 2 + γ ^ 2 * dM := by
      dsimp only [dB]; rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hE)]
    have hdB_le : dB ≤ Mp * dM := by
      have hden_pos : 0 < (1 - ν) * (1 - γ⁻¹ ^ 2) := mul_pos h1mν_pos hγ_inv_diff_pos
      have h1 : ν * CL * ζ * δ ^ 2 = ((ν * CL * ζ) / ((1 - ν) * (1 - γ⁻¹ ^ 2))) * dM := by
        dsimp only [dM]; rw [← mul_assoc, div_mul_cancel₀ _ hden_pos.ne']
      have hMp_ge : (ν * CL * ζ) / ((1 - ν) * (1 - γ⁻¹ ^ 2)) + γ ^ 2 ≤ Mp := by
        rw [hMp_eq]; linarith only [hCL_pos]
      calc dB = ((ν * CL * ζ) / ((1 - ν) * (1 - γ⁻¹ ^ 2)) + γ ^ 2) * dM := by
            rw [hdB_eq, h1]; ring
        _ ≤ Mp * dM := mul_le_mul_of_nonneg_right hMp_ge hdM_nn
    have hbad_term : (1 - θ) * (1 - β) * dB ≤ (1 / 16 : ℝ) * dM :=
      (mul_le_mul_of_nonneg_left hdB_le
        (mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr hβ1))).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hprob_Mp hdM_nn)
    have hD_eq : Dval = (1 / 2 : ℝ) * dM := by
      dsimp only [Dval]; rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hE), add_zero]
    rw [hdG_eq, hD_eq]; exact dBound_case_small hdM_nn hθ78 hθ1 hβ78 hβ1 hbad_term

end DriftStep

end Papers.arxiv_2409_01413
