module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koulik Khamaru, Cun-Hui Zhang, "Inference
   with the Upper Confidence Bound Algorithm", arXiv:2408.04595 (v1),
   https://arxiv.org/abs/2408.04595. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04595.Inference

/-!
# Asymptotically Exact Confidence Intervals for UCB (Theorem 3.2)

This module proves **Theorem 3.2** (repaired standard-error formulation `confInterval`): under the
conditions of Theorem 3.1 (`bandit_stability`), for any direction
`u : Fin K → ℝ` with `\sum_{a \in [K]} \sigma_a^2 u_a^2 > 0`, any consistent variance estimators
`\hat{\sigma}_a^2 \to^P \sigma_a^2`, and any `z ≥ 0`,
`P(u^\top \mu \in \mathcal{C}_{u, \alpha}) \to \Phi(z) - \Phi(-z)` as `T \to \infty`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2408_04595

public section

section ConfidenceIntervalHelpers

private lemma lipschitz_cdf_std_gaussian (y₁ y₂ : ℝ) :
    |cdf (gaussianReal 0 1) y₁ - cdf (gaussianReal 0 1) y₂| ≤ |y₁ - y₂| := by
  have h0 := abs_cdf_gaussianReal_sub_le 0 one_ne_zero y₁ y₂
  have hge1 : 1 ≤ Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    simp only [NNReal.coe_one, mul_one]
    linarith [Real.two_le_pi]
  exact h0.trans (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hge1))

private lemma tendsto_gaussian_norm_tail {K : ℕ} {σSq : Fin K → ℝ} :
    Tendsto (fun R : ℝ ↦ (multivariateGaussian 0 (Matrix.diagonal σSq)).real {z | R < ‖z‖})
      atTop (𝓝 0) := by
  let μ₀ : Measure (EuclideanSpace ℝ (Fin K)) := multivariateGaussian 0 (Matrix.diagonal σSq)
  have hcdf_top := tendsto_cdf_atTop (μ₀.map (norm : EuclideanSpace ℝ (Fin K) → ℝ))
  have hlim1 : Tendsto (fun R : ℝ ↦ μ₀.real {z | ‖z‖ ≤ R}) atTop (𝓝 1) := by
    refine hcdf_top.congr fun R ↦ ?_
    rw [cdf_eq_real, measureReal_def,
      Measure.map_apply continuous_norm.measurable measurableSet_Iic]
    rfl
  have hlim0 : Tendsto (fun R : ℝ ↦ 1 - μ₀.real {z | ‖z‖ ≤ R}) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim1
  refine hlim0.congr fun R ↦ ?_
  have hcompl : {z : EuclideanSpace ℝ (Fin K) | R < ‖z‖} = {z | ‖z‖ ≤ R}ᶜ := by ext z; simp
  rw [hcompl, measureReal_compl (measurableSet_le continuous_norm.measurable measurable_const)]
  simp [μ₀]

private lemma eventually_norm_gt_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {σSq : Fin K → ℝ}
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin K)} (hY_meas : ∀ T, Measurable (Y T))
    (hY : TendstoInDistribution Y atTop (id : EuclideanSpace ℝ (Fin K) → _) (fun _ ↦ P)
      (multivariateGaussian 0 (Matrix.diagonal σSq)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ T : ℕ in atTop, P.real {ω | R + 1 < ‖Y T ω‖} < δ := by
  let μ₀ : Measure (EuclideanSpace ℝ (Fin K)) := multivariateGaussian 0 (Matrix.diagonal σSq)
  have hnorm_dist :
      TendstoInDistribution (fun T ω ↦ ‖Y T ω‖) atTop
        (fun z : EuclideanSpace ℝ (Fin K) ↦ ‖z‖) (fun _ ↦ P) μ₀ :=
    hY.continuous_comp continuous_norm
  obtain ⟨R₀, hR₀⟩ :=
    eventually_atTop.mp ((tendsto_gaussian_norm_tail (σSq := σSq)).eventually
      (gt_mem_nhds (by positivity : 0 < δ / 4)))
  let R : ℝ := max 1 R₀
  have hR_ge1 : 1 ≤ R := le_max_left 1 R₀
  have hR_mass : μ₀.real {z | R < ‖z‖} < δ / 4 :=
    (measureReal_mono fun z hz ↦ lt_of_le_of_lt (le_max_right 1 R₀) hz).trans_lt (hR₀ R₀ le_rfl)
  obtain ⟨R', hR'_mem, hR'_cont⟩ :
      ∃ R' ∈ Set.Ioo R (R + 1),
        ContinuousAt (cdf (μ₀.map (norm : EuclideanSpace ℝ (Fin K) → ℝ))) R' := by
    have hcount :=
      (monotone_cdf (μ₀.map (norm : EuclideanSpace ℝ (Fin K) → ℝ))).countable_not_continuousAt
    have hnot_sub : ¬ (Set.Ioo R (R + 1) ⊆
        {x | ¬ContinuousAt (cdf (μ₀.map (norm : EuclideanSpace ℝ (Fin K) → ℝ))) x}) := by
      intro hsub
      have hv0 : volume (Set.Ioo R (R + 1)) = 0 :=
        measure_mono_null hsub (hcount.measure_zero volume)
      rw [Real.volume_Ioo] at hv0
      simp at hv0
    obtain ⟨R', hR'1, hR'2⟩ := Set.not_subset.mp hnot_sub
    exact ⟨R', hR'1, not_not.mp hR'2⟩
  have hcdf_R' := (tendstoInDistribution_iff_forall_continuousAt_tendsto_cdf
    hnorm_dist.forall_aemeasurable hnorm_dist.aemeasurable_limit).mp hnorm_dist R' hR'_cont
  have hlim_eq :
      (cdf (μ₀.map (norm : EuclideanSpace ℝ (Fin K) → ℝ)) R' : ℝ) = μ₀.real {z | ‖z‖ ≤ R'} := by
    rw [cdf_eq_real, measureReal_def,
      Measure.map_apply continuous_norm.measurable measurableSet_Iic]
    rfl
  rw [hlim_eq] at hcdf_R'
  have hcdf_eq_R' :
      Tendsto (fun T : ℕ ↦ P.real {ω | ‖Y T ω‖ ≤ R'}) atTop (𝓝 (μ₀.real {z | ‖z‖ ≤ R'})) := by
    refine hcdf_R'.congr fun T ↦ ?_
    have hm : Measurable (fun ω ↦ ‖Y T ω‖) := continuous_norm.measurable.comp (hY_meas T)
    rw [cdf_eq_real, measureReal_def, Measure.map_apply hm measurableSet_Iic]
    rfl
  have hcompl_R' :
      Tendsto (fun T : ℕ ↦ P.real {ω | R' < ‖Y T ω‖}) atTop (𝓝 (μ₀.real {z | R' < ‖z‖})) := by
    have h1 : ∀ T, P.real {ω | R' < ‖Y T ω‖} = 1 - P.real {ω | ‖Y T ω‖ ≤ R'} := fun T ↦ by
      have hm : MeasurableSet {ω | ‖Y T ω‖ ≤ R'} :=
        measurableSet_le (continuous_norm.measurable.comp (hY_meas T)) measurable_const
      rw [show {ω | R' < ‖Y T ω‖} = {ω | ‖Y T ω‖ ≤ R'}ᶜ by ext ω; simp, measureReal_compl hm]
      simp
    have h2 : μ₀.real {z | R' < ‖z‖} = 1 - μ₀.real {z | ‖z‖ ≤ R'} := by
      have hm : MeasurableSet {z : EuclideanSpace ℝ (Fin K) | ‖z‖ ≤ R'} :=
        measurableSet_le continuous_norm.measurable measurable_const
      rw [show {z : EuclideanSpace ℝ (Fin K) | R' < ‖z‖} = {z | ‖z‖ ≤ R'}ᶜ by ext z; simp,
        measureReal_compl hm]
      simp
    simp_rw [h1, h2]
    exact (tendsto_const_nhds (x := (1 : ℝ))).sub hcdf_eq_R'
  have hR'_lt : μ₀.real {z | R' < ‖z‖} < δ / 4 :=
    (measureReal_mono fun z hz ↦ hR'_mem.1.trans hz).trans_lt hR_mass
  refine ⟨R, hR_ge1, ?_⟩
  filter_upwards [hcompl_R'.eventually
    (gt_mem_nhds (by linarith : μ₀.real {z | R' < ‖z‖} < δ / 2))] with T hT
  have hsub12 : {ω | R + 1 < ‖Y T ω‖} ⊆ {ω | R' < ‖Y T ω‖} :=
    fun ω hω ↦ hR'_mem.2.trans hω
  exact (measureReal_mono hsub12).trans_lt (by linarith)

private lemma uniform_ellipsoid_inner_tendsto_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} {σSq : Fin K → ℝ}
    (hσ_pos : ∀ a : Fin K, 0 < σSq a)
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin K)} (hY_meas : ∀ T, Measurable (Y T))
    (hY : TendstoInDistribution Y atTop (id : EuclideanSpace ℝ (Fin K) → _) (fun _ ↦ P)
      (multivariateGaussian 0 (Matrix.diagonal σSq)))
    (w : ℕ → EuclideanSpace ℝ (Fin K))
    (hw : ∀ T, ∑ a : Fin K, σSq a * ((w T).ofLp a) ^ 2 = 1) (x : ℝ) :
    Tendsto (fun T : ℕ ↦ P.real {ω | ⟪Y T ω, w T⟫ ≤ x}) atTop
      (𝓝 (cdf (gaussianReal 0 1) x)) := by
  have hσ_nn : ∀ a : Fin K, 0 ≤ σSq a := fun a ↦ (hσ_pos a).le
  have hS_psd : (Matrix.diagonal σSq).PosSemidef := Matrix.PosSemidef.diagonal hσ_nn
  let E : Set (EuclideanSpace ℝ (Fin K)) :=
    {v | ∑ a : Fin K, σSq a * (v.ofLp a) ^ 2 = 1}
  have hE_closed : IsClosed E := by
    have hcont_s : ∀ s : Finset (Fin K), Continuous (fun v : EuclideanSpace ℝ (Fin K) ↦
        ∑ a ∈ s, σSq a * (v.ofLp a) ^ 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        have hterm : Continuous (fun v : EuclideanSpace ℝ (Fin K) ↦ σSq a * (v.ofLp a) ^ 2) :=
          continuous_const.mul (((continuous_apply a).comp
            (WithLp.linearEquiv 2 ℝ (Fin K → ℝ)).toContinuousLinearMap.continuous).pow 2)
        simp only [Finset.sum_insert ha]
        exact hterm.add ih
    exact isClosed_singleton.preimage (hcont_s Finset.univ)
  have hE_bdd : Bornology.IsBounded E := by
    refine Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin K)))
      (r := Real.sqrt (∑ a : Fin K, 1 / σSq a)) |>.subset fun v hv ↦ ?_
    simp only [Metric.mem_closedBall, dist_zero_right, E, Set.mem_ofPred_eq] at hv ⊢
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ ↦ ?_)
    have hsingle : σSq a * (v.ofLp a) ^ 2 ≤ 1 := by
      rw [← hv]
      exact Finset.single_le_sum (fun b _ ↦ mul_nonneg (hσ_nn b) (sq_nonneg _)) (Finset.mem_univ a)
    rw [Real.norm_eq_abs, sq_abs]
    exact (le_div_iff₀' (hσ_pos a)).mpr hsingle
  have hE_comp : IsCompact E := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hE_closed, hE_bdd⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR_ge1, hnorm_ev⟩ := eventually_norm_gt_lt hY_meas hY (by positivity : 0 < ε / 4)
  let δ : ℝ := (ε / 4) / (R + 1)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨F, hF⟩ := hE_comp.elim_nhds_subcover (fun v ↦ Metric.ball v δ)
    (fun v _ ↦ Metric.ball_mem_nhds v hδ_pos)
  have hF_unif : ∀ᶠ T : ℕ in atTop, ∀ v ∈ F,
      ∀ y : ℝ, |P.real {ω | ⟪Y T ω, v⟫ ≤ y} - cdf (gaussianReal 0 1) y| < ε / 4 := by
    rw [Finset.eventually_all]
    intro v hv
    have hv_ell : ∑ a : Fin K, σSq a * (v.ofLp a) ^ 2 = 1 := hF.1 v hv
    have hv_var :
        (⟨v.ofLp ⬝ᵥ (Matrix.diagonal σSq).mulVec v.ofLp,
          hS_psd.dotProduct_mulVec_nonneg v.ofLp⟩ : ℝ≥0) = 1 := by
      apply NNReal.coe_injective
      have hdot : v.ofLp ⬝ᵥ (Matrix.diagonal σSq).mulVec v.ofLp =
          ∑ a : Fin K, σSq a * (v.ofLp a) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Matrix.diagonal, sq, mul_left_comm]
      simp only [hdot, hv_ell]
      rfl
    have hv_law : HasLaw (fun z : EuclideanSpace ℝ (Fin K) ↦ ⟪z, v⟫) (gaussianReal 0 1)
        (multivariateGaussian 0 (Matrix.diagonal σSq)) := by
      have h0 := hasLaw_inner_right_multivariateGaussian hS_psd
        (HasLaw.id (μ := multivariateGaussian 0 (Matrix.diagonal σSq))) v
      rwa [inner_zero_left, hv_var] at h0
    have hproj_dist :
        TendstoInDistribution (fun T ω ↦ ⟪Y T ω, v⟫) atTop (id : ℝ → ℝ) (fun _ ↦ P)
          (gaussianReal 0 1) := by
      have h1 := hY.continuous_comp (g := fun z : EuclideanSpace ℝ (Fin K) ↦ ⟪z, v⟫)
        (continuous_id.inner continuous_const)
      refine ⟨h1.forall_aemeasurable, aemeasurable_id, ?_⟩
      have hpm :
          (⟨(multivariateGaussian 0 (Matrix.diagonal σSq)).map
              ((fun z : EuclideanSpace ℝ (Fin K) ↦ ⟪z, v⟫) ∘ id), inferInstance⟩ :
            ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 1).map id, inferInstance⟩ :=
        ProbabilityMeasure.toMeasure_injective (by simp [hv_law.map_eq])
      have ht := h1.tendsto
      rw [hpm] at ht
      exact ht
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have : NullSingletonClass (Measure.map (id : ℝ → ℝ) (gaussianReal 0 1)) := by
      rw [Measure.map_id]; infer_instance
    have hpolya := (MeasureTheory.tendstoInDistribution_iff_tendsto_sSup_abs_cdf_sub
      (Z := (id : ℝ → ℝ)) (P' := gaussianReal 0 1)
      hproj_dist.forall_aemeasurable aemeasurable_id).mp hproj_dist
    filter_upwards [hpolya.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))] with T hT y
    have hbdd := ProbabilityTheory.bddAbove_range_abs_cdf_sub
      (P.map (fun ω ↦ ⟪Y T ω, v⟫)) (gaussianReal 0 1)
    have hpt := le_ciSup hbdd y
    have hcdf_eq :
        (cdf (P.map (fun ω ↦ ⟪Y T ω, v⟫)) y : ℝ) = P.real {ω | ⟪Y T ω, v⟫ ≤ y} := by
      have hm : Measurable (fun ω ↦ ⟪Y T ω, v⟫) :=
        (continuous_id.inner continuous_const).measurable.comp (hY_meas T)
      rw [cdf_eq_real, measureReal_def, Measure.map_apply hm measurableSet_Iic]
      rfl
    rw [← hcdf_eq]
    rw [Measure.map_id] at hT
    exact hpt.trans_lt hT
  filter_upwards [hnorm_ev, hF_unif] with T hnormT hFT
  have hw_mem : w T ∈ E := hw T
  obtain ⟨v, hvF, hdist_wv⟩ := Set.mem_iUnion₂.mp (hF.2 hw_mem)
  have hwv_le : ‖w T - v‖ ≤ δ := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hdist_wv).le
  have hosc (ω : Ω) (hY_le : ‖Y T ω‖ ≤ R + 1) :
      |⟪Y T ω, w T⟫ - ⟪Y T ω, v⟫| ≤ ε / 4 := by
    rw [← inner_sub_right]
    calc |⟪Y T ω, w T - v⟫|
        ≤ ‖Y T ω‖ * ‖w T - v‖ := abs_real_inner_le_norm _ _
      _ ≤ (R + 1) * δ := mul_le_mul hY_le hwv_le (norm_nonneg _) (by positivity)
      _ = ε / 4 := by dsimp [δ]; field_simp [(by positivity : R + 1 ≠ 0)]
  have h_upper : P.real {ω | ⟪Y T ω, w T⟫ ≤ x} ≤ cdf (gaussianReal 0 1) x + (3 / 4) * ε := by
    have hsub : {ω | ⟪Y T ω, w T⟫ ≤ x} ⊆
        {ω | ⟪Y T ω, v⟫ ≤ x + ε / 4} ∪ {ω | R + 1 < ‖Y T ω‖} := by
      intro ω hω
      rcases le_or_gt ‖Y T ω‖ (R + 1) with hle | hgt
      · refine Or.inl ?_
        have h1 := hosc ω hle
        simp only [Set.mem_ofPred_eq] at hω ⊢
        linarith [(abs_le.mp h1).1]
      · exact Or.inr hgt
    have h1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
    have h2 : P.real {ω | ⟪Y T ω, v⟫ ≤ x + ε / 4} ≤ cdf (gaussianReal 0 1) (x + ε / 4) + ε / 4 := by
      linarith [(abs_lt.mp (hFT v hvF (x + ε / 4))).2]
    have h3 : cdf (gaussianReal 0 1) (x + ε / 4) ≤ cdf (gaussianReal 0 1) x + ε / 4 := by
      have hl := lipschitz_cdf_std_gaussian (x + ε / 4) x
      rw [show (x + ε / 4) - x = ε / 4 by ring, abs_of_pos (by positivity : 0 < ε / 4)] at hl
      linarith [(abs_le.mp hl).2]
    linarith
  have h_lower : cdf (gaussianReal 0 1) x - (3 / 4) * ε ≤ P.real {ω | ⟪Y T ω, w T⟫ ≤ x} := by
    have hsub : {ω | ⟪Y T ω, v⟫ ≤ x - ε / 4} ⊆
        {ω | ⟪Y T ω, w T⟫ ≤ x} ∪ {ω | R + 1 < ‖Y T ω‖} := by
      intro ω hω
      rcases le_or_gt ‖Y T ω‖ (R + 1) with hle | hgt
      · refine Or.inl ?_
        have h1 := hosc ω hle
        simp only [Set.mem_ofPred_eq] at hω ⊢
        linarith [(abs_le.mp h1).2]
      · exact Or.inr hgt
    have h1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
    have h2 : cdf (gaussianReal 0 1) (x - ε / 4) - ε / 4 ≤ P.real {ω | ⟪Y T ω, v⟫ ≤ x - ε / 4} := by
      linarith [(abs_lt.mp (hFT v hvF (x - ε / 4))).1]
    have h3 : cdf (gaussianReal 0 1) x - ε / 4 ≤ cdf (gaussianReal 0 1) (x - ε / 4) := by
      have hl := lipschitz_cdf_std_gaussian x (x - ε / 4)
      rw [show x - (x - ε / 4) = ε / 4 by ring, abs_of_pos (by positivity : 0 < ε / 4)] at hl
      linarith [(abs_le.mp hl).2]
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma seHat_div_seStar_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K)
    {A : ℕ → ℕ → Ω → Fin K} {σSq : Fin K → ℝ} {nStar : Fin K → ℕ → ℝ}
    {σSqHat : Fin K → ℕ → Ω → ℝ} {u : Fin K → ℝ}
    (hstab : ∀ a : Fin K, IsArmStable P (K := fun _ ↦ K) A (fun _ ↦ a) (nStar a))
    (hnStar_pos : ∀ T ≥ 2, ∀ a : Fin K, 0 < nStar a T)
    (hσ_pos : ∀ a : Fin K, 0 < σSq a)
    (hu_nondeg : 0 < ∑ a : Fin K, σSq a * (u a) ^ 2)
    (hσHat_cons : ∀ a : Fin K, TendstoInMeasure P (σSqHat a) atTop (fun _ ↦ σSq a)) :
    TendstoInMeasure P
      (fun T ω ↦
        Real.sqrt (∑ a : Fin K, σSqHat a T ω * (u a) ^ 2 / (pullCount (A T) a T ω : ℝ)) /
          Real.sqrt (∑ a : Fin K, σSq a * (u a) ^ 2 / nStar a T))
      atTop (fun _ ↦ 1) := by
  have hσ_nn : ∀ a : Fin K, 0 ≤ σSq a := fun a ↦ (hσ_pos a).le
  have hseStar_pos : ∀ T ≥ 2, 0 < Real.sqrt (∑ a : Fin K, σSq a * (u a) ^ 2 / nStar a T) := by
    intro T hT
    refine Real.sqrt_pos.mpr ?_
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu_nondeg.ne'
    have ha₀_pos : 0 < σSq a₀ * (u a₀) ^ 2 :=
      lt_of_le_of_ne (mul_nonneg (hσ_nn a₀) (sq_nonneg _)) (Ne.symm ha₀)
    exact Finset.sum_pos' (fun a _ ↦
      div_nonneg (mul_nonneg (hσ_nn a) (sq_nonneg _)) (hnStar_pos T hT a).le)
      ⟨a₀, Finset.mem_univ a₀, div_pos ha₀_pos (hnStar_pos T hT a₀)⟩
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let η : ℝ := min (ε / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le : η ≤ 1 / 2 := min_le_right _ _
  have hη_lt_ε : η < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h_arm_ev : ∀ a : Fin K, ∀ᶠ T : ℕ in atTop,
      P.real {ω | η / 4 ≤ |σSqHat a T ω / σSq a - 1|} < δ / (2 * (K : ℝ)) ∧
        P.real {ω | η / 4 ≤ |nStar a T / (pullCount (A T) a T ω : ℝ) - 1|} < δ / (2 * (K : ℝ)) := by
    intro a
    have h1 : TendstoInMeasure P (fun T ω ↦ σSqHat a T ω / σSq a) atTop (fun _ ↦ 1) := by
      have hdiv := tendstoInMeasure_mul_const (hσHat_cons a)
        (tendstoInMeasure_const_of_tendsto (tendsto_const_nhds (x := (σSq a)⁻¹)))
      rw [mul_inv_cancel₀ (hσ_pos a).ne'] at hdiv
      exact hdiv.congr (fun T ↦ Eventually.of_forall fun ω ↦ div_eq_mul_inv _ _) EventuallyEq.rfl
    have h2 : TendstoInMeasure P (fun T ω ↦ nStar a T / (pullCount (A T) a T ω : ℝ))
        atTop (fun _ ↦ 1) := by
      have hi := tendstoInMeasure_inv_one (hstab a).1
      exact hi.congr (fun T ↦ Eventually.of_forall fun ω ↦ inv_div _ _) EventuallyEq.rfl
    have hm1 := (tendstoInMeasure_iff_measureReal_norm.mp h1) (η / 4) (by positivity)
    have hm2 := (tendstoInMeasure_iff_measureReal_norm.mp h2) (η / 4) (by positivity)
    exact (hm1.eventually (gt_mem_nhds (by positivity : 0 < δ / (2 * (K : ℝ))))).and
      (hm2.eventually (gt_mem_nhds (by positivity : 0 < δ / (2 * (K : ℝ)))))
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  filter_upwards [eventually_ge_atTop (max K 2),
    eventually_all.mpr h_arm_ev] with T hT_ge hall
  have hT2 : 2 ≤ T := le_trans (le_max_right _ _) hT_ge
  let seStarT : ℝ := Real.sqrt (∑ a : Fin K, σSq a * (u a) ^ 2 / nStar a T)
  have hse_pos : 0 < seStarT := hseStar_pos T hT2
  let badSet : Set Ω :=
    (⋃ a : Fin K, {ω | η / 4 ≤ |σSqHat a T ω / σSq a - 1|}) ∪
      (⋃ a : Fin K, {ω | η / 4 ≤ |nStar a T / (pullCount (A T) a T ω : ℝ) - 1|})
  have hbad_lt : P.real badSet < δ := by
    have hu1 : P.real (⋃ a : Fin K, {ω | η / 4 ≤ |σSqHat a T ω / σSq a - 1|}) ≤
        ∑ a : Fin K, P.real {ω | η / 4 ≤ |σSqHat a T ω / σSq a - 1|} :=
      measureReal_iUnion_fintype_le _
    have hu2 : P.real (⋃ a : Fin K, {ω | η / 4 ≤ |nStar a T / (pullCount (A T) a T ω : ℝ) - 1|}) ≤
        ∑ a : Fin K, P.real {ω | η / 4 ≤ |nStar a T / (pullCount (A T) a T ω : ℝ) - 1|} :=
      measureReal_iUnion_fintype_le _
    have hs1 : ∑ a : Fin K, P.real {ω | η / 4 ≤ |σSqHat a T ω / σSq a - 1|} < δ / 2 := by
      calc ∑ a : Fin K, P.real {ω | η / 4 ≤ |σSqHat a T ω / σSq a - 1|}
          < ∑ _a : Fin K, (δ / (2 * (K : ℝ))) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ (hall a).1
        _ = δ / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [(Nat.cast_pos.mpr hK).ne']
    have hs2 : ∑ a : Fin K, P.real {ω | η / 4 ≤ |nStar a T / (pullCount (A T) a T ω : ℝ) - 1|} <
        δ / 2 := by
      calc ∑ a : Fin K, P.real {ω | η / 4 ≤ |nStar a T / (pullCount (A T) a T ω : ℝ) - 1|}
          < ∑ _a : Fin K, (δ / (2 * (K : ℝ))) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ (hall a).2
        _ = δ / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [(Nat.cast_pos.mpr hK).ne']
    exact (measureReal_union_le _ _).trans_lt (by linarith)
  have hsub :
      {ω | ε ≤ ‖Real.sqrt (∑ a : Fin K, σSqHat a T ω * (u a) ^ 2 / (pullCount (A T) a T ω : ℝ)) /
        seStarT - 1‖} ⊆ badSet := by
    intro ω hω
    by_contra hnot
    simp only [badSet, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_le] at hnot
    have hgood_term (a : Fin K) :
        (1 - η) * (σSq a * (u a) ^ 2 / nStar a T) ≤
            σSqHat a T ω * (u a) ^ 2 / (pullCount (A T) a T ω : ℝ) ∧
          σSqHat a T ω * (u a) ^ 2 / (pullCount (A T) a T ω : ℝ) ≤
            (1 + η) * (σSq a * (u a) ^ 2 / nStar a T) := by
      have h1 := abs_lt.mp (hnot.1 a)
      have h2 := abs_lt.mp (hnot.2 a)
      have hna_pos : (0 : ℝ) < (pullCount (A T) a T ω : ℝ) := by
        by_contra hle0
        have h0 : (pullCount (A T) a T ω : ℝ) = 0 :=
          le_antisymm (not_lt.mp hle0) (Nat.cast_nonneg _)
        have h2a := hnot.2 a
        rw [h0, div_zero, zero_sub, abs_neg, abs_one] at h2a
        linarith only [h2a, hη_le]
      have hbase_nn : 0 ≤ σSq a * (u a) ^ 2 / nStar a T :=
        div_nonneg (mul_nonneg (hσ_nn a) (sq_nonneg _)) (hnStar_pos T hT2 a).le
      have hprod_id :
          σSqHat a T ω * (u a) ^ 2 / (pullCount (A T) a T ω : ℝ) =
            ((σSqHat a T ω / σSq a) * (nStar a T / (pullCount (A T) a T ω : ℝ))) *
              (σSq a * (u a) ^ 2 / nStar a T) := by
        field_simp [(hσ_pos a).ne', hna_pos.ne', (hnStar_pos T hT2 a).ne']
      have hfac_lo :
          1 - η ≤ (σSqHat a T ω / σSq a) * (nStar a T / (pullCount (A T) a T ω : ℝ)) := by
        nlinarith only [h1.1, h2.1, hη_pos, hη_le]
      have hfac_hi :
          (σSqHat a T ω / σSq a) * (nStar a T / (pullCount (A T) a T ω : ℝ)) ≤ 1 + η := by
        nlinarith only [h1.1, h1.2, h2.1, h2.2, hη_pos, hη_le]
      rw [hprod_id]
      exact ⟨mul_le_mul_of_nonneg_right hfac_lo hbase_nn,
        mul_le_mul_of_nonneg_right hfac_hi hbase_nn⟩
    have hsq : seStarT ^ 2 = ∑ a : Fin K, σSq a * (u a) ^ 2 / nStar a T :=
      Real.sq_sqrt (Finset.sum_nonneg fun a _ ↦
        div_nonneg (mul_nonneg (hσ_nn a) (sq_nonneg _)) (hnStar_pos T hT2 a).le)
    have hsum_lo : (1 - η) * seStarT ^ 2 ≤
        ∑ a : Fin K, σSqHat a T ω * (u a) ^ 2 / (pullCount (A T) a T ω : ℝ) := by
      rw [hsq, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ ↦ (hgood_term a).1
    have hsum_hi : ∑ a : Fin K, σSqHat a T ω * (u a) ^ 2 / (pullCount (A T) a T ω : ℝ) ≤
        (1 + η) * seStarT ^ 2 := by
      rw [hsq, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ ↦ (hgood_term a).2
    have hseHat_lo : (1 - η) * seStarT ≤
        Real.sqrt (∑ a : Fin K, σSqHat a T ω * (u a) ^ 2 / (pullCount (A T) a T ω : ℝ)) := by
      have h1 : Real.sqrt ((1 - η) * seStarT ^ 2) ≤
          Real.sqrt (∑ a : Fin K, σSqHat a T ω * (u a) ^ 2 / (pullCount (A T) a T ω : ℝ)) :=
        Real.sqrt_le_sqrt hsum_lo
      rw [Real.sqrt_mul (by linarith), Real.sqrt_sq hse_pos.le] at h1
      have h2 : 1 - η ≤ Real.sqrt (1 - η) := by
        rw [Real.le_sqrt (by linarith) (by linarith)]
        nlinarith only [sq_nonneg η, hη_pos, hη_le]
      exact (mul_le_mul_of_nonneg_right h2 hse_pos.le).trans h1
    have hseHat_hi :
        Real.sqrt (∑ a : Fin K, σSqHat a T ω * (u a) ^ 2 / (pullCount (A T) a T ω : ℝ)) ≤
          (1 + η) * seStarT := by
      have h1 : Real.sqrt (∑ a : Fin K, σSqHat a T ω * (u a) ^ 2 / (pullCount (A T) a T ω : ℝ)) ≤
          Real.sqrt ((1 + η) * seStarT ^ 2) := Real.sqrt_le_sqrt hsum_hi
      rw [Real.sqrt_mul (by linarith), Real.sqrt_sq hse_pos.le] at h1
      have h2 : Real.sqrt (1 + η) ≤ 1 + η := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith only [sq_nonneg η, hη_pos]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hse_pos.le)
    have hrat_lo : 1 - η ≤
        Real.sqrt (∑ a : Fin K, σSqHat a T ω * (u a) ^ 2 / (pullCount (A T) a T ω : ℝ)) / seStarT :=
      (le_div_iff₀ hse_pos).mpr hseHat_lo
    have hrat_hi :
        Real.sqrt (∑ a : Fin K, σSqHat a T ω * (u a) ^ 2 / (pullCount (A T) a T ω : ℝ)) / seStarT ≤
          1 + η :=
      (div_le_iff₀ hse_pos).mpr hseHat_hi
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
    have habs_le :
        |Real.sqrt (∑ a : Fin K, σSqHat a T ω * (u a) ^ 2 / (pullCount (A T) a T ω : ℝ)) /
          seStarT - 1| ≤ η :=
      abs_le.mpr ⟨by linarith only [hrat_lo], by linarith only [hrat_hi]⟩
    linarith only [hω, habs_le, hη_lt_ε]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (μ := P) hsub).trans_lt hbad_lt

end ConfidenceIntervalHelpers

section MainConfidenceIntervalTheorem

/-- **Theorem 3.2** (repaired standard-error formulation `confInterval`):
under the conditions of Theorem 3.1 (`bandit_stability`), for any direction `u : Fin K → ℝ` with
`\sum_{a \in [K]} \sigma_a^2 u_a^2 > 0`, any consistent variance estimators
`\hat{\sigma}_a^2 \to^P \sigma_a^2`, and any `z ≥ 0`, the confidence interval `confInterval`
satisfies `P(u^\top \mu \in \mathcal{C}_{u, \alpha}) \to \Phi(z) - \Phi(-z)` as `T \to \infty`. -/
theorem ucb_confidence_interval_coverage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K)
    {A : ℕ → ℕ → Ω → Fin K} {X : ℕ → ℕ → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    {μ σSq lam : Fin K → ℝ} {B : ℝ} {σSqHat : Fin K → ℕ → Ω → ℝ} {u : Fin K → ℝ} {z : ℝ}
    (henv : IsSubgaussianBanditEnv P μ σSq lam Y)
    (hreal : ∀ T, K ≤ T → ∀ ω, IsRewardTableRealization (A T) (X T) Y T ω)
    (hucb : ∀ T, K ≤ T → ∀ ω, IsUCBAllocation (A T) (X T) T ω)
    (hopt : ∀ a : Fin K, μ a ≤ μ ⟨0, hK⟩)
    (hlam_nn : ∀ a : Fin K, 0 ≤ lam a) (hlam_le : ∀ a : Fin K, lam a ≤ B)
    (hgap : ∀ a : Fin K,
      Tendsto (fun T : ℕ ↦ (μ ⟨0, hK⟩ - μ a) / Real.sqrt (2 * Real.log T)) atTop (𝓝 0))
    (hA_meas : ∀ T t, Measurable (A T t))
    (hX_meas : ∀ T t, Measurable (X T t))
    (hσ_pos : ∀ a : Fin K, 0 < σSq a)
    (hu_nondeg : 0 < ∑ a : Fin K, σSq a * (u a) ^ 2)
    (hσHat_cons : ∀ a : Fin K, TendstoInMeasure P (σSqHat a) atTop (fun _ ↦ σSq a))
    (hz : 0 ≤ z) :
    Tendsto
      (fun T : ℕ ↦ P.real {ω | (∑ a : Fin K, u a * μ a) ∈ confInterval (A T) (X T) σSqHat u z T ω})
      atTop (𝓝 (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z))) := by
  let Δ : Fin K → ℝ := fun b ↦ μ ⟨0, hK⟩ - μ b
  let nStar : Fin K → ℕ → ℝ := fun a T ↦ armTargetPulls K Δ T a
  have hstab := bandit_stability hK henv hreal hucb hopt hlam_nn hlam_le hgap
  have hσ_nn : ∀ a : Fin K, 0 ≤ σSq a := fun a ↦ (hσ_pos a).le
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin K) := fun T ω ↦
    WithLp.toLp 2 (fun a : Fin K ↦
      Real.sqrt (pullCount (A T) a T ω : ℝ) * (sampleMean (A T) (X T) a T ω - μ a))
  have hcast_meas : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have hV_meas : ∀ T, Measurable (V T) := fun T ↦ by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).measurable.comp ?_
    refine Measurable.of_eval fun a ↦ ?_
    exact (Real.continuous_sqrt.measurable.comp
        (hcast_meas.comp (measurable_pullCount (hA_meas T) a T))).mul
      ((measurable_sampleMean (hA_meas T) (hX_meas T) a T).sub measurable_const)
  have hjoint := joint_arm_asymptotic_normality hK henv hreal hstab hA_meas hX_meas hσ_nn
    (HasLaw.id (μ := multivariateGaussian 0 (Matrix.diagonal σSq)))
  let seStar : ℕ → ℝ := fun T ↦
    Real.sqrt (∑ a : Fin K, σSq a * (u a) ^ 2 / nStar a T)
  have hΔ₀ : Δ ⟨0, hK⟩ = 0 := by simp [Δ]
  have hΔ_nn : ∀ b : Fin K, 0 ≤ Δ b := fun b ↦ sub_nonneg.mpr (hopt b)
  have hnStar_pos : ∀ T ≥ 2, ∀ a : Fin K, 0 < nStar a T := fun T hT a ↦
    armTargetPulls_pos hK hT hΔ₀ a
  have hseStar_pos : ∀ T ≥ 2, 0 < seStar T := by
    intro T hT
    refine Real.sqrt_pos.mpr ?_
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu_nondeg.ne'
    have ha₀_pos : 0 < σSq a₀ * (u a₀) ^ 2 :=
      lt_of_le_of_ne (mul_nonneg (hσ_nn a₀) (sq_nonneg _)) (Ne.symm ha₀)
    exact Finset.sum_pos' (fun a _ ↦
      div_nonneg (mul_nonneg (hσ_nn a) (sq_nonneg _)) (hnStar_pos T hT a).le)
      ⟨a₀, Finset.mem_univ a₀, div_pos ha₀_pos (hnStar_pos T hT a₀)⟩
  let w : ℕ → EuclideanSpace ℝ (Fin K) := fun T ↦
    if hT : 2 ≤ T then
      WithLp.toLp 2 (fun a : Fin K ↦
        u a / (Real.sqrt (nStar a T) * seStar T))
    else
      WithLp.toLp 2 (fun a : Fin K ↦
        if ha : a.1 = 0 then (Real.sqrt (σSq a))⁻¹ else 0)
  have hw_ell : ∀ T, ∑ a : Fin K, σSq a * ((w T).ofLp a) ^ 2 = 1 := by
    intro T
    dsimp only [w]
    split_ifs with hT
    · have hse_ne : seStar T ≠ 0 := (hseStar_pos T hT).ne'
      have hterm (a : Fin K) :
          σSq a * (u a / (Real.sqrt (nStar a T) * seStar T)) ^ 2 =
            (σSq a * (u a) ^ 2 / nStar a T) / (seStar T) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (hnStar_pos T hT a).le]
        ring
      simp_rw [hterm, ← Finset.sum_div]
      have hse_sq : (seStar T) ^ 2 = ∑ a : Fin K, σSq a * (u a) ^ 2 / nStar a T :=
        Real.sq_sqrt (Finset.sum_nonneg fun a _ ↦ div_nonneg
          (mul_nonneg (hσ_nn a) (sq_nonneg _)) (hnStar_pos T hT a).le)
      have hsum_ne : (∑ a : Fin K, σSq a * (u a) ^ 2 / nStar a T) ≠ 0 := by
        rw [← hse_sq]; exact pow_ne_zero 2 hse_ne
      rw [hse_sq, div_self hsum_ne]
    · have h0 : (⟨0, hK⟩ : Fin K) ∈ Finset.univ := Finset.mem_univ _
      have hσ0_pos : 0 < σSq ⟨0, hK⟩ := hσ_pos ⟨0, hK⟩
      rw [Finset.sum_eq_single ⟨0, hK⟩]
      · simp [Real.sq_sqrt hσ0_pos.le, mul_inv_cancel₀ hσ0_pos.ne']
      · intro b _ hb
        have hb0 : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h)
        simp [hb0]
      · intro h; exact absurd h0 h
  let seHat : ℕ → Ω → ℝ := fun T ω ↦
    Real.sqrt (∑ a : Fin K, σSqHat a T ω * (u a) ^ 2 / (pullCount (A T) a T ω : ℝ))
  have hse_ratio : TendstoInMeasure P (fun T ω ↦ seHat T ω / seStar T) atTop (fun _ ↦ 1) :=
    seHat_div_seStar_tendstoInMeasure hK hstab hnStar_pos hσ_pos hu_nondeg hσHat_cons
  let pivot : ℕ → Ω → ℝ := fun T ω ↦
    ((∑ a : Fin K, u a * sampleMean (A T) (X T) a T ω) - (∑ a : Fin K, u a * μ a)) / seStar T
  have hpivot_diff :
      TendstoInMeasure P (fun T ω ↦ pivot T ω - ⟪V T ω, w T⟫) atTop (fun _ ↦ 0) := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨R, hR_ge1, hnorm_ev⟩ := eventually_norm_gt_lt hV_meas hjoint (by positivity : 0 < δ / 2)
    let C : ℝ := Real.sqrt (∑ a : Fin K, 1 / σSq a) + 1
    have hC_pos : 0 < C := by positivity
    let η : ℝ := min (ε / ((R + 1) * C)) (1 / 2)
    have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
    have hη_le : η ≤ 1 / 2 := min_le_right _ _
    have h_ratio_ev : ∀ a : Fin K, ∀ᶠ T : ℕ in atTop,
        P.real {ω | η / 4 ≤ |Real.sqrt (nStar a T / (pullCount (A T) a T ω : ℝ)) - 1|} <
          δ / (2 * (K : ℝ)) := by
      intro a
      have h1 : TendstoInMeasure P (fun T ω ↦ nStar a T / (pullCount (A T) a T ω : ℝ))
          atTop (fun _ ↦ 1) := by
        have hi := tendstoInMeasure_inv_one (hstab a).1
        exact hi.congr (fun T ↦ Eventually.of_forall fun ω ↦ inv_div _ _) EventuallyEq.rfl
      have hsqrt :
          TendstoInMeasure P
            (fun T ω ↦ Real.sqrt (nStar a T / (pullCount (A T) a T ω : ℝ))) atTop (fun _ ↦ 1) := by
        simpa only [Real.sqrt_one] using
          tendstoInMeasure_comp_continuous_const h1 Real.continuous_sqrt.continuousAt
      have hm := (tendstoInMeasure_iff_measureReal_norm.mp hsqrt) (η / 4) (by positivity)
      exact hm.eventually (gt_mem_nhds (by positivity : 0 < δ / (2 * (K : ℝ))))
    have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    filter_upwards [eventually_ge_atTop (max K 2),
      eventually_all.mpr h_ratio_ev, hnorm_ev] with T hT_ge hall hnormT
    have hT2 : 2 ≤ T := le_trans (le_max_right _ _) hT_ge
    have hse_pos : 0 < seStar T := hseStar_pos T hT2
    let badSet : Set Ω :=
      {ω | R + 1 < ‖V T ω‖} ∪
        (⋃ a : Fin K, {ω | η / 4 ≤ |Real.sqrt (nStar a T / (pullCount (A T) a T ω : ℝ)) - 1|})
    have hbad_lt : P.real badSet < δ := by
      have h2 : P.real (⋃ a : Fin K,
          {ω | η / 4 ≤ |Real.sqrt (nStar a T / (pullCount (A T) a T ω : ℝ)) - 1|}) < δ / 2 := by
        calc P.real (⋃ a : Fin K,
              {ω | η / 4 ≤ |Real.sqrt (nStar a T / (pullCount (A T) a T ω : ℝ)) - 1|})
            ≤ ∑ a : Fin K,
                P.real {ω | η / 4 ≤ |Real.sqrt (nStar a T / (pullCount (A T) a T ω : ℝ)) - 1|} :=
              measureReal_iUnion_fintype_le _
          _ < ∑ _a : Fin K, (δ / (2 * (K : ℝ))) :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ hall a
          _ = δ / 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [(Nat.cast_pos.mpr hK).ne']
      exact (measureReal_union_le _ _).trans_lt (by linarith)
    have hsub : {ω | ε ≤ ‖pivot T ω - ⟪V T ω, w T⟫‖} ⊆ badSet := by
      intro ω hω
      by_contra hnot
      simp only [badSet, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
        not_le, not_lt] at hnot
      have hwT : w T = WithLp.toLp 2 (fun a : Fin K ↦
          u a / (Real.sqrt (nStar a T) * seStar T)) := by
        simp [w, hT2]
      have hdiff_id :
          pivot T ω - ⟪V T ω, w T⟫ =
            ⟪V T ω, WithLp.toLp 2 (fun a : Fin K ↦
              (w T).ofLp a * (Real.sqrt (nStar a T / (pullCount (A T) a T ω : ℝ)) - 1))⟫ := by
        simp only [pivot, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hwT, V,
          ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hna_pos : (0 : ℝ) < (pullCount (A T) a T ω : ℝ) := by
          by_contra hle0
          have h0 : (pullCount (A T) a T ω : ℝ) = 0 :=
            le_antisymm (not_lt.mp hle0) (Nat.cast_nonneg _)
          have h2a := hnot.2 a
          rw [h0, div_zero, Real.sqrt_zero, zero_sub, abs_neg, abs_one] at h2a
          linarith only [h2a, hη_le]
        have hnS_pos : 0 < nStar a T := hnStar_pos T hT2 a
        have hsqrt_na_ne : Real.sqrt (pullCount (A T) a T ω : ℝ) ≠ 0 :=
          (Real.sqrt_pos.mpr hna_pos).ne'
        have hsqrt_nS_ne : Real.sqrt (nStar a T) ≠ 0 := (Real.sqrt_pos.mpr hnS_pos).ne'
        rw [Real.sqrt_div hnS_pos.le]
        field_simp [hse_pos.ne', hsqrt_na_ne, hsqrt_nS_ne]
      have hvec_norm :
          ‖WithLp.toLp 2 (fun a : Fin K ↦
            (w T).ofLp a * (Real.sqrt (nStar a T / (pullCount (A T) a T ω : ℝ)) - 1))‖ ≤
            (η / 4) * ‖w T‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
          ← Real.sqrt_sq (by positivity : 0 ≤ η / 4), ← Real.sqrt_mul (sq_nonneg _),
          Finset.mul_sum]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ ↦ ?_)
        rw [norm_mul, mul_pow, mul_comm (‖(w T).ofLp a‖ ^ 2)]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [Real.norm_eq_abs, sq_abs]
        exact sq_le_sq.mpr (by
          rw [abs_of_pos (by positivity : 0 < η / 4)]
          exact (hnot.2 a).le)
      have hw_norm_le : ‖w T‖ ≤ C := by
        have h1 : ‖w T‖ ≤ Real.sqrt (∑ a : Fin K, 1 / σSq a) := by
          rw [EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ ↦ ?_)
          have hsingle : σSq a * ((w T).ofLp a) ^ 2 ≤ 1 := by
            rw [← hw_ell T]
            exact Finset.single_le_sum (fun b _ ↦ mul_nonneg (hσ_nn b) (sq_nonneg _))
              (Finset.mem_univ a)
          rw [Real.norm_eq_abs, sq_abs]
          exact (le_div_iff₀' (hσ_pos a)).mpr hsingle
        dsimp [C]; linarith
      have hbound : |pivot T ω - ⟪V T ω, w T⟫| ≤ (R + 1) * ((η / 4) * C) := by
        rw [hdiff_id]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hnot.1
            (hvec_norm.trans (mul_le_mul_of_nonneg_left hw_norm_le (by positivity)))
            (norm_nonneg _) (by positivity))
      have hη_le_div : η ≤ ε / ((R + 1) * C) := min_le_left _ _
      have hRη_le : (R + 1) * ((η / 4) * C) ≤ ε / 4 := by
        have h1 : ((R + 1) * C) * η ≤ ε :=
          (le_div_iff₀' (by positivity : 0 < (R + 1) * C)).mp hη_le_div
        linarith
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
      linarith only [hω, hbound, hRη_le, hε]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    simpa only [sub_zero] using (measureReal_mono (μ := P) hsub).trans_lt hbad_lt
  have hpivot_meas : ∀ T, Measurable (pivot T) := fun T ↦
    ((Finset.measurable_sum _ fun a _ ↦
      measurable_const.mul (measurable_sampleMean (hA_meas T) (hX_meas T) a T)).sub
      measurable_const).div_const _
  have hpivot_cdf : ∀ x : ℝ,
      Tendsto (fun T : ℕ ↦ P.real {ω | pivot T ω ≤ x}) atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
    intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := ε / 4
    have hδ_pos : 0 < δ := by positivity
    have hdiff_ev := (tendstoInMeasure_iff_measureReal_norm.mp hpivot_diff) δ hδ_pos
    have hcdf_hi := uniform_ellipsoid_inner_tendsto_cdf hσ_pos hV_meas hjoint w hw_ell (x + δ)
    have hcdf_lo := uniform_ellipsoid_inner_tendsto_cdf hσ_pos hV_meas hjoint w hw_ell (x - δ)
    filter_upwards [hdiff_ev.eventually (gt_mem_nhds hδ_pos),
      hcdf_hi.eventually (Metric.ball_mem_nhds _ hδ_pos),
      hcdf_lo.eventually (Metric.ball_mem_nhds _ hδ_pos)] with T hd hhi hlo
    simp only [sub_zero] at hd
    have h_up : P.real {ω | pivot T ω ≤ x} ≤ cdf (gaussianReal 0 1) x + (3 / 4) * ε := by
      have hsub : {ω | pivot T ω ≤ x} ⊆
          {ω | ⟪V T ω, w T⟫ ≤ x + δ} ∪ {ω | δ ≤ ‖pivot T ω - ⟪V T ω, w T⟫‖} := by
        intro ω hω
        rcases lt_or_ge ‖pivot T ω - ⟪V T ω, w T⟫‖ δ with hlt | hge
        · refine Or.inl ?_
          simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω hlt ⊢
          linarith [(abs_lt.mp hlt).1]
        · exact Or.inr hge
      have h1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
      have h2 := (abs_lt.mp (Metric.mem_ball.mp hhi)).2
      have h3 := (abs_le.mp (lipschitz_cdf_std_gaussian (x + δ) x)).2
      rw [show (x + δ) - x = δ by ring, abs_of_pos hδ_pos] at h3
      dsimp [δ] at h1 hd h2 h3
      linarith
    have h_dn : cdf (gaussianReal 0 1) x - (3 / 4) * ε ≤ P.real {ω | pivot T ω ≤ x} := by
      have hsub : {ω | ⟪V T ω, w T⟫ ≤ x - δ} ⊆
          {ω | pivot T ω ≤ x} ∪ {ω | δ ≤ ‖pivot T ω - ⟪V T ω, w T⟫‖} := by
        intro ω hω
        rcases lt_or_ge ‖pivot T ω - ⟪V T ω, w T⟫‖ δ with hlt | hge
        · refine Or.inl ?_
          simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω hlt ⊢
          linarith [(abs_lt.mp hlt).2]
        · exact Or.inr hge
      have h1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
      have h2 := (abs_lt.mp (Metric.mem_ball.mp hlo)).1
      have h3 := (abs_le.mp (lipschitz_cdf_std_gaussian x (x - δ))).2
      rw [show x - (x - δ) = δ by ring, abs_of_pos hδ_pos] at h3
      dsimp [δ] at h1 hd h2 h3
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hpivot_lt : ∀ x : ℝ,
      Tendsto (fun T : ℕ ↦ P.real {ω | pivot T ω < x}) atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
    intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := ε / 4
    have hδ_pos : 0 < δ := by positivity
    filter_upwards [(hpivot_cdf x).eventually (Metric.ball_mem_nhds _ hδ_pos),
      (hpivot_cdf (x - δ)).eventually (Metric.ball_mem_nhds _ hδ_pos)] with T hle hsub
    have h1 : P.real {ω | pivot T ω < x} ≤ P.real {ω | pivot T ω ≤ x} :=
      measureReal_mono fun _ h ↦ le_of_lt (show pivot T _ < x from h)
    have h2 : P.real {ω | pivot T ω ≤ x - δ} ≤ P.real {ω | pivot T ω < x} :=
      measureReal_mono fun _ h ↦ lt_of_le_of_lt (show pivot T _ ≤ x - δ from h) (by linarith)
    have h3 := abs_lt.mp (Metric.mem_ball.mp hle)
    have h4 := abs_lt.mp (Metric.mem_ball.mp hsub)
    have h5 := (abs_le.mp (lipschitz_cdf_std_gaussian x (x - δ))).2
    rw [show x - (x - δ) = δ by ring, abs_of_pos hδ_pos] at h5
    dsimp [δ] at h3 h4 h5
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hpivot_abs : ∀ r : ℝ, 0 ≤ r →
      Tendsto (fun T : ℕ ↦ P.real {ω | |pivot T ω| ≤ r}) atTop
        (𝓝 (cdf (gaussianReal 0 1) r - cdf (gaussianReal 0 1) (-r))) := by
    intro r _
    have heq : ∀ T, P.real {ω | |pivot T ω| ≤ r} =
        P.real {ω | pivot T ω ≤ r} - P.real {ω | pivot T ω < -r} := by
      intro T
      have hset : {ω | |pivot T ω| ≤ r} = {ω | pivot T ω ≤ r} \ {ω | pivot T ω < -r} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, abs_le, not_lt]; tauto
      rw [hset, measureReal_sdiff (μ := P)
        (fun _ h ↦ le_trans (le_of_lt (show pivot T _ < -r from h)) (by linarith))
        (measurableSet_lt (hpivot_meas T) measurable_const)]
    simp_rw [heq]
    exact (hpivot_cdf r).sub (hpivot_lt (-r))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := min (ε / (8 * (z + 1))) (1 / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hse_ev := (tendstoInMeasure_iff_measureReal_norm.mp hse_ratio) η hη_pos
  have h_hi := hpivot_abs (z * (1 + η)) (by positivity)
  have h_lo := hpivot_abs (z * (1 - η))
    (mul_nonneg hz (by linarith [min_le_right (ε / (8 * (z + 1))) (1 / 2)]))
  filter_upwards [eventually_ge_atTop 2,
    hse_ev.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)),
    h_hi.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4)),
    h_lo.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))] with T hT2 hseT hhiT hloT
  have hse_pos : 0 < seStar T := hseStar_pos T hT2
  have hmem_iff : ∀ ω,
      ((∑ a : Fin K, u a * μ a) ∈ confInterval (A T) (X T) σSqHat u z T ω) ↔
        |pivot T ω| ≤ z * (seHat T ω / seStar T) := by
    intro ω
    have hcenter :
        (∑ a : Fin K, u a * sampleMean (A T) (X T) a T ω) -
            z * seHat T ω ≤ ∑ a : Fin K, u a * μ a ∧
          ∑ a : Fin K, u a * μ a ≤
            (∑ a : Fin K, u a * sampleMean (A T) (X T) a T ω) + z * seHat T ω ↔
        |pivot T ω| ≤ z * (seHat T ω / seStar T) := by
      dsimp only [pivot]
      rw [abs_le, le_div_iff₀ hse_pos, div_le_iff₀ hse_pos]
      have h1 : -(z * (seHat T ω / seStar T)) * seStar T = -(z * seHat T ω) := by
        field_simp [hse_pos.ne']
      have h2 : z * (seHat T ω / seStar T) * seStar T = z * seHat T ω := by
        field_simp [hse_pos.ne']
      rw [h1, h2]
      constructor
      · rintro ⟨ha, hb⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨ha, hb⟩; exact ⟨by linarith, by linarith⟩
    rw [confInterval_def]
    simpa only [Set.mem_Icc, seHat] using hcenter
  have hcongr :
      P.real {ω | (∑ a : Fin K, u a * μ a) ∈ confInterval (A T) (X T) σSqHat u z T ω} =
        P.real {ω | |pivot T ω| ≤ z * (seHat T ω / seStar T)} := by
    congr 1; ext ω; exact hmem_iff ω
  rw [hcongr]
  have hzη_le : z * η ≤ ε / 8 := by
    have hη1 : η ≤ ε / (8 * (z + 1)) := min_le_left _ _
    have h1 : z * η ≤ z * (ε / (8 * (z + 1))) := mul_le_mul_of_nonneg_left hη1 hz
    have h2 : z * (ε / (8 * (z + 1))) ≤ (z + 1) * (ε / (8 * (z + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : (z + 1) * (ε / (8 * (z + 1))) = ε / 8 := by
      field_simp [(by positivity : z + 1 ≠ 0)]
    linarith
  have h_up : P.real {ω | |pivot T ω| ≤ z * (seHat T ω / seStar T)} ≤
      (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z)) + (3 / 4) * ε := by
    have hsub : {ω | |pivot T ω| ≤ z * (seHat T ω / seStar T)} ⊆
        {ω | |pivot T ω| ≤ z * (1 + η)} ∪ {ω | η ≤ ‖seHat T ω / seStar T - 1‖} := by
      intro ω hω
      rcases lt_or_ge ‖seHat T ω / seStar T - 1‖ η with hlt | hge
      · refine Or.inl ?_
        simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω hlt ⊢
        have h1 : seHat T ω / seStar T ≤ 1 + η := by linarith [(abs_lt.mp hlt).2]
        exact hω.trans (mul_le_mul_of_nonneg_left h1 hz)
      · exact Or.inr hge
    have h1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
    have h2 := (abs_lt.mp (Metric.mem_ball.mp hhiT)).2
    have h3 := (abs_le.mp (lipschitz_cdf_std_gaussian (z * (1 + η)) z)).2
    rw [show z * (1 + η) - z = z * η by ring, abs_of_nonneg (mul_nonneg hz hη_pos.le)] at h3
    have h4 := (abs_le.mp (lipschitz_cdf_std_gaussian (-z) (-(z * (1 + η))))).2
    rw [show -z - -(z * (1 + η)) = z * η by ring, abs_of_nonneg (mul_nonneg hz hη_pos.le)] at h4
    linarith
  have h_dn : (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z)) - (3 / 4) * ε ≤
      P.real {ω | |pivot T ω| ≤ z * (seHat T ω / seStar T)} := by
    have hsub : {ω | |pivot T ω| ≤ z * (1 - η)} ⊆
        {ω | |pivot T ω| ≤ z * (seHat T ω / seStar T)} ∪ {ω | η ≤ ‖seHat T ω / seStar T - 1‖} := by
      intro ω hω
      rcases lt_or_ge ‖seHat T ω / seStar T - 1‖ η with hlt | hge
      · refine Or.inl ?_
        simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω hlt ⊢
        have h1 : 1 - η ≤ seHat T ω / seStar T := by linarith [(abs_lt.mp hlt).1]
        exact hω.trans (mul_le_mul_of_nonneg_left h1 hz)
      · exact Or.inr hge
    have h1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
    have h2 := (abs_lt.mp (Metric.mem_ball.mp hloT)).1
    have h3 := (abs_le.mp (lipschitz_cdf_std_gaussian z (z * (1 - η)))).2
    rw [show z - z * (1 - η) = z * η by ring, abs_of_nonneg (mul_nonneg hz hη_pos.le)] at h3
    have h4 := (abs_le.mp (lipschitz_cdf_std_gaussian (-(z * (1 - η))) (-z))).2
    rw [show -(z * (1 - η)) - -z = z * η by ring, abs_of_nonneg (mul_nonneg hz hη_pos.le)] at h4
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end MainConfidenceIntervalTheorem

end

end Papers.arxiv_2408_04595
