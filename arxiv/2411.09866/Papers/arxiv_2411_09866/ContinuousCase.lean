module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanwei Zhang, Jamie Evans, Jingge Zhu,
   "Power Allocation for Compute-and-Forward over Fading Channels", arXiv:2411.09866 (v1),
   https://arxiv.org/abs/2411.09866v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09866.ContinuousDefs
public import Papers.arxiv_2411_09866.KKT
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Continuous-Channel Compute-and-Forward Power Allocation

Formalizes Section IV ("Continuous case", `T_W_Com_v2.tex:750-924`) of Lanwei Zhang, Jamie Evans,
and Jingge Zhu, *Power Allocation for Compute-and-Forward over Fading Channels*
(`arXiv:2411.09866v1`), proved under standard Lean axioms. Core problem definitions and carriers
are imported from `Papers.arxiv_2411_09866.ContinuousDefs`.

## Main declarations

- `cp1Obj_eq_cp2Obj_activeDomain`, `isFeasibleCP1_indicator_of_isFeasibleCP2`,
  `isOptimalCP2_of_isOptimalCP1`, `isOptimalCP2_of_isOptimalCP1_of_nonneg`: reduction of
  $CP1$ (Equation (29)) to $CP2$ (Equation (30)) on $\mathcal{D}_A^*$.
- `ae_contRate_pos_of_isOptimalCP1`, `ae_mem_goodDomain_of_isOptimalCP1`,
  `ae_notMem_badDomain_of_isOptimalCP1`, `contRate_nonneg_on_open_of_isOptimalCP1`,
  `mem_goodDomain_on_open_of_isOptimalCP1`: Continuous Lemma 1 and Theorem 1 from `IsOptimalCP1`.
- `contPKKT`, `isOptimalCP2_contPKKT`, `eq_contPKKT_ae_of_isOptimalCP2`, `contKKTTotalPower`,
  `contBisectStep`, `contBisectStep_width`, `contBisectStep_invariant`: KKT solution
  (Equations (31)–(33)), $CP2$ optimality/uniqueness, and Algorithm 2 (`T_W_Com_v2.tex:774-812`).
- `contPKKT_ge_sqrt_inv_mu`, `tendsto_integral_contPKKT_atZero`: $\sqrt{1/\mu}$ growth and
  total-power integral divergence as $\mu \to 0^+$ (`T_W_Com_v2.tex:826-828`).
- `eq_CP2_P_ineq`, `eq_CP2_P_ineq_iff_inv_mu_gt`, `ineq_mu_of_gap_le_one`,
  `ineq_mu_counterexample_of_gap_gt_one`, `no_finite_mu_active_on_goodDomain`: Equations (34)–(35),
  repaired squared denominator, counterexample, and unboundedness of $1/\mu^*$.
- `integral_halfGaussianPDF_eq_one`, `halfGaussian_no_finite_mu_active_on_goodDomain`,
  `contIterOrderInit`, `contIterOrderStep`: Equation (36) PDF/instantiation and Algorithm A4.
- `boxDomain`, `boxOpen`, `boxModel`, `isOptimalCP1_boxModel`,
  `boxModel_isOptimalCP2_and_open_witness`, `boxModel_tendsto_integral_contPKKT_atZero`,
  `halfGaussian_ineq_mu_of_gap_le_one_witness`,
  `boxModel_isFeasibleCP1_contIterOrderStep_shapingDomain1`: unconditional non-degenerate witnesses.

## Formalization notes

In Equation (35) (`\label{ineq_mu}`, `T_W_Com_v2.tex:821-826`), substituting Equation (31) into
Equation (34) for $\epsilon(\mathbf{h}) \ne 0$ yields the squared denominator
$1/\mu^* > (\mathbf{h}^T \mathbf{a})^2 / (\|\mathbf{h}\|^2 - \epsilon(\mathbf{h}))^2$
(`eq_CP2_P_ineq_iff_inv_mu_gt`), whereas the printed display omits the exponent $2$. For
$0 < \|\mathbf{h}\|^2 - \epsilon(\mathbf{h}) \le 1$, Equation (34) implies the literal display
(`ineq_mu_of_gap_le_one`) and the unboundedness conclusion holds without change
(`no_finite_mu_active_on_goodDomain`, `halfGaussian_no_finite_mu_active_on_goodDomain`); when
$\|\mathbf{h}\|^2 - \epsilon(\mathbf{h}) > 1$, the unsquared display can fail while Equation (34)
holds (`ineq_mu_counterexample_of_gap_gt_one`). See `Papers/arxiv_2411_09866/README.md`.
-/

public section

namespace Papers.arxiv_2411_09866

open MeasureTheory Real Set Filter
open scoped InnerProductSpace BigOperators

section ContinuousProblemReduction

variable {L : ℕ}

private theorem integrableOn_indicator_of_subset {μ : Measure (Vec L)} {D s : Set (Vec L)}
    (hs_meas : MeasurableSet s) (hs_sub : s ⊆ D) {g : Vec L → ℝ} (hg : IntegrableOn g s μ) :
    IntegrableOn (Set.indicator s g) D μ :=
  (integrable_indicator_iff hs_meas).mpr <| by
    change Integrable g ((μ.restrict D).restrict s)
    rwa [Measure.restrict_restrict hs_meas, Set.inter_eq_left.mpr hs_sub]

private theorem cp1Obj_eq (model : ContinuousFadingModel L) (P : Vec L → ℝ) :
    cp1Obj model P = ∫ h in model.D, contRatePos model.a h (P h) * model.f h ∂model.μ := rfl
private theorem cp2Obj_eq (model : ContinuousFadingModel L) (DS : Set (Vec L)) (P : Vec L → ℝ) :
    cp2Obj model DS P = ∫ h in DS, contRate model.a h (P h) * model.f h ∂model.μ := rfl
private theorem halfGaussianModel_a (Pbar : ℝ) (hPbar : 0 ≤ Pbar) :
    (halfGaussianModel Pbar hPbar).a = onesVec 2 := rfl

private theorem onesVec2_geom (h : Vec 2) :
    ‖onesVec 2‖ ^ 2 = 2 ∧ ‖h‖ ^ 2 = (h.ofLp 0) ^ 2 + (h.ofLp 1) ^ 2 ∧
      ⟪h, onesVec 2⟫_ℝ = h.ofLp 0 + h.ofLp 1 ∧
      misalignment h (onesVec 2) = (h.ofLp 0 - h.ofLp 1) ^ 2 := by
  have ha : ‖onesVec 2‖ ^ 2 = 2 := by
    rw [norm_sq_eq_sum, Fin.sum_univ_two]; norm_num [onesVec_apply]
  have hn : ‖h‖ ^ 2 = (h.ofLp 0) ^ 2 + (h.ofLp 1) ^ 2 := by rw [norm_sq_eq_sum, Fin.sum_univ_two]
  have hi : ⟪h, onesVec 2⟫_ℝ = h.ofLp 0 + h.ofLp 1 := by
    rw [inner_eq_sum, Fin.sum_univ_two]; simp [onesVec_apply]
  exact ⟨ha, hn, hi, by rw [misalignment_def, hn, ha, hi]; ring⟩

/-- For any non-negative policy $P$ on $\mathcal{D}(\mathbf{h})$ whose active domain
$\mathcal{D}_A$ is measurable and satisfies $g(\mathbf{h}, P(\mathbf{h})) \ge 0$ on $\mathcal{D}_A$,
the $CP1$ objective equals the $CP2$ objective on $\mathcal{D}_A$ (`T_W_Com_v2.tex:764-772`). -/
theorem cp1Obj_eq_cp2Obj_activeDomain (model : ContinuousFadingModel L) (P : Vec L → ℝ)
    (hnonneg : ∀ h ∈ model.D, 0 ≤ P h) (hmeas : MeasurableSet (activeDomain model.D P))
    (hrate : ∀ h ∈ activeDomain model.D P, 0 ≤ contRate model.a h (P h)) :
    cp1Obj model P = cp2Obj model (activeDomain model.D P) P := by
  rw [cp1Obj_eq, cp2Obj_eq, setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    model.measurableSet_D.nullMeasurableSet (activeDomain_subset model.D P)
    (Filter.Eventually.of_forall fun h hh ↦ by
      rw [eq_zero_of_mem_diff_activeDomain hnonneg hh,
        contRatePos_zero_eq_zero model.one_le_norm_a_sq, zero_mul])]
  exact setIntegral_congr_fun hmeas fun h hh ↦ by
    rw [contRatePos_def, posPart_eq_self_iff.mpr (hrate h hh)]

/-- For any non-negative policy $P$ on $\mathcal{D}(\mathbf{h})$, the power integral over
$\mathcal{D}(\mathbf{h})$ coincides with the power integral over $\mathcal{D}_A$. -/
theorem setIntegral_power_eq_activeDomain (model : ContinuousFadingModel L) (P : Vec L → ℝ)
    (hnonneg : ∀ h ∈ model.D, 0 ≤ P h) :
    (∫ h in model.D, P h * model.f h ∂model.μ) =
      ∫ h in activeDomain model.D P, P h * model.f h ∂model.μ :=
  setIntegral_eq_of_subset_of_ae_sdiff_eq_zero model.measurableSet_D.nullMeasurableSet
    (activeDomain_subset model.D P) (Filter.Eventually.of_forall fun h hh ↦ by
      rw [eq_zero_of_mem_diff_activeDomain hnonneg hh, zero_mul])

/-- If $P^*$ is feasible for $CP1$, $\mathcal{D}_A^*$ is measurable, and
$g(\mathbf{h}, P^*(\mathbf{h})) \ge 0$ on $\mathcal{D}_A^*$, then $P^*$ is feasible for $CP2$ on
$\mathcal{D}_S = \mathcal{D}_A^*$ (`T_W_Com_v2.tex:764-772`). -/
theorem isFeasibleCP2_activeDomain_of_isFeasibleCP1 {model : ContinuousFadingModel L}
    {Pstar : Vec L → ℝ} (hFeas : IsFeasibleCP1 model Pstar)
    (hmeas : MeasurableSet (activeDomain model.D Pstar))
    (hrate : ∀ h ∈ activeDomain model.D Pstar, 0 ≤ contRate model.a h (Pstar h)) :
    IsFeasibleCP2 model (activeDomain model.D Pstar) Pstar where
  nonneg h hh := hFeas.nonneg h hh.1
  integrable_power := hFeas.integrable_power.mono_set (activeDomain_subset model.D Pstar)
  integrable_rate := (hFeas.integrable_rate.mono_set (activeDomain_subset model.D Pstar)).congr_fun
    (fun h hh ↦ by dsimp only; rw [contRatePos_def, posPart_eq_self_iff.mpr (hrate h hh)]) hmeas
  avg_power_le := (setIntegral_power_eq_activeDomain model Pstar hFeas.nonneg).symm ▸
    hFeas.avg_power_le

/-- Zero-extension of any $CP2$-feasible policy on a measurable subdomain
$\mathcal{D}_S \subseteq \mathcal{D}(\mathbf{h})$ is feasible for $CP1$ on
$\mathcal{D}(\mathbf{h})$ (`T_W_Com_v2.tex:764-772`). -/
theorem isFeasibleCP1_indicator_of_isFeasibleCP2 {model : ContinuousFadingModel L}
    {DS : Set (Vec L)} (hDS_sub : DS ⊆ model.D) (hDS_meas : MeasurableSet DS)
    {P : Vec L → ℝ} (hP : IsFeasibleCP2 model DS P) :
    IsFeasibleCP1 model (Set.indicator DS P) where
  nonneg h _ := by
    by_cases hh : h ∈ DS <;> [exact (Set.indicator_of_mem hh P).symm ▸ hP.nonneg h hh;
      exact (Set.indicator_of_notMem hh P).symm ▸ le_rfl]
  integrable_power := (integrableOn_indicator_of_subset hDS_meas hDS_sub
    hP.integrable_power).congr_fun (fun h _ ↦ by by_cases hh : h ∈ DS <;> simp [hh])
    model.measurableSet_D
  integrable_rate := (integrableOn_indicator_of_subset hDS_meas hDS_sub
    hP.integrable_rate.pos_part).congr_fun (fun h hh ↦ by
      by_cases hDS : h ∈ DS
      · rw [Set.indicator_of_mem hDS, Set.indicator_of_mem hDS, contRatePos_def, posPart_def,
          max_mul_of_nonneg (0 : ℝ) _ (model.f_nonneg h hh), zero_mul, max_comm]
      · rw [Set.indicator_of_notMem hDS, Set.indicator_of_notMem hDS,
          contRatePos_zero_eq_zero model.one_le_norm_a_sq, zero_mul]) model.measurableSet_D
  avg_power_le := by
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero model.measurableSet_D.nullMeasurableSet hDS_sub
        (Filter.Eventually.of_forall fun h hh ↦ by rw [Set.indicator_of_notMem hh.2, zero_mul]),
      setIntegral_congr_fun hDS_meas fun h hh ↦ by rw [Set.indicator_of_mem hh]]
    exact hP.avg_power_le

private theorem isOptimalCP2_activeDomain_of_feasible_eq {model : ContinuousFadingModel L}
    {Pstar : Vec L → ℝ} (hOpt : IsOptimalCP1 model Pstar)
    (hmeas : MeasurableSet (activeDomain model.D Pstar))
    (hFeas2 : IsFeasibleCP2 model (activeDomain model.D Pstar) Pstar)
    (hEq : cp1Obj model Pstar = cp2Obj model (activeDomain model.D Pstar) Pstar) :
    IsOptimalCP2 model (activeDomain model.D Pstar) Pstar ∧
      cp1Obj model Pstar = cp2Obj model (activeDomain model.D Pstar) Pstar := by
  set DA := activeDomain model.D Pstar; have hsub : DA ⊆ model.D := activeDomain_subset _ _
  refine ⟨⟨hFeas2, fun P hP ↦ ?_⟩, hEq⟩
  have hPext := isFeasibleCP1_indicator_of_isFeasibleCP2 hsub hmeas hP
  have hle1 : cp2Obj model DA P ≤ cp1Obj model (Set.indicator DA P) := by
    rw [cp2Obj_eq, cp1Obj_eq, setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      model.measurableSet_D.nullMeasurableSet hsub (Filter.Eventually.of_forall fun h hh ↦ by
        simp [hh.2, contRatePos_zero_eq_zero model.one_le_norm_a_sq])]
    exact setIntegral_mono_on hP.integrable_rate (hPext.integrable_rate.mono_set hsub) hmeas
      fun h hh ↦ Set.indicator_of_mem hh P ▸
        mul_le_mul_of_nonneg_right (self_le_posPart _) (model.f_nonneg h hh.1)
  linarith [hOpt.2 _ hPext]

/-- Auxiliary continuous reduction of $CP1$ to $CP2$ on the optimal active domain
$\mathcal{D}_S = \mathcal{D}_A^*$ (`T_W_Com_v2.tex:764-772`), assuming pointwise non-negativity of
`contRate` on $\mathcal{D}_A^*$. -/
theorem isOptimalCP2_of_isOptimalCP1_of_nonneg {model : ContinuousFadingModel L}
    {Pstar : Vec L → ℝ} (hOpt : IsOptimalCP1 model Pstar)
    (hmeas : MeasurableSet (activeDomain model.D Pstar))
    (hrate : ∀ h ∈ activeDomain model.D Pstar, 0 ≤ contRate model.a h (Pstar h)) :
    IsOptimalCP2 model (activeDomain model.D Pstar) Pstar ∧
      cp1Obj model Pstar = cp2Obj model (activeDomain model.D Pstar) Pstar :=
  isOptimalCP2_activeDomain_of_feasible_eq hOpt hmeas
    (isFeasibleCP2_activeDomain_of_isFeasibleCP1 hOpt.1 hmeas hrate)
    (cp1Obj_eq_cp2Obj_activeDomain model Pstar hOpt.1.nonneg hmeas hrate)

end ContinuousProblemReduction

section ContinuousLemma1AndTheorem1

variable {L : ℕ}

private theorem contRate_mul_le_add_logb {a h : Vec L} (ha : a ≠ 0) {x α : ℝ}
    (hx : 0 ≤ x) (hα : 1 ≤ α) :
    contRate a h (α * x) ≤ contRate a h x + (1 / 2 : ℝ) * Real.logb 2 α := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hnum_x := symRate_num_pos h hx; have hden_x := symRate_den_pos h ha hx
  have hnum_α := symRate_num_pos h (mul_nonneg hα_pos.le hx)
  have hden_α := symRate_den_pos h ha (mul_nonneg hα_pos.le hx)
  have hratio_le : (1 + (α * x) * ‖h‖ ^ 2) / (‖a‖ ^ 2 + (α * x) * misalignment h a) ≤
      α * ((1 + x * ‖h‖ ^ 2) / (‖a‖ ^ 2 + x * misalignment h a)) := by
    rw [← mul_div_assoc]
    exact le_trans (div_le_div_of_nonneg_right (by nlinarith) hden_α.le)
      (div_le_div_of_nonneg_left (by positivity) hden_x
        (by have := mul_nonneg hx (misalignment_nonneg h a); nlinarith))
  have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (div_pos hnum_α hden_α) hratio_le
  rw [Real.logb_mul hα_pos.ne' (div_pos hnum_x hden_x).ne'] at hlog_le
  rw [contRate_eq_half_logb, contRate_eq_half_logb]; linarith

private theorem contRate_mul_gt_of_pos {a h : Vec L} (ha : 1 ≤ ‖a‖ ^ 2) {x α : ℝ}
    (hx : 0 ≤ x) (hα : 1 < α) (hrate : 0 < contRate a h x) :
    contRate a h x < contRate a h (α * x) := by
  have ha_ne : a ≠ 0 := fun h0 ↦ by simp [h0] at ha; linarith
  have hx_pos : 0 < x :=
    lt_of_le_of_ne hx fun h0 ↦ by subst h0; linarith [contRate_zero_nonpos ha h]
  have hinner_ne : ⟪h, a⟫_ℝ ≠ 0 := fun h0 ↦ by
    have hmis : misalignment h a = ‖h‖ ^ 2 * ‖a‖ ^ 2 := by rw [misalignment_def, h0]; ring
    have hratio : (1 + x * ‖h‖ ^ 2) / (‖a‖ ^ 2 + x * misalignment h a) = (‖a‖ ^ 2)⁻¹ := by
      rw [hmis, show ‖a‖ ^ 2 + x * (‖h‖ ^ 2 * ‖a‖ ^ 2) = (1 + x * ‖h‖ ^ 2) * ‖a‖ ^ 2 by ring,
        div_mul_eq_div_div, div_self (symRate_num_pos h hx).ne', one_div]
    rw [contRate_eq_half_logb, hratio] at hrate
    linarith [contRate_zero a h, contRate_zero_nonpos ha h]
  rw [contRate_def, contRate_def]
  exact rawRateSym_strictMonoOn ha_ne hinner_ne hx (mul_nonneg (by linarith) hx)
    (lt_mul_of_one_lt_left hx_pos hα)

private theorem setIntegral_pos_of_ae_pos {μ : Measure (Vec L)} {s : Set (Vec L)}
    (hs_pos : 0 < μ s) {g : Vec L → ℝ} (hg_int : IntegrableOn g s μ)
    (hg_pos : ∀ᵐ h ∂(μ.restrict s), 0 < g h) : 0 < ∫ h in s, g h ∂μ := by
  have hg_nn : 0 ≤ᵐ[μ.restrict s] g := hg_pos.mono fun _ h ↦ h.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hg_nn) fun h0 ↦ hs_pos.ne' ?_
  have hzero := (setIntegral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp h0.symm
  rw [← Measure.restrict_apply_univ (μ := μ) (s := s)]
  simpa using ae_iff.mp (hg_pos.mp (hzero.mono fun _ hEq hpos ↦ ne_of_gt hpos hEq))

private theorem measurable_contRate (a : Vec L) :
    Measurable (fun p : Vec L × ℝ ↦ contRate a p.1 p.2) :=
  let hn : Measurable (fun p : Vec L × ℝ ↦ ‖p.1‖ ^ 2) :=
    ((continuous_norm.pow 2).comp continuous_fst).measurable
  let hi : Measurable (fun p : Vec L × ℝ ↦ ⟪p.1, a⟫_ℝ ^ 2) :=
    (((continuous_id.inner continuous_const).pow 2).comp continuous_fst).measurable
  measurable_const.mul ((Real.measurable_log.comp ((measurable_const.add
    (measurable_snd.mul hn)).div (measurable_const.add (measurable_snd.mul
      ((hn.mul measurable_const).sub hi))))).div_const (Real.log 2))

private theorem exists_pos_slice_of_cp1Obj_pos {model : ContinuousFadingModel L}
    [SigmaFinite (model.μ.restrict model.D)]
    (hf_meas : AEMeasurable model.f (model.μ.restrict model.D))
    {Pstar : Vec L → ℝ} (hObj : 0 < cp1Obj model Pstar)
    {rf_m : Vec L → ℝ} (hrf_m : Measurable rf_m)
    (hrf_ae : (fun h ↦ contRatePos model.a h (Pstar h) * model.f h) =ᵐ[model.μ.restrict model.D]
      rf_m) :
    ∃ J0 : Set (Vec L), MeasurableSet J0 ∧ J0 ⊆ {h ∈ model.D | 0 < rf_m h} ∧
      0 < model.μ J0 ∧ IntegrableOn model.f J0 model.μ := by
  set ν := model.μ.restrict model.D; set f_m := hf_meas.mk model.f
  set J : Set (Vec L) := {h ∈ model.D | 0 < rf_m h}
  have hJ_meas : MeasurableSet J :=
    model.measurableSet_D.inter (measurableSet_lt measurable_const hrf_m)
  have hJ_pos : 0 < ν J := pos_iff_ne_zero.mpr fun h0 ↦ by
    have hJ_ae : ∀ᵐ h ∂ν, h ∉ J := by rw [ae_iff]; simpa using h0
    have hrf_le : ∀ᵐ h ∂ν, contRatePos model.a h (Pstar h) * model.f h ≤ 0 := by
      filter_upwards [ae_restrict_mem model.measurableSet_D, hrf_ae, hJ_ae] with h hD hEq hn
      exact hEq ▸ not_lt.mp fun hp ↦ hn ⟨hD, hp⟩
    rw [cp1Obj_eq] at hObj; linarith [integral_nonpos_of_ae hrf_le]
  let E : ℕ → Set (Vec L) := fun k ↦ J ∩ spanningSets ν k ∩ {h | f_m h ≤ (k : ℝ) + 1}
  have hJ_eq : J = ⋃ k : ℕ, E k := by
    ext h; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, E]
    refine ⟨fun hJ ↦ ?_, fun ⟨_, ⟨hJ, _⟩, _⟩ ↦ hJ⟩
    obtain ⟨k1, hk1⟩ := Set.mem_iUnion.mp (iUnion_spanningSets ν ▸ Set.mem_univ h)
    obtain ⟨k2, hk2⟩ := exists_nat_gt (f_m h)
    exact ⟨max k1 k2, ⟨hJ, spanningSets_mono (le_max_left k1 k2) hk1⟩,
      by linarith [hk2, show (k2 : ℝ) ≤ (max k1 k2 : ℕ) from Nat.cast_le.mpr (le_max_right _ _)]⟩
  obtain ⟨k, hk_pos⟩ : ∃ k : ℕ, 0 < ν (E k) := by
    by_contra hall; push Not at hall
    exact hJ_pos.ne' (hJ_eq ▸ measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.mp (hall k))
  set J0 := E k; have hJ0_sub : J0 ⊆ model.D := fun _ hh ↦ hh.1.1.1
  have hJ0_meas : MeasurableSet J0 := (hJ_meas.inter (measurableSet_spanningSets ν k)).inter
    (measurableSet_le hf_meas.measurable_mk measurable_const)
  have hJ0_mu : model.μ J0 = ν J0 := ((Measure.restrict_apply hJ0_meas).trans
    (congrArg model.μ (Set.inter_eq_left.mpr hJ0_sub))).symm
  have : IsFiniteMeasure (model.μ.restrict J0) := ⟨by
    rw [Measure.restrict_apply_univ, hJ0_mu]
    exact lt_of_le_of_lt (measure_mono fun _ hh ↦ hh.1.2) (measure_spanningSets_lt_top ν k)⟩
  refine ⟨J0, hJ0_meas, fun _ hh ↦ hh.1.1, hJ0_mu ▸ hk_pos, (integrable_const ((k : ℝ) + 1)).mono'
    (hf_meas.mono_measure (Measure.restrict_mono hJ0_sub le_rfl)).aestronglyMeasurable ?_⟩
  filter_upwards [ae_restrict_mem hJ0_meas,
    ae_restrict_of_ae_restrict_of_subset hJ0_sub hf_meas.ae_eq_mk] with h hh hEq
  rw [Real.norm_eq_abs, abs_of_nonneg (model.f_nonneg h (hJ0_sub hh)), hEq]; exact hh.2

/-- Continuous Lemma 1 on $\mathcal{D}(\mathbf{h})$ (`T_W_Com_v2.tex:814-819`): if $P^*$ is optimal
for $CP1$ with `cp1Obj model Pstar > 0` on a $\sigma$-finite measure space with a.e.-measurable
density $f$, then for $\mu$-a.e. $\mathbf{h} \in \mathcal{D}(\mathbf{h})$, $P^*(\mathbf{h}) > 0$
and $f(\mathbf{h}) > 0$ imply $g(\mathbf{h}, P^*(\mathbf{h})) > 0$. -/
theorem ae_contRate_pos_of_isOptimalCP1_on_D {model : ContinuousFadingModel L}
    [SigmaFinite (model.μ.restrict model.D)]
    (hf_meas : AEMeasurable model.f (model.μ.restrict model.D))
    {Pstar : Vec L → ℝ} (hOpt : IsOptimalCP1 model Pstar) (hObj : 0 < cp1Obj model Pstar) :
    ∀ᵐ h ∂(model.μ.restrict model.D),
      h ∈ activeDomain model.D Pstar → 0 < model.f h → 0 < contRate model.a h (Pstar h) := by
  classical
  set ν := model.μ.restrict model.D; set pf : Vec L → ℝ := fun h ↦ Pstar h * model.f h
  set rf : Vec L → ℝ := fun h ↦ contRatePos model.a h (Pstar h) * model.f h
  have hpf_am : AEMeasurable pf ν := hOpt.1.integrable_power.aemeasurable
  have hrf_am : AEMeasurable rf ν := hOpt.1.integrable_rate.aemeasurable
  set S_bad : Set (Vec L) := {h ∈ model.D | 0 < hpf_am.mk pf h ∧ hrf_am.mk rf h ≤ 0}
  have hSbad_sub : S_bad ⊆ model.D := fun _ hh ↦ hh.1
  have hSbad_meas : MeasurableSet S_bad := model.measurableSet_D.inter
    ((measurableSet_lt measurable_const hpf_am.measurable_mk).inter
      (measurableSet_le hrf_am.measurable_mk measurable_const))
  by_contra hnot
  have hSbad_pos : 0 < model.μ S_bad := pos_iff_ne_zero.mpr fun h0 ↦ hnot <| by
    have hSbad_ae : ∀ᵐ h ∂ν, h ∉ S_bad := by
      rw [ae_iff]; simp only [not_not]; change ν S_bad = 0
      rwa [Measure.restrict_apply hSbad_meas, Set.inter_eq_left.mpr hSbad_sub]
    filter_upwards [ae_restrict_mem model.measurableSet_D, hpf_am.ae_eq_mk, hrf_am.ae_eq_mk,
      hSbad_ae] with h hD hpf_eq hrf_eq hnotS hact hf_pos
    by_contra hle; push Not at hle
    exact hnotS ⟨hD, hpf_eq ▸ mul_pos hact.2 hf_pos, by
      rw [← hrf_eq]; change contRatePos model.a h (Pstar h) * model.f h ≤ 0
      rw [contRatePos_def, posPart_eq_zero_iff.mpr hle, zero_mul]⟩
  have hMbad_pos : 0 < ∫ h in S_bad, pf h ∂model.μ :=
    setIntegral_pos_of_ae_pos hSbad_pos (hOpt.1.integrable_power.mono_set hSbad_sub)
      (by
        filter_upwards [ae_restrict_mem hSbad_meas,
          ae_restrict_of_ae_restrict_of_subset hSbad_sub hpf_am.ae_eq_mk] with h hh hEq
        exact hEq.symm ▸ hh.2.1)
  obtain ⟨J0, hJ0_meas, hJ0_sub_J, hJ0_pos, hJ0_f_int⟩ :=
    exists_pos_slice_of_cp1Obj_pos hf_meas hObj hrf_am.measurable_mk hrf_am.ae_eq_mk
  have hJ0_sub : J0 ⊆ model.D := fun _ hh ↦ (hJ0_sub_J hh).1
  have hJ0_disj : Disjoint S_bad J0 :=
    Set.disjoint_left.mpr fun _ hS hJ0 ↦ not_lt_of_ge hS.2.2 (hJ0_sub_J hJ0).2
  have hJ0_ae_good : ∀ᵐ h ∂(model.μ.restrict J0),
      h ∈ J0 ∧ 0 < model.f h ∧ 0 < contRate model.a h (Pstar h) ∧ 0 < Pstar h ∧ 0 < pf h := by
    filter_upwards [ae_restrict_mem hJ0_meas,
      ae_restrict_of_ae_restrict_of_subset hJ0_sub hrf_am.ae_eq_mk] with h hh hrf_eq
    have hrf_pos : 0 < rf h := hrf_eq.symm ▸ (hJ0_sub_J hh).2; have hD := hJ0_sub hh
    have hf_pos := pos_of_mul_pos_right hrf_pos (contRatePos_nonneg model.a h (Pstar h))
    have hcr_pos : 0 < contRate model.a h (Pstar h) :=
      posPart_pos_iff.mp (pos_of_mul_pos_left hrf_pos (model.f_nonneg h hD))
    have hP_pos : 0 < Pstar h := lt_of_le_of_ne (hOpt.1.nonneg h hD) fun h0 ↦ by
      rw [← h0] at hcr_pos; linarith [contRate_zero_nonpos model.one_le_norm_a_sq h]
    exact ⟨hh, hf_pos, hcr_pos, hP_pos, mul_pos hP_pos hf_pos⟩
  have hMJ_pos : 0 < ∫ h in J0, pf h ∂model.μ := setIntegral_pos_of_ae_pos hJ0_pos
    (hOpt.1.integrable_power.mono_set hJ0_sub) (hJ0_ae_good.mono fun _ h ↦ h.2.2.2.2)
  set M_bad := ∫ h in S_bad, pf h ∂model.μ; set M_J := ∫ h in J0, pf h ∂model.μ
  set δ := M_bad / M_J; set α := 1 + δ
  have hα_gt : 1 < α := by linarith [div_pos hMbad_pos hMJ_pos]
  let P' : Vec L → ℝ := fun h ↦ if h ∈ S_bad then 0 else if h ∈ J0 then α * Pstar h else Pstar h
  have hP'_pow_eq : ∀ h, P' h * model.f h =
      (pf h - Set.indicator S_bad pf h) + Set.indicator J0 (fun h ↦ δ * pf h) h := fun h ↦ by
    by_cases hS : h ∈ S_bad
    · simp [P', pf, hS, Set.disjoint_left.mp hJ0_disj hS]
    · by_cases hJ : h ∈ J0 <;> simp [P', pf, α, hS, hJ]; ring
  have hIndS := integrableOn_indicator_of_subset hSbad_meas hSbad_sub
    (hOpt.1.integrable_power.mono_set hSbad_sub)
  have hIndJ := integrableOn_indicator_of_subset hJ0_meas hJ0_sub
    ((hOpt.1.integrable_power.mono_set hJ0_sub).const_mul δ)
  have hP'_pow_int : IntegrableOn (fun h ↦ P' h * model.f h) model.D model.μ :=
    ((hOpt.1.integrable_power.sub hIndS).add hIndJ).congr_fun
      (fun h _ ↦ (hP'_pow_eq h).symm) model.measurableSet_D
  have hP'_pow_le : (∫ h in model.D, P' h * model.f h ∂model.μ) ≤ model.Pbar := by
    have hSub : IntegrableOn (fun h ↦ pf h - Set.indicator S_bad pf h) model.D model.μ :=
      hOpt.1.integrable_power.sub hIndS
    have hPf : IntegrableOn pf model.D model.μ := hOpt.1.integrable_power
    rw [setIntegral_congr_fun model.measurableSet_D fun h _ ↦ hP'_pow_eq h,
      integral_add hSub hIndJ, integral_sub hPf hIndS, setIntegral_indicator hSbad_meas,
      Set.inter_eq_right.mpr hSbad_sub, setIntegral_indicator hJ0_meas,
      Set.inter_eq_right.mpr hJ0_sub, integral_const_mul, div_mul_cancel₀ M_bad hMJ_pos.ne']
    linarith [hOpt.1.avg_power_le]
  have hJ0_rate'_int :
      IntegrableOn (fun h ↦ contRatePos model.a h (α * Pstar h) * model.f h) J0 model.μ := by
    have hle_J0 : model.μ.restrict J0 ≤ ν := Measure.restrict_mono hJ0_sub le_rfl
    have hP_am : AEMeasurable Pstar (model.μ.restrict J0) :=
      ((hpf_am.mono_measure hle_J0).div (hf_meas.mono_measure hle_J0)).congr
        (hJ0_ae_good.mono fun h hh ↦ mul_div_cancel_right₀ (Pstar h) hh.2.1.ne')
    refine ((hOpt.1.integrable_rate.mono_set hJ0_sub).add (hJ0_f_int.const_mul
      ((1 / 2 : ℝ) * Real.logb 2 α))).mono'
      (((measurable_const.max measurable_id).comp_aemeasurable ((measurable_contRate
        model.a).comp_aemeasurable (aemeasurable_id.prodMk (hP_am.const_mul α)))).mul
        (hf_meas.mono_measure hle_J0)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hJ0_meas] with h hh
    have hf_nn := model.f_nonneg h (hJ0_sub hh)
    have hcr := contRate_mul_le_add_logb (h := h) model.a_ne_zero (hOpt.1.nonneg h (hJ0_sub hh))
      hα_gt.le
    have hcp : contRatePos model.a h (α * Pstar h) ≤
        contRatePos model.a h (Pstar h) + (1 / 2 : ℝ) * Real.logb 2 α := by
      rw [contRatePos_def (x := α * Pstar h), contRatePos_def (x := Pstar h), posPart_def]
      exact max_le (add_nonneg (posPart_nonneg _) (mul_nonneg (by norm_num)
        (Real.logb_nonneg (b := 2) (by norm_num) hα_gt.le))) (by
        linarith [self_le_posPart (contRate model.a h (Pstar h))])
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (contRatePos_nonneg _ _ _) hf_nn)]
    have := mul_le_mul_of_nonneg_right hcp hf_nn; simp only [Pi.add_apply]; linarith
  have hP'_rate_int :
      IntegrableOn (fun h ↦ contRatePos model.a h (P' h) * model.f h) model.D model.μ :=
    ((integrableOn_indicator_of_subset (model.measurableSet_D.diff (hSbad_meas.union hJ0_meas))
        Set.sdiff_subset (hOpt.1.integrable_rate.mono_set Set.sdiff_subset)).add
      (integrableOn_indicator_of_subset hJ0_meas hJ0_sub hJ0_rate'_int)).congr_fun
      (fun h hD ↦ by
        by_cases hS : h ∈ S_bad
        · simp [P', hS, Set.disjoint_left.mp hJ0_disj hS, show h ∉ model.D \ (S_bad ∪ J0) from
            fun m ↦ m.2 (.inl hS), contRatePos_zero_eq_zero model.one_le_norm_a_sq]
        · by_cases hJ : h ∈ J0 <;> simp [P', hS, hJ, hD]) model.measurableSet_D
  have hFeas' : IsFeasibleCP1 model P' := ⟨fun h hD ↦ (by
    dsimp [P']; split_ifs
    exacts [le_rfl, mul_nonneg (by linarith) (hOpt.1.nonneg h hD), hOpt.1.nonneg h hD]),
    hP'_pow_int, hP'_rate_int, hP'_pow_le⟩
  set rf' : Vec L → ℝ := fun h ↦ contRatePos model.a h (P' h) * model.f h
  have hdiff_zero : ∀ᵐ h ∂(model.μ.restrict (model.D \ J0)), rf' h - rf h = 0 := by
    filter_upwards [ae_restrict_mem (model.measurableSet_D.diff hJ0_meas),
      ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hrf_am.ae_eq_mk] with h ⟨hD, hnotJ⟩ hEq
    by_cases hS : h ∈ S_bad
    · have hrf0 : rf h = 0 := le_antisymm (hEq.symm ▸ hS.2.2)
        (mul_nonneg (contRatePos_nonneg _ _ _) (model.f_nonneg h hD))
      simp [rf', P', hS, contRatePos_zero_eq_zero model.one_le_norm_a_sq, hrf0]
    · simp [rf', rf, P', hS, hnotJ]
  have hdiff_J0_pos : ∀ᵐ h ∂(model.μ.restrict J0), 0 < rf' h - rf h := by
    filter_upwards [hJ0_ae_good] with h ⟨hJ0, hf_pos, hcr_pos, hP_pos, _⟩
    have hlt := contRate_mul_gt_of_pos model.one_le_norm_a_sq hP_pos.le hα_gt hcr_pos
    have hnotS : h ∉ S_bad := fun hS ↦ Set.disjoint_left.mp hJ0_disj hS hJ0
    dsimp only [rf, rf']; simp only [P', hnotS, hJ0, ↓reduceIte, contRatePos_def]
    rw [posPart_eq_self_iff.mpr (by linarith), posPart_eq_self_iff.mpr hcr_pos.le]
    linarith [mul_lt_mul_of_pos_right hlt hf_pos]
  have hstrict : 0 < cp1Obj model P' - cp1Obj model Pstar := by
    rw [cp1Obj_eq, cp1Obj_eq, ← integral_sub hP'_rate_int hOpt.1.integrable_rate,
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero model.measurableSet_D.nullMeasurableSet hJ0_sub
        ((ae_restrict_iff' (model.measurableSet_D.diff hJ0_meas)).mp hdiff_zero)]
    exact setIntegral_pos_of_ae_pos hJ0_pos
      ((hP'_rate_int.sub hOpt.1.integrable_rate).mono_set hJ0_sub) hdiff_J0_pos
  linarith [hOpt.2 P' hFeas']

/-- Measure-theoretic Continuous Lemma 1 (`T_W_Com_v2.tex:814-819`): for $\mu$-a.e.
$\mathbf{h} \in \mathcal{D}_A^*$ of an optimal $CP1$ policy with positive objective,
$f(\mathbf{h}) > 0 \implies g(\mathbf{h}, P^*(\mathbf{h})) > 0$. -/
theorem ae_contRate_pos_of_isOptimalCP1 {model : ContinuousFadingModel L}
    [SigmaFinite (model.μ.restrict model.D)]
    (hf_meas : AEMeasurable model.f (model.μ.restrict model.D))
    {Pstar : Vec L → ℝ} (hOpt : IsOptimalCP1 model Pstar)
    (hmeas : MeasurableSet (activeDomain model.D Pstar)) (hObj : 0 < cp1Obj model Pstar) :
    ∀ᵐ h ∂(model.μ.restrict (activeDomain model.D Pstar)),
      0 < model.f h → 0 < contRate model.a h (Pstar h) := by
  filter_upwards [ae_restrict_mem hmeas,
    ae_restrict_of_ae_restrict_of_subset (activeDomain_subset model.D Pstar)
      (ae_contRate_pos_of_isOptimalCP1_on_D hf_meas hOpt hObj)] with h hh hpos
  exact hpos hh

/-- Exact continuous reduction of $CP1$ to $CP2$ on the optimal active domain
$\mathcal{D}_S = \mathcal{D}_A^*$ (`T_W_Com_v2.tex:764-772`), derived directly from Continuous
Lemma 1 (`ae_contRate_pos_of_isOptimalCP1`) without pointwise rate assumptions. -/
theorem isOptimalCP2_of_isOptimalCP1 {model : ContinuousFadingModel L}
    [SigmaFinite (model.μ.restrict model.D)]
    (hf_meas : AEMeasurable model.f (model.μ.restrict model.D))
    {Pstar : Vec L → ℝ} (hOpt : IsOptimalCP1 model Pstar)
    (hmeas : MeasurableSet (activeDomain model.D Pstar)) (hObj : 0 < cp1Obj model Pstar) :
    IsOptimalCP2 model (activeDomain model.D Pstar) Pstar ∧
      cp1Obj model Pstar = cp2Obj model (activeDomain model.D Pstar) Pstar := by
  set DA := activeDomain model.D Pstar
  have hsub : DA ⊆ model.D := activeDomain_subset model.D Pstar
  have hae_eq : (fun h ↦ contRatePos model.a h (Pstar h) * model.f h) =ᵐ[model.μ.restrict DA]
      fun h ↦ contRate model.a h (Pstar h) * model.f h := by
    filter_upwards [ae_restrict_mem hmeas,
      ae_contRate_pos_of_isOptimalCP1 hf_meas hOpt hmeas hObj] with h hh hpos
    rcases (model.f_nonneg h hh.1).eq_or_lt with hf0 | hf_pos
    · simp [← hf0]
    · rw [contRatePos_def, posPart_eq_self_iff.mpr (hpos hf_pos).le]
  refine isOptimalCP2_activeDomain_of_feasible_eq hOpt hmeas
    ⟨fun h hh ↦ hOpt.1.nonneg h hh.1, hOpt.1.integrable_power.mono_set hsub,
      (hOpt.1.integrable_rate.mono_set hsub).congr hae_eq,
      (setIntegral_power_eq_activeDomain model Pstar hOpt.1.nonneg).symm ▸
        hOpt.1.avg_power_le⟩ ?_
  rw [cp1Obj_eq, cp2Obj_eq, setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    model.measurableSet_D.nullMeasurableSet hsub (Filter.Eventually.of_forall fun h hh ↦ by
      rw [eq_zero_of_mem_diff_activeDomain hOpt.1.nonneg hh,
        contRatePos_zero_eq_zero model.one_le_norm_a_sq, zero_mul])]
  exact integral_congr_ae hae_eq

/-- For any $\mathbf{h} \in \mathcal{D}_B$ and $x \ge 0$, $g(\mathbf{h}, x) \le 0$
(`T_W_Com_v2.tex:814-815`). -/
theorem contRate_nonpos_of_mem_badDomain {model : ContinuousFadingModel L} {h : Vec L}
    (hh : h ∈ badDomain model) {x : ℝ} (hx : 0 ≤ x) : contRate model.a h x ≤ 0 := by
  have hden := symRate_den_pos h model.a_ne_zero hx
  have hle : 1 + x * ‖h‖ ^ 2 ≤ ‖model.a‖ ^ 2 + x * misalignment h model.a := by
    have := model.one_le_norm_a_sq; have := hh.2; nlinarith
  rw [contRate_eq_half_logb]; linarith [Real.logb_nonpos (by norm_num : (1 : ℝ) < 2)
    (div_pos (symRate_num_pos h hx) hden).le ((div_le_one hden).mpr hle)]

/-- When $\|\mathbf{a}\|^2 > 1$, every $\mathbf{h} \in \mathcal{D}_B$ has $g(\mathbf{h}, x) < 0$
for all $x \ge 0$. -/
theorem contRate_neg_of_mem_badDomain {model : ContinuousFadingModel L}
    (ha_gt : 1 < ‖model.a‖ ^ 2) {h : Vec L} (hh : h ∈ badDomain model) {x : ℝ} (hx : 0 ≤ x) :
    contRate model.a h x < 0 := by
  have hden := symRate_den_pos h model.a_ne_zero hx
  have hlt : 1 + x * ‖h‖ ^ 2 < ‖model.a‖ ^ 2 + x * misalignment h model.a := by
    have := hh.2; nlinarith
  rw [contRate_eq_half_logb]; linarith [Real.logb_neg (by norm_num : (1 : ℝ) < 2)
    (div_pos (symRate_num_pos h hx) hden) ((div_lt_one hden).mpr hlt)]

theorem contRatePos_eq_zero_of_mem_badDomain {model : ContinuousFadingModel L} {h : Vec L}
    (hh : h ∈ badDomain model) {x : ℝ} (hx : 0 ≤ x) : contRatePos model.a h x = 0 :=
  contRatePos_def _ _ _ ▸ posPart_eq_zero_iff.mpr (contRate_nonpos_of_mem_badDomain hh hx)

theorem mem_goodDomain_of_contRate_pos {model : ContinuousFadingModel L} {h : Vec L}
    (hD : h ∈ model.D) {x : ℝ} (hx : 0 ≤ x) (hrate : 0 < contRate model.a h x) :
    h ∈ goodDomain model :=
  ⟨hD, by by_contra hnot; linarith [contRate_nonpos_of_mem_badDomain (⟨hD, not_lt.mp hnot⟩ :
    h ∈ badDomain model) hx]⟩

/-- Measure-theoretic Continuous Theorem 1 (`T_W_Com_v2.tex:814-815`): for $\mu$-a.e.
$\mathbf{h} \in \mathcal{D}_A^*$ of an optimal $CP1$ policy with positive objective,
$f(\mathbf{h}) > 0 \implies \mathbf{h} \in \mathcal{D}_G \land \mathbf{h} \notin \mathcal{D}_B$. -/
theorem ae_mem_goodDomain_of_isOptimalCP1 {model : ContinuousFadingModel L}
    [SigmaFinite (model.μ.restrict model.D)]
    (hf_meas : AEMeasurable model.f (model.μ.restrict model.D))
    {Pstar : Vec L → ℝ} (hOpt : IsOptimalCP1 model Pstar)
    (hmeas : MeasurableSet (activeDomain model.D Pstar)) (hObj : 0 < cp1Obj model Pstar) :
    ∀ᵐ h ∂(model.μ.restrict (activeDomain model.D Pstar)),
      0 < model.f h → h ∈ goodDomain model ∧ h ∉ badDomain model := by
  filter_upwards [ae_restrict_mem hmeas,
    ae_contRate_pos_of_isOptimalCP1 hf_meas hOpt hmeas hObj] with h hact hpos hf_pos
  have hgood := mem_goodDomain_of_contRate_pos hact.1 (hOpt.1.nonneg h hact.1) (hpos hf_pos)
  exact ⟨hgood, Set.disjoint_left.mp (disjoint_goodDomain_badDomain model) hgood⟩

/-- Measure-theoretic Continuous Theorem 1 (`T_W_Com_v2.tex:814-815`): for $\mu$-a.e.
$\mathbf{h} \in \mathcal{D}_A^*$, $f(\mathbf{h}) > 0 \implies \mathbf{h} \notin \mathcal{D}_B$. -/
theorem ae_notMem_badDomain_of_isOptimalCP1 {model : ContinuousFadingModel L}
    [SigmaFinite (model.μ.restrict model.D)]
    (hf_meas : AEMeasurable model.f (model.μ.restrict model.D))
    {Pstar : Vec L → ℝ} (hOpt : IsOptimalCP1 model Pstar)
    (hmeas : MeasurableSet (activeDomain model.D Pstar)) (hObj : 0 < cp1Obj model Pstar) :
    ∀ᵐ h ∂(model.μ.restrict (activeDomain model.D Pstar)), 0 < model.f h → h ∉ badDomain model :=
  (ae_mem_goodDomain_of_isOptimalCP1 hf_meas hOpt hmeas hObj).mono fun _ h hf ↦ (h hf).2

private theorem continuousOn_contRate_comp {a : Vec L} (ha : a ≠ 0) {U : Set (Vec L)}
    {P : Vec L → ℝ} (hP_cont : ContinuousOn P U) (hP_nn : ∀ h ∈ U, 0 ≤ P h) :
    ContinuousOn (fun h ↦ contRate a h (P h)) U := by
  have hn : ContinuousOn (fun h : Vec L ↦ ‖h‖ ^ 2) U := (continuous_norm.pow 2).continuousOn
  have hm : ContinuousOn (fun h : Vec L ↦ misalignment h a) U :=
    (hn.mul continuousOn_const).sub ((continuous_id.inner continuous_const).pow 2).continuousOn
  have hq : ContinuousOn (fun h ↦ (1 + P h * ‖h‖ ^ 2) / (‖a‖ ^ 2 + P h * misalignment h a)) U :=
    (continuousOn_const.add (hP_cont.mul hn)).div (continuousOn_const.add (hP_cont.mul hm))
      fun h hh ↦ (symRate_den_pos h ha (hP_nn h hh)).ne'
  exact continuousOn_const.mul ((hq.log fun h hh ↦
    (div_pos (symRate_num_pos h (hP_nn h hh)) (symRate_den_pos h ha (hP_nn h hh))).ne').div_const _)

/-- Pointwise Continuous Lemma 1 on an open set (`T_W_Com_v2.tex:814-819`): if $P^*$ is optimal for
$CP1$ with positive objective and continuous on an open set $U \subseteq \mathcal{D}(\mathbf{h})$
where $f > 0$ under an open-positive $\sigma$-finite measure $\mu$, then every active point
$\mathbf{h} \in U$ satisfies $g(\mathbf{h}, P^*(\mathbf{h})) \ge 0$. -/
theorem contRate_nonneg_on_open_of_isOptimalCP1 {model : ContinuousFadingModel L}
    [SigmaFinite (model.μ.restrict model.D)] [Measure.IsOpenPosMeasure model.μ]
    (hf_meas : AEMeasurable model.f (model.μ.restrict model.D))
    {Pstar : Vec L → ℝ} (hOpt : IsOptimalCP1 model Pstar) (hObj : 0 < cp1Obj model Pstar)
    {U : Set (Vec L)} (hU_open : IsOpen U) (hU_sub : U ⊆ model.D)
    (hP_cont : ContinuousOn Pstar U) (hf_pos : ∀ h ∈ U, 0 < model.f h) :
    ∀ h ∈ U, 0 < Pstar h → 0 ≤ contRate model.a h (Pstar h) := by
  intro h0 hh0 hP0; by_contra hneg; push Not at hneg
  have hrate_cont := continuousOn_contRate_comp model.a_ne_zero hP_cont
    fun h hh ↦ hOpt.1.nonneg h (hU_sub hh)
  set V : Set (Vec L) := U ∩ {h | 0 < Pstar h} ∩ {h | contRate model.a h (Pstar h) < 0}
  have hV_sub : V ⊆ U := fun _ hh ↦ hh.1.1
  have hV_open : IsOpen V := by
    rw [show V = (U ∩ Pstar ⁻¹' Ioi 0) ∩ (U ∩ (fun h ↦ contRate model.a h (Pstar h)) ⁻¹' Iio 0)
      from by ext h; simp [V, and_left_comm, and_comm]]
    exact (hP_cont.isOpen_inter_preimage hU_open isOpen_Ioi).inter
      (hrate_cont.isOpen_inter_preimage hU_open isOpen_Iio)
  have hfalse : ∀ᵐ h ∂(model.μ.restrict V), False := by
    filter_upwards [ae_restrict_mem hV_open.measurableSet,
      ae_restrict_of_ae_restrict_of_subset (hV_sub.trans hU_sub)
        (ae_contRate_pos_of_isOptimalCP1_on_D hf_meas hOpt hObj)] with h hh hpos
    exact not_lt_of_gt (hpos ⟨hU_sub (hV_sub hh), hh.1.2⟩ (hf_pos h (hV_sub hh))) hh.2
  exact (hV_open.measure_pos model.μ ⟨h0, ⟨hh0, hP0⟩, hneg⟩).ne'
    (by simpa [Measure.restrict_apply_univ] using ae_iff.mp hfalse)

/-- Pointwise Continuous Theorem 1 on an open set (`T_W_Com_v2.tex:814-815`): when
$\|\mathbf{a}\|^2 > 1$, under the hypotheses of `contRate_nonneg_on_open_of_isOptimalCP1`, every
active point $\mathbf{h} \in U$ lies in $\mathcal{D}_G$ (and outside $\mathcal{D}_B$). -/
theorem mem_goodDomain_on_open_of_isOptimalCP1 {model : ContinuousFadingModel L}
    [SigmaFinite (model.μ.restrict model.D)] [Measure.IsOpenPosMeasure model.μ]
    (ha_gt : 1 < ‖model.a‖ ^ 2) (hf_meas : AEMeasurable model.f (model.μ.restrict model.D))
    {Pstar : Vec L → ℝ} (hOpt : IsOptimalCP1 model Pstar) (hObj : 0 < cp1Obj model Pstar)
    {U : Set (Vec L)} (hU_open : IsOpen U) (hU_sub : U ⊆ model.D)
    (hP_cont : ContinuousOn Pstar U) (hf_pos : ∀ h ∈ U, 0 < model.f h) :
    ∀ h ∈ U, 0 < Pstar h → h ∈ goodDomain model ∧ h ∉ badDomain model := fun h hh hP_pos ↦ by
  have := contRate_nonneg_on_open_of_isOptimalCP1 hf_meas hOpt hObj hU_open hU_sub hP_cont hf_pos h
    hh hP_pos
  have hgood : h ∈ goodDomain model := ⟨hU_sub hh, by
    by_contra hnot; linarith [contRate_neg_of_mem_badDomain ha_gt
      (⟨hU_sub hh, not_lt.mp hnot⟩ : h ∈ badDomain model) hP_pos.le]⟩
  exact ⟨hgood, Set.disjoint_left.mp (disjoint_goodDomain_badDomain model) hgood⟩

/-- If every active state achieves strictly positive rate, then
$\mathcal{D}_A^* \cap \mathcal{D}_B = \emptyset$ (`T_W_Com_v2.tex:814-815`). -/
theorem disjoint_activeDomain_badDomain_of_pos_rate {model : ContinuousFadingModel L}
    {Pstar : Vec L → ℝ} (hnonneg : ∀ h ∈ model.D, 0 ≤ Pstar h)
    (hpos : ∀ h ∈ activeDomain model.D Pstar, 0 < contRate model.a h (Pstar h)) :
    Disjoint (activeDomain model.D Pstar) (badDomain model) :=
  Set.disjoint_left.mpr fun h hact hbad ↦ by
    linarith [hpos h hact, contRate_nonpos_of_mem_badDomain hbad (hnonneg h hact.1)]

/-- If every active state achieves strictly positive rate, then
$\mathcal{D}_A^* \subseteq \mathcal{D}_G$ (`T_W_Com_v2.tex:814-815`). -/
theorem activeDomain_subset_goodDomain_of_pos_rate {model : ContinuousFadingModel L}
    {Pstar : Vec L → ℝ} (hnonneg : ∀ h ∈ model.D, 0 ≤ Pstar h)
    (hpos : ∀ h ∈ activeDomain model.D Pstar, 0 < contRate model.a h (Pstar h)) :
    activeDomain model.D Pstar ⊆ goodDomain model :=
  fun h hact ↦ mem_goodDomain_of_contRate_pos hact.1 (hnonneg h hact.1) (hpos h hact)

end ContinuousLemma1AndTheorem1

section ContinuousKKTSolutionAndAlgorithm2

variable {L : ℕ}

/-- Continuous KKT power allocation $P(\mathbf{h}, \mu) = (P^{\mathrm{KKT}}(\mathbf{h},
\mathbf{a}, \mu))^+$ (Equation (31), `T_W_Com_v2.tex:775-781`). -/
noncomputable def contPKKT (a h : Vec L) (mu : ℝ) : ℝ := posPart (pKKT h a mu)

theorem contPKKT_def (a h : Vec L) (mu : ℝ) : contPKKT a h mu = posPart (pKKT h a mu) := by rfl

@[simp]
theorem contPKKT_nonneg (a h : Vec L) (mu : ℝ) : 0 ≤ contPKKT a h mu := by
  rw [contPKKT_def]; exact posPart_nonneg _

/-- Collinear branch of Equation (31) (`\label{eq_p_star_ct}`, `T_W_Com_v2.tex:777`). -/
theorem contPKKT_collinear {a h : Vec L} (hcol : AreCollinear h a) (mu : ℝ) :
    contPKKT a h mu = posPart (1 / mu - 1 / ‖h‖ ^ 2) := by rw [contPKKT_def, pKKT_collinear hcol]

/-- Non-collinear branch of Equation (31) (`\label{eq_p_star_ct}`, `T_W_Com_v2.tex:778`). -/
theorem contPKKT_not_collinear {a h : Vec L} (hnotcol : ¬AreCollinear h a) (mu : ℝ) :
    contPKKT a h mu =
      posPart ((-kktB h a + √((kktB h a) ^ 2 - 4 * kktD h a * kktC h a mu)) / (2 * kktD h a)) := by
  rw [contPKKT_def, pKKT_not_collinear hnotcol]

theorem contPKKT_antitone {a h : Vec L} (ha : a ≠ 0) {mu1 mu2 : ℝ} (hmu1 : 0 < mu1)
    (hle : mu1 ≤ mu2) : contPKKT a h mu2 ≤ contPKKT a h mu1 :=
  contPKKT_def a h mu2 ▸ contPKKT_def a h mu1 ▸ posPart_mono (pKKT_antitone ha hmu1 hle)

private theorem contPKKT_kkt_mul_sub_le {model : ContinuousFadingModel L} {DS : Set (Vec L)}
    (hDS_sub : DS ⊆ model.D) (hDS_ne : ∀ h ∈ DS, h ≠ 0) {muStar : ℝ} (hmu : 0 < muStar)
    {P : Vec L → ℝ} (hP_nn : ∀ h ∈ DS, 0 ≤ P h) {h : Vec L} (hh : h ∈ DS) :
    contRate model.a h (P h) * model.f h -
        contRate model.a h (contPKKT model.a h muStar) * model.f h ≤
      (muStar / (2 * Real.log 2)) * (P h * model.f h - contPKKT model.a h muStar * model.f h) := by
  have := mul_le_mul_of_nonneg_right (rawRateSym_sub_posPart_pKKT_le model.a_ne_zero (hDS_ne h hh)
    hmu (hP_nn h hh)) (model.f_nonneg h (hDS_sub hh))
  rw [contRate_def, contRate_def, contPKKT_def]; linarith

/-- Global optimality of the continuous KKT solution $P^\star(\mathbf{h}) = P(\mathbf{h}, \mu^*)$
for $CP2$ (Equations (31)–(33), `T_W_Com_v2.tex:774-789`). -/
theorem isOptimalCP2_contPKKT (model : ContinuousFadingModel L)
    (DS : Set (Vec L)) (hDS_meas : MeasurableSet DS) (hDS_sub : DS ⊆ model.D)
    (hDS_ne : ∀ h ∈ DS, h ≠ 0) {muStar : ℝ} (hmu : 0 < muStar)
    (hint_pow : IntegrableOn (fun h ↦ contPKKT model.a h muStar * model.f h) DS model.μ)
    (hint_rate : IntegrableOn
      (fun h ↦ contRate model.a h (contPKKT model.a h muStar) * model.f h) DS model.μ)
    (hpow_eq : (∫ h in DS, contPKKT model.a h muStar * model.f h ∂model.μ) = model.Pbar) :
    IsOptimalCP2 model DS (fun h ↦ contPKKT model.a h muStar) := by
  set Pstar : Vec L → ℝ := fun h ↦ contPKKT model.a h muStar
  refine ⟨⟨fun _ _ ↦ contPKKT_nonneg _ _ _, hint_pow, hint_rate, hpow_eq.le⟩, fun P hP ↦ ?_⟩
  set c := muStar / (2 * Real.log 2)
  have hc_nn : 0 ≤ c := div_nonneg hmu.le (mul_pos (by norm_num) (Real.log_pos (by norm_num))).le
  have hint_le : (∫ h in DS, (contRate model.a h (P h) * model.f h -
      contRate model.a h (Pstar h) * model.f h) ∂model.μ) ≤
      ∫ h in DS, c * (P h * model.f h - Pstar h * model.f h) ∂model.μ :=
    setIntegral_mono_on (hP.integrable_rate.sub hint_rate)
      ((hP.integrable_power.sub hint_pow).const_mul c) hDS_meas
      fun h hh ↦ contPKKT_kkt_mul_sub_le hDS_sub hDS_ne hmu hP.nonneg hh
  rw [integral_sub hP.integrable_rate hint_rate, integral_const_mul,
    integral_sub hP.integrable_power hint_pow, hpow_eq] at hint_le
  have := mul_nonpos_of_nonneg_of_nonpos hc_nn (sub_nonpos.mpr hP.avg_power_le)
  rw [cp2Obj_eq, cp2Obj_eq]; linarith

/-- Uniqueness of the continuous KKT solution for $CP2$ (`T_W_Com_v2.tex:782-788`): any optimal
policy $P^*$ of $CP2$ on $\mathcal{D}_S$ agrees $\mu$-a.e. with $P(\mathbf{h}, \mu^*)$ where
$f(\mathbf{h}) > 0$. -/
theorem eq_contPKKT_ae_of_isOptimalCP2 (model : ContinuousFadingModel L)
    (DS : Set (Vec L)) (hDS_meas : MeasurableSet DS) (hDS_sub : DS ⊆ model.D)
    (hDS_ne : ∀ h ∈ DS, h ≠ 0) {muStar : ℝ} (hmu : 0 < muStar)
    (hint_pow : IntegrableOn (fun h ↦ contPKKT model.a h muStar * model.f h) DS model.μ)
    (hint_rate : IntegrableOn
      (fun h ↦ contRate model.a h (contPKKT model.a h muStar) * model.f h) DS model.μ)
    (hpow_eq : (∫ h in DS, contPKKT model.a h muStar * model.f h ∂model.μ) = model.Pbar)
    {Pstar : Vec L → ℝ} (hOpt : IsOptimalCP2 model DS Pstar) :
    ∀ᵐ h ∂(model.μ.restrict DS), 0 < model.f h → Pstar h = contPKKT model.a h muStar := by
  set Pkkt : Vec L → ℝ := fun h ↦ contPKKT model.a h muStar; set c := muStar / (2 * Real.log 2)
  have hc_nn : 0 ≤ c := div_nonneg hmu.le (mul_pos (by norm_num) (Real.log_pos (by norm_num))).le
  have hobj_ge := hOpt.2 Pkkt ⟨fun _ _ ↦ contPKKT_nonneg _ _ _, hint_pow, hint_rate, hpow_eq.le⟩
  set fPow : Vec L → ℝ := fun h ↦ c * (Pstar h * model.f h - Pkkt h * model.f h)
  set fRate : Vec L → ℝ :=
    fun h ↦ contRate model.a h (Pstar h) * model.f h - contRate model.a h (Pkkt h) * model.f h
  have hfP : IntegrableOn fPow DS model.μ := (hOpt.1.integrable_power.sub hint_pow).const_mul c
  have hfR : IntegrableOn fRate DS model.μ := hOpt.1.integrable_rate.sub hint_rate
  set gap : Vec L → ℝ := fun h ↦ fPow h - fRate h
  have hgap_ae_nn : 0 ≤ᵐ[model.μ.restrict DS] gap := (ae_restrict_mem hDS_meas).mono
    fun h hh ↦ sub_nonneg.mpr (contPKKT_kkt_mul_sub_le hDS_sub hDS_ne hmu hOpt.1.nonneg hh)
  have hgap_le : (∫ h in DS, (fPow h - fRate h) ∂model.μ) ≤ 0 := by
    rw [integral_sub hfP hfR, show (∫ h in DS, fPow h ∂model.μ) = c * ((∫ h in DS,
        Pstar h * model.f h ∂model.μ) - model.Pbar) by dsimp only [fPow]; rw [integral_const_mul,
          integral_sub hOpt.1.integrable_power hint_pow, hpow_eq],
      show (∫ h in DS, fRate h ∂model.μ) = cp2Obj model DS Pstar - cp2Obj model DS Pkkt by
        dsimp only [fRate]
        rw [cp2Obj_eq, cp2Obj_eq, integral_sub hOpt.1.integrable_rate hint_rate]]
    linarith [mul_nonpos_of_nonneg_of_nonpos hc_nn (sub_nonpos.mpr hOpt.1.avg_power_le)]
  have hgap_zero : gap =ᵐ[model.μ.restrict DS] 0 := (setIntegral_eq_zero_iff_of_nonneg_ae
    hgap_ae_nn (hfP.sub hfR)).mp (le_antisymm hgap_le (integral_nonneg_of_ae hgap_ae_nn))
  filter_upwards [ae_restrict_mem hDS_meas, hgap_zero] with h hh hgap0 hf_pos
  by_contra hne
  have := mul_lt_mul_of_pos_right (rawRateSym_sub_posPart_pKKT_lt model.a_ne_zero (hDS_ne h hh)
    hmu (hOpt.1.nonneg h hh) (by rwa [← contPKKT_def model.a h muStar])) hf_pos
  dsimp only [gap, fPow, fRate, Pkkt] at hgap0
  rw [Pi.zero_apply] at hgap0; rw [contRate_def, contRate_def, contPKKT_def] at *; linarith

/-- Total continuous KKT power $q(\mu) = \int_{\mathcal{D}_S} P(\mathbf{h}, \mu) f(\mathbf{h})
\, d\mathbf{h}$ in Line 1 of Algorithm 2 (`\label{algo_optimal_simple_c}`,
`T_W_Com_v2.tex:798`). -/
noncomputable def contKKTTotalPower (model : ContinuousFadingModel L) (DS : Set (Vec L))
    (mu : ℝ) : ℝ := ∫ h in DS, contPKKT model.a h mu * model.f h ∂model.μ

theorem contKKTTotalPower_def (model : ContinuousFadingModel L) (DS : Set (Vec L)) (mu : ℝ) :
    contKKTTotalPower model DS mu =
      ∫ h in DS, contPKKT model.a h mu * model.f h ∂model.μ := by rfl

theorem contKKTTotalPower_nonneg (model : ContinuousFadingModel L) (DS : Set (Vec L))
    (hDS_meas : MeasurableSet DS) (hDS_sub : DS ⊆ model.D) (mu : ℝ) :
    0 ≤ contKKTTotalPower model DS mu :=
  contKKTTotalPower_def model DS mu ▸ setIntegral_nonneg hDS_meas fun h hh ↦
    mul_nonneg (contPKKT_nonneg model.a h mu) (model.f_nonneg h (hDS_sub hh))

/-- Antitonicity of $q(\mu)$ in $\mu > 0$ (`T_W_Com_v2.tex:798-809`). -/
theorem contKKTTotalPower_antitone (model : ContinuousFadingModel L) (DS : Set (Vec L))
    (hDS_meas : MeasurableSet DS) (hDS_sub : DS ⊆ model.D) {mu1 mu2 : ℝ}
    (hmu1 : 0 < mu1) (hle : mu1 ≤ mu2)
    (hint1 : IntegrableOn (fun h ↦ contPKKT model.a h mu1 * model.f h) DS model.μ)
    (hint2 : IntegrableOn (fun h ↦ contPKKT model.a h mu2 * model.f h) DS model.μ) :
    contKKTTotalPower model DS mu2 ≤ contKKTTotalPower model DS mu1 := by
  rw [contKKTTotalPower_def, contKKTTotalPower_def]
  exact setIntegral_mono_on hint2 hint1 hDS_meas fun h hh ↦ mul_le_mul_of_nonneg_right
    (contPKKT_antitone model.a_ne_zero hmu1 hle) (model.f_nonneg h (hDS_sub hh))

/-- Single bisection update of Algorithm 2 (`\label{algo_optimal_simple_c}`,
`T_W_Com_v2.tex:801-809`). -/
noncomputable def contBisectStep (model : ContinuousFadingModel L) (DS : Set (Vec L))
    (mu_l mu_u : ℝ) : ℝ × ℝ :=
  let mu := (mu_l + mu_u) / 2
  if model.Pbar - contKKTTotalPower model DS mu > 0 then (mu_l, mu) else (mu, mu_u)

theorem contBisectStep_def (model : ContinuousFadingModel L) (DS : Set (Vec L)) (mu_l mu_u : ℝ) :
    contBisectStep model DS mu_l mu_u = let mu := (mu_l + mu_u) / 2
      if model.Pbar - contKKTTotalPower model DS mu > 0 then (mu_l, mu) else (mu, mu_u) := by rfl

/-- Each bisection step in Algorithm 2 halves the interval width $\mu_u - \mu_l$. -/
theorem contBisectStep_width (model : ContinuousFadingModel L) (DS : Set (Vec L)) (mu_l mu_u : ℝ) :
    (contBisectStep model DS mu_l mu_u).2 - (contBisectStep model DS mu_l mu_u).1 =
      (mu_u - mu_l) / 2 := by rw [contBisectStep_def]; dsimp only; split_ifs <;> ring

theorem contBisectStep_le (model : ContinuousFadingModel L) (DS : Set (Vec L)) {mu_l mu_u : ℝ}
    (hle : mu_l ≤ mu_u) :
    (contBisectStep model DS mu_l mu_u).1 ≤ (contBisectStep model DS mu_l mu_u).2 := by
  linarith [contBisectStep_width model DS mu_l mu_u]

/-- Bracketing invariant of Algorithm 2 (`\label{algo_optimal_simple_c}`,
`T_W_Com_v2.tex:799-809`). -/
theorem contBisectStep_invariant (model : ContinuousFadingModel L) (DS : Set (Vec L))
    {mu_l mu_u : ℝ} (hu : contKKTTotalPower model DS mu_u ≤ model.Pbar)
    (hl : model.Pbar ≤ contKKTTotalPower model DS mu_l) :
    contKKTTotalPower model DS (contBisectStep model DS mu_l mu_u).2 ≤ model.Pbar ∧
      model.Pbar ≤ contKKTTotalPower model DS (contBisectStep model DS mu_l mu_u).1 := by
  rw [contBisectStep_def]; dsimp only; split_ifs
  exacts [⟨by linarith, hl⟩, ⟨hu, by linarith⟩]

/-- Connecting Algorithm 2 to $CP2$ optimality when $q(\mu^*) = \bar{P}$. -/
theorem isOptimalCP2_of_contKKTTotalPower_eq (model : ContinuousFadingModel L)
    (DS : Set (Vec L)) (hDS_meas : MeasurableSet DS) (hDS_sub : DS ⊆ model.D)
    (hDS_ne : ∀ h ∈ DS, h ≠ 0) {muStar : ℝ} (hmu : 0 < muStar)
    (hint_pow : IntegrableOn (fun h ↦ contPKKT model.a h muStar * model.f h) DS model.μ)
    (hint_rate : IntegrableOn
      (fun h ↦ contRate model.a h (contPKKT model.a h muStar) * model.f h) DS model.μ)
    (hpow_eq : contKKTTotalPower model DS muStar = model.Pbar) :
    IsOptimalCP2 model DS (fun h ↦ contPKKT model.a h muStar) :=
  isOptimalCP2_contPKKT model DS hDS_meas hDS_sub hDS_ne hmu hint_pow hint_rate
    (contKKTTotalPower_def model DS muStar ▸ hpow_eq)

/-- Explicit $\sqrt{1/\mu}$ lower growth bound on $P(\mathbf{h}, \mu)$ in the non-collinear
regime (`T_W_Com_v2.tex:826-828`). -/
theorem contPKKT_ge_sqrt_inv_mu {a h : Vec L} (hnotcol : ¬AreCollinear h a) (ha : a ≠ 0)
    {mu : ℝ} (hmu : 0 < mu) :
    (|⟪h, a⟫_ℝ| / √(kktD h a)) * √(1 / mu) - kktB h a / (2 * kktD h a) ≤ contPKKT a h mu :=
  contPKKT_def a h mu ▸ le_trans (pKKT_ge_sqrt_inv_lam hnotcol ha hmu) (self_le_posPart _)

/-- Integral divergence of the total KKT power as $\mu \to 0^+$ (`T_W_Com_v2.tex:826-828`). -/
theorem tendsto_integral_contPKKT_atZero {model : ContinuousFadingModel L}
    {DS E : Set (Vec L)} (hDS_meas : MeasurableSet DS) (hDS_sub : DS ⊆ model.D)
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ DS)
    (hE_notcol : ∀ h ∈ E, ¬AreCollinear h model.a)
    (hint_c : IntegrableOn
      (fun h ↦ (|⟪h, model.a⟫_ℝ| / √(kktD h model.a)) * model.f h) E model.μ)
    (hc_pos : 0 < ∫ h in E, (|⟪h, model.a⟫_ℝ| / √(kktD h model.a)) * model.f h ∂model.μ)
    (hint_d : IntegrableOn (fun h ↦ (kktB h model.a / (2 * kktD h model.a)) * model.f h) E model.μ)
    (hint_DS : ∀ᶠ mu in nhdsWithin 0 (Ioi 0),
      IntegrableOn (fun h ↦ contPKKT model.a h mu * model.f h) DS model.μ) :
    Tendsto (fun mu ↦ ∫ h in DS, contPKKT model.a h mu * model.f h ∂model.μ)
      (nhdsWithin 0 (Ioi 0)) atTop := by
  rw [tendsto_atTop]; intro B
  set C := ∫ h in E, (|⟪h, model.a⟫_ℝ| / √(kktD h model.a)) * model.f h ∂model.μ
  set D0 := ∫ h in E, (kktB h model.a / (2 * kktD h model.a)) * model.f h ∂model.μ
  set M := max 1 ((B + D0) / C); have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr (sq_pos_of_pos hM)), hint_DS] with mu hmu hInt_DS
  have hCM : B + D0 ≤ C * √(1 / mu) := le_trans ((div_le_iff₀' hc_pos).mp (le_max_right _ _))
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
      ((lt_one_div hmu.1 (sq_pos_of_pos hM)).mp hmu.2).le) hc_pos.le)
  have hmono_E : C * √(1 / mu) - D0 ≤ ∫ h in E, contPKKT model.a h mu * model.f h ∂model.μ := by
    rw [show C * √(1 / mu) - D0 = ∫ h in E, (((|⟪h, model.a⟫_ℝ| / √(kktD h model.a)) *
        model.f h) * √(1 / mu) - (kktB h model.a / (2 * kktD h model.a)) * model.f h) ∂model.μ by
      rw [integral_sub (hint_c.mul_const _) hint_d, integral_mul_const]]
    exact setIntegral_mono_on ((hint_c.mul_const _).sub hint_d) (hInt_DS.mono_set hE_sub) hE_meas
      fun h hh ↦ by linarith [mul_le_mul_of_nonneg_right (contPKKT_ge_sqrt_inv_mu
        (hE_notcol h hh) model.a_ne_zero hmu.1) (model.f_nonneg h (hDS_sub (hE_sub hh)))]
  linarith [setIntegral_mono_set hInt_DS ((ae_restrict_mem hDS_meas).mono fun h hh ↦
    mul_nonneg (contPKKT_nonneg model.a h mu) (model.f_nonneg h (hDS_sub hh)))
    (Filter.Eventually.of_forall hE_sub)]

end ContinuousKKTSolutionAndAlgorithm2

section GoodBadDomainsAndUnboundedMultiplier

variable {L : ℕ}

/-- For $\mathbf{h} \in \mathcal{D}_G$ and $x \ge 0$, $g(\mathbf{h}, x) > 0 \iff
x > (\|\mathbf{a}\|^2 - 1) / (\|\mathbf{h}\|^2 - \epsilon(\mathbf{h}))$
(`T_W_Com_v2.tex:816-819`). -/
theorem contRate_pos_iff_gt_threshold {model : ContinuousFadingModel L} {h : Vec L}
    (hh : h ∈ goodDomain model) {x : ℝ} (hx : 0 ≤ x) :
    0 < contRate model.a h x ↔ (‖model.a‖ ^ 2 - 1) / (‖h‖ ^ 2 - misalignment h model.a) < x := by
  rw [contRate_eq_half_logb, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 1 / 2)]
  have hnum := symRate_num_pos h hx; have hden := symRate_den_pos h model.a_ne_zero hx
  rw [Real.logb_pos_iff (by norm_num) (div_pos hnum hden), one_lt_div hden,
    div_lt_iff₀ (norm_sq_sub_misalignment_pos_of_mem_goodDomain hh)]
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- Equation (34) (`\label{eq_CP2_P_ineq}`, `T_W_Com_v2.tex:817-819`). -/
theorem eq_CP2_P_ineq {model : ContinuousFadingModel L} {h : Vec L}
    (hh : h ∈ goodDomain model) (muStar : ℝ) :
    0 < contRate model.a h (contPKKT model.a h muStar) ↔
      (‖model.a‖ ^ 2 - 1) / (‖h‖ ^ 2 - misalignment h model.a) < contPKKT model.a h muStar :=
  contRate_pos_iff_gt_threshold hh (contPKKT_nonneg model.a h muStar)

/-- Exact evaluation of $d T^2 + b T + \|\mathbf{a}\|^2$ at
$T = (\|\mathbf{a}\|^2 - 1) / (\|\mathbf{h}\|^2 - \epsilon(\mathbf{h}))$. -/
theorem kkt_quad_at_rate_threshold (h a : Vec L) (hgap : ‖h‖ ^ 2 - misalignment h a ≠ 0) :
    kktD h a * ((‖a‖ ^ 2 - 1) / (‖h‖ ^ 2 - misalignment h a)) ^ 2 +
        kktB h a * ((‖a‖ ^ 2 - 1) / (‖h‖ ^ 2 - misalignment h a)) + ‖a‖ ^ 2 =
      ⟪h, a⟫_ℝ ^ 4 / (‖h‖ ^ 2 - misalignment h a) ^ 2 := by
  set T := (‖a‖ ^ 2 - 1) / (‖h‖ ^ 2 - misalignment h a); rw [← symRate_denom_poly_eq h a T]
  have hId : ‖h‖ ^ 2 * ‖a‖ ^ 2 - misalignment h a = ⟪h, a⟫_ℝ ^ 2 := by rw [misalignment_def]; ring
  rw [show 1 + T * ‖h‖ ^ 2 = ⟪h, a⟫_ℝ ^ 2 / (‖h‖ ^ 2 - misalignment h a) by
        dsimp [T]; rw [← hId]; field_simp [hgap]; ring,
      show ‖a‖ ^ 2 + T * misalignment h a = ⟪h, a⟫_ℝ ^ 2 / (‖h‖ ^ 2 - misalignment h a) by
        dsimp [T]; rw [← hId]; field_simp [hgap]; ring,
      div_mul_div_comm, ← sq (‖h‖ ^ 2 - misalignment h a)]; ring

private theorem kktQuad_sign_iff_pKKT {h a : Vec L} (ha : a ≠ 0) (hh : h ≠ 0) {mu : ℝ}
    (hmu : 0 < mu) (x : ℝ) (hx : 0 ≤ x) :
    (x < pKKT h a mu ↔ kktD h a * x ^ 2 + kktB h a * x + kktC h a mu < 0) ∧
      (pKKT h a mu < x ↔ 0 < kktD h a * x ^ 2 + kktB h a * x + kktC h a mu) := by
  set p := pKKT h a mu
  have hlin : 0 < kktD h a * p + kktB h a + kktD h a * x := add_pos_of_pos_of_nonneg
    (kktD_mul_pKKT_add_kktB_pos ha hh mu) (mul_nonneg (kktD_nonneg h a) hx)
  have heq : (p - x) * (kktD h a * p + kktB h a + kktD h a * x) =
      -(kktD h a * x ^ 2 + kktB h a * x + kktC h a mu) := by
    have := eq_optimal_solution_T3 ha hh hmu
    linarith [show (p - x) * (kktD h a * p + kktB h a + kktD h a * x) = (kktD h a * p ^ 2 +
      kktB h a * p + kktC h a mu) - (kktD h a * x ^ 2 + kktB h a * x + kktC h a mu) by ring]
  rw [show x < p ↔ 0 < (p - x) * (kktD h a * p + kktB h a + kktD h a * x) from ⟨fun h ↦ mul_pos
        (sub_pos.mpr h) hlin, fun m ↦ sub_pos.mp (pos_of_mul_pos_left m hlin.le)⟩,
      show p < x ↔ (p - x) * (kktD h a * p + kktB h a + kktD h a * x) < 0 from ⟨fun h ↦
        mul_neg_of_neg_of_pos (sub_neg.mpr h) hlin,
        fun m ↦ sub_neg.mp (neg_of_mul_neg_left m hlin.le)⟩, heq]
  exact ⟨neg_pos, neg_lt_zero⟩

/-- Unified form of Equation (35) (`\label{ineq_mu}`, `T_W_Com_v2.tex:821-826`). -/
theorem eq_CP2_P_ineq_iff_inv_mu_gt_unified {model : ContinuousFadingModel L}
    (ha_gt : 1 < ‖model.a‖ ^ 2) {h : Vec L} (hh : h ∈ goodDomain model)
    {muStar : ℝ} (hmu : 0 < muStar) :
    (‖model.a‖ ^ 2 - 1) / (‖h‖ ^ 2 - misalignment h model.a) < contPKKT model.a h muStar ↔
      ⟪h, model.a⟫_ℝ ^ 2 / (‖h‖ ^ 2 - misalignment h model.a) ^ 2 < 1 / muStar := by
  set T := (‖model.a‖ ^ 2 - 1) / (‖h‖ ^ 2 - misalignment h model.a)
  have hgap := norm_sq_sub_misalignment_pos_of_mem_goodDomain hh
  have hT_pos : 0 < T := div_pos (sub_pos.mpr ha_gt) hgap
  have hposPart : T < contPKKT model.a h muStar ↔ T < pKKT h model.a muStar := by
    rw [contPKKT_def, posPart_def, lt_max_iff]
    exact ⟨fun h_or ↦ h_or.elim (fun h0 ↦ absurd h0 (not_lt_of_gt hT_pos)) id, Or.inr⟩
  rw [hposPart, (kktQuad_sign_iff_pKKT model.a_ne_zero (h_ne_zero_of_mem_goodDomain hh)
    hmu T hT_pos.le).1, kktC_def, show kktD h model.a * T ^ 2 + kktB h model.a * T +
      (‖model.a‖ ^ 2 - ⟪h, model.a⟫_ℝ ^ 2 / muStar) = (kktD h model.a * T ^ 2 +
      kktB h model.a * T + ‖model.a‖ ^ 2) - ⟪h, model.a⟫_ℝ ^ 2 / muStar by ring,
    kkt_quad_at_rate_threshold h model.a hgap.ne', sub_lt_zero,
    show ⟪h, model.a⟫_ℝ ^ 4 / (‖h‖ ^ 2 - misalignment h model.a) ^ 2 = ⟪h, model.a⟫_ℝ ^ 2 *
      (⟪h, model.a⟫_ℝ ^ 2 / (‖h‖ ^ 2 - misalignment h model.a) ^ 2) by ring,
    show ⟪h, model.a⟫_ℝ ^ 2 / muStar = ⟪h, model.a⟫_ℝ ^ 2 * (1 / muStar) by ring]
  exact mul_lt_mul_iff_right₀ (inner_sq_pos_of_mem_goodDomain hh)

/-- Exact repaired piecewise equivalence for Equation (35) (`\label{ineq_mu}`,
`T_W_Com_v2.tex:821-826`). -/
theorem eq_CP2_P_ineq_iff_inv_mu_gt {model : ContinuousFadingModel L}
    (ha_gt : 1 < ‖model.a‖ ^ 2) {h : Vec L} (hh : h ∈ goodDomain model)
    {muStar : ℝ} (hmu : 0 < muStar) :
    (‖model.a‖ ^ 2 - 1) / (‖h‖ ^ 2 - misalignment h model.a) < contPKKT model.a h muStar ↔
      (if misalignment h model.a = 0 then ‖model.a‖ ^ 2 / ‖h‖ ^ 2
      else ⟪h, model.a⟫_ℝ ^ 2 / (‖h‖ ^ 2 - misalignment h model.a) ^ 2) < 1 / muStar := by
  rw [eq_CP2_P_ineq_iff_inv_mu_gt_unified ha_gt hh hmu]; split_ifs with hmis0
  · have hinner_eq : ⟪h, model.a⟫_ℝ ^ 2 = ‖h‖ ^ 2 * ‖model.a‖ ^ 2 := by
      rw [misalignment_def] at hmis0; linarith
    have hh_ne := pow_ne_zero 2 (norm_ne_zero_iff.mpr (h_ne_zero_of_mem_goodDomain hh))
    rw [hmis0, sub_zero, hinner_eq, sq (‖h‖ ^ 2), mul_div_mul_left _ (‖h‖ ^ 2) hh_ne]
  · rfl

/-- In the asymptotic boundary regime $0 < \|\mathbf{h}\|^2 - \epsilon(\mathbf{h}) \le 1$,
Equation (34) implies the literal printed display of Equation (35) (`T_W_Com_v2.tex:821-828`). -/
theorem ineq_mu_of_gap_le_one {model : ContinuousFadingModel L}
    (ha_gt : 1 < ‖model.a‖ ^ 2) {h : Vec L} (hh : h ∈ goodDomain model)
    (hgap_le : ‖h‖ ^ 2 - misalignment h model.a ≤ 1) {muStar : ℝ} (hmu : 0 < muStar)
    (hP : (‖model.a‖ ^ 2 - 1) / (‖h‖ ^ 2 - misalignment h model.a) < contPKKT model.a h muStar) :
    (if misalignment h model.a = 0 then ‖model.a‖ ^ 2 / ‖h‖ ^ 2
    else ⟪h, model.a⟫_ℝ ^ 2 / (‖h‖ ^ 2 - misalignment h model.a)) < 1 / muStar := by
  have hrep := (eq_CP2_P_ineq_iff_inv_mu_gt ha_gt hh hmu).mp hP; split_ifs at hrep ⊢ with hmis0
  · exact hrep
  · have hpos := norm_sq_sub_misalignment_pos_of_mem_goodDomain hh
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hpos)
      (by nlinarith)) hrep

/-- Counterexample on `halfGaussianModel 1` showing that when
$\|\mathbf{h}\|^2 - \epsilon(\mathbf{h}) > 1$, Equation (34) can hold while the unsquared display
of Equation (35) fails (`T_W_Com_v2.tex:821-826`). -/
theorem ineq_mu_counterexample_of_gap_gt_one :
    let model := halfGaussianModel 1 (by norm_num)
    let h : Vec 2 := WithLp.toLp 2 ![3, 2]
    let muStar : ℝ := 1
    h ∈ goodDomain model ∧ 1 < ‖model.a‖ ^ 2 ∧ misalignment h model.a ≠ 0 ∧
      1 < ‖h‖ ^ 2 - misalignment h model.a ∧
      (‖model.a‖ ^ 2 - 1) / (‖h‖ ^ 2 - misalignment h model.a) < contPKKT model.a h muStar ∧
      ¬(⟪h, model.a⟫_ℝ ^ 2 / (‖h‖ ^ 2 - misalignment h model.a) < 1 / muStar) := by
  dsimp only; set model := halfGaussianModel 1 (by norm_num); set h : Vec 2 := WithLp.toLp 2 ![3, 2]
  obtain ⟨ha_sq, hh_sq, hinner, hmis⟩ := onesVec2_geom h
  rw [← halfGaussianModel_a 1 (by norm_num)] at ha_sq hinner hmis
  norm_num [h] at hh_sq hinner hmis
  have hh_good : h ∈ goodDomain model :=
    ⟨by change 0 ≤ h.ofLp 0 ∧ 0 ≤ h.ofLp 1; norm_num [h], by linarith⟩
  have hP : (‖model.a‖ ^ 2 - 1) / (‖h‖ ^ 2 - misalignment h model.a) < contPKKT model.a h 1 := by
    rw [eq_CP2_P_ineq_iff_inv_mu_gt_unified (by linarith) hh_good zero_lt_one, hinner, hh_sq, hmis]
    norm_num
  exact ⟨hh_good, by linarith, by linarith, by linarith, hP, by rw [hinner, hh_sq, hmis]; norm_num⟩

/-- Non-existence of a finite KKT multiplier $\mu^* > 0$ making the entire good domain
$\mathcal{D}_G$ achieve strictly positive rate (`T_W_Com_v2.tex:826-828`). -/
theorem no_finite_mu_active_on_goodDomain {model : ContinuousFadingModel L}
    (ha_gt : 1 < ‖model.a‖ ^ 2) {hSeq : ℕ → Vec L} (hmem : ∀ n : ℕ, hSeq n ∈ goodDomain model)
    (htend : Tendsto (fun n ↦ ‖hSeq n‖ ^ 2 - misalignment (hSeq n) model.a) atTop (nhds 0)) :
    ¬∃ muStar > 0, ∀ h ∈ goodDomain model,
        (‖model.a‖ ^ 2 - 1) / (‖h‖ ^ 2 - misalignment h model.a) < contPKKT model.a h muStar := by
  rintro ⟨muStar, hmu_pos, hall⟩
  set g : ℕ → ℝ := fun n ↦ ‖hSeq n‖ ^ 2 - misalignment (hSeq n) model.a
  obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds hmu_pos)).exists
  have hmu := (eq_CP2_P_ineq_iff_inv_mu_gt_unified ha_gt (hmem N) hmu_pos).mp (hall _ (hmem N))
  have hg := norm_sq_sub_misalignment_pos_of_mem_goodDomain (hmem N)
  have hg_le : g N ≤ ⟪hSeq N, model.a⟫_ℝ ^ 2 := by
    have := model.one_le_norm_a_sq; have : 0 ≤ ‖hSeq N‖ ^ 2 := sq_nonneg _
    dsimp only [g]; rw [misalignment_def]; nlinarith
  have hlt : 1 / g N < 1 / muStar := by
    rw [show 1 / g N = g N / g N ^ 2 by field_simp [hg.ne']]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hg_le (sq_pos_of_pos hg).le) hmu
  exact not_lt_of_gt hN ((one_div_lt_one_div hg hmu_pos).mp hlt)

end GoodBadDomainsAndUnboundedMultiplier

section HalfGaussianAndAlgorithmA4

variable {L : ℕ}

private noncomputable def vec2ProdEquiv : Vec 2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ))

private theorem vec2ProdEquiv_apply (h : Vec 2) : vec2ProdEquiv h = (h.ofLp 0, h.ofLp 1) := rfl

private theorem measurePreserving_vec2ProdEquiv :
    MeasurePreserving vec2ProdEquiv volume (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).comp
    (PiLp.volume_preserving_ofLp (Fin 2))

/-- Normalization of the two-user half-Gaussian joint PDF on $\mathbb{R}_{\ge 0}^2$
(Equation (36), `T_W_Com_v2.tex:912-914`). -/
theorem integral_halfGaussianPDF_eq_one :
    (∫ h in halfGaussianDomain, halfGaussianPDF h ∂MeasureTheory.volume) = 1 := by
  let k : ℝ → ℝ := fun x ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)
  let g : ℝ × ℝ → ℝ := fun p ↦ (2 / Real.pi) * (k p.1 * k p.2)
  have hpre : vec2ProdEquiv ⁻¹' (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) = halfGaussianDomain := by
    ext h; simp [vec2ProdEquiv_apply h, mem_halfGaussianDomain_iff]
  have hfun : ∀ h : Vec 2, halfGaussianPDF h = g (vec2ProdEquiv h) := fun h ↦ by
    rw [halfGaussianPDF_def, vec2ProdEquiv_apply h]; dsimp only [g, k]; rw [← Real.exp_add]
    congr 2; ring
  calc (∫ h in halfGaussianDomain, halfGaussianPDF h ∂volume)
      = ∫ h in vec2ProdEquiv ⁻¹' (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)), g (vec2ProdEquiv h) ∂volume := by
          rw [hpre]; exact setIntegral_congr_fun measurableSet_halfGaussianDomain fun h _ ↦ hfun h
    _ = ∫ p in Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), g p ∂(volume.prod volume) :=
          measurePreserving_vec2ProdEquiv.setIntegral_preimage_emb
            vec2ProdEquiv.measurableEmbedding g (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
    _ = (2 / Real.pi) *
          ((∫ x in Ioi (0 : ℝ), k x ∂volume) * (∫ y in Ioi (0 : ℝ), k y ∂volume)) := by
          dsimp only [g]; rw [integral_const_mul, MeasureTheory.setIntegral_prod_mul,
            setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    _ = 1 := by
          dsimp only [k]; rw [integral_gaussian_Ioi (1 / 2 : ℝ), show Real.pi / (1 / 2 : ℝ) =
            2 * Real.pi by ring, div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
          field_simp [Real.pi_pos.ne']

/-- Instantiation of `no_finite_mu_active_on_goodDomain` on `halfGaussianModel`
(Equation (36), `T_W_Com_v2.tex:826-828, 910-915`). -/
theorem halfGaussian_no_finite_mu_active_on_goodDomain (Pbar : ℝ) (hPbar : 0 ≤ Pbar) :
    ¬∃ muStar > 0, ∀ h ∈ goodDomain (halfGaussianModel Pbar hPbar),
        (‖(halfGaussianModel Pbar hPbar).a‖ ^ 2 - 1) /
            (‖h‖ ^ 2 - misalignment h (halfGaussianModel Pbar hPbar).a) <
          contPKKT (halfGaussianModel Pbar hPbar).a h muStar := by
  set model := halfGaussianModel Pbar hPbar
  let hSeq : ℕ → Vec 2 := fun n ↦ WithLp.toLp 2 ![1, 1 / ((n : ℝ) + 1)]
  have ha_sq : ‖model.a‖ ^ 2 = 2 := by rw [halfGaussianModel_a]; exact (onesVec2_geom 0).1
  have hgap : ∀ n : ℕ, ‖hSeq n‖ ^ 2 - misalignment (hSeq n) model.a = 2 / ((n : ℝ) + 1) := by
    intro n; obtain ⟨_, hn, _, hm⟩ := onesVec2_geom (hSeq n)
    rw [halfGaussianModel_a, hn, hm]; dsimp [hSeq]; ring
  have hmem : ∀ n : ℕ, hSeq n ∈ goodDomain model := fun n ↦
    ⟨⟨by dsimp [hSeq]; norm_num, by dsimp [hSeq]; positivity⟩,
      by linarith [hgap n, show (0 : ℝ) < 2 / ((n : ℝ) + 1) by positivity]⟩
  have htend : Tendsto (fun n ↦ ‖hSeq n‖ ^ 2 - misalignment (hSeq n) model.a) atTop (nhds 0) := by
    rw [show (fun n : ℕ ↦ ‖hSeq n‖ ^ 2 - misalignment (hSeq n) model.a) = fun n : ℕ ↦
      2 * ((1 : ℝ) / ((n : ℝ) + 1)) by ext n; rw [hgap n]; ring]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  exact no_finite_mu_active_on_goodDomain (by linarith) hmem htend

private theorem continuous_misalignment (a : Vec L) :
    Continuous (fun h : Vec L ↦ misalignment h a) := by
  simp_rw [misalignment_def]
  exact ((continuous_norm.pow 2).mul continuous_const).sub
    ((continuous_id.inner continuous_const).pow 2)

/-- Measurability of the Ordering Method 1 shaping domain $\mathcal{D}_S^{(1)}(C_t)$. -/
theorem measurableSet_shapingDomain1 (model : ContinuousFadingModel L) (Ct : ℝ) :
    MeasurableSet (shapingDomain1 model Ct) :=
  model.measurableSet_D.inter (isOpen_lt continuous_const
    ((continuous_norm.pow 2).sub (continuous_misalignment model.a))).measurableSet

/-- Measurability of the Ordering Method 2 shaping domain $\mathcal{D}_S^{(2)}(C_t)$. -/
theorem measurableSet_shapingDomain2 (model : ContinuousFadingModel L) (Ct : ℝ) :
    MeasurableSet (shapingDomain2 model Ct) :=
  model.measurableSet_D.inter (isOpen_lt (continuous_const.mul (continuous_misalignment model.a))
    (continuous_norm.pow 2)).measurableSet

/-- Initial state $(C_t, P', P) = (0, 0, 0)$ of Algorithm A4 (`\label{algo_iter_order_c}`,
`T_W_Com_v2.tex:873-874`). -/
def contIterOrderInit : ℝ × (Vec L → ℝ) × (Vec L → ℝ) := (0, fun _ ↦ 0, fun _ ↦ 0)

theorem contIterOrderInit_def :
    (contIterOrderInit : ℝ × (Vec L → ℝ) × (Vec L → ℝ)) = (0, fun _ ↦ 0, fun _ ↦ 0) := by rfl

theorem isFeasibleCP1_contIterOrderInit (model : ContinuousFadingModel L) :
    IsFeasibleCP1 model (contIterOrderInit : ℝ × (Vec L → ℝ) × (Vec L → ℝ)).2.1 ∧
      IsFeasibleCP1 model (contIterOrderInit : ℝ × (Vec L → ℝ) × (Vec L → ℝ)).2.2 :=
  contIterOrderInit_def ▸ ⟨isFeasibleCP1_zero model, isFeasibleCP1_zero model⟩

/-- Single iteration update of Algorithm A4 (`\label{algo_iter_order_c}`,
`T_W_Com_v2.tex:875-880`). -/
noncomputable def contIterOrderStep (model : ContinuousFadingModel L) (DS : ℝ → Set (Vec L))
    (s mu : ℝ) (state : ℝ × (Vec L → ℝ) × (Vec L → ℝ)) : ℝ × (Vec L → ℝ) × (Vec L → ℝ) :=
  (state.1 + s, Set.indicator (DS state.1) (fun h ↦ contPKKT model.a h mu), state.2.1)

theorem contIterOrderStep_def (model : ContinuousFadingModel L) (DS : ℝ → Set (Vec L)) (s mu : ℝ)
    (state : ℝ × (Vec L → ℝ) × (Vec L → ℝ)) : contIterOrderStep model DS s mu state =
      (state.1 + s, Set.indicator (DS state.1) (fun h ↦ contPKKT model.a h mu),
        state.2.1) := by rfl

/-- Domain nesting along Algorithm A4 under Ordering Method 1 (`T_W_Com_v2.tex:876-879`). -/
theorem contIterOrderStep_shapingDomain1_subset (model : ContinuousFadingModel L) {s : ℝ}
    (hs : 0 ≤ s) (mu : ℝ) (state : ℝ × (Vec L → ℝ) × (Vec L → ℝ)) :
    shapingDomain1 model (contIterOrderStep model (shapingDomain1 model) s mu state).1 ⊆
      shapingDomain1 model state.1 :=
  shapingDomain1_antitone model (by rw [contIterOrderStep_def]; dsimp only; linarith)

/-- Domain nesting along Algorithm A4 under Ordering Method 2 (`T_W_Com_v2.tex:876-879`). -/
theorem contIterOrderStep_shapingDomain2_subset (model : ContinuousFadingModel L) {s : ℝ}
    (hs : 0 ≤ s) (mu : ℝ) (state : ℝ × (Vec L → ℝ) × (Vec L → ℝ)) :
    shapingDomain2 model (contIterOrderStep model (shapingDomain2 model) s mu state).1 ⊆
      shapingDomain2 model state.1 :=
  shapingDomain2_antitone model (by rw [contIterOrderStep_def]; dsimp only; linarith)

/-- Feasibility preservation of Algorithm A4 (`\label{algo_iter_order_c}`,
`T_W_Com_v2.tex:875-881`). -/
theorem isFeasibleCP1_contIterOrderStep {model : ContinuousFadingModel L} {DS : ℝ → Set (Vec L)}
    {s mu : ℝ} {state : ℝ × (Vec L → ℝ) × (Vec L → ℝ)} (hDS_sub : DS state.1 ⊆ model.D)
    (hDS_meas : MeasurableSet (DS state.1)) (hcur : IsFeasibleCP1 model state.2.1)
    (hnext : IsFeasibleCP2 model (DS state.1) (fun h ↦ contPKKT model.a h mu)) :
    IsFeasibleCP1 model (contIterOrderStep model DS s mu state).2.1 ∧
      IsFeasibleCP1 model (contIterOrderStep model DS s mu state).2.2 :=
  contIterOrderStep_def model DS s mu state ▸
    ⟨isFeasibleCP1_indicator_of_isFeasibleCP2 hDS_sub hDS_meas hnext, hcur⟩

/-- Feasibility preservation of Algorithm A4 with Ordering Method 1 (`shapingDomain1`). -/
theorem isFeasibleCP1_contIterOrderStep_shapingDomain1 {model : ContinuousFadingModel L}
    {s mu : ℝ} {state : ℝ × (Vec L → ℝ) × (Vec L → ℝ)} (hcur : IsFeasibleCP1 model state.2.1)
    (hnext : IsFeasibleCP2 model (shapingDomain1 model state.1) (fun h ↦ contPKKT model.a h mu)) :
    IsFeasibleCP1 model (contIterOrderStep model (shapingDomain1 model) s mu state).2.1 ∧
      IsFeasibleCP1 model (contIterOrderStep model (shapingDomain1 model) s mu state).2.2 :=
  isFeasibleCP1_contIterOrderStep (shapingDomain1_subset model state.1)
    (measurableSet_shapingDomain1 model state.1) hcur hnext

/-- Feasibility preservation of Algorithm A4 with Ordering Method 2 (`shapingDomain2`). -/
theorem isFeasibleCP1_contIterOrderStep_shapingDomain2 {model : ContinuousFadingModel L}
    {s mu : ℝ} {state : ℝ × (Vec L → ℝ) × (Vec L → ℝ)} (hcur : IsFeasibleCP1 model state.2.1)
    (hnext : IsFeasibleCP2 model (shapingDomain2 model state.1) (fun h ↦ contPKKT model.a h mu)) :
    IsFeasibleCP1 model (contIterOrderStep model (shapingDomain2 model) s mu state).2.1 ∧
      IsFeasibleCP1 model (contIterOrderStep model (shapingDomain2 model) s mu state).2.2 :=
  isFeasibleCP1_contIterOrderStep (shapingDomain2_subset model state.1)
    (measurableSet_shapingDomain2 model state.1) hcur hnext

end HalfGaussianAndAlgorithmA4

section NonVacuityWitnesses

variable {L : ℕ}

private theorem coord_cont (i : Fin 2) : Continuous (fun h : Vec 2 ↦ h.ofLp i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i

/-- Compact unit-volume box $[1, 2]^2 \subset \mathbb{R}^2$. -/
def boxDomain : Set (Vec 2) :=
  {h : Vec 2 | 1 ≤ h.ofLp 0 ∧ h.ofLp 0 ≤ 2 ∧ 1 ≤ h.ofLp 1 ∧ h.ofLp 1 ≤ 2}

theorem measurableSet_boxDomain : MeasurableSet boxDomain :=
  ((isClosed_le continuous_const (coord_cont 0)).inter ((isClosed_le (coord_cont 0)
    continuous_const).inter ((isClosed_le continuous_const (coord_cont 1)).inter
      (isClosed_le (coord_cont 1) continuous_const)))).measurableSet

theorem volume_boxDomain_eq_one : MeasureTheory.volume boxDomain = 1 := by
  have hpre : vec2ProdEquiv ⁻¹' (Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2) = boxDomain := by
    ext h; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, vec2ProdEquiv_apply, boxDomain,
      Set.mem_ofPred_eq]; tauto
  rw [← hpre, measurePreserving_vec2ProdEquiv.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.prod_prod,
    Real.volume_Icc]; norm_num

/-- Nonempty open non-collinear subset $(1, 5/4) \times (7/4, 2) \subset [1, 2]^2$. -/
def boxOpen : Set (Vec 2) :=
  {h : Vec 2 | 1 < h.ofLp 0 ∧ h.ofLp 0 < 5 / 4 ∧ 7 / 4 < h.ofLp 1 ∧ h.ofLp 1 < 2}

theorem isOpen_boxOpen : IsOpen boxOpen :=
  (isOpen_lt continuous_const (coord_cont 0)).inter ((isOpen_lt (coord_cont 0)
    continuous_const).inter ((isOpen_lt continuous_const (coord_cont 1)).inter
      (isOpen_lt (coord_cont 1) continuous_const)))

theorem boxOpen_nonempty : boxOpen.Nonempty :=
  ⟨WithLp.toLp 2 ![9 / 8, 15 / 8], by change 1 < _ ∧ _ < 5 / 4 ∧ 7 / 4 < _ ∧ _ < 2; norm_num⟩

theorem boxOpen_subset_boxDomain : boxOpen ⊆ boxDomain :=
  fun _ ⟨h0l, h0u, h1l, h1u⟩ ↦ ⟨h0l.le, by linarith, by linarith, h1u.le⟩

/-- Average power $\bar{P} = \int_{[1,2]^2} P(\mathbf{h}, 1/200)\,d\mathbf{h} > 0$. -/
noncomputable def boxPbar : ℝ :=
  ∫ h in boxDomain, contPKKT (onesVec 2) h (1 / 200) ∂MeasureTheory.volume

/-- Compact unit-volume continuous fading model on $[1, 2]^2$ with $f \equiv 1$ and
$\mathbf{a} = (1, 1)^T$. -/
noncomputable def boxModel : ContinuousFadingModel 2 where
  μ := MeasureTheory.volume; D := boxDomain; f := fun _ ↦ 1; a := onesVec 2; Pbar := boxPbar
  measurableSet_D := measurableSet_boxDomain; f_nonneg _ _ := zero_le_one
  one_le_norm_a_sq := by rw [(onesVec2_geom 0).1]; norm_num
  Pbar_nonneg := setIntegral_nonneg measurableSet_boxDomain fun _ _ ↦ contPKKT_nonneg _ _ _

private theorem boxModel_a : boxModel.a = onesVec 2 := rfl
private theorem boxModel_f : boxModel.f = fun _ ↦ 1 := rfl
private theorem boxModel_mu : boxModel.μ = MeasureTheory.volume := rfl
private theorem boxModel_D : boxModel.D = boxDomain := rfl
private theorem boxModel_Pbar : boxModel.Pbar = boxPbar := rfl

private theorem boxOpen_notCollinear {h : Vec 2} (hh : h ∈ boxOpen) :
    ¬AreCollinear h boxModel.a := fun ⟨_, hc⟩ ↦ by
  have : h.ofLp 0 = h.ofLp 1 := by rw [hc, boxModel_a]; simp [onesVec_apply]
  linarith [hh.2.1, hh.2.2.1]

private theorem kkt_continuous (a : Vec L) (mu : ℝ) :
    Continuous (fun h : Vec L ↦ ‖h‖ ^ 2) ∧ Continuous (fun h : Vec L ↦ ⟪h, a⟫_ℝ) ∧
      Continuous (fun h : Vec L ↦ misalignment h a) ∧ Continuous (fun h : Vec L ↦ kktD h a) ∧
      Continuous (fun h : Vec L ↦ kktB h a) ∧ Continuous (fun h : Vec L ↦
        -kktB h a + √((kktB h a) ^ 2 - 4 * kktD h a * kktC h a mu)) := by
  have hn : Continuous (fun h : Vec L ↦ ‖h‖ ^ 2) := continuous_norm.pow 2
  have hi : Continuous (fun h : Vec L ↦ ⟪h, a⟫_ℝ) := continuous_id.inner continuous_const
  have hm := continuous_misalignment a
  have hd : Continuous (fun h : Vec L ↦ kktD h a) := by simp_rw [kktD_def]; exact hn.mul hm
  have hb : Continuous (fun h : Vec L ↦ kktB h a) := by
    simp_rw [kktB_eq]; exact (hn.mul continuous_const).add hm
  have hc : Continuous (fun h : Vec L ↦ kktC h a mu) := by
    simp_rw [kktC_def]; exact continuous_const.sub ((hi.pow 2).div_const mu)
  exact ⟨hn, hi, hm, hd, hb,
    hb.neg.add (Real.continuous_sqrt.comp ((hb.pow 2).sub ((continuous_const.mul hd).mul hc)))⟩

private theorem measurable_contPKKT {a : Vec L} (ha : a ≠ 0) (mu : ℝ) :
    Measurable (fun h ↦ contPKKT a h mu) := by
  obtain ⟨hn, _, hm, hd, _, hnum⟩ := kkt_continuous a mu
  have heq : (fun h : Vec L ↦ contPKKT a h mu) = fun h ↦ max 0 (if misalignment h a = 0 then
      1 / mu - 1 / ‖h‖ ^ 2 else (-kktB h a + √((kktB h a) ^ 2 -
      4 * kktD h a * kktC h a mu)) / (2 * kktD h a)) := by
    ext h; rw [contPKKT_def, posPart_def]; split_ifs with h0
    · rw [pKKT_collinear ((misalignment_eq_zero_iff h ha).mp h0)]
    · rw [pKKT_not_collinear (fun hc ↦ h0 ((misalignment_eq_zero_iff h ha).mpr hc))]
  rw [heq]; exact (continuous_const.max continuous_id).measurable.comp
    (Measurable.ite (isClosed_eq hm continuous_const).measurableSet
      (measurable_const.sub (measurable_const.div hn.measurable))
      (hnum.measurable.div (measurable_const.mul hd.measurable)))

private theorem pKKT_lt_inv_mu {h a : Vec L} (ha : a ≠ 0) (hh : h ≠ 0) {mu : ℝ} (hmu : 0 < mu) :
    pKKT h a mu < 1 / mu := by
  refine (kktQuad_sign_iff_pKKT ha hh hmu (1 / mu) (by positivity)).2.mpr ?_
  have hbm : ⟪h, a⟫_ℝ ^ 2 ≤ kktB h a := by
    rw [kktB_eq]; have := misalignment_def h a; linarith [misalignment_nonneg h a]
  rw [kktC_def]; linarith [sq_pos_of_pos (norm_pos_iff.mpr ha),
    mul_nonneg (kktD_nonneg h a) (sq_nonneg (1 / mu)),
    mul_le_mul_of_nonneg_right hbm (one_div_nonneg.mpr hmu.le),
    show ⟪h, a⟫_ℝ ^ 2 / mu = ⟪h, a⟫_ℝ ^ 2 * (1 / mu) by ring]

private theorem integrableOn_boxSubset_of_bound {S : Set (Vec 2)} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ boxDomain) {g : Vec 2 → ℝ} (hg_meas : Measurable g) (C : ℝ)
    (hC : ∀ h ∈ S, ‖g h‖ ≤ C) : IntegrableOn g S MeasureTheory.volume := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hS_sub) (volume_boxDomain_eq_one ▸ ENNReal.one_lt_top)⟩
  exact (integrable_const C).mono' hg_meas.aestronglyMeasurable
    ((ae_restrict_mem hS_meas).mono fun h hh ↦ hC h hh)

private theorem box_geom {h : Vec 2} (hh : h ∈ boxDomain) :
    h ≠ 0 ∧ 2 ≤ ‖h‖ ^ 2 ∧ ‖h‖ ^ 2 ≤ 8 ∧ 0 ≤ misalignment h (onesVec 2) ∧
      misalignment h (onesVec 2) ≤ 1 ∧ 4 ≤ ⟪h, onesVec 2⟫_ℝ ^ 2 ∧
      1 ≤ ‖h‖ ^ 2 - 4 * misalignment h (onesVec 2) := by
  rcases hh with ⟨h0l, h0u, h1l, h1u⟩; obtain ⟨_, hn, hi, hm⟩ := onesVec2_geom h
  refine ⟨fun h0 ↦ by simp [h0] at h0l; norm_num at h0l, by nlinarith, by nlinarith,
    hm ▸ sq_nonneg _, by rw [hm]; nlinarith, by nlinarith, ?_⟩
  rw [hn, hm]; linarith [mul_nonneg (sub_nonneg.mpr h0l) (sub_nonneg.mpr h0u),
    mul_nonneg (sub_nonneg.mpr h1l) (sub_nonneg.mpr h1u),
    mul_nonneg (sub_nonneg.mpr h0u) (sub_nonneg.mpr h1u),
    mul_nonneg (sub_nonneg.mpr h0l) (sub_nonneg.mpr h1l)]

private theorem box_pstar_bounds {h : Vec 2} (hh : h ∈ boxDomain) :
    8 < contPKKT (onesVec 2) h (1 / 200) ∧ contPKKT (onesVec 2) h (1 / 200) < 200 ∧
      1 ≤ contRate (onesVec 2) h (contPKKT (onesVec 2) h (1 / 200)) ∧
      contRate (onesVec 2) h (contPKKT (onesVec 2) h (1 / 200)) ≤ 5 ∧
      ((1 / 200 : ℝ) / (2 * Real.log 2)) * contPKKT (onesVec 2) h (1 / 200) ≤
        contRate (onesVec 2) h (contPKKT (onesVec 2) h (1 / 200)) := by
  obtain ⟨hne, hn_lo, hn_hi, hm_lo, hm_hi, hi_lo, hgap4⟩ := box_geom hh
  have ha_sq := (onesVec2_geom 0).1; have ha_ne : onesVec 2 ≠ 0 := boxModel.a_ne_zero
  have h8 : 8 < pKKT h (onesVec 2) (1 / 200) := by
    refine (kktQuad_sign_iff_pKKT ha_ne hne (by norm_num) 8 (by norm_num)).1.mpr ?_
    have : kktD h (onesVec 2) ≤ 8 := by rw [kktD_def]; nlinarith
    have : kktB h (onesVec 2) ≤ 17 := by rw [kktB_eq, ha_sq]; linarith
    rw [kktC_def, ha_sq]; linarith
  have h200 : pKKT h (onesVec 2) (1 / 200) < 200 := by
    simpa using pKKT_lt_inv_mu ha_ne hne (by norm_num : (0 : ℝ) < 1 / 200)
  set P := contPKKT (onesVec 2) h (1 / 200)
  have hP_eq : P = pKKT h (onesVec 2) (1 / 200) :=
    (contPKKT_def _ _ _).trans (posPart_eq_self_iff.mpr (by linarith))
  have hP_gt : 8 < P := hP_eq ▸ h8; have hP_lt : P < 200 := hP_eq ▸ h200
  set num := 1 + P * ‖h‖ ^ 2; set den := ‖onesVec 2‖ ^ 2 + P * misalignment h (onesVec 2)
  have hden := symRate_den_pos h ha_ne (contPKKT_nonneg (onesVec 2) h (1 / 200))
  have hnum := symRate_num_pos h (contPKKT_nonneg (onesVec 2) h (1 / 200))
  have hl4 : Real.logb 2 (2 ^ (2 : ℕ)) ≤ Real.logb 2 (num / den) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      ((le_div_iff₀ hden).mpr (by rw [ha_sq]; norm_num; nlinarith))
  have hl10 : Real.logb 2 (num / den) ≤ Real.logb 2 (2 ^ (10 : ℕ)) :=
    Real.logb_le_logb_of_le (by norm_num) (div_pos hnum hden)
      ((div_le_iff₀ hden).mpr (by rw [ha_sq]; norm_num; nlinarith))
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl4 hl10
  have hlog_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)]
    rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)] at hexp
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith)
  exact ⟨hP_gt, hP_lt, by rw [contRate_eq_half_logb]; linarith,
    by rw [contRate_eq_half_logb]; linarith, by
      rw [contRate_eq_half_logb]
      linarith [(div_lt_one (by linarith : 0 < 2 * Real.log 2)).mpr (by nlinarith :
        (1 / 200 : ℝ) * P < 2 * Real.log 2), show ((1 / 200 : ℝ) / (2 * Real.log 2)) * P =
        (1 / 200 : ℝ) * P / (2 * Real.log 2) by ring]⟩

private theorem boxModel_integrable_power :
    IntegrableOn (fun h ↦ contPKKT boxModel.a h (1 / 200) * boxModel.f h) boxDomain boxModel.μ :=
  boxModel_mu ▸ boxModel_a ▸ boxModel_f ▸ integrableOn_boxSubset_of_bound measurableSet_boxDomain
    Subset.rfl ((measurable_contPKKT boxModel.a_ne_zero _).mul measurable_const) 200 fun _ hh ↦ by
      have := box_pstar_bounds hh; rw [mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith

private theorem boxModel_integrable_rate :
    IntegrableOn (fun h ↦ contRate boxModel.a h (contPKKT boxModel.a h (1 / 200)) * boxModel.f h)
      boxDomain boxModel.μ :=
  boxModel_mu ▸ boxModel_a ▸ boxModel_f ▸ integrableOn_boxSubset_of_bound measurableSet_boxDomain
    Subset.rfl (((measurable_contRate (onesVec 2)).comp (measurable_id.prodMk
      (measurable_contPKKT boxModel.a_ne_zero _))).mul measurable_const) 5 fun _ hh ↦ by
      have := box_pstar_bounds hh; rw [mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith

theorem boxPbar_pos : 0 < boxPbar :=
  setIntegral_pos_of_ae_pos (volume_boxDomain_eq_one ▸ one_pos)
    (by simpa [boxModel_mu, boxModel_a, boxModel_f] using boxModel_integrable_power)
    ((ae_restrict_mem measurableSet_boxDomain).mono fun _ hh ↦
      lt_trans (by norm_num) (box_pstar_bounds hh).1)

/-- Joint-hypothesis non-vacuity witness for `IsOptimalCP1` on `boxModel` (`0 < cp1Obj`,
measurable active domain, and `ContinuousOn` on open `boxOpen`). -/
theorem isOptimalCP1_boxModel :
    let Pstar : Vec 2 → ℝ := fun h ↦ contPKKT boxModel.a h (1 / 200)
    IsOptimalCP1 boxModel Pstar ∧ 0 < cp1Obj boxModel Pstar ∧
      MeasurableSet (activeDomain boxModel.D Pstar) ∧ ContinuousOn Pstar boxOpen := by
  dsimp only; set Pstar : Vec 2 → ℝ := fun h ↦ contPKKT boxModel.a h (1 / 200)
  have hpow_int := boxModel_integrable_power; have hrate_int := boxModel_integrable_rate
  have hpow_eq : (∫ h in boxModel.D, Pstar h * boxModel.f h ∂boxModel.μ) = boxModel.Pbar := by
    simp only [Pstar, boxModel_D, boxModel_mu, boxModel_Pbar, boxModel_a, boxModel_f, mul_one]; rfl
  have hratePos_int : IntegrableOn (fun h ↦ contRatePos boxModel.a h (Pstar h) * boxModel.f h)
      boxModel.D boxModel.μ := boxModel_D ▸ hrate_int.congr_fun (fun h hh ↦ by
    dsimp only [Pstar]; rw [contRatePos_def, posPart_eq_self_iff.mpr (by
      rw [boxModel_a]; linarith [(box_pstar_bounds hh).2.2.1])]) measurableSet_boxDomain
  refine ⟨⟨⟨fun _ _ ↦ contPKKT_nonneg _ _ _, hpow_int, hratePos_int, hpow_eq.le⟩,
      fun P hP ↦ ?_⟩, ?_, ?_, ?_⟩
  · set c := (1 / 200 : ℝ) / (2 * Real.log 2); have hc_nn : 0 ≤ c := by positivity
    have hpt : ∀ h ∈ boxModel.D, contRatePos boxModel.a h (P h) * boxModel.f h -
        contRatePos boxModel.a h (Pstar h) * boxModel.f h ≤
          c * (P h * boxModel.f h - Pstar h * boxModel.f h) := fun h hh ↦ by
      rw [boxModel_D] at hh; obtain ⟨hne, _⟩ := box_geom hh; have hPb := box_pstar_bounds hh
      simp only [Pstar, boxModel_a, boxModel_f, mul_one]
      rw [contRatePos_def (x := contPKKT _ _ _),
        posPart_eq_self_iff.mpr (by linarith [hPb.2.2.1])]
      rcases le_or_gt (contRate (onesVec 2) h (P h)) 0 with hle | hgt
      · rw [contRatePos_def, posPart_eq_zero_iff.mpr hle]
        linarith [mul_nonneg hc_nn (hP.nonneg h (boxModel_D ▸ hh)), hPb.2.2.2.2]
      · rw [contRatePos_def, posPart_eq_self_iff.mpr hgt.le]
        have hk := rawRateSym_sub_posPart_pKKT_le boxModel.a_ne_zero hne
          (by norm_num : (0 : ℝ) < 1 / 200) (hP.nonneg h (boxModel_D ▸ hh))
        rwa [← contRate_def, ← contRate_def, ← contPKKT_def, boxModel_a] at hk
    have hint : (∫ h in boxModel.D, (contRatePos boxModel.a h (P h) * boxModel.f h -
        contRatePos boxModel.a h (Pstar h) * boxModel.f h) ∂boxModel.μ) ≤
        ∫ h in boxModel.D, c * (P h * boxModel.f h - Pstar h * boxModel.f h) ∂boxModel.μ :=
      setIntegral_mono_on (hP.integrable_rate.sub hratePos_int)
        ((hP.integrable_power.sub hpow_int).const_mul c) boxModel.measurableSet_D hpt
    rw [integral_sub hP.integrable_rate hratePos_int, integral_const_mul,
      integral_sub hP.integrable_power hpow_int, hpow_eq] at hint
    rw [cp1Obj_eq, cp1Obj_eq]
    linarith [mul_nonpos_of_nonneg_of_nonpos hc_nn (sub_nonpos.mpr hP.avg_power_le)]
  · exact cp1Obj_eq boxModel Pstar ▸ boxModel_D ▸ boxModel_mu ▸ setIntegral_pos_of_ae_pos
      (volume_boxDomain_eq_one ▸ one_pos) (boxModel_D ▸ boxModel_mu ▸ hratePos_int)
      ((ae_restrict_mem measurableSet_boxDomain).mono fun h hh ↦ by
        simp only [Pstar, boxModel_a, boxModel_f, mul_one, contRatePos_def, posPart_pos_iff]
        linarith [(box_pstar_bounds hh).2.2.1])
  · rw [show activeDomain boxModel.D Pstar = boxDomain from by
      ext h; rw [mem_activeDomain_iff, boxModel_D]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_trans (by norm_num) (box_pstar_bounds h).1⟩⟩]
    exact measurableSet_boxDomain
  · obtain ⟨_, _, _, hd, _, hnum⟩ := kkt_continuous boxModel.a (1 / 200)
    exact ((continuous_const.max continuous_id).continuousOn.comp
      (hnum.continuousOn.div (continuous_const.mul hd).continuousOn fun h hh ↦ mul_ne_zero
        two_ne_zero ((kktD_pos_iff h boxModel.a_ne_zero).mpr (boxOpen_notCollinear hh)).ne')
      fun _ _ ↦ Set.mem_univ _).congr fun h hh ↦ contPKKT_not_collinear (boxOpen_notCollinear hh) _

/-- Joint-hypothesis witness instantiating `isOptimalCP2_contPKKT`, `isOptimalCP2_of_isOptimalCP1`,
`contRate_nonneg_on_open_of_isOptimalCP1`, and `mem_goodDomain_on_open_of_isOptimalCP1`. -/
theorem boxModel_isOptimalCP2_and_open_witness :
    let Pstar : Vec 2 → ℝ := fun h ↦ contPKKT boxModel.a h (1 / 200)
    IsOptimalCP2 boxModel boxDomain Pstar ∧
      (IsOptimalCP2 boxModel (activeDomain boxModel.D Pstar) Pstar ∧
        cp1Obj boxModel Pstar = cp2Obj boxModel (activeDomain boxModel.D Pstar) Pstar) ∧
      (∀ h ∈ boxOpen, 0 < Pstar h → 0 ≤ contRate boxModel.a h (Pstar h)) ∧
      (∀ h ∈ boxOpen, 0 < Pstar h → h ∈ goodDomain boxModel ∧ h ∉ badDomain boxModel) := by
  dsimp only; obtain ⟨hOpt, hObjPos, hActMeas, hCont⟩ := isOptimalCP1_boxModel
  have : SigmaFinite (boxModel.μ.restrict boxModel.D) := by rw [boxModel_mu]; infer_instance
  have : Measure.IsOpenPosMeasure boxModel.μ := by rw [boxModel_mu]; infer_instance
  have hf_am : AEMeasurable boxModel.f (boxModel.μ.restrict boxModel.D) := aemeasurable_const
  have hf_pos : ∀ h ∈ boxOpen, 0 < boxModel.f h := fun _ _ ↦ by rw [boxModel_f]; exact zero_lt_one
  exact ⟨isOptimalCP2_contPKKT boxModel boxDomain measurableSet_boxDomain Subset.rfl
      (fun _ hh ↦ (box_geom hh).1) (by norm_num) boxModel_integrable_power boxModel_integrable_rate
      (by rw [boxModel_mu, boxModel_Pbar, boxModel_a, boxModel_f]; simp only [mul_one]; rfl),
    isOptimalCP2_of_isOptimalCP1 hf_am hOpt hActMeas hObjPos,
    contRate_nonneg_on_open_of_isOptimalCP1 hf_am hOpt hObjPos isOpen_boxOpen
      boxOpen_subset_boxDomain hCont hf_pos,
    mem_goodDomain_on_open_of_isOptimalCP1 (by rw [boxModel_a, (onesVec2_geom 0).1]; norm_num)
      hf_am hOpt hObjPos isOpen_boxOpen boxOpen_subset_boxDomain hCont hf_pos⟩

/-- Joint-hypothesis witness instantiating `tendsto_integral_contPKKT_atZero` on `boxModel`. -/
theorem boxModel_tendsto_integral_contPKKT_atZero :
    Tendsto (fun mu ↦ ∫ h in boxDomain, contPKKT boxModel.a h mu * boxModel.f h ∂boxModel.μ)
      (nhdsWithin 0 (Ioi 0)) atTop := by
  have hE_geom : ∀ h ∈ boxOpen, 1 ≤ kktD h boxModel.a ∧ |⟪h, boxModel.a⟫_ℝ| ≤ 4 ∧
      2 ≤ |⟪h, boxModel.a⟫_ℝ| ∧ kktB h boxModel.a ≤ 17 := fun h ⟨h0l, h0u, h1l, h1u⟩ ↦ by
    obtain ⟨ha_sq, hn, hi, hm⟩ := onesVec2_geom h; rw [boxModel_a]
    have : 4 ≤ ‖h‖ ^ 2 := by rw [hn]; nlinarith
    have : 1 / 4 ≤ misalignment h (onesVec 2) := by rw [hm]; nlinarith
    refine ⟨by rw [kktD_def]; nlinarith, ?_, ?_, by rw [kktB_eq, ha_sq]; nlinarith⟩ <;>
      rw [hi, abs_of_nonneg (by linarith)] <;> linarith
  obtain ⟨_, hi, _, hd, hb, _⟩ := kkt_continuous boxModel.a (1 / 200)
  have hint_c : IntegrableOn (fun h ↦ (|⟪h, boxModel.a⟫_ℝ| / √(kktD h boxModel.a)) * boxModel.f h)
      boxOpen boxModel.μ :=
    boxModel_mu ▸ boxModel_f ▸ integrableOn_boxSubset_of_bound isOpen_boxOpen.measurableSet
      boxOpen_subset_boxDomain (((continuous_abs.comp hi).measurable.div
        (Real.continuous_sqrt.comp hd).measurable).mul measurable_const) 4 fun h hh ↦ by
      have := Real.one_le_sqrt.mpr (hE_geom h hh).1
      rw [mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith [(hE_geom h hh).2.1])
  refine tendsto_integral_contPKKT_atZero measurableSet_boxDomain Subset.rfl
    isOpen_boxOpen.measurableSet boxOpen_subset_boxDomain (fun _ ↦ boxOpen_notCollinear)
    hint_c ?_ ?_ ?_
  · have : Measure.IsOpenPosMeasure boxModel.μ := by rw [boxModel_mu]; infer_instance
    exact setIntegral_pos_of_ae_pos (isOpen_boxOpen.measure_pos _ boxOpen_nonempty) hint_c
      ((ae_restrict_mem isOpen_boxOpen.measurableSet).mono fun h hh ↦ by
        have := Real.one_le_sqrt.mpr (hE_geom h hh).1
        rw [boxModel_f, mul_one]; exact div_pos (by linarith [(hE_geom h hh).2.2.1]) (by linarith))
  · exact boxModel_mu ▸ boxModel_f ▸ integrableOn_boxSubset_of_bound isOpen_boxOpen.measurableSet
      boxOpen_subset_boxDomain ((hb.measurable.div (measurable_const.mul hd.measurable)).mul
        measurable_const) (17 / 2) fun h hh ↦ by
      obtain ⟨hd1, _, _, hb17⟩ := hE_geom h hh
      rw [mul_one, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (kktB_nonneg _ _) (by linarith))]
      exact div_le_div₀ (by positivity) hb17 (by norm_num) (by linarith)
  · filter_upwards [self_mem_nhdsWithin] with mu (hmu : 0 < mu); rw [boxModel_mu, boxModel_f]
    exact integrableOn_boxSubset_of_bound measurableSet_boxDomain Subset.rfl
      ((measurable_contPKKT boxModel.a_ne_zero mu).mul measurable_const) (1 / mu) fun h hh ↦ by
        rw [mul_one, Real.norm_eq_abs, abs_of_nonneg (contPKKT_nonneg _ _ _), contPKKT_def,
          posPart_def]
        exact max_le (by positivity) (pKKT_lt_inv_mu boxModel.a_ne_zero (box_geom hh).1 hmu).le

/-- Non-degenerate witness instantiating `ineq_mu_of_gap_le_one` on `halfGaussianModel 1`. -/
theorem halfGaussian_ineq_mu_of_gap_le_one_witness :
    let model := halfGaussianModel 1 (by norm_num)
    let h : Vec 2 := WithLp.toLp 2 ![1 / 2, 1 / 4]
    let muStar : ℝ := 1 / 10
    h ∈ goodDomain model ∧ 1 < ‖model.a‖ ^ 2 ∧ misalignment h model.a ≠ 0 ∧
      ‖h‖ ^ 2 - misalignment h model.a ≤ 1 ∧
      (‖model.a‖ ^ 2 - 1) / (‖h‖ ^ 2 - misalignment h model.a) < contPKKT model.a h muStar ∧
      ⟪h, model.a⟫_ℝ ^ 2 / (‖h‖ ^ 2 - misalignment h model.a) < 1 / muStar := by
  dsimp only; set model := halfGaussianModel 1 (by norm_num)
  set h : Vec 2 := WithLp.toLp 2 ![1 / 2, 1 / 4]
  obtain ⟨ha_sq, hh_sq, hinner, hmis⟩ := onesVec2_geom h
  rw [← halfGaussianModel_a 1 (by norm_num)] at ha_sq hinner hmis
  norm_num [h] at hh_sq hinner hmis
  have hh_good : h ∈ goodDomain model :=
    ⟨by change 0 ≤ h.ofLp 0 ∧ 0 ≤ h.ofLp 1; norm_num [h], by linarith⟩
  have hP : (‖model.a‖ ^ 2 - 1) / (‖h‖ ^ 2 - misalignment h model.a) <
      contPKKT model.a h (1 / 10) := by
    rw [eq_CP2_P_ineq_iff_inv_mu_gt_unified (by linarith) hh_good (by norm_num),
      hinner, hh_sq, hmis]; norm_num
  have hineq := ineq_mu_of_gap_le_one (by linarith) hh_good (by linarith) (by norm_num) hP
  split_ifs at hineq
  exacts [by linarith, ⟨hh_good, by linarith, by linarith, by linarith, hP, hineq⟩]

/-- Joint-hypothesis witness instantiating `isFeasibleCP1_contIterOrderStep_shapingDomain1`. -/
theorem boxModel_isFeasibleCP1_contIterOrderStep_shapingDomain1 :
    let state := (contIterOrderInit : ℝ × (Vec 2 → ℝ) × (Vec 2 → ℝ))
    IsFeasibleCP1 boxModel (contIterOrderStep boxModel (shapingDomain1 boxModel) (1 / 10)
        (1 / 200) state).2.1 ∧
      IsFeasibleCP1 boxModel (contIterOrderStep boxModel (shapingDomain1 boxModel) (1 / 10)
        (1 / 200) state).2.2 := by
  have hdom : shapingDomain1 boxModel (contIterOrderInit : ℝ × (Vec 2 → ℝ) × (Vec 2 → ℝ)).1 =
      boxDomain := by
    rw [contIterOrderInit_def]; dsimp only; rw [shapingDomain1_zero_eq_goodDomain]
    ext h; rw [mem_goodDomain_iff, boxModel_D, boxModel_a]
    exact ⟨fun hh ↦ hh.1, fun hh ↦ ⟨hh, by obtain ⟨_, hn, _, _, hm, _⟩ := box_geom hh; linarith⟩⟩
  exact isFeasibleCP1_contIterOrderStep_shapingDomain1 (isFeasibleCP1_contIterOrderInit boxModel).1
    (hdom ▸ boxModel_isOptimalCP2_and_open_witness.1.1)

end NonVacuityWitnesses

end Papers.arxiv_2411_09866
