module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thamer Hmidhi, Radhouane Fekih-Salem, and
   Jérôme Harmand, "Analysis of anaerobic digestion model with two serial interconnected
   chemostats", arXiv:2408.04984 (v1, HFH-24-08-09.tex), https://arxiv.org/abs/2408.04984v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2408_04984.StabilityCoexistence
public import Papers.arxiv_2408_04984.Surfaces

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Steady-State Family Status Predicates, Converse Hurwitz Equivalence, and Multistability API

Establishes the converse Hurwitz theorem (`isBranchLES_iff_isHurwitzStable`) for reduced steady
states, defines the 15 steady-state family existence/stability predicates directly on `State4` and
`State8` ODE dynamics (`IsReducedEq`, `IsSerialEq`, `IsBranchLES`, `IsBranchUnstable`), proves
atomic curve-inequality bridge lemmas and coexistence root-uniqueness upgrades, and defines
monostability, bistability, and tristability (`IsMonostable`, `IsBistable`, `IsTristable`) on
both the 4D reduced system and the 8D serial chemostat system (`arXiv:2408.04984v1`,
`HFH-24-08-09.tex`, Section 5, lines 1240–1265).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Filter Matrix Metric Set Topology

/-! ## 1. Converse Hurwitz Stability and Exclusivity of `IsBranchLES` vs `IsBranchUnstable` -/

private lemma reducedCoord_lt_upper_of_diag_nonneg {sc : StoichCoeffs} {op : SerialOpParams}
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {xStar : State4} (hx : IsReducedEq sc op μ₁ μ₂ xStar) {i : Fin 4}
    (hnn_diag : 0 ≤ jacobian4D sc op μ₁ μ₂ xStar i i) :
    match i with
    | 0 => x11R xStar < op.s1In / sc.k₁
    | 1 => x21R xStar < (op.s2In + sc.k₂ * x11R xStar) / sc.k₃
    | 2 => x12R xStar < op.s1In / sc.k₁
    | 3 => x22R xStar < (op.s2In + sc.k₂ * x12R xStar) / sc.k₃ := by
  obtain ⟨hnn, h11, h12, h21, h22⟩ := mem_reducedDomainM_iff.mp hx.1
  fin_cases i
  · change 0 ≤ jacobian4D sc op μ₁ μ₂ xStar 0 0 at hnn_diag
    refine lt_of_le_of_ne h11 fun heq ↦ ?_
    have hx0 : x11R xStar = 0 := by_contra fun hne ↦
      absurd (s11_pos_of_isReducedEq_pos h₁ hx (lt_of_le_of_ne (hnn 0) (Ne.symm hne)))
        (by rw [heq, mul_div_cancel₀ _ sc.k₁_ne_zero, sub_self]; exact lt_irrefl 0)
    rw [jacobian4D_zero_zero_of_eq_zero hx0] at hnn_diag
    have hs0 : op.s1In = 0 := by
      rw [← mul_div_cancel₀ op.s1In sc.k₁_ne_zero, ← heq, hx0, mul_zero]
    rw [hs0, h₁.apply_zero, zero_sub] at hnn_diag; linarith [op.D₁_pos]
  · change 0 ≤ jacobian4D sc op μ₁ μ₂ xStar 1 1 at hnn_diag
    refine lt_of_le_of_ne h21 fun heq ↦ ?_
    have hx1 : x21R xStar = 0 := by_contra fun hne ↦
      absurd (s21_pos_of_isReducedEq_pos h₂ hx (lt_of_le_of_ne (hnn 1) (Ne.symm hne)))
        (by rw [heq, mul_div_cancel₀ _ sc.k₃_ne_zero, sub_self]; exact lt_irrefl 0)
    rw [jacobian4D_one_one_of_eq_zero hx1 (hnn 0)] at hnn_diag
    have hs0 : op.s2In + sc.k₂ * x11R xStar = 0 := by
      rw [← mul_div_cancel₀ (op.s2In + sc.k₂ * x11R xStar) sc.k₃_ne_zero, ← heq, hx1, mul_zero]
    rw [hs0, h₂.apply_zero, zero_sub] at hnn_diag; linarith [op.D₁_pos]
  · change 0 ≤ jacobian4D sc op μ₁ μ₂ xStar 2 2 at hnn_diag
    refine lt_of_le_of_ne h12 fun heq ↦ ?_
    have hx2 : x12R xStar = 0 := by_contra fun hne ↦
      absurd (s12_pos_of_isReducedEq_pos h₁ hx (lt_of_le_of_ne (hnn 2) (Ne.symm hne)))
        (by rw [heq, mul_div_cancel₀ _ sc.k₁_ne_zero, sub_self]; exact lt_irrefl 0)
    rw [jacobian4D_two_two_of_eq_zero hx2] at hnn_diag
    have hs0 : op.s1In = 0 := by
      rw [← mul_div_cancel₀ op.s1In sc.k₁_ne_zero, ← heq, hx2, mul_zero]
    rw [hs0, h₁.apply_zero, zero_sub] at hnn_diag; linarith [op.D₂_pos]
  · change 0 ≤ jacobian4D sc op μ₁ μ₂ xStar 3 3 at hnn_diag
    refine lt_of_le_of_ne h22 fun heq ↦ ?_
    have hx3 : x22R xStar = 0 := by_contra fun hne ↦
      absurd (s22_pos_of_isReducedEq_pos h₁ h₂ hx (lt_of_le_of_ne (hnn 3) (Ne.symm hne)))
        (by rw [heq, mul_div_cancel₀ _ sc.k₃_ne_zero, sub_self]; exact lt_irrefl 0)
    rw [jacobian4D_three_three_of_eq_zero hx3 (hnn 2)] at hnn_diag
    have hs0 : op.s2In + sc.k₂ * x12R xStar = 0 := by
      rw [← mul_div_cancel₀ (op.s2In + sc.k₂ * x12R xStar) sc.k₃_ne_zero, ← heq, hx3, mul_zero]
    rw [hs0, h₂.apply_zero, zero_sub] at hnn_diag; linarith [op.D₂_pos]

private lemma const_eq_of_sol_1D_ext {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {yStar : ℝ} (hψ0 : ψ yStar = 0) {y : ℝ → ℝ} (hy0 : y 0 = yStar)
    (hyd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (ψ (y t)) (Ici 0) t) :
    ∀ t ≥ (0 : ℝ), y t = yStar := by
  have hlip : LocallyLipschitzOn univ ψ := fun z _ ↦
    let ⟨K, s, hs, hK⟩ := (hψ.contDiffAt (x := z)).exists_lipschitzOnWith
    ⟨K, s, nhdsWithin_le_nhds hs, hK⟩
  exact fun t ht ↦ ODE.eqOn_Ici_of_locallyLipschitzOn hlip
    ⟨hy0, fun _ _ ↦ mem_univ _, hyd⟩
    ⟨rfl, fun _ _ ↦ mem_univ _, fun s _ ↦ by
      rw [hψ0]; exact hasDerivWithinAt_const s (Ici 0) yStar⟩ ht

private lemma not_exp_decay_of_deriv_nonneg_1D {ψ : ℝ → ℝ} {yStar a α K : ℝ}
    (hψ0 : ψ yStar = 0) (hψd : HasDerivAt ψ a yStar) (ha : 0 ≤ a) (hα : 0 < α) :
    ∃ η > (0 : ℝ), ∀ c > (0 : ℝ), ∀ y : ℝ → ℝ, ContinuousOn y (Ici 0) → y 0 = yStar + c →
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (ψ (y t)) (Ici 0) t) →
      (∀ t ≥ (0 : ℝ), |y t - yStar| < η) →
      ¬ (∀ t ≥ (0 : ℝ), |y t - yStar| ≤ K * Real.exp (-α * t) * c) := by
  obtain ⟨η, hη, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hψd.isLittleO (half_pos hα))
  refine ⟨η, hη, fun c hc y hy_cont hy0 hyd hstay hdec ↦ ?_⟩
  have hψ_ge : ∀ u : ℝ, yStar ≤ u → u < yStar + η → -(α / 2) * (u - yStar) ≤ ψ u := by
    intro u hu1 hu2
    have hb := hrem (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu1)]; linarith :
      dist u yStar < η)
    rw [hψ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul,
      abs_of_nonneg (sub_nonneg.mpr hu1)] at hb
    have h1 := (abs_le.mp hb).1
    nlinarith [sub_nonneg.mpr hu1]
  let μ : ℝ := α / 2
  let g : ℝ → ℝ := fun t ↦ (y t - yStar) * Real.exp (μ * t)
  have hg_cont : ContinuousOn g (Ici 0) :=
    (hy_cont.sub continuousOn_const).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hg_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt g ((ψ (y t) + μ * (y t - yStar)) * Real.exp (μ * t)) (Ici 0) t :=
    fun t ht ↦ (((hyd t ht).sub_const yStar).mul
      (((hasDerivAt_id' t).const_mul μ).exp.hasDerivWithinAt)).congr_deriv (by ring)
  have hg_gt_half : ∀ T ≥ (0 : ℝ), c / 2 < g T := fun T hT ↦ by
    by_contra hle; push Not at hle
    let S : Set ℝ := {t ∈ Icc 0 T | g t ≤ c / 2}
    have hS_closed : IsClosed S :=
      (hg_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let tstar : ℝ := sInf S
    have ht_mem : tstar ∈ S := hS_closed.csInf_mem ⟨T, ⟨hT, le_rfl⟩, hle⟩ ⟨0, fun _ h ↦ h.1.1⟩
    have ht_pos : 0 < tstar := lt_of_le_of_ne ht_mem.1.1 fun h0 ↦ by
      have hg0 : g 0 = c := by simp [g, hy0]
      linarith [ht_mem.2, h0 ▸ hg0]
    have hy_nonneg : ∀ s ∈ Icc 0 tstar, 0 ≤ y s - yStar := fun s hs ↦ by
      have hgs : c / 2 ≤ g s := by
        rcases hs.2.lt_or_eq with hlt | rfl
        · by_contra hlt'; push Not at hlt'
          exact not_le_of_gt hlt (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
            ⟨⟨hs.1, hs.2.trans ht_mem.1.2⟩, hlt'.le⟩)
        · by_contra hlt'; push Not at hlt'
          have hne : (𝓝[Ioo 0 tstar] tstar).NeBot := by
            rw [nhdsWithin_Ioo_eq_nhdsLT ht_pos]; infer_instance
          have hmem : ∀ᶠ u in 𝓝[Ioo 0 tstar] tstar, c / 2 ≤ g u :=
            mem_of_superset (self_mem_nhdsWithin (s := Ioo 0 tstar))
              fun u (hu : u ∈ Ioo 0 tstar) ↦ by
                by_contra hlt''
                exact not_le_of_gt hu.2 (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
                  ⟨⟨hu.1.le, hu.2.le.trans ht_mem.1.2⟩, (not_le.mp hlt'').le⟩)
          have hge_lim : c / 2 ≤ g tstar := ge_of_tendsto
            ((hg_cont tstar ht_mem.1.1).mono_left
              (nhdsWithin_mono tstar (Ioo_subset_Icc_self.trans Icc_subset_Ici_self))) hmem
          linarith
      exact nonneg_of_mul_nonneg_left (by linarith) (Real.exp_pos _)
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 tstar)
      (hg_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hg_deriv s (interior_subset hs).1).mono
        (interior_subset.trans Icc_subset_Ici_self))
      fun s hs ↦ mul_nonneg (by
        have hs' := interior_subset hs
        have hys := hy_nonneg s hs'
        have hub := (abs_lt.mp (hstay s hs'.1)).2
        dsimp only [μ]
        linarith [hψ_ge (y s) (by linarith) (by linarith)]) (Real.exp_pos _).le
    have h0_le := hmono ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
    have hg0 : g 0 = c := by simp [g, hy0]
    linarith [ht_mem.2]
  have htend := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (half_pos hα))
  obtain ⟨T, hT0, hT_big⟩ := (eventually_ge_atTop (0 : ℝ) |>.and
    (htend.eventually_gt_atTop (2 * K))).exists
  change 2 * K < Real.exp (μ * T) at hT_big
  have hgT := hg_gt_half T hT0
  have hyT_pos : 0 < y T - yStar := pos_of_mul_pos_left (by linarith) (Real.exp_pos _).le
  have hdT := hdec T hT0
  rw [abs_of_pos hyT_pos] at hdT
  have hmul := mul_le_mul_of_nonneg_right hdT (Real.exp_pos (μ * T)).le
  have hexp_prod : Real.exp (-α * T) * Real.exp (μ * T) = Real.exp (-μ * T) := by
    rw [← Real.exp_add]; congr 1; dsimp [μ]; ring
  have h1 : g T ≤ K * c * Real.exp (-μ * T) := by
    calc g T = (y T - yStar) * Real.exp (μ * T) := rfl
      _ ≤ (K * Real.exp (-α * T) * c) * Real.exp (μ * T) := hmul
      _ = K * c * (Real.exp (-α * T) * Real.exp (μ * T)) := by ring
      _ = K * c * Real.exp (-μ * T) := by rw [hexp_prod]
  have h2 := mul_lt_mul_of_pos_right hgT (Real.exp_pos (μ * T))
  have h3 : K * c * Real.exp (-μ * T) * Real.exp (μ * T) = K * c := by
    rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  have h4 : (c / 2) * Real.exp (μ * T) < K * c :=
    h2.trans_le ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos (μ * T)).le).trans_eq h3)
  nlinarith [hc]

/-- **Converse Hurwitz theorem**: if a reduced steady state `xStar` is locally exponentially stable
for `am2ReducedField_ext`, then `jacobian4D sc op μ₁ μ₂ xStar` is Hurwitz stable. -/
theorem isHurwitzStable_of_isLocallyExponentiallyStable {sc : StoichCoeffs} {op : SerialOpParams}
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {xStar : State4} (hx : IsReducedEq sc op μ₁ μ₂ xStar)
    (hles : IsLocallyExponentiallyStable (am2ReducedField_ext sc op μ₁ μ₂) xStar) :
    (jacobian4D sc op μ₁ μ₂ xStar).IsHurwitzStable := by
  rw [jacobian4D_isHurwitzStable_iff]
  intro i
  by_contra hnot_lt
  have hnn_diag : 0 ≤ jacobian4D sc op μ₁ μ₂ xStar i i := not_lt.mp hnot_lt
  obtain ⟨-, δ, hδ, K, hK, α, hα, hdec⟩ := hles
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  obtain ⟨hnn, h11, h12, h21, h22⟩ := mem_reducedDomainM_iff.mp hx.1
  have hmargin := reducedCoord_lt_upper_of_diag_nonneg h₁ h₂ hx hnn_diag
  have hc1 := contDiff_c1ExtendIci h₁.contDiffOn
  have hc2 := contDiff_c1ExtendIci h₂.contDiffOn
  have hcd_c1 (a b : ℝ) : ContDiff ℝ 1 fun u : ℝ ↦ c1ExtendIci μ₁ (a - b * u) :=
    hc1.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hcd_c2 (a b : ℝ) : ContDiff ℝ 1 fun u : ℝ ↦ c1ExtendIci μ₂ (a - b * u) :=
    hc2.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hcd0 : ContDiff ℝ 1 (sliceField4 sc op μ₁ μ₂ xStar 0) :=
    ((hcd_c1 _ _).sub contDiff_const).mul contDiff_id
  have hcd1 : ContDiff ℝ 1 (sliceField4 sc op μ₁ μ₂ xStar 1) :=
    ((hcd_c2 _ _).sub contDiff_const).mul contDiff_id
  have hcd2 : ContDiff ℝ 1 (sliceField4 sc op μ₁ μ₂ xStar 2) :=
    (contDiff_const.mul (contDiff_const.sub contDiff_id)).add ((hcd_c1 _ _).mul contDiff_id)
  have hψ0_0 : sliceField4 sc op μ₁ μ₂ xStar 0 (x11R xStar) = 0 := by
    have := congrArg x11R hx.2
    change (c1ExtendIci μ₁ (op.s1In - sc.k₁ * x11R xStar) - op.D₁) * x11R xStar = 0
    simpa [c1ExtendIci_of_nonneg _ (sub_nonneg.mpr ((le_div_iff₀' sc.k₁_pos).mp h11))] using this
  have hψ0_1 : sliceField4 sc op μ₁ μ₂ xStar 1 (x21R xStar) = 0 := by
    have := congrArg x21R hx.2
    change (c1ExtendIci μ₂ (op.s2In + sc.k₂ * x11R xStar - sc.k₃ * x21R xStar) - op.D₁) *
      x21R xStar = 0
    simpa [c1ExtendIci_of_nonneg _ (sub_nonneg.mpr ((le_div_iff₀' sc.k₃_pos).mp h21))] using this
  have hψ0_2 : sliceField4 sc op μ₁ μ₂ xStar 2 (x12R xStar) = 0 := by
    have := congrArg x12R hx.2
    change op.D₂ * (x11R xStar - x12R xStar) +
      c1ExtendIci μ₁ (op.s1In - sc.k₁ * x12R xStar) * x12R xStar = 0
    simpa [c1ExtendIci_of_nonneg _ (sub_nonneg.mpr ((le_div_iff₀' sc.k₁_pos).mp h12))] using this
  have hψ0_3 : sliceField4 sc op μ₁ μ₂ xStar 3 (x22R xStar) = 0 := by
    have := congrArg x22R hx.2
    change op.D₂ * (x21R xStar - x22R xStar) +
      c1ExtendIci μ₂ (op.s2In + sc.k₂ * x12R xStar - sc.k₃ * x22R xStar) * x22R xStar = 0
    simpa [c1ExtendIci_of_nonneg _ (sub_nonneg.mpr ((le_div_iff₀' sc.k₃_pos).mp h22))] using this
  have hd_aff (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (a b u : ℝ) :
      HasDerivAt (fun t ↦ f (a - b * t)) (-b * deriv f (a - b * u)) u := by
    have haff : HasDerivAt (fun t ↦ a - b * t) (-b) u := by
      simpa using (hasDerivAt_const u a).fun_sub ((hasDerivAt_id' u).const_mul b)
    exact (((hf.differentiable one_ne_zero (a - b * u)).hasDerivAt).comp u haff).congr_deriv
      (by ring)
  let ψ : ℝ → ℝ := sliceField4 sc op μ₁ μ₂ xStar i
  have hψ_0 : ψ (xStar.ofLp i) = 0 := by
    fin_cases i <;> [exact hψ0_0; exact hψ0_1; exact hψ0_2; exact hψ0_3]
  have hψ_d : HasDerivAt ψ (jacobian4D sc op μ₁ μ₂ xStar i i) (xStar.ofLp i) := by
    fin_cases i
    · refine (((hd_aff _ hc1 op.s1In sc.k₁ (x11R xStar)).sub_const op.D₁).mul
        (hasDerivAt_id' _)).congr_deriv ?_
      simp [jacobian4D_apply_diag, x11R_def]; ring
    · refine (((hd_aff _ hc2 (op.s2In + sc.k₂ * x11R xStar) sc.k₃ (x21R xStar)).sub_const
        op.D₁).mul (hasDerivAt_id' _)).congr_deriv ?_
      simp [jacobian4D_apply_diag, x21R_def]; ring
    · have hlin : HasDerivAt (fun u ↦ op.D₂ * (x11R xStar - u)) (-op.D₂) (x12R xStar) := by
        simpa using ((hasDerivAt_const (x12R xStar) (x11R xStar)).fun_sub
          (hasDerivAt_id' _)).const_mul op.D₂
      refine (hlin.add ((hd_aff _ hc1 op.s1In sc.k₁ (x12R xStar)).mul
        (hasDerivAt_id' _))).congr_deriv ?_
      simp [jacobian4D_apply_diag, x12R_def]; ring
    · have hlin : HasDerivAt (fun u ↦ op.D₂ * (x21R xStar - u)) (-op.D₂) (x22R xStar) := by
        simpa using ((hasDerivAt_const (x22R xStar) (x21R xStar)).fun_sub
          (hasDerivAt_id' _)).const_mul op.D₂
      refine (hlin.add ((hd_aff _ hc2 (op.s2In + sc.k₂ * x12R xStar) sc.k₃ (x22R xStar)).mul
        (hasDerivAt_id' _))).congr_deriv ?_
      simp [jacobian4D_apply_diag, x22R_def]; ring
  obtain ⟨η, hη, hno_dec⟩ := not_exp_decay_of_deriv_nonneg_1D hψ_0 hψ_d hnn_diag hα
  let gap : ℝ := match i with
    | 0 => op.s1In / sc.k₁ - x11R xStar
    | 1 => (op.s2In + sc.k₂ * x11R xStar) / sc.k₃ - x21R xStar
    | 2 => op.s1In / sc.k₁ - x12R xStar
    | 3 => (op.s2In + sc.k₂ * x12R xStar) / sc.k₃ - x22R xStar
  have hgap_pos : 0 < gap := by fin_cases i <;> dsimp only [gap] <;> linarith [hmargin]
  let c : ℝ := min (η / (2 * K)) (min (δ / 2) (gap / 2))
  have hc_pos : 0 < c :=
    lt_min (div_pos hη (by positivity)) (lt_min (half_pos hδ) (half_pos hgap_pos))
  have hc_eta : K * c < η := by
    have h1 : c ≤ η / (2 * K) := min_le_left _ _
    have h2 : K * (η / (2 * K)) = η / 2 := by field_simp [hK_pos.ne']
    nlinarith
  have hc_del : c < δ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hc_gap : c ≤ gap :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (half_le_self hgap_pos.le))
  let x₀ : State4 := xStar + c • EuclideanSpace.single i 1
  have hx₀_apply (j : Fin 4) : x₀.ofLp j = xStar.ofLp j + if j = i then c else 0 := by
    simp [x₀, EuclideanSpace.single, PiLp.single_apply]
  have hx₀_self : x₀.ofLp i = xStar.ofLp i + c := by
    simp [x₀, EuclideanSpace.single]
  have hx₀_ne {j : Fin 4} (hji : j ≠ i) : x₀.ofLp j = xStar.ofLp j := by
    simp [x₀, EuclideanSpace.single, hji]
  have hx₀_norm : ‖x₀ - xStar‖ = c := by
    rw [show x₀ - xStar = c • EuclideanSpace.single i (1 : ℝ) by simp [x₀],
      norm_smul, Real.norm_of_nonneg hc_pos.le]
    dsimp only [EuclideanSpace.single]
    rw [PiLp.norm_single, norm_one, mul_one]
  have hx₀_M : x₀ ∈ reducedDomainM sc op := by
    rw [mem_reducedDomainM_iff]
    refine ⟨fun j ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rw [hx₀_apply j]; split_ifs <;> linarith [hnn j]
    · by_cases hi0 : i = 0
      · subst hi0; change x₀.ofLp 0 ≤ _; rw [hx₀_self, ← x11R_def]
        dsimp [gap] at hc_gap; linarith
      · change x₀.ofLp 0 ≤ _; rw [hx₀_ne (Ne.symm hi0)]; exact h11
    · by_cases hi2 : i = 2
      · subst hi2; change x₀.ofLp 2 ≤ _; rw [hx₀_self, ← x12R_def]
        dsimp [gap] at hc_gap; linarith
      · change x₀.ofLp 2 ≤ _; rw [hx₀_ne (Ne.symm hi2)]; exact h12
    · change x₀.ofLp 1 ≤ (op.s2In + sc.k₂ * x₀.ofLp 0) / sc.k₃
      by_cases hi1 : i = 1
      · subst hi1; rw [hx₀_self, hx₀_ne (by decide : (0 : Fin 4) ≠ 1), ← x11R_def, ← x21R_def]
        dsimp [gap] at hc_gap; linarith
      · rw [hx₀_ne (Ne.symm hi1)]
        by_cases hi0 : i = 0
        · subst hi0; rw [hx₀_self, ← x11R_def, ← x21R_def]
          exact h21.trans (div_le_div_of_nonneg_right (by nlinarith [sc.k₂_nonneg]) sc.k₃_nonneg)
        · rw [hx₀_ne (Ne.symm hi0)]; exact h21
    · change x₀.ofLp 3 ≤ (op.s2In + sc.k₂ * x₀.ofLp 2) / sc.k₃
      by_cases hi3 : i = 3
      · subst hi3; rw [hx₀_self, hx₀_ne (by decide : (2 : Fin 4) ≠ 3), ← x12R_def, ← x22R_def]
        dsimp [gap] at hc_gap; linarith
      · rw [hx₀_ne (Ne.symm hi3)]
        by_cases hi2 : i = 2
        · subst hi2; rw [hx₀_self, ← x12R_def, ← x22R_def]
          exact h22.trans (div_le_div_of_nonneg_right (by nlinarith [sc.k₂_nonneg]) sc.k₃_nonneg)
        · rw [hx₀_ne (Ne.symm hi2)]; exact h22
  obtain ⟨x, -, hx_ext, -, -⟩ := existsUnique_globalForwardODESol_am2ReducedField sc op h₁ h₂ hx₀_M
  have hx_bound : ∀ t ≥ (0 : ℝ), |(x t).ofLp i - xStar.ofLp i| ≤ K * Real.exp (-α * t) * c := by
    intro t ht
    have hd := hdec x hx_ext.continuousOn (fun s hs ↦ hx_ext.hasDerivWithinAt hs)
      (by rw [hx_ext.apply_zero, hx₀_norm]; exact hc_del) t ht
    rw [hx_ext.apply_zero, hx₀_norm] at hd
    have hcoord : |(x t - xStar).ofLp i| ≤ ‖x t - xStar‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ((x t - xStar).ofLp j)) (Finset.mem_univ i)
    exact hcoord.trans hd
  have hx_stay : ∀ t ≥ (0 : ℝ), |(x t).ofLp i - xStar.ofLp i| < η := fun t ht ↦ by
    have hle1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact (hx_bound t ht).trans_lt (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK_pos.le hle1) hc_pos.le) hc_eta)
  have hy_cont : ContinuousOn (fun t ↦ (x t).ofLp i) (Ici 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx_ext.continuousOn
  have hy0 : (x 0).ofLp i = xStar.ofLp i + c := by rw [hx_ext.apply_zero, hx₀_self]
  have hd_coord (j : Fin 4) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt (fun s ↦ (x s).ofLp j)
        ((am2ReducedField_ext sc op μ₁ μ₂ (x t)).ofLp j) (Ici 0) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt t
      (hx_ext.hasDerivWithinAt ht)
  have h0_hd {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt (fun s ↦ x11R (x s)) (sliceField4 sc op μ₁ μ₂ xStar 0 (x11R (x t)))
        (Ici 0) t := by
    have h0 := hd_coord 0 ht
    change HasDerivWithinAt (fun s ↦ x11R (x s))
      (x11R (am2ReducedField_ext sc op μ₁ μ₂ (x t))) (Ici 0) t at h0
    rw [am2ReducedField_ext_def, x11R_am2ReducedField] at h0
    exact h0
  have hyd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ (x s).ofLp i) (ψ ((x t).ofLp i)) (Ici 0) t := by
    fin_cases i
    · exact fun _ ht ↦ h0_hd ht
    · have h0_eq : ∀ t ≥ (0 : ℝ), x11R (x t) = x11R xStar :=
        const_eq_of_sol_1D_ext hcd0 hψ0_0
          (by rw [hx_ext.apply_zero]; exact hx₀_ne (by decide : (0 : Fin 4) ≠ 1))
          (fun _ ht ↦ h0_hd ht)
      intro t ht
      have h1 := hd_coord 1 ht
      change HasDerivWithinAt (fun s ↦ x21R (x s))
        (x21R (am2ReducedField_ext sc op μ₁ μ₂ (x t))) (Ici 0) t at h1
      rw [am2ReducedField_ext_def, x21R_am2ReducedField, h0_eq t ht] at h1
      exact h1
    · have h0_eq : ∀ t ≥ (0 : ℝ), x11R (x t) = x11R xStar :=
        const_eq_of_sol_1D_ext hcd0 hψ0_0
          (by rw [hx_ext.apply_zero]; exact hx₀_ne (by decide : (0 : Fin 4) ≠ 2))
          (fun _ ht ↦ h0_hd ht)
      intro t ht
      have h2 := hd_coord 2 ht
      change HasDerivWithinAt (fun s ↦ x12R (x s))
        (x12R (am2ReducedField_ext sc op μ₁ μ₂ (x t))) (Ici 0) t at h2
      rw [am2ReducedField_ext_def, x12R_am2ReducedField, h0_eq t ht] at h2
      exact h2
    · have h0_eq : ∀ t ≥ (0 : ℝ), x11R (x t) = x11R xStar :=
        const_eq_of_sol_1D_ext hcd0 hψ0_0
          (by rw [hx_ext.apply_zero]; exact hx₀_ne (by decide : (0 : Fin 4) ≠ 3))
          (fun _ ht ↦ h0_hd ht)
      have h2_eq : ∀ t ≥ (0 : ℝ), x12R (x t) = x12R xStar :=
        const_eq_of_sol_1D_ext hcd2 hψ0_2
          (by rw [hx_ext.apply_zero]; exact hx₀_ne (by decide : (2 : Fin 4) ≠ 3))
          (fun t ht ↦ by
            have h2 := hd_coord 2 ht
            change HasDerivWithinAt (fun s ↦ x12R (x s))
              (x12R (am2ReducedField_ext sc op μ₁ μ₂ (x t))) (Ici 0) t at h2
            rw [am2ReducedField_ext_def, x12R_am2ReducedField, h0_eq t ht] at h2
            exact h2)
      have h1_eq : ∀ t ≥ (0 : ℝ), x21R (x t) = x21R xStar :=
        const_eq_of_sol_1D_ext hcd1 hψ0_1
          (by rw [hx_ext.apply_zero]; exact hx₀_ne (by decide : (1 : Fin 4) ≠ 3))
          (fun t ht ↦ by
            have h1 := hd_coord 1 ht
            change HasDerivWithinAt (fun s ↦ x21R (x s))
              (x21R (am2ReducedField_ext sc op μ₁ μ₂ (x t))) (Ici 0) t at h1
            rw [am2ReducedField_ext_def, x21R_am2ReducedField, h0_eq t ht] at h1
            exact h1)
      intro t ht
      have h3 := hd_coord 3 ht
      change HasDerivWithinAt (fun s ↦ x22R (x s))
        (x22R (am2ReducedField_ext sc op μ₁ μ₂ (x t))) (Ici 0) t at h3
      rw [am2ReducedField_ext_def, x22R_am2ReducedField, h1_eq t ht, h2_eq t ht] at h3
      exact h3
  exact hno_dec c hc_pos _ hy_cont hy0 hyd hx_stay hx_bound

/-- Exact equivalence between `IsBranchLES` and `IsHurwitzStable` of `jacobian4D` at any reduced
steady state `xStar`. -/
theorem isBranchLES_iff_isHurwitzStable {sc : StoichCoeffs} {op : SerialOpParams}
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {xStar : State4} (hx : IsReducedEq sc op μ₁ μ₂ xStar) :
    IsBranchLES sc op μ₁ μ₂ xStar ↔ (jacobian4D sc op μ₁ μ₂ xStar).IsHurwitzStable :=
  ⟨fun h ↦ isHurwitzStable_of_isLocallyExponentiallyStable h₁ h₂ hx h.1,
   fun h ↦ isLES_of_diag_neg sc op h₁ h₂ hx ((jacobian4D_isHurwitzStable_iff _ _ _ _ _).mp h)⟩

/-- `IsBranchUnstable` rules out 4D `IsLocallyExponentiallyStable`. -/
theorem not_isLocallyExponentiallyStable_reduced_of_unstable {sc : StoichCoeffs}
    {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {xStar : State4}
    (hu : IsBranchUnstable sc op μ₁ μ₂ xStar) :
    ¬ IsLocallyExponentiallyStable (am2ReducedField_ext sc op μ₁ μ₂) xStar := by
  rintro ⟨-, δ, hδ, K, hK, α, hα, hdec⟩
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  refine hu.1 (ODE.isLyapunovStableOn_iff.mpr fun ε hε ↦ ?_)
  refine ⟨min δ (ε / K), lt_min hδ (div_pos hε hK_pos), fun x₀ _ hdist x hx t ht ↦ ?_⟩
  have hx_ext := ((isGlobalForwardODESol_am2ReducedField_iff sc op μ₁ μ₂ x₀ x).mpr
    hx).mono_domain (subset_univ _)
  rw [dist_eq_norm] at hdist ⊢
  have hd := hdec x hx_ext.continuousOn (fun s hs ↦ hx_ext.hasDerivWithinAt hs)
    (hx_ext.apply_zero ▸ hdist.trans_le (min_le_left _ _)) t ht
  rw [hx_ext.apply_zero] at hd
  have hle1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : ‖x t - xStar‖ ≤ K * ‖x₀ - xStar‖ :=
    hd.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK_pos.le hle1) (norm_nonneg _))
  have h2 : K * ‖x₀ - xStar‖ < K * (ε / K) :=
    mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hK_pos
  linarith [mul_div_cancel₀ ε hK_pos.ne']

/-- `IsBranchUnstable` rules out 8D `IsLocallyExponentiallyStable` on `liftToOmega`. -/
theorem not_isLocallyExponentiallyStable_serial_of_unstable {sc : StoichCoeffs}
    {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {xStar : State4}
    (hu : IsBranchUnstable sc op μ₁ μ₂ xStar) :
    ¬ IsLocallyExponentiallyStable (am2SerialField_ext sc op μ₁ μ₂)
      (liftToOmega sc op xStar) := by
  rintro ⟨-, δ, hδ, K, hK, α, hα, hdec⟩
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  refine hu.2.2.1 (ODE.isLyapunovStableOn_iff.mpr fun ε hε ↦ ?_)
  refine ⟨min δ (ε / K), lt_min hδ (div_pos hε hK_pos), fun ξ₀ _ hdist ξ hξ t ht ↦ ?_⟩
  have hsol := (((isGlobalForwardODESol_am2SerialField_iff sc op μ₁ μ₂ ξ₀ ξ).mpr
    (hξ.mono_domain fun _ hm ↦ hm.1)).mono_domain (subset_univ _))
  rw [dist_eq_norm] at hdist ⊢
  have hd := hdec ξ hsol.continuousOn (fun s hs ↦ hsol.hasDerivWithinAt hs)
    (hsol.apply_zero ▸ hdist.trans_le (min_le_left _ _)) t ht
  rw [hsol.apply_zero] at hd
  have hle1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : ‖ξ t - liftToOmega sc op xStar‖ ≤ K * ‖ξ₀ - liftToOmega sc op xStar‖ :=
    hd.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK_pos.le hle1) (norm_nonneg _))
  have h2 : K * ‖ξ₀ - liftToOmega sc op xStar‖ < K * (ε / K) :=
    mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hK_pos
  linarith [mul_div_cancel₀ ε hK_pos.ne']

/-- Mutual exclusivity of `IsBranchLES` and `IsBranchUnstable`. -/
theorem not_isBranchLES_and_isBranchUnstable {sc : StoichCoeffs} {op : SerialOpParams}
    {μ₁ μ₂ : ℝ → ℝ} {xStar : State4} :
    ¬ (IsBranchLES sc op μ₁ μ₂ xStar ∧ IsBranchUnstable sc op μ₁ μ₂ xStar) :=
  fun ⟨hles, hu⟩ ↦ not_isLocallyExponentiallyStable_reduced_of_unstable hu hles.1

/-! ## 2. Steady-State Family Status Predicates -/

/-- Washout steady state `E_{00}^{00}` is locally exponentially stable (`'S'`). -/
def E00_00_LES (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) : Prop :=
  IsReducedEq sc op μ₁ μ₂ eqE00_00 ∧ IsBranchLES sc op μ₁ μ₂ eqE00_00

/-- Washout steady state `E_{00}^{00}` is nonlinearly Lyapunov unstable (`'U'`). -/
def E00_00_Unstable (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) : Prop :=
  IsReducedEq sc op μ₁ μ₂ eqE00_00 ∧ IsBranchUnstable sc op μ₁ μ₂ eqE00_00

/-- Steady state `E_{00}^{01}` does not exist with `x_{22} > 0` (`blank`). -/
def E00_01_Absent (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (s₂m : ℝ) : Prop :=
  ¬ (IsReducedEq sc op μ₁ μ₂ (eqE00_01 sc op μ₂ s₂m) ∧ 0 < x22R (eqE00_01 sc op μ₂ s₂m))

/-- Steady state `E_{00}^{01}` exists and is locally exponentially stable (`'S'`). -/
def E00_01_LES (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (s₂m : ℝ) : Prop :=
  IsReducedEq sc op μ₁ μ₂ (eqE00_01 sc op μ₂ s₂m) ∧ 0 < x22R (eqE00_01 sc op μ₂ s₂m) ∧
    IsBranchLES sc op μ₁ μ₂ (eqE00_01 sc op μ₂ s₂m)

/-- Steady state `E_{00}^{01}` exists and is nonlinearly Lyapunov unstable (`'U'`). -/
def E00_01_Unstable (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (s₂m : ℝ) : Prop :=
  IsReducedEq sc op μ₁ μ₂ (eqE00_01 sc op μ₂ s₂m) ∧ 0 < x22R (eqE00_01 sc op μ₂ s₂m) ∧
    IsBranchUnstable sc op μ₁ μ₂ (eqE00_01 sc op μ₂ s₂m)

/-- Steady state `E_{00}^{02}` does not exist with `x_{22} > 0` (`blank`). -/
def E00_02_Absent (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (s₂m : ℝ) : Prop :=
  ¬ (IsReducedEq sc op μ₁ μ₂ (eqE00_02 sc op μ₂ s₂m) ∧ 0 < x22R (eqE00_02 sc op μ₂ s₂m))

/-- Steady state `E_{00}^{02}` exists and is nonlinearly Lyapunov unstable (`'U'`). -/
def E00_02_Unstable (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (s₂m : ℝ) : Prop :=
  IsReducedEq sc op μ₁ μ₂ (eqE00_02 sc op μ₂ s₂m) ∧ 0 < x22R (eqE00_02 sc op μ₂ s₂m) ∧
    IsBranchUnstable sc op μ₁ μ₂ (eqE00_02 sc op μ₂ s₂m)

/-- Steady state `E_{00}^{10}` does not exist with `x_{12} > 0` (`blank`). -/
def E00_10_Absent (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ : ℝ) : Prop :=
  ¬ (IsReducedEq sc op μ₁ μ₂ (eqE00_10 sc op μ₁ m₁) ∧ 0 < x12R (eqE00_10 sc op μ₁ m₁))

/-- Steady state `E_{00}^{10}` exists and is locally exponentially stable (`'S'`). -/
def E00_10_LES (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ : ℝ) : Prop :=
  IsReducedEq sc op μ₁ μ₂ (eqE00_10 sc op μ₁ m₁) ∧ 0 < x12R (eqE00_10 sc op μ₁ m₁) ∧
    IsBranchLES sc op μ₁ μ₂ (eqE00_10 sc op μ₁ m₁)

/-- Steady state `E_{00}^{10}` exists and is nonlinearly Lyapunov unstable (`'U'`). -/
def E00_10_Unstable (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ : ℝ) : Prop :=
  IsReducedEq sc op μ₁ μ₂ (eqE00_10 sc op μ₁ m₁) ∧ 0 < x12R (eqE00_10 sc op μ₁ m₁) ∧
    IsBranchUnstable sc op μ₁ μ₂ (eqE00_10 sc op μ₁ m₁)

/-- Steady state `E_{00}^{11}` does not exist (`blank`). -/
def E00_11_Absent (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Prop :=
  ¬ (IsReducedEq sc op μ₁ μ₂ (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) ∧
    0 < x12R (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) ∧ 0 < x22R (eqE00_11 sc op μ₁ μ₂ m₁ s₂m))

/-- Steady state `E_{00}^{11}` exists and is locally exponentially stable (`'S'`). -/
def E00_11_LES (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Prop :=
  IsReducedEq sc op μ₁ μ₂ (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) ∧
    0 < x12R (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) ∧ 0 < x22R (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) ∧
    IsBranchLES sc op μ₁ μ₂ (eqE00_11 sc op μ₁ μ₂ m₁ s₂m)

/-- Steady state `E_{00}^{11}` exists and is nonlinearly Lyapunov unstable (`'U'`). -/
def E00_11_Unstable (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  IsReducedEq sc op μ₁ μ₂ (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) ∧
    0 < x12R (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) ∧ 0 < x22R (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) ∧
    IsBranchUnstable sc op μ₁ μ₂ (eqE00_11 sc op μ₁ μ₂ m₁ s₂m)

/-- Steady state `E_{00}^{12}` does not exist (`blank`). -/
def E00_12_Absent (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Prop :=
  ¬ (IsReducedEq sc op μ₁ μ₂ (eqE00_12 sc op μ₁ μ₂ m₁ s₂m) ∧
    0 < x12R (eqE00_12 sc op μ₁ μ₂ m₁ s₂m) ∧ 0 < x22R (eqE00_12 sc op μ₁ μ₂ m₁ s₂m))

/-- Steady state `E_{00}^{12}` exists and is nonlinearly Lyapunov unstable (`'U'`). -/
def E00_12_Unstable (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  IsReducedEq sc op μ₁ μ₂ (eqE00_12 sc op μ₁ μ₂ m₁ s₂m) ∧
    0 < x12R (eqE00_12 sc op μ₁ μ₂ m₁ s₂m) ∧ 0 < x22R (eqE00_12 sc op μ₁ μ₂ m₁ s₂m) ∧
    IsBranchUnstable sc op μ₁ μ₂ (eqE00_12 sc op μ₁ μ₂ m₁ s₂m)

/-- Steady state `E_{10}^{10}` does not exist (`blank`). -/
def E10_10_Absent (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ : ℝ) : Prop :=
  ¬ (IsReducedEq sc op μ₁ μ₂ (eqE10_10 sc op μ₁ m₁) ∧
    0 < x11R (eqE10_10 sc op μ₁ m₁) ∧ 0 < x12R (eqE10_10 sc op μ₁ m₁))

/-- Steady state `E_{10}^{10}` exists and is locally exponentially stable (`'S'`). -/
def E10_10_LES (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ : ℝ) : Prop :=
  IsReducedEq sc op μ₁ μ₂ (eqE10_10 sc op μ₁ m₁) ∧
    0 < x11R (eqE10_10 sc op μ₁ m₁) ∧ 0 < x12R (eqE10_10 sc op μ₁ m₁) ∧
    IsBranchLES sc op μ₁ μ₂ (eqE10_10 sc op μ₁ m₁)

/-- Steady state `E_{10}^{10}` exists and is nonlinearly Lyapunov unstable (`'U'`). -/
def E10_10_Unstable (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ : ℝ) : Prop :=
  IsReducedEq sc op μ₁ μ₂ (eqE10_10 sc op μ₁ m₁) ∧
    0 < x11R (eqE10_10 sc op μ₁ m₁) ∧ 0 < x12R (eqE10_10 sc op μ₁ m₁) ∧
    IsBranchUnstable sc op μ₁ μ₂ (eqE10_10 sc op μ₁ m₁)

/-- Steady state `E_{10}^{11}` does not exist (`blank`). -/
def E10_11_Absent (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Prop :=
  ¬ (IsReducedEq sc op μ₁ μ₂ (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) ∧
    0 < x11R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) ∧ 0 < x12R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) ∧
    0 < x22R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m))

/-- Steady state `E_{10}^{11}` exists and is locally exponentially stable (`'S'`). -/
def E10_11_LES (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Prop :=
  IsReducedEq sc op μ₁ μ₂ (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) ∧
    0 < x11R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) ∧ 0 < x12R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) ∧
    0 < x22R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) ∧
    IsBranchLES sc op μ₁ μ₂ (eqE10_11 sc op μ₁ μ₂ m₁ s₂m)

/-- Steady state `E_{10}^{11}` exists and is nonlinearly Lyapunov unstable (`'U'`). -/
def E10_11_Unstable (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  IsReducedEq sc op μ₁ μ₂ (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) ∧
    0 < x11R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) ∧ 0 < x12R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) ∧
    0 < x22R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) ∧
    IsBranchUnstable sc op μ₁ μ₂ (eqE10_11 sc op μ₁ μ₂ m₁ s₂m)

/-- Steady state `E_{10}^{12}` does not exist (`blank`). -/
def E10_12_Absent (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Prop :=
  ¬ (IsReducedEq sc op μ₁ μ₂ (eqE10_12 sc op μ₁ μ₂ m₁ s₂m) ∧
    0 < x11R (eqE10_12 sc op μ₁ μ₂ m₁ s₂m) ∧ 0 < x12R (eqE10_12 sc op μ₁ μ₂ m₁ s₂m) ∧
    0 < x22R (eqE10_12 sc op μ₁ μ₂ m₁ s₂m))

/-- Steady state `E_{10}^{12}` exists and is nonlinearly Lyapunov unstable (`'U'`). -/
def E10_12_Unstable (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  IsReducedEq sc op μ₁ μ₂ (eqE10_12 sc op μ₁ μ₂ m₁ s₂m) ∧
    0 < x11R (eqE10_12 sc op μ₁ μ₂ m₁ s₂m) ∧ 0 < x12R (eqE10_12 sc op μ₁ μ₂ m₁ s₂m) ∧
    0 < x22R (eqE10_12 sc op μ₁ μ₂ m₁ s₂m) ∧
    IsBranchUnstable sc op μ₁ μ₂ (eqE10_12 sc op μ₁ μ₂ m₁ s₂m)

/-- Steady state `E_{01}^{01}` does not exist (`blank`). -/
def E01_01_Absent (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (s₂m : ℝ) : Prop :=
  ¬ (IsReducedEq sc op μ₁ μ₂ (eqE01_01 sc op μ₂ s₂m) ∧
    0 < x21R (eqE01_01 sc op μ₂ s₂m) ∧ 0 < x22R (eqE01_01 sc op μ₂ s₂m))

/-- Steady state `E_{01}^{01}` exists and is locally exponentially stable (`'S'`). -/
def E01_01_LES (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (s₂m : ℝ) : Prop :=
  IsReducedEq sc op μ₁ μ₂ (eqE01_01 sc op μ₂ s₂m) ∧
    0 < x21R (eqE01_01 sc op μ₂ s₂m) ∧ 0 < x22R (eqE01_01 sc op μ₂ s₂m) ∧
    IsBranchLES sc op μ₁ μ₂ (eqE01_01 sc op μ₂ s₂m)

/-- Steady state `E_{01}^{01}` exists and is nonlinearly Lyapunov unstable (`'U'`). -/
def E01_01_Unstable (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (s₂m : ℝ) : Prop :=
  IsReducedEq sc op μ₁ μ₂ (eqE01_01 sc op μ₂ s₂m) ∧
    0 < x21R (eqE01_01 sc op μ₂ s₂m) ∧ 0 < x22R (eqE01_01 sc op μ₂ s₂m) ∧
    IsBranchUnstable sc op μ₁ μ₂ (eqE01_01 sc op μ₂ s₂m)

/-- Family `\mathcal{E}_{02}^{01}` has no branches (`blank`). -/
def E02_01_Absent (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (s₂m : ℝ) : Prop :=
  ¬ ∃ x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE02_01At sc op μ₂ s₂m x22) ∧
    0 < x21R (eqE02_01At sc op μ₂ s₂m x22) ∧ 0 < x22

/-- Family `\mathcal{E}_{02}^{01}` exists and every branch is unstable (`'U'`). -/
def E02_01_Unstable (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (s₂m : ℝ) : Prop :=
  (∃ x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE02_01At sc op μ₂ s₂m x22) ∧
      0 < x21R (eqE02_01At sc op μ₂ s₂m x22) ∧ 0 < x22) ∧
    ∀ x22 : ℝ, (IsReducedEq sc op μ₁ μ₂ (eqE02_01At sc op μ₂ s₂m x22) ∧
        0 < x21R (eqE02_01At sc op μ₂ s₂m x22) ∧ 0 < x22) →
      IsBranchUnstable sc op μ₁ μ₂ (eqE02_01At sc op μ₂ s₂m x22)

/-- Family `\mathcal{E}_{01}^{11}` has no branches (`blank`). -/
def E01_11_Absent (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  ¬ ∃ x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
    0 < x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
    0 < x12R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22

/-- Unconditional `'S'`-cell status for `\mathcal{E}_{01}^{11}`: at least one branch exists, and
upper-chemostat stability (`S_1^{in} < \lambda_1^1`, `D < D_1^m`) holds so every branch with
`f_3'(x_{22}) < g_2'(x_{22})` is `IsBranchLES` while every branch with
`g_2'(x_{22}) < f_3'(x_{22})` is `IsBranchUnstable`. -/
def E01_11_Stabilizable (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  (∃ x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) ∧
    (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁ ∧ op.D < op.r₁ * μ₂ s₂m ∧
    ∀ x22 : ℝ, (IsReducedEq sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) →
      (deriv (f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) x22 <
          deriv (g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)) x22 →
        IsBranchLES sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22)) ∧
      (deriv (g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)) x22 <
          deriv (f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) x22 →
        IsBranchUnstable sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22))

/-- Unique-branch `IsBranchLES` status for `\mathcal{E}_{01}^{11}`. -/
def E01_11_UniqueLES (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  ∃! x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
    0 < x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
    0 < x12R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22 ∧
    IsBranchLES sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22)

/-- Family `\mathcal{E}_{01}^{11}` exists and every branch is unstable (`'U'`). -/
def E01_11_Unstable (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  (∃ x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) ∧
    ∀ x22 : ℝ, (IsReducedEq sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) →
      IsBranchUnstable sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22)

/-- Family `\mathcal{E}_{02}^{11}` has no branches (`blank`). -/
def E02_11_Absent (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  ¬ ∃ x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
    0 < x21R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
    0 < x12R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22

/-- Family `\mathcal{E}_{02}^{11}` exists and every branch is unstable (`'U'`). -/
def E02_11_Unstable (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  (∃ x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) ∧
    ∀ x22 : ℝ, (IsReducedEq sc op μ₁ μ₂ (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) →
      IsBranchUnstable sc op μ₁ μ₂ (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22)

/-- Coexistence family `\mathcal{E}_{11}^{11}` has no branches (`blank`). -/
def E11_11_Absent (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  ¬ ∃ x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
    0 < x11R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
    0 < x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
    0 < x12R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22

/-- Unconditional `'S'`-cell status for `\mathcal{E}_{11}^{11}`: at least one branch exists, and
`D < D_1^m` holds so every branch with `f_3'(x_{22}) < g_2'(x_{22})` is `IsBranchLES` while every
branch with `g_2'(x_{22}) < f_3'(x_{22})` is `IsBranchUnstable`. -/
def E11_11_Stabilizable (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  (∃ x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x11R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) ∧
    op.D < op.r₁ * μ₂ s₂m ∧
    ∀ x22 : ℝ, (IsReducedEq sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x11R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) →
      (deriv (f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁)) x22 <
          deriv (g2Fun op (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0))) x22 →
        IsBranchLES sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22)) ∧
      (deriv (g2Fun op (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0))) x22 <
          deriv (f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁)) x22 →
        IsBranchUnstable sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22))

/-- Unique-branch `IsBranchLES` status for `\mathcal{E}_{11}^{11}`. -/
def E11_11_UniqueLES (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  ∃! x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
    0 < x11R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
    0 < x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
    0 < x12R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22 ∧
    IsBranchLES sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22)

/-- Family `\mathcal{E}_{12}^{11}` has no branches (`blank`). -/
def E12_11_Absent (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  ¬ ∃ x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
    0 < x11R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
    0 < x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
    0 < x12R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22

/-- Family `\mathcal{E}_{12}^{11}` exists and every branch is unstable (`'U'`). -/
def E12_11_Unstable (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  (∃ x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x11R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) ∧
    ∀ x22 : ℝ, (IsReducedEq sc op μ₁ μ₂ (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x11R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) →
      IsBranchUnstable sc op μ₁ μ₂ (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22)

/-! ## 3. Atomic Curve-Inequality Bridge Lemmas and Coexistence Upgrades -/

private lemma notMem_Icc_of_lt_or_gt {α : Type*} [LinearOrder α] {x a b : α} (h : x < a ∨ b < x) :
    x ∉ Icc a b :=
  fun hm ↦ h.elim (fun h1 ↦ h1.not_ge hm.1) (fun h2 ↦ h2.not_ge hm.2)

section AtomicBridges

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
  (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
include h₁ h₂

theorem e00_00_les_of
    (hs1 : (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁))
    (h1 : (op.s2In : WithTop ℝ) < lambda21One op μ₂ s₂m ∨
      lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (h2 : (op.s2In : WithTop ℝ) < lambda21Two op μ₂ s₂m ∨
      lambda22Two op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    E00_00_LES sc op μ₁ μ₂ :=
  ⟨isReducedEq_eqE00_00 sc op μ₁ μ₂,
    isLES_E00_00_of_cond h₁ h₂ hs1 (notMem_Icc_of_lt_or_gt h1) (notMem_Icc_of_lt_or_gt h2)⟩

theorem e00_00_unstable_of
    (h : min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) < (op.s1In : WithTop ℝ) ∨
      (lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        (op.s2In : WithTop ℝ) < lambda22One op μ₂ s₂m) ∨
      (lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        (op.s2In : WithTop ℝ) < lambda22Two op μ₂ s₂m)) :
    E00_00_Unstable sc op μ₁ μ₂ :=
  ⟨isReducedEq_eqE00_00 sc op μ₁ μ₂, unstable_E00_00_of_cond h₁ h₂ h⟩

theorem e00_01_absent_of (hle : (op.s2In : WithTop ℝ) ≤ lambda21Two op μ₂ s₂m) :
    E00_01_Absent sc op μ₁ μ₂ s₂m :=
  fun h ↦ hle.not_gt ((isReducedEq_eqE00_01_iff h₁ h₂).mp h)

theorem e00_01_les_of (hlt : lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hD : op.D < op.r₂ * μ₂ s₂m)
    (hs1 : (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁))
    (hs21 : (op.s2In : WithTop ℝ) < lambda21One op μ₂ s₂m ∨
      lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    E00_01_LES sc op μ₁ μ₂ s₂m :=
  let hE := (isReducedEq_eqE00_01_iff (sc := sc) h₁ h₂).mpr hlt
  ⟨hE.1, hE.2, isLES_E00_01_of_cond h₁ h₂ hlt hD hs1 (notMem_Icc_of_lt_or_gt hs21)⟩

theorem e00_01_unstable_of (hlt : lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (h : min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) < (op.s1In : WithTop ℝ) ∨
      (lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        (op.s2In : WithTop ℝ) < lambda22One op μ₂ s₂m)) :
    E00_01_Unstable sc op μ₁ μ₂ s₂m :=
  let hE := (isReducedEq_eqE00_01_iff (sc := sc) h₁ h₂).mpr hlt
  ⟨hE.1, hE.2, unstable_E00_01_of_cond h₁ h₂ hlt h⟩

theorem e00_02_absent_of (hle : (op.s2In : WithTop ℝ) ≤ lambda22Two op μ₂ s₂m) :
    E00_02_Absent sc op μ₁ μ₂ s₂m :=
  fun h ↦ hle.not_gt ((isReducedEq_eqE00_02_iff h₁ h₂).mp h)

theorem e00_02_unstable_of (hlt : lambda22Two op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    E00_02_Unstable sc op μ₁ μ₂ s₂m :=
  let hE := (isReducedEq_eqE00_02_iff (sc := sc) h₁ h₂).mpr hlt
  ⟨hE.1, hE.2, (unstable_E00_02 h₁ h₂ hlt).2.2⟩

theorem e00_10_absent_of (hle : (op.s1In : WithTop ℝ) ≤ lambda1Two op μ₁ m₁) :
    E00_10_Absent sc op μ₁ μ₂ m₁ :=
  fun h ↦ hle.not_gt ((isReducedEq_eqE00_10_iff h₁ h₂).mp h)

theorem e00_10_les_of (hl12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hs1 : (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁)
    (hs21 : (op.s2In : WithTop ℝ) < lambda21One op μ₂ s₂m ∨
      lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hlo : op.r₂ * μ₂ s₂m < op.D ∨
      ((op.s1In : WithTop ℝ) < F21 sc op μ₁ μ₂ m₁ s₂m ∨
        F22 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ))) :
    E00_10_LES sc op μ₁ μ₂ m₁ :=
  let hE := (isReducedEq_eqE00_10_iff (sc := sc) h₁ h₂).mpr hl12
  ⟨hE.1, hE.2, isLES_E00_10_of_cond h₁ h₂ hl12 hs1 (notMem_Icc_of_lt_or_gt hs21)
    ((e00_10_lower_cond_iff h₂ hl12).mpr hlo)⟩

private lemma btwn_lambda2Two_of_btwn_F2 (hl12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hF : F21 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧
      (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m) :
    lambda21Two op μ₂ s₂m <
        ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) : ℝ) :
          WithTop ℝ) ∧
      ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) : ℝ) :
        WithTop ℝ) < lambda22Two op μ₂ s₂m := by
  have _ := h₁; have _ := hl12
  obtain ⟨hl1_ne, hl21_ne⟩ := (Fcurve_ne_top_iff sc op.s2In _ _).mp
    (ne_top_of_lt (F21_def sc op μ₁ μ₂ m₁ s₂m ▸ hF.1))
  have hD_le : op.D ≤ op.r₂ * μ₂ s₂m := (lambda21Two_ne_top_iff op h₂).mp hl21_ne
  obtain ⟨s₁, hs₁⟩ := WithTop.ne_top_iff_exists.mp hl1_ne
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hl21_ne
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp ((lambda22Two_ne_top_iff op h₂).mpr hD_le)
  have hf1 : s₁ + (sc.k₁ / sc.k₂) * (a - op.s2In) < op.s1In := by
    have h := hF.1; rwa [F21_def, ← hs₁, ← ha, Fcurve_coe_coe, WithTop.coe_lt_coe] at h
  have hf2 : op.s1In < s₁ + (sc.k₁ / sc.k₂) * (b - op.s2In) := by
    have h := hF.2; rwa [F22_def, ← hs₁, ← hb, Fcurve_coe_coe, WithTop.coe_lt_coe] at h
  rw [← hs₁, ← ha, ← hb, WithTop.untopD_coe, WithTop.coe_lt_coe, WithTop.coe_lt_coe]
  have hk : 0 < sc.k₂ / sc.k₁ := div_pos sc.k₂_pos sc.k₁_pos
  have hmul1 := mul_lt_mul_of_pos_left (show (sc.k₁ / sc.k₂) * (a - op.s2In) < op.s1In - s₁ by
    linarith) hk
  have hmul2 := mul_lt_mul_of_pos_left (show op.s1In - s₁ < (sc.k₁ / sc.k₂) * (b - op.s2In) by
    linarith) hk
  have heq1 : (sc.k₂ / sc.k₁) * ((sc.k₁ / sc.k₂) * (a - op.s2In)) = a - op.s2In := by
    field_simp [sc.k₁_ne_zero, sc.k₂_ne_zero]
  have heq2 : (sc.k₂ / sc.k₁) * ((sc.k₁ / sc.k₂) * (b - op.s2In)) = b - op.s2In := by
    field_simp [sc.k₁_ne_zero, sc.k₂_ne_zero]
  exact ⟨by linarith, by linarith⟩

theorem e00_10_unstable_of (hl12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (h : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∨
      (lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        (op.s2In : WithTop ℝ) < lambda22One op μ₂ s₂m) ∨
      (F21 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧
        (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m)) :
    E00_10_Unstable sc op μ₁ μ₂ m₁ :=
  let hE := (isReducedEq_eqE00_10_iff (sc := sc) h₁ h₂).mpr hl12
  ⟨hE.1, hE.2, unstable_E00_10_of_cond h₁ h₂ hl12 <|
    h.elim Or.inl (fun h' ↦ Or.inr (h'.elim Or.inl fun hF ↦
      Or.inr (btwn_lambda2Two_of_btwn_F2 h₁ h₂ hl12 hF)))⟩

theorem e00_11_absent_of
    (hle : (op.s1In : WithTop ℝ) ≤ max (lambda1Two op μ₁ m₁) (F21 sc op μ₁ μ₂ m₁ s₂m)) :
    E00_11_Absent sc op μ₁ μ₂ m₁ s₂m :=
  fun h ↦ hle.not_gt ((isReducedEq_eqE00_11_iff h₁ h₂).mp h)

theorem e00_11_les_of
    (hmax : max (lambda1Two op μ₁ m₁) (F21 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ))
    (hD : op.D < op.r₂ * μ₂ s₂m) (hs1 : (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁)
    (hs21 : (op.s2In : WithTop ℝ) < lambda21One op μ₂ s₂m ∨
      lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    E00_11_LES sc op μ₁ μ₂ m₁ s₂m :=
  let hE := (isReducedEq_eqE00_11_iff (sc := sc) h₁ h₂).mpr hmax
  ⟨hE.1, hE.2.1, hE.2.2, isLES_E00_11_of_cond h₁ h₂ hmax hD hs1 (notMem_Icc_of_lt_or_gt hs21)⟩

theorem e00_11_unstable_of
    (hmax : max (lambda1Two op μ₁ m₁) (F21 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ))
    (h : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∨
      (lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        (op.s2In : WithTop ℝ) < lambda22One op μ₂ s₂m)) :
    E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m :=
  let hE := (isReducedEq_eqE00_11_iff (sc := sc) h₁ h₂).mpr hmax
  ⟨hE.1, hE.2.1, hE.2.2, unstable_E00_11_of_cond h₁ h₂ hmax h⟩

theorem e00_12_absent_of
    (hle : (op.s1In : WithTop ℝ) ≤ max (lambda1Two op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m)) :
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m :=
  fun h ↦ hle.not_gt ((isReducedEq_eqE00_12_iff h₁ h₂).mp h)

theorem e00_12_unstable_of
    (hmax : max (lambda1Two op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ)) :
    E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m :=
  let hE := (isReducedEq_eqE00_12_iff (sc := sc) h₁ h₂).mpr hmax
  ⟨hE.1, hE.2.1, hE.2.2, (unstable_E00_12 h₁ h₂ hmax).2.2⟩

theorem e10_10_absent_of (hle : (op.s1In : WithTop ℝ) ≤ lambda1One op μ₁ m₁) :
    E10_10_Absent sc op μ₁ μ₂ m₁ :=
  fun h ↦ hle.not_gt ((isReducedEq_eqE10_10_iff h₁ h₂).mp h)

theorem e10_10_les_of (hl11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hup : op.r₁ * μ₂ s₂m < op.D ∨
      ((op.s1In : WithTop ℝ) < F11 sc op μ₁ μ₂ m₁ s₂m ∨
        F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ)))
    (hphi : phi1 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ) ∨
      (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m) :
    E10_10_LES sc op μ₁ μ₂ m₁ :=
  let hE := (isReducedEq_eqE10_10_iff (sc := sc) h₁ h₂).mpr hl11
  ⟨hE.1, hE.2.1, hE.2.2, isLES_E10_10_of_cond h₁ h₂ hl11
    ((e10_10_upper_cond_iff h₂ hl11).mpr hup) hphi⟩

private lemma btwn_lambda2One_of_btwn_F1 (hl11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hF : F11 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧
      (op.s1In : WithTop ℝ) < F12 sc op μ₁ μ₂ m₁ s₂m) :
    lambda21One op μ₂ s₂m <
        ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1One op μ₁ m₁).untopD 0) : ℝ) :
          WithTop ℝ) ∧
      ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1One op μ₁ m₁).untopD 0) : ℝ) :
        WithTop ℝ) < lambda22One op μ₂ s₂m := by
  have _ := h₁; have _ := hl11
  obtain ⟨hl1_ne, hl21_ne⟩ := (Fcurve_ne_top_iff sc op.s2In _ _).mp
    (ne_top_of_lt (F11_def sc op μ₁ μ₂ m₁ s₂m ▸ hF.1))
  have hD_le : op.D ≤ op.r₁ * μ₂ s₂m := (lambda21One_ne_top_iff op h₂).mp hl21_ne
  obtain ⟨s₁, hs₁⟩ := WithTop.ne_top_iff_exists.mp hl1_ne
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hl21_ne
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp ((lambda22One_ne_top_iff op h₂).mpr hD_le)
  have hf1 : s₁ + (sc.k₁ / sc.k₂) * (a - op.s2In) < op.s1In := by
    have h := hF.1; rwa [F11_def, ← hs₁, ← ha, Fcurve_coe_coe, WithTop.coe_lt_coe] at h
  have hf2 : op.s1In < s₁ + (sc.k₁ / sc.k₂) * (b - op.s2In) := by
    have h := hF.2; rwa [F12_def, ← hs₁, ← hb, Fcurve_coe_coe, WithTop.coe_lt_coe] at h
  rw [← hs₁, ← ha, ← hb, WithTop.untopD_coe, WithTop.coe_lt_coe, WithTop.coe_lt_coe]
  have hk : 0 < sc.k₂ / sc.k₁ := div_pos sc.k₂_pos sc.k₁_pos
  have hmul1 := mul_lt_mul_of_pos_left (show (sc.k₁ / sc.k₂) * (a - op.s2In) < op.s1In - s₁ by
    linarith) hk
  have hmul2 := mul_lt_mul_of_pos_left (show op.s1In - s₁ < (sc.k₁ / sc.k₂) * (b - op.s2In) by
    linarith) hk
  have heq1 : (sc.k₂ / sc.k₁) * ((sc.k₁ / sc.k₂) * (a - op.s2In)) = a - op.s2In := by
    field_simp [sc.k₁_ne_zero, sc.k₂_ne_zero]
  have heq2 : (sc.k₂ / sc.k₁) * ((sc.k₁ / sc.k₂) * (b - op.s2In)) = b - op.s2In := by
    field_simp [sc.k₁_ne_zero, sc.k₂_ne_zero]
  exact ⟨by linarith, by linarith⟩

theorem e10_10_unstable_of (hl11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (h : (F11 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧
        (op.s1In : WithTop ℝ) < F12 sc op μ₁ μ₂ m₁ s₂m) ∨
      ((0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m ∧
        phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ))) :
    E10_10_Unstable sc op μ₁ μ₂ m₁ :=
  let hE := (isReducedEq_eqE10_10_iff (sc := sc) h₁ h₂).mpr hl11
  ⟨hE.1, hE.2.1, hE.2.2, unstable_E10_10_of_cond h₁ h₂ hl11 <|
    h.elim (fun hF ↦ Or.inl (btwn_lambda2One_of_btwn_F1 h₁ h₂ hl11 hF)) Or.inr⟩

theorem e10_11_absent_of
    (h : (op.s1In : WithTop ℝ) ≤ lambda1One op μ₁ m₁ ∨ phi1 sc op μ₁ μ₂ m₁ s₂m ≤ 0) :
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m := fun hE ↦
  let ⟨hl1, hp1⟩ := (isReducedEq_eqE10_11_iff h₁ h₂).mp hE
  h.elim (fun hle ↦ hle.not_gt hl1) (fun hle ↦ hle.not_gt hp1)

theorem e10_11_les_of (hl11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hphi : (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m) (hD : op.D < op.r₂ * μ₂ s₂m)
    (hup : op.r₁ * μ₂ s₂m < op.D ∨
      ((op.s1In : WithTop ℝ) < F11 sc op μ₁ μ₂ m₁ s₂m ∨
        F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ))) :
    E10_11_LES sc op μ₁ μ₂ m₁ s₂m :=
  let hE := (isReducedEq_eqE10_11_iff (sc := sc) h₁ h₂).mpr ⟨hl11, hphi⟩
  ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2,
    isLES_E10_11_of_cond h₁ h₂ hl11 hphi hD ((e10_10_upper_cond_iff h₂ hl11).mpr hup)⟩

theorem e10_11_unstable_of (hl11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hphi : (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m)
    (hF : F11 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧
      (op.s1In : WithTop ℝ) < F12 sc op μ₁ μ₂ m₁ s₂m) :
    E10_11_Unstable sc op μ₁ μ₂ m₁ s₂m :=
  let hE := (isReducedEq_eqE10_11_iff (sc := sc) h₁ h₂).mpr ⟨hl11, hphi⟩
  ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2,
    unstable_E10_11_of_cond h₁ h₂ hl11 hphi (btwn_lambda2One_of_btwn_F1 h₁ h₂ hl11 hF)⟩

theorem e10_12_absent_of
    (h : (op.s1In : WithTop ℝ) ≤ lambda1One op μ₁ m₁ ∨ phi2 sc op μ₁ μ₂ m₁ s₂m ≤ 0) :
    E10_12_Absent sc op μ₁ μ₂ m₁ s₂m := fun hE ↦
  let ⟨hl1, hp2⟩ := (isReducedEq_eqE10_12_iff h₁ h₂).mp hE
  h.elim (fun hle ↦ hle.not_gt hl1) (fun hle ↦ hle.not_gt hp2)

theorem e10_12_unstable_of (hl11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hp2 : (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m) :
    E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m :=
  let hE := (isReducedEq_eqE10_12_iff (sc := sc) h₁ h₂).mpr ⟨hl11, hp2⟩
  ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2, (unstable_E10_12 h₁ h₂ hl11 hp2).2.2⟩

theorem e01_01_absent_of (hle : (op.s2In : WithTop ℝ) ≤ lambda21One op μ₂ s₂m) :
    E01_01_Absent sc op μ₁ μ₂ s₂m :=
  fun h ↦ hle.not_gt ((isReducedEq_eqE01_01_iff h₁ h₂).mp h)

theorem e01_01_les_of (hl21 : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hD : op.D < op.r₁ * μ₂ s₂m)
    (hs1 : (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁)) :
    E01_01_LES sc op μ₁ μ₂ s₂m :=
  let hE := (isReducedEq_eqE01_01_iff (sc := sc) h₁ h₂).mpr hl21
  ⟨hE.1, hE.2.1, hE.2.2, isLES_E01_01_of_cond h₁ h₂ hl21 hD hs1⟩

theorem e01_01_unstable_of (hl21 : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hs1 : min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) < (op.s1In : WithTop ℝ)) :
    E01_01_Unstable sc op μ₁ μ₂ s₂m :=
  let hE := (isReducedEq_eqE01_01_iff (sc := sc) h₁ h₂).mpr hl21
  ⟨hE.1, hE.2.1, hE.2.2, unstable_E01_01_of_cond h₁ h₂ hl21 hs1⟩

theorem e02_01_absent_of (hle : (op.s2In : WithTop ℝ) ≤ lambda22One op μ₂ s₂m) :
    E02_01_Absent sc op μ₁ μ₂ s₂m :=
  fun h ↦ hle.not_gt ((exists_isReducedEq_E02_01_iff h₁ h₂).mp h)

theorem e02_01_unstable_of (hlt : lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    E02_01_Unstable sc op μ₁ μ₂ s₂m :=
  ⟨(exists_isReducedEq_E02_01_iff h₁ h₂).mpr hlt, fun _ hE ↦ (unstable_E02_01 h₁ h₂ hE).2.2⟩

theorem e01_11_absent_of
    (h : (op.s1In : WithTop ℝ) ≤ lambda1Two op μ₁ m₁ ∨
      (op.s2In : WithTop ℝ) ≤ lambda21One op μ₂ s₂m) :
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m := fun hE ↦
  let ⟨hl12, hl21⟩ := (exists_isReducedEq_E01_11_iff h₁ h₂).mp hE
  h.elim (fun hle ↦ hle.not_gt hl12) (fun hle ↦ hle.not_gt hl21)

theorem e01_11_stabilizable_of (hl12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hl21 : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hs1 : (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁) (hD : op.D < op.r₁ * μ₂ s₂m) :
    E01_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m :=
  ⟨(exists_isReducedEq_E01_11_iff h₁ h₂).mpr ⟨hl12, hl21⟩, hs1, hD, fun _ hE ↦
    ⟨isLES_E01_11At_of_cond h₁ h₂ hE hs1 hD,
     fun hgt ↦ unstable_E01_11At_of_cond h₁ h₂ hE (Or.inr hgt)⟩⟩

theorem e01_11_unstable_of (hl12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hl21 : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hs1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m :=
  ⟨(exists_isReducedEq_E01_11_iff h₁ h₂).mpr ⟨hl12, hl21⟩,
    fun _ hE ↦ unstable_E01_11At_of_cond h₁ h₂ hE (Or.inl hs1)⟩

theorem e02_11_absent_of
    (h : (op.s1In : WithTop ℝ) ≤ lambda1Two op μ₁ m₁ ∨
      (op.s2In : WithTop ℝ) ≤ lambda22One op μ₂ s₂m) :
    E02_11_Absent sc op μ₁ μ₂ m₁ s₂m := fun hE ↦
  let ⟨hl12, hl22⟩ := (exists_isReducedEq_E02_11_iff h₁ h₂).mp hE
  h.elim (fun hle ↦ hle.not_gt hl12) (fun hle ↦ hle.not_gt hl22)

theorem e02_11_unstable_of (hl12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hl22 : lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    E02_11_Unstable sc op μ₁ μ₂ m₁ s₂m :=
  ⟨(exists_isReducedEq_E02_11_iff h₁ h₂).mpr ⟨hl12, hl22⟩,
    fun _ hE ↦ (unstable_E02_11 h₁ h₂ hE).2.2⟩

theorem e11_11_absent_of
    (hle : (op.s1In : WithTop ℝ) ≤ max (lambda1One op μ₁ m₁) (F11 sc op μ₁ μ₂ m₁ s₂m)) :
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m :=
  fun h ↦ hle.not_gt ((exists_isReducedEq_E11_11_iff h₁ h₂).mp h)

theorem e11_11_stabilizable_of
    (hmax : max (lambda1One op μ₁ m₁) (F11 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ))
    (hD : op.D < op.r₁ * μ₂ s₂m) :
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m :=
  ⟨(exists_isReducedEq_E11_11_iff h₁ h₂).mpr hmax, hD, fun _ hE ↦
    ⟨isLES_E11_11At_of_cond h₁ h₂ hE hD, unstable_E11_11At_of_cond h₁ h₂ hE⟩⟩

theorem e12_11_absent_of
    (hle : (op.s1In : WithTop ℝ) ≤ max (lambda1One op μ₁ m₁) (F12 sc op μ₁ μ₂ m₁ s₂m)) :
    E12_11_Absent sc op μ₁ μ₂ m₁ s₂m :=
  fun h ↦ hle.not_gt ((exists_isReducedEq_E12_11_iff h₁ h₂).mp h)

theorem e12_11_unstable_of
    (hmax : max (lambda1One op μ₁ m₁) (F12 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ)) :
    E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m :=
  ⟨(exists_isReducedEq_E12_11_iff h₁ h₂).mpr hmax, fun _ hE ↦ (unstable_E12_11 h₁ h₂ hE).2.2⟩

/-- Upgrade `E01_11_Stabilizable` to `E01_11_UniqueLES` under `x_2^m ≤ X_2^{1*}`
(`\label{lemH3}(1)`). -/
theorem e01_11_uniqueLES_of_stabilizable_x2m_le (hs : E01_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m)
    (hxm : x2m sc op s₂m ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) ≤
      (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) :
    E01_11_UniqueLES sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨⟨x₀, hx₀⟩, hs1, hD, -⟩ := hs
  obtain ⟨hl12, hl21, hm₀, hfg₀⟩ := (isReducedEq_eqE01_11At_iff h₁ h₂).mp hx₀
  have huniq := lemH3_unique (sc := sc) h₂ hx₀.2.1 (hm₀.1.trans hm₀.2) hxm
  refine ⟨x₀, ⟨hx₀.1, hx₀.2.1, hx₀.2.2.1, hx₀.2.2.2,
    isLES_E01_11At_of_x2m_le h₁ h₂ hx₀ hs1 hD hxm⟩, fun y hy ↦ ?_⟩
  have hcy := (isReducedEq_eqE01_11At_iff h₁ h₂).mp ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1⟩
  exact (huniq.unique ⟨hcy.2.2.1, hcy.2.2.2⟩ ⟨hm₀, hfg₀⟩)

/-- Upgrade `E11_11_Stabilizable` to `E11_11_UniqueLES` under `x_2^m ≤ X_2^{1*}`
(`\label{lemH3}(1)`). -/
theorem e11_11_uniqueLES_of_stabilizable_x2m_le (hs : E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m)
    (hxm : x2m sc op s₂m (x12SolE10 sc op μ₁ m₁) ≤
      x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0)) :
    E11_11_UniqueLES sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨⟨x₀, hx₀⟩, hD, -⟩ := hs
  obtain ⟨hmax, hm₀, hfg₀⟩ := (isReducedEq_eqE11_11At_iff h₁ h₂).mp hx₀
  have hx21_0 : x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0) =
      x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x₀) := rfl
  have huniq := lemH3_unique (sc := sc) h₂ (hx21_0 ▸ hx₀.2.2.1)
    (hx21_0 ▸ hm₀.1.trans hm₀.2) hxm
  refine ⟨x₀, ⟨hx₀.1, hx₀.2.1, hx₀.2.2.1, hx₀.2.2.2.1, hx₀.2.2.2.2,
    isLES_E11_11At_of_x2m_le h₁ h₂ hx₀ hD hxm⟩, fun y hy ↦ ?_⟩
  have hcy := (isReducedEq_eqE11_11At_iff h₁ h₂).mp
    ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1⟩
  exact huniq.unique ⟨by simpa [x21R_eqE11_11At] using hcy.2.1,
    by simpa [x21R_eqE11_11At] using hcy.2.2⟩
    ⟨by simpa [x21R_eqE11_11At] using hm₀, by simpa [x21R_eqE11_11At] using hfg₀⟩

/-- Upgrade `E01_11_Stabilizable` to `E01_11_UniqueLES` whenever `f_3 = g_2` has a unique,
simple root in `(X_2^{1*}, (S_2^{in} + k_2 X_1^{2*}) / k_3)`. -/
theorem e01_11_uniqueLES_of_stabilizable_unique_simple
    (hs : E01_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m)
    (huniq : ∃! x22 : ℝ,
      x22 ∈ Ioo ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)
        ((op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃) ∧
      f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) x22 =
        g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) x22)
    (hsimple : ∀ x22 ∈ Ioo ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)
        ((op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃),
      f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) x22 =
          g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) x22 →
        deriv (f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) x22 ≠
          deriv (g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)) x22) :
    E01_11_UniqueLES sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨⟨x₀, hx₀⟩, -, -, hbr⟩ := hs
  obtain ⟨hl12, hl21, hm₀, -⟩ := (isReducedEq_eqE01_11At_iff h₁ h₂).mp hx₀
  obtain ⟨_, _, x₁, hm₁, hfg₁, hder₁⟩ :=
    lemH3_odd (sc := sc) h₂ hx₀.2.1 (hm₀.1.trans hm₀.2) hsimple
  have hx₁ := (isReducedEq_eqE01_11At_iff h₁ h₂).mpr ⟨hl12, hl21, hm₁, hfg₁⟩
  refine ⟨x₁, ⟨hx₁.1, hx₁.2.1, hx₁.2.2.1, hx₁.2.2.2, (hbr x₁ hx₁).1 hder₁⟩, fun y hy ↦ ?_⟩
  have hcy := (isReducedEq_eqE01_11At_iff h₁ h₂).mp ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1⟩
  exact huniq.unique ⟨hcy.2.2.1, hcy.2.2.2⟩ ⟨hm₁, hfg₁⟩

/-- Upgrade `E11_11_Stabilizable` to `E11_11_UniqueLES` whenever `f_3 = g_2` has a unique,
simple root in `(X_2^{1*}, (S_2^{in} + k_2 X_1^{2*}) / k_3)`. -/
theorem e11_11_uniqueLES_of_stabilizable_unique_simple
    (hs : E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m)
    (huniq : ∃! x22 : ℝ,
      x22 ∈ Ioo (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0))
        ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁) / sc.k₃) ∧
      f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁) x22 =
        g2Fun op (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0)) x22)
    (hsimple : ∀ x22 ∈ Ioo (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0))
        ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁) / sc.k₃),
      f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁) x22 =
          g2Fun op (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0)) x22 →
        deriv (f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁)) x22 ≠
          deriv (g2Fun op (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0))) x22) :
    E11_11_UniqueLES sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨⟨x₀, hx₀⟩, -, hbr⟩ := hs
  obtain ⟨hmax, hm₀, -⟩ := (isReducedEq_eqE11_11At_iff h₁ h₂).mp hx₀
  have hx21_0 : x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0) =
      x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x₀) := rfl
  obtain ⟨_, _, x₁, hm₁, hfg₁, hder₁⟩ :=
    lemH3_odd (sc := sc) h₂ (hx21_0 ▸ hx₀.2.2.1) (hx21_0 ▸ hm₀.1.trans hm₀.2) hsimple
  have hx₁ := (isReducedEq_eqE11_11At_iff h₁ h₂).mpr
    ⟨hmax, by simpa [x21R_eqE11_11At] using hm₁, by simpa [x21R_eqE11_11At] using hfg₁⟩
  refine ⟨x₁, ⟨hx₁.1, hx₁.2.1, hx₁.2.2.1, hx₁.2.2.2.1, hx₁.2.2.2.2, (hbr x₁ hx₁).1 hder₁⟩,
    fun y hy ↦ ?_⟩
  have hcy := (isReducedEq_eqE11_11At_iff h₁ h₂).mp
    ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1⟩
  exact huniq.unique ⟨by simpa [x21R_eqE11_11At] using hcy.2.1,
    by simpa [x21R_eqE11_11At] using hcy.2.2⟩ ⟨hm₁, hfg₁⟩

end AtomicBridges

/-! ## 4. Genuine 4D and 8D Multistability Predicates (`HasExactLESCount`) -/

/-- Exact `k`-multistability on both 4D `State4` and 8D `State8`: every steady state is either
`IsBranchLES` or `IsBranchUnstable`, and both the 4D LES steady-state set and the 8D LES
steady-state set are finite of exact cardinality `k`. -/
def HasExactLESCount (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (k : ℕ) : Prop :=
  (∀ x : State4, IsReducedEq sc op μ₁ μ₂ x →
    IsBranchLES sc op μ₁ μ₂ x ∨ IsBranchUnstable sc op μ₁ μ₂ x) ∧
  {x : State4 | IsReducedEq sc op μ₁ μ₂ x ∧
    IsLocallyExponentiallyStable (am2ReducedField_ext sc op μ₁ μ₂) x}.Finite ∧
  {x : State4 | IsReducedEq sc op μ₁ μ₂ x ∧
    IsLocallyExponentiallyStable (am2ReducedField_ext sc op μ₁ μ₂) x}.ncard = k ∧
  {ξ : State8 | IsSerialEq sc op μ₁ μ₂ ξ ∧
    IsLocallyExponentiallyStable (am2SerialField_ext sc op μ₁ μ₂) ξ}.Finite ∧
  {ξ : State8 | IsSerialEq sc op μ₁ μ₂ ξ ∧
    IsLocallyExponentiallyStable (am2SerialField_ext sc op μ₁ μ₂) ξ}.ncard = k

/-- Monostability: exactly 1 LES steady state (4D & 8D), and all others unstable when existing. -/
abbrev IsMonostable (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) : Prop :=
  HasExactLESCount sc op μ₁ μ₂ 1

/-- Bistability: exactly 2 LES steady states (4D & 8D), and all others unstable when existing. -/
abbrev IsBistable (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) : Prop :=
  HasExactLESCount sc op μ₁ μ₂ 2

/-- Tristability: exactly 3 LES steady states (4D & 8D), and all others unstable when existing. -/
abbrev IsTristable (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) : Prop :=
  HasExactLESCount sc op μ₁ μ₂ 3

/-- Construct `HasExactLESCount` from an explicit finite set `S : Finset State4` of reduced LES
steady states when every other reduced steady state is `IsBranchUnstable`. -/
theorem hasExactLESCount_of_finset {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    (S : Finset State4)
    (hmem : ∀ x ∈ S, IsReducedEq sc op μ₁ μ₂ x ∧ IsBranchLES sc op μ₁ μ₂ x)
    (hother : ∀ x : State4, IsReducedEq sc op μ₁ μ₂ x → x ∉ S → IsBranchUnstable sc op μ₁ μ₂ x) :
    HasExactLESCount sc op μ₁ μ₂ S.card := by
  have hset4 : {x : State4 | IsReducedEq sc op μ₁ μ₂ x ∧
      IsLocallyExponentiallyStable (am2ReducedField_ext sc op μ₁ μ₂) x} = (S : Set State4) := by
    ext x; simp only [Set.mem_ofPred, Finset.mem_coe]
    exact ⟨fun ⟨hr, hles⟩ ↦ by_contra fun hn ↦
      not_isLocallyExponentiallyStable_reduced_of_unstable (hother x hr hn) hles,
      fun hx ↦ ⟨(hmem x hx).1, (hmem x hx).2.1⟩⟩
  have hset8 : {ξ : State8 | IsSerialEq sc op μ₁ μ₂ ξ ∧
      IsLocallyExponentiallyStable (am2SerialField_ext sc op μ₁ μ₂) ξ} =
      liftToOmega sc op '' (S : Set State4) := by
    ext ξ; simp only [Set.mem_ofPred, mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨hser, hles8⟩
      obtain ⟨_, hred, hlift⟩ :=
        (isSerialEq_iff_mem_omegaSet_and_isReducedEq sc op μ₁ μ₂ ξ).mp hser
      refine ⟨projReduced ξ, by_contra fun hn ↦ ?_, hlift.symm⟩
      exact not_isLocallyExponentiallyStable_serial_of_unstable
        (hother _ hred hn) (hlift ▸ hles8)
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(isReducedEq_iff_isSerialEq_liftToOmega sc op μ₁ μ₂ x).mp (hmem x hx).1,
        (hmem x hx).2.2.2.1⟩
  have hinj : Function.Injective (liftToOmega sc op) :=
    Function.LeftInverse.injective (projReduced_liftToOmega sc op)
  refine ⟨fun x hr ↦ if hx : x ∈ S then Or.inl (hmem x hx).2 else Or.inr (hother x hr hx), ?_⟩
  rw [hset4, hset8]
  exact ⟨S.finite_toSet, Set.ncard_coe_finset S, S.finite_toSet.image _,
    (Set.ncard_image_of_injective (S : Set State4) hinj).trans (Set.ncard_coe_finset S)⟩

end Papers.arxiv_2408_04984
