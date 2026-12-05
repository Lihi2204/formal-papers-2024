module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Ponce, Horst R. Thieme, "A
   Kermack--McKendrick type epidemic model with double threshold phenomenon (and a possible
   application to Covid-19)", arXiv:2409.17278 (v1), https://arxiv.org/abs/2409.17278v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17278.Defs
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Infectivity-Age Formulation, Susceptible Dynamics, and State-Dependent Delay

This module formalizes the infectivity-age integral identities, Tonelli change-of-variables
formulas for the cumulative initial force of infection, susceptible differential equations,
and threshold-delay derivations of Joan Ponce and Horst R. Thieme, *"A Kermack--McKendrick type
epidemic model with double threshold phenomenon (and a possible application to Covid-19)"*
(`arXiv:2409.17278v1`), under standard Lean axioms.

## Main declarations

- `integral_ageDensity`, `cumForceFromInfluence_infectiveInfluence_eq`,
  `integral_ageDensity_mul_kappa_eq`, `initialForceRate_le`,
  `initialForceAgeForm_eq_initialCumForce`, `initialCumForce_zero`, `monotoneOn_initialCumForce`,
  `initialCumForce_nonneg`, `continuousOn_initialCumForce`, `tendsto_initialCumForce_atTop`
- `susceptibles_eq_of_hasDerivAt`, `susceptibles_sub_eq_skellam`,
  `cumForce_eq_log_div_susceptibles`, `isCompact_thresholdDelaySet`,
  `thresholdDelaySet_nonempty`, `tauInf_mem_thresholdDelaySet`, `tauSup_mem_thresholdDelaySet`,
  `tauInf_le_tauSup`, `existsUnique_mem_thresholdDelaySet_of_pos`,
  `cumForce_of_mem_thresholdDelaySet`, `mem_Icc_tauSup_of_mem_thresholdDelaySet`,
  `exists_mem_thresholdDelaySet_of_le_tauInf`, `exists_mem_thresholdDelaySet_Icc_iff`,
  `cumIncidence_eq_skellam_posPart`, `integral_cumIncidence_eq_fixedVolterraOp`

## Source correspondence

- `main.tex`, Sections 1.2, 2.1--2.4, and 3.1:
  equations `(eq:force-cum)`, `(eq:thres-cum-force)`, `(eq:infectiv-influence)`--
  `(eq:cum-inf-infl2)`, `(eq:inf-age-dens)`--`(eq:cum-inf-age-density2)`,
  `(eq:susceptibles-diff)`--`(eq:nonlinearity)`, `(eq:cum-infec-rate-func)`--
  `(eq:cum-init-infec-influ)`, and `(eq:cum-init-infec-influ-fin)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_17278

open Filter MeasureTheory Set Topology
open scoped Interval

/-! ### Infectivity-age integrals and cumulative initial force of infection -/

private noncomputable def pExt (P : ℝ → ℝ) (x : ℝ) : ℝ := if 0 ≤ x then P x else P 0

private lemma measurable_pExt {P : ℝ → ℝ} (hP : AntitoneOn P (Ici 0)) : Measurable (pExt P) :=
  Antitone.measurable fun x y hxy ↦ by
    by_cases hx : 0 ≤ x
    · simp only [pExt, hx, hx.trans hxy, ↓reduceIte]; exact hP hx (hx.trans hxy) hxy
    · by_cases hy : 0 ≤ y
      · simp only [pExt, hx, hy, ↓reduceIte]; exact hP (le_refl (0 : ℝ)) hy hy
      · simp [pExt, hx, hy]

private lemma div_bounds_of_antitoneOn {P : ℝ → ℝ} (hP_anti : AntitoneOn P (Ici 0))
    (hP_nonneg : ∀ a ≥ 0, 0 ≤ P a) {s a : ℝ} (hs : 0 ≤ s) (hsa : s ≤ a) :
    0 ≤ P a / P s ∧ P a / P s ≤ 1 := by
  have hPa := hP_nonneg a (hs.trans hsa); have hPs := hP_nonneg s hs
  rcases hPs.eq_or_lt with h0 | hpos
  · simp [le_antisymm ((hP_anti hs (hs.trans hsa) hsa).trans h0.symm.le) hPa, ← h0]
  · exact ⟨div_nonneg hPa hPs, (div_le_one hpos).mpr (hP_anti hs (hs.trans hsa) hsa)⟩

private lemma integrable_u₀_global {u₀ : ℝ → ℝ} (hu₀_int : IntegrableOn u₀ (Ici 0) volume)
    (hu₀_neg : ∀ s < 0, u₀ s = 0) : Integrable u₀ volume := by
  refine (show Set.indicator (Ici (0 : ℝ)) u₀ = u₀ from funext fun s ↦ ?_) ▸
    (integrable_indicator_iff measurableSet_Ici).mpr hu₀_int
  by_cases hs : 0 ≤ s
  · simp [hs]
  · simp [hs, hu₀_neg s (lt_of_not_ge hs)]

/-- Integrating the infectivity-age density $u(r, a)$ over $r \in [0, t]$ splits into newly
infected hosts $C(t - a) P(a)$ and surviving initial infectives. -/
theorem integral_ageDensity {u₀ B P : ℝ → ℝ} (hu₀_int : IntegrableOn u₀ (Ici 0) volume)
    (hu₀_neg : ∀ s < 0, u₀ s = 0) (hP_anti : AntitoneOn P (Ici 0))
    (hP_nonneg : ∀ s ≥ 0, 0 ≤ P s) {t a : ℝ} (hB : IntegrableOn B (Icc 0 t) volume)
    (ht : 0 ≤ t) (ha : 0 ≤ a) :
    (∫ r in (0 : ℝ)..t, ageDensity u₀ B P r a) =
      cumIncidence B (t - a) * P a + ∫ r in (0 : ℝ)..t, u₀ (a - r) * (P a / P (a - r)) := by
  have hP_meas := measurable_pExt hP_anti
  have hae_ne : ∀ᵐ r : ℝ ∂volume, r ≠ a := by rw [ae_iff]; simp [measure_singleton]
  have hint_init : ∀ b ≥ (0 : ℝ),
      IntervalIntegrable (fun r ↦ u₀ (a - r) * (P a / P (a - r))) volume 0 b := fun b hb ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    have hdom := (integrable_u₀_global hu₀_int hu₀_neg).comp_sub_left a
    have hfn : (fun r ↦ u₀ (a - r) * (P a / P (a - r))) =
        fun r ↦ u₀ (a - r) * (P a / pExt P (a - r)) := by
      ext r; by_cases har : 0 ≤ a - r
      · simp [pExt, sub_nonneg.mp har]
      · simp [hu₀_neg (a - r) (lt_of_not_ge har)]
    rw [hfn]
    refine hdom.norm.integrableOn.mono' ((hdom.aestronglyMeasurable.mul
      ((measurable_const.div (hP_meas.comp (measurable_const.sub measurable_id)))
        |>.aestronglyMeasurable)).restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    by_cases har : 0 ≤ a - r
    · have hbnd := div_bounds_of_antitoneOn hP_anti hP_nonneg har (sub_le_self a hr.1.le)
      simp only [pExt, har, ↓reduceIte, norm_mul, Real.norm_eq_abs (P a / _), abs_of_nonneg hbnd.1]
      exact mul_le_of_le_one_right (norm_nonneg _) hbnd.2
    · simp [hu₀_neg (a - r) (lt_of_not_ge har)]
  rcases le_or_gt t a with hta | hat
  · have hae : ∀ᵐ r ∂volume, r ∈ Ι 0 t →
        ageDensity u₀ B P r a = u₀ (a - r) * (P a / P (a - r)) := by
      filter_upwards [hae_ne] with r hne hr
      exact ageDensity_of_gt (lt_of_le_of_ne (((uIoc_of_le ht) ▸ hr).2.trans hta) hne)
    rw [intervalIntegral.integral_congr_ae hae]
    rcases hta.eq_or_lt with rfl | hlt
    · simp [cumIncidence_of_nonneg (le_refl (0 : ℝ))]
    · rw [cumIncidence_of_neg (sub_neg.mpr hlt), zero_mul, zero_add]
  · have hae_0a : ∀ᵐ r ∂volume, r ∈ Ι 0 a →
        ageDensity u₀ B P r a = u₀ (a - r) * (P a / P (a - r)) := by
      filter_upwards [hae_ne] with r hne hr
      exact ageDensity_of_gt (lt_of_le_of_ne (((uIoc_of_le ha) ▸ hr).2) hne)
    have hae_at_age : ∀ᵐ r ∂volume, r ∈ Ι a t → ageDensity u₀ B P r a = B (r - a) * P a :=
      ae_of_all _ fun r hr ↦ ageDensity_of_lt (((uIoc_of_le hat.le) ▸ hr).1)
    have hint_B_sub : IntervalIntegrable (fun r ↦ B (r - a) * P a) volume a t := by
      have hB_sub : IntervalIntegrable B volume (a - a) (t - a) := by
        rw [sub_self, intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.mpr hat.le)]
        exact hB.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (sub_le_self t ha)))
      simpa [sub_add_cancel] using (hB_sub.comp_sub_right a).mul_const (P a)
    have hae_at_init : ∀ᵐ r ∂volume, r ∈ Ι a t → u₀ (a - r) * (P a / P (a - r)) = 0 :=
      ae_of_all _ fun r hr ↦ by simp [hu₀_neg (a - r) (sub_neg.mpr (((uIoc_of_le hat.le) ▸ hr).1))]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hint_init a ha).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
          (hae_0a.mono fun _ h hr ↦ (h hr).symm)))
        (hint_B_sub.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
          (hae_at_age.mono fun _ h hr ↦ (h hr).symm))),
      ← intervalIntegral.integral_add_adjacent_intervals (hint_init a ha)
        ((intervalIntegrable_const (c := (0 : ℝ))).congr_ae
          ((ae_restrict_iff' measurableSet_uIoc).mpr (hae_at_init.mono fun _ h hr ↦ (h hr).symm))),
      intervalIntegral.integral_congr_ae hae_0a, intervalIntegral.integral_congr_ae hae_at_age,
      intervalIntegral.integral_congr_ae hae_at_init, intervalIntegral.integral_zero, add_zero,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_right, sub_self,
      cumIncidence_of_nonneg (sub_nonneg.mpr hat.le), add_comm]

private noncomputable def initKernelExt (u₀ P κ : ℝ → ℝ) (r a : ℝ) : ℝ :=
  u₀ (a - r) * (pExt P a / pExt P (a - r)) * κ a

private lemma initKernelExt_eq {u₀ P κ : ℝ → ℝ} (hu₀_neg : ∀ s < 0, u₀ s = 0)
    (r : ℝ) {a : ℝ} (ha : a ∈ Ici (0 : ℝ)) :
    initKernelExt u₀ P κ r a = u₀ (a - r) * (P a / P (a - r)) * κ a := by
  by_cases har : 0 ≤ a - r
  · simp [initKernelExt, pExt, mem_Ici.mp ha, sub_nonneg.mp har]
  · simp [initKernelExt, hu₀_neg (a - r) (lt_of_not_ge har)]

private lemma integrable_uncurry_initKernelExt {u₀ P κ : ℝ → ℝ} {κ_max : ℝ}
    (hu₀_meas : Measurable u₀) (hu₀_nonneg : ∀ s ≥ 0, 0 ≤ u₀ s)
    (hu₀_int : IntegrableOn u₀ (Ici 0) volume) (hu₀_neg : ∀ s < 0, u₀ s = 0)
    (hP_anti : AntitoneOn P (Ici 0)) (hP_nonneg : ∀ a ≥ 0, 0 ≤ P a) (hκ_meas : Measurable κ)
    (hκ_nonneg : ∀ a ≥ 0, 0 ≤ κ a) (hκ_le : ∀ a ≥ 0, κ a ≤ κ_max) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (Function.uncurry (initKernelExt u₀ P κ))
      ((volume.restrict (Ι 0 t)).prod (volume.restrict (Ici (0 : ℝ)))) := by
  have hu₀_glob := integrable_u₀_global hu₀_int hu₀_neg
  have hP_meas := measurable_pExt hP_anti
  have hf_meas : Measurable (Function.uncurry (initKernelExt u₀ P κ)) :=
    ((hu₀_meas.comp (measurable_snd.sub measurable_fst)).mul
      ((hP_meas.comp measurable_snd).div (hP_meas.comp (measurable_snd.sub measurable_fst)))).mul
      (hκ_meas.comp measurable_snd)
  have hf_int_a : ∀ r ≥ (0 : ℝ), IntegrableOn (initKernelExt u₀ P κ r) (Ici 0) volume ∧
      (∫ a in Ici (0 : ℝ), ‖initKernelExt u₀ P κ r a‖) ≤ κ_max * ∫ s, u₀ s := fun r hr ↦ by
    have hdom := (hu₀_glob.comp_sub_right r).const_mul κ_max
    have hpt : ∀ a ∈ Ici (0 : ℝ), 0 ≤ initKernelExt u₀ P κ r a ∧
        initKernelExt u₀ P κ r a ≤ κ_max * u₀ (a - r) := fun a ha ↦ by
      rw [initKernelExt_eq hu₀_neg r ha]
      by_cases har : 0 ≤ a - r
      · have hb := div_bounds_of_antitoneOn hP_anti hP_nonneg har (sub_le_self a hr)
        exact ⟨mul_nonneg (mul_nonneg (hu₀_nonneg _ har) hb.1) (hκ_nonneg a ha),
          (mul_le_mul (mul_le_of_le_one_right (hu₀_nonneg _ har) hb.2)
            (hκ_le a ha) (hκ_nonneg a ha) (hu₀_nonneg _ har)).trans_eq (mul_comm _ _)⟩
      · simp [hu₀_neg (a - r) (lt_of_not_ge har)]
    have hint : IntegrableOn (initKernelExt u₀ P κ r) (Ici 0) volume := hdom.integrableOn.mono'
      ((hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)
      (by filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
          rw [Real.norm_of_nonneg (hpt a ha).1]; exact (hpt a ha).2)
    refine ⟨hint, ((setIntegral_mono_on hint.norm hdom.integrableOn measurableSet_Ici fun a ha ↦ by
      rw [Real.norm_of_nonneg (hpt a ha).1]; exact (hpt a ha).2).trans
        (setIntegral_le_integral hdom (ae_of_all _ fun a ↦ by
          by_cases har : 0 ≤ a - r
          · exact mul_nonneg ((hκ_nonneg 0 le_rfl).trans (hκ_le 0 le_rfl)) (hu₀_nonneg _ har)
          · simp [hu₀_neg (a - r) (lt_of_not_ge har)]))).trans_eq ?_⟩
    rw [integral_const_mul, integral_sub_right_eq_self]
  rw [integrable_prod_iff hf_meas.aestronglyMeasurable, uIoc_of_le ht]
  refine ⟨?_, (integrableOn_const (hs := measure_Ioc_lt_top.ne)
    (C := κ_max * ∫ s, u₀ s)).mono' hf_meas.aestronglyMeasurable.norm.integral_prod_right' ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr; exact (hf_int_a r hr.1.le).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact (hf_int_a r hr.1.le).2

/-- Interchanging time and infectivity-age integration expresses the cumulative force of infection
$J(t) = \int_0^t I(s) \, ds$ for $u = \mathrm{ageDensity}(u_0, B, P)$ as
$\int_0^\infty (\int_0^t u(s, a) \, ds) \kappa(a) \, da$. -/
theorem cumForceFromInfluence_infectiveInfluence_eq {u₀ B P κ : ℝ → ℝ} {κ_max : ℝ}
    (hu₀_meas : Measurable u₀) (hu₀_nonneg : ∀ s ≥ 0, 0 ≤ u₀ s)
    (hu₀_int : IntegrableOn u₀ (Ici 0) volume) (hu₀_neg : ∀ s < 0, u₀ s = 0)
    (hP_anti : AntitoneOn P (Ici 0)) (hP_nonneg : ∀ s ≥ 0, 0 ≤ P s)
    (hκ_meas : Measurable κ) (hκ_nonneg : ∀ a ≥ 0, 0 ≤ κ a) (hκ_le : ∀ a ≥ 0, κ a ≤ κ_max)
    (hB_meas : Measurable B) {t : ℝ} (hB : IntegrableOn B (Icc 0 t) volume) (ht : 0 ≤ t) :
    cumForceFromInfluence (infectiveInfluence (ageDensity u₀ B P) κ) t =
      ∫ a in Ici (0 : ℝ), (∫ r in (0 : ℝ)..t, ageDensity u₀ B P r a) * κ a := by
  have hP_meas := measurable_pExt hP_anti
  set B_ind := Set.indicator (Icc 0 t) B
  have hB_glob : Integrable B_ind volume :=
    (integrable_indicator_iff isClosed_Icc.measurableSet).mpr hB
  set g_new : ℝ → ℝ → ℝ := fun r a ↦ if a < r then B_ind (r - a) * pExt P a * κ a else 0
  have hg_new_meas : Measurable (Function.uncurry g_new) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((((hB_meas.indicator isClosed_Icc.measurableSet).comp
        (measurable_fst.sub measurable_snd)).mul (hP_meas.comp measurable_snd)).mul
        (hκ_meas.comp measurable_snd)) measurable_const
  have hκ0 : 0 ≤ κ_max := (hκ_nonneg 0 le_rfl).trans (hκ_le 0 le_rfl)
  have hP0 : 0 ≤ P 0 := hP_nonneg 0 le_rfl
  have hg_new_int : Integrable (Function.uncurry g_new)
      ((volume.restrict (Ι 0 t)).prod (volume.restrict (Ici (0 : ℝ)))) := by
    rw [integrable_prod_iff hg_new_meas.aestronglyMeasurable, uIoc_of_le ht]
    have hrow : ∀ r ∈ Ioc 0 t, IntegrableOn (g_new r) (Ici 0) volume ∧
        (∫ a in Ici (0 : ℝ), ‖g_new r a‖) ≤ P 0 * κ_max * ∫ s, ‖B_ind s‖ := fun r _ ↦ by
      have hdom := (hB_glob.norm.comp_sub_left r).const_mul (P 0 * κ_max)
      have hpt : ∀ a ∈ Ici (0 : ℝ), ‖g_new r a‖ ≤ P 0 * κ_max * ‖B_ind (r - a)‖ := fun a ha ↦ by
        by_cases har : a < r
        · simp only [g_new, har, ↓reduceIte, pExt, mem_Ici.mp ha, norm_mul,
            Real.norm_of_nonneg (hP_nonneg a ha), Real.norm_of_nonneg (hκ_nonneg a ha)]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left (hP_anti le_rfl ha ha) (norm_nonneg _))
            (hκ_le a ha) (hκ_nonneg a ha) (mul_nonneg (norm_nonneg _) hP0)).trans_eq (by ring)
        · simp only [g_new, har, ↓reduceIte, norm_zero]
          exact mul_nonneg (mul_nonneg hP0 hκ0) (norm_nonneg _)
      have hint : IntegrableOn (g_new r) (Ici 0) volume := hdom.integrableOn.mono'
        ((hg_new_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)
        ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ hpt))
      refine ⟨hint, (setIntegral_mono_on hint.norm hdom.integrableOn measurableSet_Ici hpt).trans
        ((setIntegral_le_integral hdom (ae_of_all _ fun _ ↦
          mul_nonneg (mul_nonneg hP0 hκ0) (norm_nonneg _))).trans ?_)⟩
      rw [integral_const_mul, integral_sub_left_eq_self (fun s ↦ ‖B_ind s‖) volume r]
    refine ⟨?_, (integrableOn_const (hs := measure_Ioc_lt_top.ne)
      (C := P 0 * κ_max * ∫ s, ‖B_ind s‖)).mono'
      hg_new_meas.aestronglyMeasurable.norm.integral_prod_right' ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr; exact (hrow r hr).1
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact (hrow r hr).2
  set g_old : ℝ → ℝ → ℝ := fun r a ↦ if r < a then initKernelExt u₀ P κ r a else 0
  have hprod_init := integrable_uncurry_initKernelExt hu₀_meas hu₀_nonneg hu₀_int hu₀_neg
    hP_anti hP_nonneg hκ_meas hκ_nonneg hκ_le ht
  have hg_old_meas : Measurable (Function.uncurry g_old) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (((hu₀_meas.comp (measurable_snd.sub measurable_fst)).mul ((hP_meas.comp measurable_snd).div
        (hP_meas.comp (measurable_snd.sub measurable_fst)))).mul (hκ_meas.comp measurable_snd))
      measurable_const
  have hg_old_int : Integrable (Function.uncurry g_old)
      ((volume.restrict (Ι 0 t)).prod (volume.restrict (Ici (0 : ℝ)))) :=
    hprod_init.norm.mono' hg_old_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ by
      by_cases hlt : p.1 < p.2 <;> simp [Function.uncurry, g_old, hlt])
  have hpt_eq : ∀ r ∈ uIcc 0 t, ∀ a ∈ Ici (0 : ℝ),
      ageDensity u₀ B P r a * κ a = g_new r a + g_old r a := fun r hr a ha ↦ by
    rw [uIcc_of_le ht] at hr
    rcases lt_trichotomy a r with har | rfl | hra
    · have hmem : r - a ∈ Icc 0 t := ⟨sub_nonneg.mpr har.le, (sub_le_self r ha).trans hr.2⟩
      simp [ageDensity_of_lt har, g_new, g_old, har, not_lt_of_gt har, B_ind,
        Set.indicator_of_mem hmem, pExt, mem_Ici.mp ha]
    · simp [ageDensity_def, g_new, g_old]
    · simp [ageDensity_of_gt hra, g_new, g_old, not_lt_of_gt hra, hra,
        initKernelExt_eq hu₀_neg r ha]
  calc cumForceFromInfluence (infectiveInfluence (ageDensity u₀ B P) κ) t
      = ∫ r in (0 : ℝ)..t, ∫ a in Ici (0 : ℝ), (g_new r a + g_old r a) := by
        rw [cumForceFromInfluence_apply]
        exact intervalIntegral.integral_congr fun r hr ↦ by
          rw [infectiveInfluence_apply]
          exact setIntegral_congr_fun measurableSet_Ici fun a ha ↦ hpt_eq r hr a ha
    _ = ∫ a in Ici (0 : ℝ), ∫ r in (0 : ℝ)..t, (g_new r a + g_old r a) :=
        intervalIntegral_integral_swap (hg_new_int.add hg_old_int)
    _ = ∫ a in Ici (0 : ℝ), (∫ r in (0 : ℝ)..t, ageDensity u₀ B P r a) * κ a :=
        setIntegral_congr_fun measurableSet_Ici fun a ha ↦ by
          rw [← intervalIntegral.integral_mul_const]
          exact intervalIntegral.integral_congr fun r hr ↦ (hpt_eq r hr a ha).symm

/-- Multiplying the integrated infectivity-age identity by $\kappa(a)$ and integrating over
$a \in [0, \infty)$ decomposes the cumulative force of infection into newly infected hosts on
$[0, t]$ and `initialForceAgeForm u₀ P κ t`. -/
theorem integral_ageDensity_mul_kappa_eq {u₀ B P κ : ℝ → ℝ} {κ_max : ℝ}
    (hu₀_meas : Measurable u₀) (hu₀_nonneg : ∀ s ≥ 0, 0 ≤ u₀ s)
    (hu₀_int : IntegrableOn u₀ (Ici 0) volume) (hu₀_neg : ∀ s < 0, u₀ s = 0)
    (hP_anti : AntitoneOn P (Ici 0)) (hP_nonneg : ∀ s ≥ 0, 0 ≤ P s)
    (hκ_meas : Measurable κ) (hκ_nonneg : ∀ a ≥ 0, 0 ≤ κ a) (hκ_le : ∀ a ≥ 0, κ a ≤ κ_max)
    {t : ℝ} (hB : IntegrableOn B (Icc 0 t) volume) (ht : 0 ≤ t) :
    (∫ a in Ici (0 : ℝ), (∫ r in (0 : ℝ)..t, ageDensity u₀ B P r a) * κ a) =
      (∫ a in (0 : ℝ)..t, cumIncidence B (t - a) * P a * κ a) +
        initialForceAgeForm u₀ P κ t := by
  set B_ind := Set.indicator (Icc 0 t) B
  have hB_glob : Integrable B_ind volume :=
    (integrable_indicator_iff isClosed_Icc.measurableSet).mpr hB
  set F_B : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, B_ind s
  have hFB_cont : Continuous F_B :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hB_glob.intervalIntegrable) 0
  have hC_eq_FB : ∀ a ∈ Icc 0 t, cumIncidence B (t - a) = F_B (t - a) := fun a ha ↦ by
    have hta : 0 ≤ t - a := sub_nonneg.mpr ha.2
    rw [cumIncidence_of_nonneg hta]; dsimp only [F_B, B_ind]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hta] at hs
    exact (Set.indicator_of_mem (s := Icc 0 t) ⟨hs.1, hs.2.trans (sub_le_self t ha.1)⟩ B).symm
  set g₁ : ℝ → ℝ := fun a ↦ cumIncidence B (t - a) * P a * κ a
  set g₁_ind : ℝ → ℝ := Set.indicator (Icc 0 t) (fun a ↦ F_B (t - a) * pExt P a * κ a)
  have hg₁_eq : ∀ a ∈ Ici (0 : ℝ), g₁ a = g₁_ind a := fun a ha ↦ by
    by_cases hat : a ≤ t
    · have hmem : a ∈ Icc 0 t := ⟨ha, hat⟩
      simp only [g₁, g₁_ind, Set.indicator_of_mem hmem, hC_eq_FB a hmem, pExt, mem_Ici.mp ha,
        ↓reduceIte]
    · simp [g₁, g₁_ind, Set.indicator_of_notMem (fun h : a ∈ Icc 0 t ↦ hat h.2),
        cumIncidence_of_neg (sub_neg.mpr (lt_of_not_ge hat))]
  have hg₁_ind_int : IntegrableOn (fun a ↦ F_B (t - a) * pExt P a * κ a) (Icc 0 t) volume := by
    have hFB_sub : Continuous (fun a ↦ F_B (t - a)) :=
      hFB_cont.comp (continuous_const.sub continuous_id)
    rcases isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc 0 t) hFB_sub.continuousOn with ⟨M_B, hM_B⟩
    have hM_nn : 0 ≤ M_B := (norm_nonneg _).trans (hM_B 0 ⟨le_rfl, ht⟩)
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M_B * P 0 * κ_max)).mono'
      (((hFB_sub.measurable.mul (measurable_pExt hP_anti)).mul hκ_meas)
        |>.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with a ha
    simp only [pExt, ha.1, ↓reduceIte, norm_mul,
      Real.norm_of_nonneg (hP_nonneg a ha.1), Real.norm_of_nonneg (hκ_nonneg a ha.1)]
    exact mul_le_mul (mul_le_mul (hM_B a ha) (hP_anti le_rfl ha.1 ha.1) (hP_nonneg a ha.1) hM_nn)
      (hκ_le a ha.1) (hκ_nonneg a ha.1) (mul_nonneg hM_nn (hP_nonneg 0 le_rfl))
  have hg₁_int : IntegrableOn g₁ (Ici 0) volume :=
    (((integrable_indicator_iff isClosed_Icc.measurableSet).mpr hg₁_ind_int).integrableOn).congr_fun
      (fun a ha ↦ (hg₁_eq a ha).symm) measurableSet_Ici
  set g₂ : ℝ → ℝ := fun a ↦ (∫ r in (0 : ℝ)..t, u₀ (a - r) * (P a / P (a - r))) * κ a
  have hprod_init := integrable_uncurry_initKernelExt hu₀_meas hu₀_nonneg hu₀_int hu₀_neg
    hP_anti hP_nonneg hκ_meas hκ_nonneg hκ_le ht
  have hg₂_eq : ∀ a ∈ Ici (0 : ℝ), g₂ a = ∫ r in Ι 0 t, initKernelExt u₀ P κ r a := fun a ha ↦ by
    rw [uIoc_of_le ht, ← intervalIntegral.integral_of_le ht]
    simp only [g₂, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun r _ ↦ (initKernelExt_eq hu₀_neg r ha).symm
  have hg₂_int : IntegrableOn g₂ (Ici 0) volume :=
    (show IntegrableOn (fun a ↦ ∫ r in Ι 0 t, initKernelExt u₀ P κ r a) (Ici 0) volume from
      hprod_init.swap.integral_prod_left).congr_fun
      (fun a ha ↦ (hg₂_eq a ha).symm) measurableSet_Ici
  have hsum : (∫ a in Ici (0 : ℝ), (∫ r in (0 : ℝ)..t, ageDensity u₀ B P r a) * κ a) =
      ∫ a in Ici (0 : ℝ), (g₁ a + g₂ a) :=
    setIntegral_congr_fun measurableSet_Ici fun a ha ↦ by
      rw [integral_ageDensity hu₀_int hu₀_neg hP_anti hP_nonneg hB ht ha]; simp only [g₁, g₂]; ring
  rw [hsum, integral_add hg₁_int hg₂_int, ← initialForceAgeForm_apply]
  congr 1
  rw [setIntegral_congr_fun measurableSet_Ici hg₁_eq,
    setIntegral_indicator isClosed_Icc.measurableSet, inter_eq_right.mpr Icc_subset_Ici_self,
    ← setIntegral_congr_set Ioc_ae_eq_Icc, intervalIntegral.integral_of_le ht]
  exact setIntegral_congr_fun measurableSet_Ioc fun a ha ↦ by
    simp [hC_eq_FB a (Ioc_subset_Icc_self ha), pExt, ha.1.le]

/-- For $r \ge 0$, the instantaneous initial force of infection is nonnegative and bounded above
by $\kappa_{\max} \int_0^\infty u_0(s) \, ds$. -/
theorem initialForceRate_le {u₀ P κ : ℝ → ℝ} {κ_max : ℝ} (hu₀_meas : Measurable u₀)
    (hu₀_nonneg : ∀ s ≥ 0, 0 ≤ u₀ s) (hu₀_int : IntegrableOn u₀ (Ici 0) volume)
    (hP_anti : AntitoneOn P (Ici 0)) (hP_nonneg : ∀ a ≥ 0, 0 ≤ P a) (hκ_meas : Measurable κ)
    (hκ_nonneg : ∀ a ≥ 0, 0 ≤ κ a) (hκ_le : ∀ a ≥ 0, κ a ≤ κ_max) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ initialForceRate u₀ P κ r ∧
      initialForceRate u₀ P κ r ≤ κ_max * ∫ s in Ici (0 : ℝ), u₀ s := by
  have hP_meas := measurable_pExt hP_anti
  have hpt : ∀ s ∈ Ici (0 : ℝ), 0 ≤ u₀ s * (P (s + r) / P s) * κ (s + r) ∧
      u₀ s * (P (s + r) / P s) * κ (s + r) ≤ κ_max * u₀ s := fun s hs ↦ by
    have hb := div_bounds_of_antitoneOn hP_anti hP_nonneg hs (le_add_of_nonneg_right hr)
    refine ⟨mul_nonneg (mul_nonneg (hu₀_nonneg s hs) hb.1) (hκ_nonneg _ (add_nonneg hs hr)), ?_⟩
    exact (mul_le_mul (mul_le_of_le_one_right (hu₀_nonneg s hs) hb.2)
      (hκ_le _ (add_nonneg hs hr)) (hκ_nonneg _ (add_nonneg hs hr))
      (hu₀_nonneg s hs)).trans_eq (mul_comm _ _)
  have hint : IntegrableOn (fun s ↦ u₀ s * (P (s + r) / P s) * κ (s + r)) (Ici 0) volume := by
    refine (hu₀_int.const_mul κ_max).mono' ?_ ?_
    · refine ((hu₀_meas.mul ((hP_meas.comp (measurable_id.add_const r)).div hP_meas)).mul
        (hκ_meas.comp (measurable_id.add_const r))).aestronglyMeasurable.restrict.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      simp [pExt, mem_Ici.mp hs, add_nonneg hs hr]
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (hpt s hs).1]; exact (hpt s hs).2
  rw [initialForceRate_apply, ← integral_const_mul]
  exact ⟨setIntegral_nonneg measurableSet_Ici fun s hs ↦ (hpt s hs).1,
    setIntegral_mono_on hint (hu₀_int.const_mul κ_max) measurableSet_Ici fun s hs ↦ (hpt s hs).2⟩

/-- Tonelli's theorem and the translation $s = a - r$ equate the infectivity-age and time-ordered
representations of the cumulative initial force of infection $J_0(t)$ for $t \ge 0$. -/
theorem initialForceAgeForm_eq_initialCumForce {u₀ P κ : ℝ → ℝ} {κ_max : ℝ}
    (hu₀_meas : Measurable u₀) (hu₀_nonneg : ∀ s ≥ 0, 0 ≤ u₀ s)
    (hu₀_int : IntegrableOn u₀ (Ici 0) volume) (hu₀_neg : ∀ s < 0, u₀ s = 0)
    (hP_anti : AntitoneOn P (Ici 0)) (hP_nonneg : ∀ a ≥ 0, 0 ≤ P a) (hκ_meas : Measurable κ)
    (hκ_nonneg : ∀ a ≥ 0, 0 ≤ κ a) (hκ_le : ∀ a ≥ 0, κ a ≤ κ_max) {t : ℝ} (ht : 0 ≤ t) :
    initialForceAgeForm u₀ P κ t = initialCumForce u₀ P κ t := by
  have hprod_int := integrable_uncurry_initKernelExt hu₀_meas hu₀_nonneg hu₀_int hu₀_neg
    hP_anti hP_nonneg hκ_meas hκ_nonneg hκ_le ht
  calc initialForceAgeForm u₀ P κ t
      = ∫ a in Ici (0 : ℝ), ∫ r in (0 : ℝ)..t, initKernelExt u₀ P κ r a := by
        rw [initialForceAgeForm_apply]
        exact setIntegral_congr_fun measurableSet_Ici fun a ha ↦ by
          rw [← intervalIntegral.integral_mul_const]
          exact intervalIntegral.integral_congr fun r _ ↦ (initKernelExt_eq hu₀_neg r ha).symm
    _ = ∫ r in (0 : ℝ)..t, ∫ a in Ici (0 : ℝ), initKernelExt u₀ P κ r a :=
        (intervalIntegral_integral_swap hprod_int).symm
    _ = initialCumForce u₀ P κ t := by
        rw [initialCumForce_apply]
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        have hr0 : 0 ≤ r := ((uIcc_of_le ht) ▸ hr).1
        have h1 : (∫ a in Ici (0 : ℝ), initKernelExt u₀ P κ r a) =
            ∫ a : ℝ, initKernelExt u₀ P κ r a := by
          rw [← integral_indicator measurableSet_Ici]
          exact integral_congr_ae (ae_of_all _ fun a ↦ by
            by_cases ha : 0 ≤ a; · simp [ha]
            · simp [ha, initKernelExt, hu₀_neg (a - r) (by linarith)])
        have h2 : (∫ a : ℝ, initKernelExt u₀ P κ r a) =
            ∫ s : ℝ, u₀ s * (pExt P (s + r) / pExt P s) * κ (s + r) := by
          simpa [initKernelExt, sub_add_cancel] using integral_sub_right_eq_self
            (fun s ↦ u₀ s * (pExt P (s + r) / pExt P s) * κ (s + r)) r (μ := volume)
        have h3 : (∫ s : ℝ, u₀ s * (pExt P (s + r) / pExt P s) * κ (s + r)) =
            initialForceRate u₀ P κ r := by
          rw [initialForceRate_apply, ← integral_indicator measurableSet_Ici]
          exact integral_congr_ae (ae_of_all _ fun s ↦ by
            by_cases hs : 0 ≤ s; · simp [hs, add_nonneg hs hr0, pExt]
            · simp [hs, hu₀_neg s (lt_of_not_ge hs)])
        exact h1.trans (h2.trans h3)

private lemma intervalIntegrable_initialForceRate_max {u₀ P κ : ℝ → ℝ} {κ_max : ℝ}
    (hu₀_meas : Measurable u₀) (hu₀_nonneg : ∀ s ≥ 0, 0 ≤ u₀ s)
    (hu₀_int : IntegrableOn u₀ (Ici 0) volume) (hP_anti : AntitoneOn P (Ici 0))
    (hP_nonneg : ∀ a ≥ 0, 0 ≤ P a) (hκ_meas : Measurable κ)
    (hκ_nonneg : ∀ a ≥ 0, 0 ≤ κ a) (hκ_le : ∀ a ≥ 0, κ a ≤ κ_max) (a b : ℝ) :
    IntervalIntegrable (fun r ↦ initialForceRate u₀ P κ (max r 0)) volume a b := by
  have hP_meas := measurable_pExt hP_anti
  set g : ℝ × ℝ → ℝ := fun p ↦
    u₀ p.2 * (pExt P (p.2 + max p.1 0) / pExt P p.2) * κ (p.2 + max p.1 0)
  have hg : Measurable g :=
    ((hu₀_meas.comp measurable_snd).mul
      ((hP_meas.comp (measurable_snd.add (measurable_fst.max measurable_const))).div
        (hP_meas.comp measurable_snd))).mul
      (hκ_meas.comp (measurable_snd.add (measurable_fst.max measurable_const)))
  have hg_int : AEStronglyMeasurable (fun r ↦ ∫ s in Ici (0 : ℝ), g (r, s)) volume :=
    hg.aestronglyMeasurable.integral_prod_right' (μ := volume) (ν := volume.restrict (Ici (0 : ℝ)))
  have hfn : (fun r ↦ initialForceRate u₀ P κ (max r 0)) =
      fun r ↦ ∫ s in Ici (0 : ℝ), g (r, s) := funext fun r ↦
    (initialForceRate_apply u₀ P κ _).trans <| setIntegral_congr_fun measurableSet_Ici fun s hs ↦ by
      simp [g, pExt, mem_Ici.mp hs, add_nonneg hs (le_max_right r 0)]
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (hs := by rw [uIoc]; exact measure_Ioc_lt_top.ne)
    (C := κ_max * ∫ s in Ici (0 : ℝ), u₀ s)).mono' (hfn ▸ hg_int.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r _
  have hb := initialForceRate_le hu₀_meas hu₀_nonneg hu₀_int hP_anti hP_nonneg
    hκ_meas hκ_nonneg hκ_le (le_max_right r 0)
  rw [Real.norm_of_nonneg hb.1]; exact hb.2

/-- At $t = 0$, the cumulative initial force of infection vanishes: $J_0(0) = 0$. -/
theorem initialCumForce_zero (u₀ P κ : ℝ → ℝ) : initialCumForce u₀ P κ 0 = 0 := by
  simp [initialCumForce_apply]

/-- The cumulative initial force of infection $J_0$ is monotone increasing on $[0, \infty)$. -/
theorem monotoneOn_initialCumForce {u₀ P κ : ℝ → ℝ} {κ_max : ℝ} (hu₀_meas : Measurable u₀)
    (hu₀_nonneg : ∀ s ≥ 0, 0 ≤ u₀ s) (hu₀_int : IntegrableOn u₀ (Ici 0) volume)
    (hP_anti : AntitoneOn P (Ici 0)) (hP_nonneg : ∀ a ≥ 0, 0 ≤ P a) (hκ_meas : Measurable κ)
    (hκ_nonneg : ∀ a ≥ 0, 0 ≤ κ a) (hκ_le : ∀ a ≥ 0, κ a ≤ κ_max) :
    MonotoneOn (initialCumForce u₀ P κ) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ h12
  have hint : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable (initialForceRate u₀ P κ) volume a b :=
    fun a b ha hb ↦ (intervalIntegrable_initialForceRate_max hu₀_meas hu₀_nonneg hu₀_int hP_anti
      hP_nonneg hκ_meas hκ_nonneg hκ_le a b).congr fun r hr ↦ by
        rw [max_eq_left ((le_min ha hb).trans (uIoc_subset_uIcc hr).1)]
  rw [initialCumForce_apply, initialCumForce_apply,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 t₁ le_rfl ht₁) (hint t₁ t₂ ht₁ ht₂),
    le_add_iff_nonneg_right]
  exact intervalIntegral.integral_nonneg (μ := volume) h12 fun r hr ↦
    (initialForceRate_le hu₀_meas hu₀_nonneg hu₀_int hP_anti hP_nonneg hκ_meas hκ_nonneg hκ_le
      (ht₁.trans hr.1)).1

/-- The cumulative initial force of infection $J_0(t)$ is nonnegative for all $t \ge 0$. -/
theorem initialCumForce_nonneg {u₀ P κ : ℝ → ℝ} {κ_max : ℝ} (hu₀_meas : Measurable u₀)
    (hu₀_nonneg : ∀ s ≥ 0, 0 ≤ u₀ s) (hu₀_int : IntegrableOn u₀ (Ici 0) volume)
    (hP_anti : AntitoneOn P (Ici 0)) (hP_nonneg : ∀ a ≥ 0, 0 ≤ P a) (hκ_meas : Measurable κ)
    (hκ_nonneg : ∀ a ≥ 0, 0 ≤ κ a) (hκ_le : ∀ a ≥ 0, κ a ≤ κ_max) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ initialCumForce u₀ P κ t := by
  simpa using monotoneOn_initialCumForce hu₀_meas hu₀_nonneg hu₀_int hP_anti hP_nonneg
    hκ_meas hκ_nonneg hκ_le (le_refl (0 : ℝ)) ht ht

/-- The cumulative initial force of infection $J_0$ is continuous on $[0, \infty)$. -/
theorem continuousOn_initialCumForce {u₀ P κ : ℝ → ℝ} {κ_max : ℝ} (hu₀_meas : Measurable u₀)
    (hu₀_nonneg : ∀ s ≥ 0, 0 ≤ u₀ s) (hu₀_int : IntegrableOn u₀ (Ici 0) volume)
    (hP_anti : AntitoneOn P (Ici 0)) (hP_nonneg : ∀ a ≥ 0, 0 ≤ P a) (hκ_meas : Measurable κ)
    (hκ_nonneg : ∀ a ≥ 0, 0 ≤ κ a) (hκ_le : ∀ a ≥ 0, κ a ≤ κ_max) :
    ContinuousOn (initialCumForce u₀ P κ) (Ici 0) :=
  (intervalIntegral.continuous_primitive (intervalIntegrable_initialForceRate_max hu₀_meas
    hu₀_nonneg hu₀_int hP_anti hP_nonneg hκ_meas hκ_nonneg hκ_le) 0).continuousOn.congr fun t ht ↦
      (initialCumForce_apply u₀ P κ t).trans <| intervalIntegral.integral_congr fun r hr ↦ by
        rw [max_eq_left (((uIcc_of_le ht) ▸ hr).1)]

/-- When the instantaneous initial force rate is integrable on $[0, \infty)$, the cumulative
initial force $J_0(t)$ is bounded above by $J_0^\infty$ and converges to $J_0^\infty$ as
$t \to \infty$. -/
theorem tendsto_initialCumForce_atTop {u₀ P κ : ℝ → ℝ}
    (h_nonneg : ∀ r ≥ 0, 0 ≤ initialForceRate u₀ P κ r)
    (h_int : IntegrableOn (initialForceRate u₀ P κ) (Ici 0) volume) :
    Tendsto (initialCumForce u₀ P κ) atTop (𝓝 (initialCumForceFinal u₀ P κ)) ∧
      ∀ t ≥ 0, initialCumForce u₀ P κ t ≤ initialCumForceFinal u₀ P κ := by
  have h_eq : (∫ r in Ioi (0 : ℝ), initialForceRate u₀ P κ r) = initialCumForceFinal u₀ P κ := by
    rw [initialCumForceFinal_def]; exact setIntegral_congr_set Ioi_ae_eq_Ici
  refine ⟨h_eq ▸ initialCumForce_def u₀ P κ ▸ intervalIntegral_tendsto_integral_Ioi 0
    (h_int.mono_set Ioi_subset_Ici_self) tendsto_id, fun t ht ↦ ?_⟩
  rw [initialCumForce_apply, intervalIntegral.integral_of_le ht, initialCumForceFinal_def]
  exact setIntegral_mono_set h_int ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ h_nonneg))
    (Eventually.of_forall fun _ hx ↦ hx.1.le)

/-! ### Susceptible dynamics and threshold-delay set -/

private lemma intervalIntegrable_of_continuousOn_Ici {I : ℝ → ℝ} (hI : ContinuousOn I (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable I volume a b := by
  have hcont : Continuous (fun x ↦ I (max x 0)) :=
    hI.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  exact (hcont.intervalIntegrable a b).congr fun x hx ↦ by
    rw [max_eq_left ((le_min ha hb).trans (uIoc_subset_uIcc hx).1)]

private lemma continuousOn_cumForce {I : ℝ → ℝ} (hI : ContinuousOn I (Ici 0)) :
    ContinuousOn (cumForceFromInfluence I) (Ici 0) := by
  have hcont : Continuous (fun x ↦ I (max x 0)) :=
    hI.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  refine (intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b)
    0).continuousOn.congr fun u hu ↦ (cumForceFromInfluence_apply I u).trans <|
      intervalIntegral.integral_congr fun s hs ↦ by rw [max_eq_left (((uIcc_of_le hu) ▸ hs).1)]

/-- Integrating the susceptible differential equation $S'(t) = -S(t) I(t)$ on $(0, \infty)$
for continuous $S$ and $I$ yields $S(t) = S(0) e^{-J(t)}$ for all $t \ge 0$. -/
theorem susceptibles_eq_of_hasDerivAt {S I : ℝ → ℝ} (hI : ContinuousOn I (Ici 0))
    (hS_cont : ContinuousOn S (Ici 0)) (hS_deriv : ∀ t > 0, HasDerivAt S (-S t * I t) t)
    {t : ℝ} (ht : 0 ≤ t) : S t = susceptibles (S 0) (cumForceFromInfluence I) t := by
  set J := cumForceFromInfluence I
  have hI_ext : Continuous (fun x ↦ I (max x 0)) :=
    hI.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  set g : ℝ → ℝ := fun u ↦ S u * Real.exp (J u)
  have hg_cont : ContinuousOn g (Ici 0) :=
    hS_cont.mul (Real.continuous_exp.comp_continuousOn (continuousOn_cumForce hI))
  have hg_deriv : ∀ u ∈ interior (Ici (0 : ℝ)), HasDerivAt g 0 u := fun u hu ↦ by
    rw [interior_Ici, mem_Ioi] at hu
    have hJ_d : HasDerivAt J (I u) u :=
      (show HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, I (max s 0)) (I u) u by
        simpa [max_eq_left hu.le] using intervalIntegral.integral_hasDerivAt_right
          (hI_ext.intervalIntegrable 0 u) (hI_ext.stronglyMeasurableAtFilter volume (𝓝 u))
          hI_ext.continuousAt).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ici_mem_nhds hu) fun x hx ↦
        (cumForceFromInfluence_apply I x).trans (intervalIntegral.integral_congr fun s hs ↦ by
          rw [max_eq_left (((uIcc_of_le hx) ▸ hs).1)]))
    convert (hS_deriv u hu).mul ((Real.hasDerivAt_exp (J u)).comp u hJ_d) using 1 <;>
      [rfl; (dsimp; ring)]
  have hgd : DifferentiableOn ℝ g (interior (Ici 0)) :=
    fun u hu ↦ (hg_deriv u hu).differentiableAt.differentiableWithinAt
  have hge : g t = g 0 := le_antisymm
    (antitoneOn_of_deriv_nonpos (convex_Ici 0) hg_cont hgd
      (fun u hu ↦ le_of_eq (hg_deriv u hu).deriv) le_rfl ht ht)
    (monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont hgd
      (fun u hu ↦ le_of_eq (hg_deriv u hu).deriv.symm) le_rfl ht ht)
  have hmul : S t * Real.exp (J t) = S 0 := by simpa [g, J, cumForceFromInfluence_apply] using hge
  rw [susceptibles_apply, ← hmul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Cumulative disease prevalence $S(0) - S(t)$ equals $S(0) f(J(t))$ for $t \ge 0$. -/
theorem susceptibles_sub_eq_skellam {S I : ℝ → ℝ} (hI : ContinuousOn I (Ici 0))
    (hS_cont : ContinuousOn S (Ici 0)) (hS_deriv : ∀ t > 0, HasDerivAt S (-S t * I t) t)
    {t : ℝ} (ht : 0 ≤ t) : S 0 - S t = S 0 * skellam (cumForceFromInfluence I t) := by
  rw [susceptibles_eq_of_hasDerivAt hI hS_cont hS_deriv ht, susceptibles_apply, skellam_apply]; ring

/-- When $S(0) > 0$, the cumulative force of infection satisfies $J(t) = \log(S(0) / S(t))$
for all $t \ge 0$. -/
theorem cumForce_eq_log_div_susceptibles {S I : ℝ → ℝ} (hI : ContinuousOn I (Ici 0))
    (hS_cont : ContinuousOn S (Ici 0)) (hS_deriv : ∀ t > 0, HasDerivAt S (-S t * I t) t)
    (hS0 : 0 < S 0) {t : ℝ} (ht : 0 ≤ t) :
    cumForceFromInfluence I t = Real.log (S 0 / S t) := by
  rw [susceptibles_eq_of_hasDerivAt hI hS_cont hS_deriv ht, susceptibles_apply,
    div_mul_eq_div_div, div_self hS0.ne', one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

private lemma continuousOn_dosage {I : ℝ → ℝ} (hI : ContinuousOn I (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (fun r ↦ ∫ s in r..t, I s) (Icc 0 t) :=
  ((continuousOn_const (c := cumForceFromInfluence I t)).sub
    ((continuousOn_cumForce hI).mono Icc_subset_Ici_self)).congr fun r hr ↦ by
      simp only [cumForceFromInfluence_apply, Pi.sub_apply]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_continuousOn_Ici hI le_rfl hr.1)
        (intervalIntegrable_of_continuousOn_Ici hI hr.1 ht)]

/-- For continuous $I$ on $[0, \infty)$ and $t \ge 0$, the threshold-delay set $L(t, m)$ is
compact. -/
theorem isCompact_thresholdDelaySet {I : ℝ → ℝ} (hI : ContinuousOn I (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) (m : ℝ) : IsCompact (thresholdDelaySet I t m) := by
  refine isCompact_Icc.of_isClosed_subset ?_ fun _ hr ↦ (mem_thresholdDelaySet_iff.mp hr).1
  convert (continuousOn_dosage hI ht).preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_singleton (x := m)) using 1; ext r; simp [mem_thresholdDelaySet_iff]

/-- When $0 \le m \le J(t)$ and $I$ is continuous on $[0, \infty)$, the threshold-delay set
$L(t, m)$ is nonempty. -/
theorem thresholdDelaySet_nonempty {I : ℝ → ℝ} (hI : ContinuousOn I (Ici 0))
    {t m : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m) (hmJ : m ≤ cumForceFromInfluence I t) :
    (thresholdDelaySet I t m).Nonempty := by
  rcases intermediate_value_Icc' ht (continuousOn_dosage hI ht)
    ⟨by simpa using hm, by simpa [cumForceFromInfluence_apply] using hmJ⟩ with ⟨r, hr, hrm⟩
  exact ⟨r, mem_thresholdDelaySet_iff.mpr ⟨hr, hrm⟩⟩

/-- When $0 \le m \le J(t)$, the lower threshold-delay time $\tau_\diamond(t, m) = \inf L(t, m)$
belongs to $L(t, m)$. -/
theorem tauInf_mem_thresholdDelaySet {I : ℝ → ℝ} (hI : ContinuousOn I (Ici 0))
    {t m : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m) (hmJ : m ≤ cumForceFromInfluence I t) :
    tauInf I t m ∈ thresholdDelaySet I t m :=
  tauInf_def I t m ▸ (isCompact_thresholdDelaySet hI ht m).sInf_mem
    (thresholdDelaySet_nonempty hI ht hm hmJ)

/-- When $0 \le m \le J(t)$, the upper threshold-delay time $\tau^\diamond(t, m) = \sup L(t, m)$
belongs to $L(t, m)$. -/
theorem tauSup_mem_thresholdDelaySet {I : ℝ → ℝ} (hI : ContinuousOn I (Ici 0))
    {t m : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m) (hmJ : m ≤ cumForceFromInfluence I t) :
    tauSup I t m ∈ thresholdDelaySet I t m :=
  tauSup_def I t m ▸ (isCompact_thresholdDelaySet hI ht m).sSup_mem
    (thresholdDelaySet_nonempty hI ht hm hmJ)

/-- When $0 \le m \le J(t)$, the threshold-delay times satisfy
$\tau_\diamond(t, m) \le \tau^\diamond(t, m)$, and for nonnegative $I$ the set $L(t, m)$ is the
closed interval $[\tau_\diamond(t, m), \tau^\diamond(t, m)]$. -/
theorem tauInf_le_tauSup {I : ℝ → ℝ} (hI : ContinuousOn I (Ici 0))
    (hI_nonneg : ∀ s ≥ 0, 0 ≤ I s) {t m : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hmJ : m ≤ cumForceFromInfluence I t) :
    tauInf I t m ≤ tauSup I t m ∧
      thresholdDelaySet I t m = Icc (tauInf I t m) (tauSup I t m) := by
  have hcomp := isCompact_thresholdDelaySet hI ht m
  have hinf := mem_thresholdDelaySet_iff.mp (tauInf_mem_thresholdDelaySet hI ht hm hmJ)
  have hsup := mem_thresholdDelaySet_iff.mp (tauSup_mem_thresholdDelaySet hI ht hm hmJ)
  refine ⟨tauInf_def I t m ▸ csInf_le hcomp.bddBelow (tauSup_mem_thresholdDelaySet hI ht hm hmJ),
    Subset.antisymm (fun r hr ↦ ⟨tauInf_def I t m ▸ csInf_le hcomp.bddBelow hr,
      tauSup_def I t m ▸ le_csSup hcomp.bddAbove hr⟩) fun r hr ↦ ?_⟩
  have hr_Icc : r ∈ Icc 0 t := ⟨hinf.1.1.trans hr.1, hr.2.trans hsup.1.2⟩
  refine mem_thresholdDelaySet_iff.mpr ⟨hr_Icc, le_antisymm ?_ ?_⟩
  · linarith [hinf.2, intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_continuousOn_Ici hI hinf.1.1 hr_Icc.1)
      (intervalIntegrable_of_continuousOn_Ici hI hr_Icc.1 ht),
      intervalIntegral.integral_nonneg (μ := volume) hr.1 fun s hs ↦
        hI_nonneg s (hinf.1.1.trans hs.1)]
  · linarith [hsup.2, intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_continuousOn_Ici hI hr_Icc.1 hsup.1.1)
      (intervalIntegrable_of_continuousOn_Ici hI hsup.1.1 ht),
      intervalIntegral.integral_nonneg (μ := volume) hr.2 fun s hs ↦
        hI_nonneg s (hr_Icc.1.trans hs.1)]

/-- When the infective influence $I$ is continuous and strictly positive on $[0, \infty)$ and
$0 \le m \le J(t)$, the threshold-delay set $L(t, m)$ is a singleton and
$\tau_\diamond(t, m) = \tau^\diamond(t, m)$. -/
theorem existsUnique_mem_thresholdDelaySet_of_pos {I : ℝ → ℝ} (hI : ContinuousOn I (Ici 0))
    (hI_pos : ∀ s ≥ 0, 0 < I s) {t m : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hmJ : m ≤ cumForceFromInfluence I t) :
    (∃! r, r ∈ thresholdDelaySet I t m) ∧ tauInf I t m = tauSup I t m := by
  have huniq : ∀ r₁ ∈ thresholdDelaySet I t m, ∀ r₂ ∈ thresholdDelaySet I t m, r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂
    wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
    · exact (this r₂ hr₂ r₁ hr₁ (le_of_not_ge hle)).symm
    refine hle.eq_or_lt.elim id fun hlt ↦ False.elim ?_
    rcases mem_thresholdDelaySet_iff.mp hr₁ with ⟨h1_Icc, h1_eq⟩
    rcases mem_thresholdDelaySet_iff.mp hr₂ with ⟨h2_Icc, h2_eq⟩
    linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_continuousOn_Ici hI h1_Icc.1 h2_Icc.1)
        (intervalIntegrable_of_continuousOn_Ici hI h2_Icc.1 ht),
      intervalIntegral.integral_pos hlt (hI.mono fun s hs ↦ h1_Icc.1.trans hs.1)
        (fun s hs ↦ (hI_pos s (h1_Icc.1.trans hs.1.le)).le)
        ⟨r₁, left_mem_Icc.mpr hlt.le, hI_pos r₁ h1_Icc.1⟩]
  have hinf := tauInf_mem_thresholdDelaySet hI ht hm hmJ
  have hsup := tauSup_mem_thresholdDelaySet hI ht hm hmJ
  exact ⟨⟨tauInf I t m, hinf, fun r hr ↦ huniq r hr (tauInf I t m) hinf⟩,
    huniq (tauInf I t m) hinf (tauSup I t m) hsup⟩

/-- Every infection time $r \in L(t, m)$ satisfies $J(r) = J(t) - m$, and when $m \le J(t)$
the cumulative prevalence at $r$ equals $S_0 f([J(t) - m]_+)$. -/
theorem cumForce_of_mem_thresholdDelaySet {I : ℝ → ℝ} (hI : ContinuousOn I (Ici 0))
    {t m r : ℝ} (S₀ : ℝ) (hmJ : m ≤ cumForceFromInfluence I t)
    (hr : r ∈ thresholdDelaySet I t m) :
    cumForceFromInfluence I r = cumForceFromInfluence I t - m ∧
      S₀ - susceptibles S₀ (cumForceFromInfluence I) r =
        S₀ * skellam (posPart (cumForceFromInfluence I t - m)) := by
  rcases mem_thresholdDelaySet_iff.mp hr with ⟨hr_Icc, hrm⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_continuousOn_Ici hI le_rfl hr_Icc.1)
    (intervalIntegrable_of_continuousOn_Ici hI hr_Icc.1 (hr_Icc.1.trans hr_Icc.2))
  have hJr : cumForceFromInfluence I r = cumForceFromInfluence I t - m := by
    rw [cumForceFromInfluence_apply, cumForceFromInfluence_apply]; linarith
  refine ⟨hJr, ?_⟩
  rw [susceptibles_apply, hJr, posPart_of_nonneg (sub_nonneg.mpr hmJ), skellam_apply]; ring

/-- If a host infected at time $r'$ turns infective at time $t' \in [0, t]$ ($r' \in L(t', m)$),
then $m \le J(t)$, there exists $r \in L(t, m)$ with $r' \le r$, and
$r' \in [0, \tau^\diamond(t, m)]$. -/
theorem mem_Icc_tauSup_of_mem_thresholdDelaySet {I : ℝ → ℝ} (hI : ContinuousOn I (Ici 0))
    (hI_nonneg : ∀ s ≥ 0, 0 ≤ I s) {t t' m r' : ℝ} (hm : 0 ≤ m) (ht' : t' ∈ Icc 0 t)
    (hr' : r' ∈ thresholdDelaySet I t' m) :
    m ≤ cumForceFromInfluence I t ∧ (∃ r ∈ thresholdDelaySet I t m, r' ≤ r) ∧
      r' ∈ Icc 0 (tauSup I t m) := by
  have ht : 0 ≤ t := ht'.1.trans ht'.2
  rcases mem_thresholdDelaySet_iff.mp hr' with ⟨hr'_Icc, hr'_eq⟩
  have hadd_rt := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_continuousOn_Ici hI hr'_Icc.1 ht'.1)
    (intervalIntegrable_of_continuousOn_Ici hI ht'.1 ht)
  have hnn_tt := intervalIntegral.integral_nonneg (μ := volume) ht'.2 fun s hs ↦
    hI_nonneg s (ht'.1.trans hs.1)
  have hadd_0t := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_continuousOn_Ici hI le_rfl hr'_Icc.1)
    (intervalIntegrable_of_continuousOn_Ici hI hr'_Icc.1 ht)
  have hmJ : m ≤ cumForceFromInfluence I t := by
    rw [cumForceFromInfluence_apply]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hr'_Icc.1 fun s hs ↦ hI_nonneg s hs.1]
  rcases intermediate_value_Icc' (hr'_Icc.2.trans ht'.2)
    ((continuousOn_dosage hI ht).mono fun s hs ↦ ⟨hr'_Icc.1.trans hs.1, hs.2⟩)
    ⟨by simpa using hm, by linarith⟩ with ⟨r, hr_sub, hrm⟩
  have hr_mem : r ∈ thresholdDelaySet I t m :=
    mem_thresholdDelaySet_iff.mpr ⟨⟨hr'_Icc.1.trans hr_sub.1, hr_sub.2⟩, hrm⟩
  refine ⟨hmJ, ⟨r, hr_mem, hr_sub.1⟩, ⟨hr'_Icc.1, hr_sub.1.trans ?_⟩⟩
  rw [tauSup_def]; exact le_csSup (isCompact_thresholdDelaySet hI ht m).bddAbove hr_mem

private lemma exists_mem_thresholdDelaySet_of_mem {I : ℝ → ℝ} (hI : ContinuousOn I (Ici 0))
    (hI_nonneg : ∀ s ≥ 0, 0 ≤ I s) {t m r r' : ℝ} (hm : 0 ≤ m)
    (hr : r ∈ thresholdDelaySet I t m) (hr' : r' ∈ Icc 0 r) :
    ∃ t' ∈ Icc 0 t, r' ∈ thresholdDelaySet I t' m := by
  rcases mem_thresholdDelaySet_iff.mp hr with ⟨hr_Icc, hr_eq⟩
  have ht : 0 ≤ t := hr_Icc.1.trans hr_Icc.2
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_continuousOn_Ici hI hr'.1 hr_Icc.1)
    (intervalIntegrable_of_continuousOn_Ici hI hr_Icc.1 ht)
  have hnn := intervalIntegral.integral_nonneg (μ := volume) hr'.2 fun s hs ↦
    hI_nonneg s (hr'.1.trans hs.1)
  have hI_ext : Continuous (fun x ↦ I (max x 0)) :=
    hI.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  have hcont_u : ContinuousOn (fun u ↦ ∫ s in r'..u, I s) (Icc r' t) :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hI_ext.intervalIntegrable a b) r'
      |>.continuousOn).congr fun u hu ↦ intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hu.1] at hs; rw [max_eq_left (hr'.1.trans hs.1)]
  rcases intermediate_value_Icc (hr'.2.trans hr_Icc.2) hcont_u ⟨by simpa using hm, by linarith⟩
    with ⟨t', ht'_sub, ht'_eq⟩
  exact ⟨t', ⟨hr'.1.trans ht'_sub.1, ht'_sub.2⟩,
    mem_thresholdDelaySet_iff.mpr ⟨⟨hr'.1, ht'_sub.1⟩, ht'_eq⟩⟩

/-- Conversely, when $0 \le m \le J(t)$, every host infected at a time
$r' \in [0, \tau_\diamond(t, m)]$ turns infective at some time $t' \in [0, t]$. -/
theorem exists_mem_thresholdDelaySet_of_le_tauInf {I : ℝ → ℝ} (hI : ContinuousOn I (Ici 0))
    (hI_nonneg : ∀ s ≥ 0, 0 ≤ I s) {t m r' : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hmJ : m ≤ cumForceFromInfluence I t) (hr' : r' ∈ Icc 0 (tauInf I t m)) :
    ∃ t' ∈ Icc 0 t, r' ∈ thresholdDelaySet I t' m :=
  exists_mem_thresholdDelaySet_of_mem hI hI_nonneg hm
    (tauInf_mem_thresholdDelaySet hI ht hm hmJ) hr'

/-- A host infected at time $r'$ turns infective during $[0, t]$ if and only if $r' \in [0, r]$
for some $r \in L(t, m)$. -/
theorem exists_mem_thresholdDelaySet_Icc_iff {I : ℝ → ℝ} (hI : ContinuousOn I (Ici 0))
    (hI_nonneg : ∀ s ≥ 0, 0 ≤ I s) {t m r' : ℝ} (hm : 0 ≤ m) :
    (∃ t' ∈ Icc 0 t, r' ∈ thresholdDelaySet I t' m) ↔
      ∃ r ∈ thresholdDelaySet I t m, r' ∈ Icc 0 r :=
  ⟨fun ⟨_, ht', hr'⟩ ↦
      let ⟨_, ⟨r, hr, hle⟩, hr'_Icc⟩ :=
        mem_Icc_tauSup_of_mem_thresholdDelaySet hI hI_nonneg hm ht' hr'
      ⟨r, hr, ⟨hr'_Icc.1, hle⟩⟩,
    fun ⟨_, hr, hr'⟩ ↦ exists_mem_thresholdDelaySet_of_mem hI hI_nonneg hm hr hr'⟩

/-- Squeezing cumulative incidence $C(t)$ between cumulative susceptible prevalence at
$\tau_\diamond(t, m)$ and $\tau^\diamond(t, m)$ when $m \le J(t)$ and vanishing when $J(t) < m$
yields $C(t) = S_0 f([J(t) - m]_+)$. -/
theorem cumIncidence_eq_skellam_posPart {I : ℝ → ℝ} (hI : ContinuousOn I (Ici 0))
    {S₀ t m C_t : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m)
    (h_lt : cumForceFromInfluence I t < m → C_t = 0)
    (h_ge : m ≤ cumForceFromInfluence I t →
      S₀ - susceptibles S₀ (cumForceFromInfluence I) (tauInf I t m) ≤ C_t ∧
        C_t ≤ S₀ - susceptibles S₀ (cumForceFromInfluence I) (tauSup I t m)) :
    C_t = S₀ * skellam (posPart (cumForceFromInfluence I t - m)) := by
  rcases lt_or_ge (cumForceFromInfluence I t) m with hlt | hge
  · rw [h_lt hlt, posPart_of_nonpos (sub_nonpos.mpr hlt.le), skellam_zero, mul_zero]
  · rcases h_ge hge with ⟨hlow, hhigh⟩
    exact le_antisymm
      (hhigh.trans_eq (cumForce_of_mem_thresholdDelaySet hI S₀ hge
        (tauSup_mem_thresholdDelaySet hI ht hm hge)).2)
      ((cumForce_of_mem_thresholdDelaySet hI S₀ hge
        (tauInf_mem_thresholdDelaySet hI ht hm hge)).2.symm.trans_le hlow)

/-- Substituting $C(s) = S_0 f([J(s) - m]_+)$ for $s \in [0, t]$ expresses the cumulative force
of infection identity in terms of `fixedVolterraOp (infectivityKernel S₀ P κ) m J₀ J t`. -/
theorem integral_cumIncidence_eq_fixedVolterraOp {C P κ J₀ J : ℝ → ℝ} {S₀ m t : ℝ} (ht : 0 ≤ t)
    (hC : ∀ s ∈ Icc 0 t, C s = S₀ * skellam (posPart (J s - m))) :
    (∫ a in (0 : ℝ)..t, C (t - a) * P a * κ a) + J₀ t =
      fixedVolterraOp (infectivityKernel S₀ P κ) m J₀ J t := by
  rw [fixedVolterraOp_apply]; congr 1; refine intervalIntegral.integral_congr fun a ha ↦ ?_
  rw [uIcc_of_le ht] at ha
  rw [hC (t - a) ⟨sub_nonneg.mpr ha.2, sub_le_self t ha.1⟩, infectivityKernel_apply]; ring

end Papers.arxiv_2409_17278
