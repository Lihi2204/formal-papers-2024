module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: CH Ramanjaneyulu, Dinesh Nayak, D K K
   Vamsi, "A Study of Quantitative Correlations Between Crucial Bio-markers and the Optimal Drug
   Regimen of Type-I Lepra Reaction", arXiv:2405.07183 (v1), https://arxiv.org/abs/2405.07183v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07183.WellPosedness

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Dosage Optimal Drug Regimen Existence (`arXiv:2405.07183v1`)

This module proves uniform downstream trajectory stability and existence of optimal multidrug
therapy (MDT) controls for the single-dosage 11-compartment Type-I Lepra reaction model:

1. **Downstream uniform trajectory stability** (`tendstoUniformlyOn_downstream_of_pk`): uniform
   convergence of $(c_1, c_2)$ and $c_{1,\mathrm{tox}}$ on `[0, T]` implies uniform convergence of
   all 11 biological compartments on `[0, T]`.
2. **Single-dosage optimal control existence** (`exists_optimal_singleDosage_control`), proving the
   main analytical existence result of Section 3 unconditionally for every toxicity delay
   $\tau_d \ge 0$, together with zero-history, zero-delay, and clinical parameter specializations.

## Main declarations

* `Papers.arxiv_2405_07183.tendstoUniformlyOn_downstream_of_pk`,
  `Papers.arxiv_2405_07183.norm_projPkCLM_le`:
  11-compartment uniform trajectory stability from pharmacokinetic uniform convergence.
* `Papers.arxiv_2405_07183.singleControlPenalty`,
  `Papers.arxiv_2405_07183.delayControlPenalty`,
  `Papers.arxiv_2405_07183.convexOn_singleControlPenalty`,
  `Papers.arxiv_2405_07183.convexOn_delayControlPenalty`:
  quadratic drug penalty functionals and their convexity on admissible control sets.
* `Papers.arxiv_2405_07183.exists_optimal_singleDosage_control`,
  `Papers.arxiv_2405_07183.exists_optimal_singleDosage_control_zero_history`,
  `Papers.arxiv_2405_07183.exists_optimal_singleDosage_control_zero_delay`,
  `Papers.arxiv_2405_07183.exists_optimal_clinical_singleDosage`:
  existence of optimal MDT controls $(D_1^*, D_2^*, D_3^*)$ minimizing $\mathcal{J}_{\min}$ on
  `[0, T]` and attaining the infimum over `singleAdmissibleSolutions`.

## Source correspondence

Read against `main.tex` (`arXiv:2405.07183v1`):

* Section 3 (`\label{th1}`, `main.tex:346-411`, conditions `F1`–`F5`):
  `convexOn_singleControlPenalty`, `exists_optimal_singleDosage_control`,
  `exists_optimal_singleDosage_control_zero_history`,
  `exists_optimal_singleDosage_control_zero_delay`, `exists_optimal_clinical_singleDosage`.

## Formalization Notes

None in this module (the main existence statement at `main.tex:346-349` holds for all nonnegative
rate parameters, nonnegative core initial data, nonnegative quadratic weights $P, Q, R \ge 0$, and
delays $\tau_d \ge 0$).
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2405_07183

/-! ### 1. Downstream Uniform Trajectory Stability under Pharmacokinetic Convergence -/

/-- **Uniform downstream stability on `[0, T]`:** if trajectories `x_n` and `x_star` starting at
`x₀` remain uniformly bounded in `ℝ¹¹` with nonnegative core compartments, and their
pharmacokinetic projections `projPkCLM (x_n t)` together with effective delayed plasma toxicity
concentrations `tox_n t` converge uniformly on `[0, T]` to `projPkCLM (x_star t)` and `tox_star t`,
then `x_n → x_star` uniformly in all 11 compartments on `[0, T]`. -/
theorem tendstoUniformlyOn_downstream_of_pk {K : LepraReactionKinetics} (hK : NonnegKinetics K)
    {T R_all : ℝ} (hT : 0 ≤ T) (hR_all : 0 ≤ R_all)
    {x₀ : CompartmentVec}
    {drugSeq : ℕ → ℝ → ℝ} {drugStar : ℝ → ℝ}
    {toxSeq : ℕ → ℝ → ℝ} {toxStar : ℝ → ℝ}
    (hDrugSeq_m : ∀ n, AEStronglyMeasurable (drugSeq n) (volume.restrict (Icc 0 T)))
    (hDrugStar_m : AEStronglyMeasurable drugStar (volume.restrict (Icc 0 T)))
    (hDrugSeq_b : ∀ n, ∀ t ∈ Icc 0 T, |drugSeq n t| ≤ R_all)
    (hDrugStar_b : ∀ t ∈ Icc 0 T, |drugStar t| ≤ R_all)
    (hToxSeq_cont : ∀ n, ContinuousOn (toxSeq n) (Icc 0 T))
    (hToxStar_cont : ContinuousOn toxStar (Icc 0 T))
    {xSeq : ℕ → ℝ → CompartmentVec} {xStar : ℝ → CompartmentVec}
    (hxSeq_cont : ∀ n, ContinuousOn (xSeq n) (Icc 0 T))
    (hxStar_cont : ContinuousOn xStar (Icc 0 T))
    (hxSeq_sol : ∀ n, ∀ t ∈ Icc 0 T,
      xSeq n t = x₀ + ∫ s in (0 : ℝ)..t, coreCompartmentRHS K (drugSeq n s) (toxSeq n s) (xSeq n s))
    (hxStar_sol : ∀ t ∈ Icc 0 T,
      xStar t = x₀ + ∫ s in (0 : ℝ)..t, coreCompartmentRHS K (drugStar s) (toxStar s) (xStar s))
    (hxSeq_nn : ∀ n, ∀ t ∈ Icc 0 T, NonnegCoreCompartments (xSeq n t))
    (hxStar_nn : ∀ t ∈ Icc 0 T, NonnegCoreCompartments (xStar t))
    (hxSeq_norm : ∀ n, ∀ t ∈ Icc 0 T, ‖xSeq n t‖ ≤ R_all)
    (hxStar_norm : ∀ t ∈ Icc 0 T, ‖xStar t‖ ≤ R_all)
    (hpk_unif : TendstoUniformlyOn (fun n t ↦ projPkCLM (xSeq n t))
      (fun t ↦ projPkCLM (xStar t)) atTop (Icc 0 T))
    (htox_unif : TendstoUniformlyOn toxSeq toxStar atTop (Icc 0 T)) :
    TendstoUniformlyOn xSeq xStar atTop (Icc 0 T) := by
  obtain ⟨M_toxS, hM_toxS⟩ := isCompact_Icc.exists_bound_of_continuousOn hToxStar_cont
  set mTox : ℝ := max M_toxS 0
  have hToxStar_b : ∀ t ∈ Icc 0 T, |toxStar t| ≤ mTox := fun t ht ↦
    (hM_toxS t ht).trans (le_max_left _ _)
  set mEff : ℝ := max (R_all - K.cMin) 0
  have hc2Star_b : ∀ t ∈ Icc 0 T, thresholdExcess (concAction (xStar t)) K.cMin ≤ mEff :=
    fun t ht ↦ by
      rw [thresholdExcess_eq_max, concAction_def]
      have hc2 : (xStar t).ofLp 1 ≤ R_all :=
        (le_abs_self _).trans ((abs_ofLp_le_norm (xStar t) 1).trans (hxStar_norm t ht))
      exact max_le_max_right 0 (sub_le_sub_right hc2 K.cMin)
  have hc2Star_m : AEStronglyMeasurable (fun s ↦ concAction (xStar s))
      (volume.restrict (Icc 0 T)) := by
    simp_rw [concAction_def]
    exact ((PiLp.continuous_apply 2 _ 1).comp_continuousOn hxStar_cont).aestronglyMeasurable
      measurableSet_Icc
  have hCara_sib := isCaratheodoryLipschitzOn_sibClamped hK hT hR_all (le_max_right M_toxS 0)
    (le_max_right (R_all - K.cMin) 0) (hToxStar_cont.aestronglyMeasurable measurableSet_Icc)
    hc2Star_m hToxStar_b hc2Star_b
  let L_sib : ℝ := 4 * K.beta * R_all + (K.gamma + K.mu1 + K.totalToxicity * mTox) +
    (K.delta + K.mu1 + K.eta * K.totalClearance * mEff) +
    K.alpha + (K.yClear + K.mu2 + K.totalClearance * mEff)
  have hL_sib0 : 0 ≤ L_sib := by
    have hToxK := hK.totalToxicity_nonneg
    have hClrK := hK.totalClearance_nonneg
    rcases (nonnegKinetics_iff K).mp hK with
      ⟨-, -, -, -, -, -, hβ, hγ, hμ1, hδ, -, -, -, hη, -, -, -, hα, hy, hμ2⟩
    dsimp only [L_sib]; positivity
  have hwStar_sol : ∀ t ∈ Icc 0 T,
      projSibCLM (xStar t) = projSibCLM x₀ +
        ∫ s in (0 : ℝ)..t,
          sibClampedRHS K R_all (toxStar s) (concAction (xStar s)) (projSibCLM (xStar s)) := by
    intro t ht
    have hvel_int := integrableOn_coreCompartmentRHS hK hDrugStar_m
      (hToxStar_cont.aestronglyMeasurable measurableSet_Icc) hDrugStar_b hToxStar_b hxStar_cont
    have hvi : IntervalIntegrable
        (fun s ↦ coreCompartmentRHS K (drugStar s) (toxStar s) (xStar s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hvel_int.mono_set (Icc_subset_Icc_right ht.2))
    rw [hxStar_sol t ht, map_add, ← projSibCLM.intervalIntegral_comp_comm hvi]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsT : s ∈ Icc 0 T := ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
    rcases (nonnegCoreCompartments_iff _).mp (hxStar_nn s hsT) with ⟨-, -, hS, hI, hB⟩
    have hS_le : susceptible (xStar s) ≤ R_all := by
      rw [susceptible_def]
      exact (le_abs_self _).trans ((abs_ofLp_le_norm (xStar s) 2).trans (hxStar_norm s hsT))
    have hI_le : infected (xStar s) ≤ R_all := by
      rw [infected_def]
      exact (le_abs_self _).trans ((abs_ofLp_le_norm (xStar s) 3).trans (hxStar_norm s hsT))
    have hB_le : bacteria (xStar s) ≤ R_all := by
      rw [bacteria_def]
      exact (le_abs_self _).trans ((abs_ofLp_le_norm (xStar s) 4).trans (hxStar_norm s hsT))
    rw [projSib_coreCompartmentRHS, ← sibClampedRHS_eq_sibRHS
      ⟨by simpa using hS, by simpa using hS_le⟩ ⟨by simpa using hI, by simpa using hI_le⟩
      ⟨by simpa using hB, by simpa using hB_le⟩]
  have hwSeq_sol (n : ℕ) : ∀ t ∈ Icc 0 T,
      projSibCLM (xSeq n t) = projSibCLM x₀ +
        ∫ s in (0 : ℝ)..t,
          sibClampedRHS K R_all (toxSeq n s) (concAction (xSeq n s)) (projSibCLM (xSeq n s)) := by
    intro t ht
    obtain ⟨M_tn, hM_tn⟩ := isCompact_Icc.exists_bound_of_continuousOn (hToxSeq_cont n)
    have hvel_int := integrableOn_coreCompartmentRHS hK (hDrugSeq_m n)
      ((hToxSeq_cont n).aestronglyMeasurable measurableSet_Icc) (hDrugSeq_b n) hM_tn (hxSeq_cont n)
    have hvi : IntervalIntegrable
        (fun s ↦ coreCompartmentRHS K (drugSeq n s) (toxSeq n s) (xSeq n s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hvel_int.mono_set (Icc_subset_Icc_right ht.2))
    rw [hxSeq_sol n t ht, map_add, ← projSibCLM.intervalIntegral_comp_comm hvi]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsT : s ∈ Icc 0 T := ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
    rcases (nonnegCoreCompartments_iff _).mp (hxSeq_nn n s hsT) with ⟨-, -, hS, hI, hB⟩
    have hS_le : susceptible (xSeq n s) ≤ R_all := by
      rw [susceptible_def]
      exact (le_abs_self _).trans ((abs_ofLp_le_norm (xSeq n s) 2).trans (hxSeq_norm n s hsT))
    have hI_le : infected (xSeq n s) ≤ R_all := by
      rw [infected_def]
      exact (le_abs_self _).trans ((abs_ofLp_le_norm (xSeq n s) 3).trans (hxSeq_norm n s hsT))
    have hB_le : bacteria (xSeq n s) ≤ R_all := by
      rw [bacteria_def]
      exact (le_abs_self _).trans ((abs_ofLp_le_norm (xSeq n s) 4).trans (hxSeq_norm n s hsT))
    rw [projSib_coreCompartmentRHS, ← sibClampedRHS_eq_sibRHS
      ⟨by simpa using hS, by simpa using hS_le⟩ ⟨by simpa using hI, by simpa using hI_le⟩
      ⟨by simpa using hB, by simpa using hB_le⟩]
  have hsib_unif : TendstoUniformlyOn (fun n t ↦ projSibCLM (xSeq n t))
      (fun t ↦ projSibCLM (xStar t)) atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set C_sib : ℝ := (K.totalToxicity * R_all + (K.eta + 1) * K.totalClearance * R_all) * T *
      Real.exp (L_sib * T) + 1
    have hC_sib_pos : 0 < C_sib := by
      have hToxK := hK.totalToxicity_nonneg
      have hClrK := hK.totalClearance_nonneg
      have hη := ((nonnegKinetics_iff K).mp hK).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      dsimp only [C_sib]; positivity
    have hδ_pos : 0 < ε / (2 * C_sib) := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hpk_unif (ε / (2 * C_sib)) hδ_pos,
      Metric.tendstoUniformlyOn_iff.mp htox_unif (ε / (2 * C_sib)) hδ_pos] with n hpk_n htox_n t ht
    obtain ⟨M_tn, hM_tn⟩ := isCompact_Icc.exists_bound_of_continuousOn (hToxSeq_cont n)
    have hc2Seq_m : AEStronglyMeasurable (fun s ↦ concAction (xSeq n s))
        (volume.restrict (Icc 0 T)) := by
      simp_rw [concAction_def]
      exact ((PiLp.continuous_apply 2 _ 1).comp_continuousOn (hxSeq_cont n)).aestronglyMeasurable
        measurableSet_Icc
    have hCara_n := isCaratheodoryLipschitzOn_sibClamped hK hT hR_all (le_max_right M_tn 0)
      (le_max_right (R_all - K.cMin) 0) ((hToxSeq_cont n).aestronglyMeasurable measurableSet_Icc)
      hc2Seq_m (fun s hs ↦ (hM_tn s hs).trans (le_max_left M_tn 0))
      (fun s hs ↦ by
        rw [thresholdExcess_eq_max, concAction_def]
        have hc2 : (xSeq n s).ofLp 1 ≤ R_all :=
          (le_abs_self _).trans ((abs_ofLp_le_norm (xSeq n s) 1).trans (hxSeq_norm n s hs))
        exact max_le_max_right 0 (sub_le_sub_right hc2 K.cMin))
    have hf₂_int := hCara_n.integrableOn_comp (projSibCLM.continuous.comp_continuousOn
      (hxSeq_cont n))
    have hwStar0 : projSibCLM (xStar 0) = projSibCLM x₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using
        hwStar_sol 0 (left_mem_Icc.mpr hT)
    have hwSeq0 : projSibCLM (xSeq n 0) = projSibCLM x₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using
        hwSeq_sol n 0 (left_mem_Icc.mpr hT)
    have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral hCara_sib
      (projSibCLM.continuous.comp_continuousOn hxStar_cont)
      (projSibCLM.continuous.comp_continuousOn (hxSeq_cont n)) hf₂_int
      (fun r hr ↦ by dsimp only [Function.comp_apply]; rw [hwStar0]; exact hwStar_sol r hr)
      (fun r hr ↦ by dsimp only [Function.comp_apply]; rw [hwSeq0]; exact hwSeq_sol n r hr) t ht
    dsimp only [Function.comp_apply] at hgr
    rw [hwStar0, hwSeq0, sub_self, norm_zero, zero_add] at hgr
    set rate_δ : ℝ := (K.totalToxicity * R_all + (K.eta + 1) * K.totalClearance * R_all) *
      (ε / (2 * C_sib))
    have hdiff_int : IntervalIntegrable
        (fun s ↦ ‖sibClampedRHS K R_all (toxStar s) (concAction (xStar s)) (projSibCLM (xSeq n s)) -
          sibClampedRHS K R_all (toxSeq n s) (concAction (xSeq n s)) (projSibCLM (xSeq n s))‖)
        volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (((hCara_sib.integrableOn_comp (projSibCLM.continuous.comp_continuousOn (hxSeq_cont n))
          ).sub hf₂_int).mono_set (Icc_subset_Icc_right ht.2)).norm
    have hint_le : (∫ s in (0 : ℝ)..t,
        ‖sibClampedRHS K R_all (toxStar s) (concAction (xStar s)) (projSibCLM (xSeq n s)) -
          sibClampedRHS K R_all (toxSeq n s) (concAction (xSeq n s)) (projSibCLM (xSeq n s))‖) ≤
        rate_δ * T := by
      have h1 : (∫ s in (0 : ℝ)..t,
          ‖sibClampedRHS K R_all (toxStar s) (concAction (xStar s)) (projSibCLM (xSeq n s)) -
            sibClampedRHS K R_all (toxSeq n s) (concAction (xSeq n s)) (projSibCLM (xSeq n s))‖) ≤
          ∫ _ in (0 : ℝ)..t, rate_δ := by
        refine intervalIntegral.integral_mono_on ht.1 hdiff_int intervalIntegrable_const
          fun s hs ↦ ?_
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        have hparam := norm_sibClampedRHS_param_sub_le hK hR_all (toxStar s) (concAction (xStar s))
          (toxSeq n s) (concAction (xSeq n s)) (projSibCLM (xSeq n s))
        have hdt : |toxStar s - toxSeq n s| ≤ ε / (2 * C_sib) := by
          simpa only [Real.dist_eq] using (htox_n s hsT).le
        have hdc2 : |concAction (xStar s) - concAction (xSeq n s)| ≤ ε / (2 * C_sib) := by
          have hp := (hpk_n s hsT).le
          rw [dist_eq_norm] at hp
          calc |concAction (xStar s) - concAction (xSeq n s)|
              = |(projPkCLM (xStar s) - projPkCLM (xSeq n s)).ofLp 1| := by simp
            _ ≤ ‖projPkCLM (xStar s) - projPkCLM (xSeq n s)‖ := abs_ofLp_le_norm _ 1
            _ ≤ ε / (2 * C_sib) := hp
        have hToxK := hK.totalToxicity_nonneg
        have hClrK := hK.totalClearance_nonneg
        have hη := ((nonnegKinetics_iff K).mp hK).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        calc ‖sibClampedRHS K R_all (toxStar s) (concAction (xStar s)) (projSibCLM (xSeq n s)) -
                sibClampedRHS K R_all (toxSeq n s) (concAction (xSeq n s))
                  (projSibCLM (xSeq n s))‖
            ≤ K.totalToxicity * R_all * |toxStar s - toxSeq n s| +
                (K.eta + 1) * K.totalClearance * R_all *
                  |concAction (xStar s) - concAction (xSeq n s)| := hparam
          _ ≤ K.totalToxicity * R_all * (ε / (2 * C_sib)) +
                (K.eta + 1) * K.totalClearance * R_all * (ε / (2 * C_sib)) := by gcongr
          _ = rate_δ := by dsimp [rate_δ]; ring
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      have hrate_nn : 0 ≤ rate_δ := by
        have hToxK := hK.totalToxicity_nonneg
        have hClrK := hK.totalClearance_nonneg
        have hη := ((nonnegKinetics_iff K).mp hK).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        dsimp only [rate_δ]; positivity
      nlinarith [ht.2]
    have hexp_le : Real.exp (∫ _ in (0 : ℝ)..t, L_sib) ≤ Real.exp (L_sib * T) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t,
        ‖sibClampedRHS K R_all (toxStar s) (concAction (xStar s)) (projSibCLM (xSeq n s)) -
          sibClampedRHS K R_all (toxSeq n s) (concAction (xSeq n s)) (projSibCLM (xSeq n s))‖ :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
    have hprod_le : ‖projSibCLM (xStar t) - projSibCLM (xSeq n t)‖ ≤
        (ε / (2 * C_sib)) * C_sib := by
      calc ‖projSibCLM (xStar t) - projSibCLM (xSeq n t)‖
          ≤ (rate_δ * T) * Real.exp (L_sib * T) :=
            hgr.trans (mul_le_mul hint_le hexp_le (Real.exp_nonneg _)
              (hint_nn.trans hint_le))
        _ = (ε / (2 * C_sib)) * (C_sib - 1) := by dsimp [rate_δ, C_sib]; ring
        _ ≤ (ε / (2 * C_sib)) * C_sib := by nlinarith [hδ_pos]
    have hhalf : (ε / (2 * C_sib)) * C_sib = ε / 2 := by field_simp [hC_sib_pos.ne']
    rw [dist_eq_norm]
    linarith
  have hIStar_cont : ContinuousOn (fun s ↦ infected (xStar s)) (Icc 0 T) := by
    simp_rw [infected_def]; exact (PiLp.continuous_apply 2 _ 3).comp_continuousOn hxStar_cont
  have hCara_cyt := isCaratheodoryLipschitzOn_cytRHS K hT hR_all hIStar_cont
    (fun s hs ↦ by
      rw [infected_def]; exact (abs_ofLp_le_norm (xStar s) 3).trans (hxStar_norm s hs))
  have hcytStar_sol : ∀ t ∈ Icc 0 T,
      projCytCLM (xStar t) = projCytCLM x₀ +
        ∫ s in (0 : ℝ)..t, cytRHS K (infected (xStar s)) (projCytCLM (xStar s)) := by
    intro t ht
    have hvel_int := integrableOn_coreCompartmentRHS hK hDrugStar_m
      (hToxStar_cont.aestronglyMeasurable measurableSet_Icc) hDrugStar_b hToxStar_b hxStar_cont
    have hvi : IntervalIntegrable
        (fun s ↦ coreCompartmentRHS K (drugStar s) (toxStar s) (xStar s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hvel_int.mono_set (Icc_subset_Icc_right ht.2))
    rw [hxStar_sol t ht, map_add, ← projCytCLM.intervalIntegral_comp_comm hvi]; rfl
  have hcytSeq_sol (n : ℕ) : ∀ t ∈ Icc 0 T,
      projCytCLM (xSeq n t) = projCytCLM x₀ +
        ∫ s in (0 : ℝ)..t, cytRHS K (infected (xSeq n s)) (projCytCLM (xSeq n s)) := by
    intro t ht
    obtain ⟨M_tn, hM_tn⟩ := isCompact_Icc.exists_bound_of_continuousOn (hToxSeq_cont n)
    have hvel_int := integrableOn_coreCompartmentRHS hK (hDrugSeq_m n)
      ((hToxSeq_cont n).aestronglyMeasurable measurableSet_Icc) (hDrugSeq_b n) hM_tn (hxSeq_cont n)
    have hvi : IntervalIntegrable
        (fun s ↦ coreCompartmentRHS K (drugSeq n s) (toxSeq n s) (xSeq n s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hvel_int.mono_set (Icc_subset_Icc_right ht.2))
    rw [hxSeq_sol n t ht, map_add, ← projCytCLM.intervalIntegral_comp_comm hvi]; rfl
  have hcyt_norm_le : ∀ n, ∀ s ∈ Icc 0 T, ‖projCytCLM (xSeq n s)‖ ≤ 6 * R_all := fun n s hs ↦ by
    calc ‖projCytCLM (xSeq n s)‖
        ≤ ∑ j : Fin 6, |(projCytCLM (xSeq n s)).ofLp j| := by
          simpa only [WithLp.equiv_symm_apply] using norm_symm_le_sum (projCytCLM (xSeq n s)).ofLp
      _ ≤ ∑ _ : Fin 6, R_all := Finset.sum_le_sum fun j _ ↦ by
          rw [projCytCLM_ofLp]
          exact (abs_ofLp_le_norm (xSeq n s) _).trans (hxSeq_norm n s hs)
      _ = 6 * R_all := by simp [mul_comm]
  have hcyt_unif : TendstoUniformlyOn (fun n t ↦ projCytCLM (xSeq n t))
      (fun t ↦ projCytCLM (xStar t)) atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set M_inf : ℝ := |K.alphaIfn| + |K.alphaIl10| +
      (|K.deltaTnfIfn| + |K.deltaIl12Ifn| + |K.deltaIl15Ifn| + |K.deltaIl17Ifn| +
        |K.betaTnf| + |K.betaIl12| + |K.betaIl15| + |K.betaIl17|) * (6 * R_all)
    have hM_inf_nn : 0 ≤ M_inf := by dsimp only [M_inf]; positivity
    set C_cyt : ℝ := M_inf * T * Real.exp (cytLipConst K R_all * T) + 1
    have hC_cyt_pos : 0 < C_cyt := by positivity
    have hδ_pos : 0 < ε / (2 * C_cyt) := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hsib_unif (ε / (2 * C_cyt)) hδ_pos]
      with n hsib_n t ht
    have hISeq_cont : ContinuousOn (fun s ↦ infected (xSeq n s)) (Icc 0 T) := by
      simp_rw [infected_def]; exact (PiLp.continuous_apply 2 _ 3).comp_continuousOn (hxSeq_cont n)
    have hCara_n := isCaratheodoryLipschitzOn_cytRHS K hT hR_all hISeq_cont
      (fun s hs ↦ by
        rw [infected_def]; exact (abs_ofLp_le_norm (xSeq n s) 3).trans (hxSeq_norm n s hs))
    have hf₂_int := hCara_n.integrableOn_comp
      (projCytCLM.continuous.comp_continuousOn (hxSeq_cont n))
    have hzStar0 : projCytCLM (xStar 0) = projCytCLM x₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using
        hcytStar_sol 0 (left_mem_Icc.mpr hT)
    have hzSeq0 : projCytCLM (xSeq n 0) = projCytCLM x₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using
        hcytSeq_sol n 0 (left_mem_Icc.mpr hT)
    have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral hCara_cyt
      (projCytCLM.continuous.comp_continuousOn hxStar_cont)
      (projCytCLM.continuous.comp_continuousOn (hxSeq_cont n)) hf₂_int
      (fun r hr ↦ by dsimp only [Function.comp_apply]; rw [hzStar0]; exact hcytStar_sol r hr)
      (fun r hr ↦ by dsimp only [Function.comp_apply]; rw [hzSeq0]; exact hcytSeq_sol n r hr) t ht
    dsimp only [Function.comp_apply] at hgr
    rw [hzStar0, hzSeq0, sub_self, norm_zero, zero_add] at hgr
    have hdiff_int : IntervalIntegrable
        (fun s ↦ ‖cytRHS K (infected (xStar s)) (projCytCLM (xSeq n s)) -
          cytRHS K (infected (xSeq n s)) (projCytCLM (xSeq n s))‖) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (((hCara_cyt.integrableOn_comp (projCytCLM.continuous.comp_continuousOn (hxSeq_cont n))
          ).sub hf₂_int).mono_set (Icc_subset_Icc_right ht.2)).norm
    have hint_le : (∫ s in (0 : ℝ)..t,
        ‖cytRHS K (infected (xStar s)) (projCytCLM (xSeq n s)) -
          cytRHS K (infected (xSeq n s)) (projCytCLM (xSeq n s))‖) ≤
        M_inf * (ε / (2 * C_cyt)) * T := by
      have h1 : (∫ s in (0 : ℝ)..t,
          ‖cytRHS K (infected (xStar s)) (projCytCLM (xSeq n s)) -
            cytRHS K (infected (xSeq n s)) (projCytCLM (xSeq n s))‖) ≤
          ∫ _ in (0 : ℝ)..t, (M_inf * (ε / (2 * C_cyt))) := by
        refine intervalIntegral.integral_mono_on ht.1 hdiff_int intervalIntegrable_const
          fun s hs ↦ ?_
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        have hinf := norm_cytRHS_inf_sub_le K (infected (xStar s)) (infected (xSeq n s))
          (projCytCLM (xSeq n s))
        have hdI : |infected (xStar s) - infected (xSeq n s)| ≤ ε / (2 * C_cyt) := by
          have hp := (hsib_n s hsT).le
          rw [dist_eq_norm] at hp
          calc |infected (xStar s) - infected (xSeq n s)|
              = |(projSibCLM (xStar s) - projSibCLM (xSeq n s)).ofLp 1| := by simp
            _ ≤ ‖projSibCLM (xStar s) - projSibCLM (xSeq n s)‖ := abs_ofLp_le_norm _ 1
            _ ≤ ε / (2 * C_cyt) := hp
        have hzn := hcyt_norm_le n s hsT
        have hcoef_le : |K.alphaIfn| + |K.alphaIl10| +
            (|K.deltaTnfIfn| + |K.deltaIl12Ifn| + |K.deltaIl15Ifn| + |K.deltaIl17Ifn| +
              |K.betaTnf| + |K.betaIl12| + |K.betaIl15| + |K.betaIl17|) *
              ‖projCytCLM (xSeq n s)‖ ≤ M_inf := by
          dsimp only [M_inf]; gcongr
        exact hinf.trans (mul_le_mul hcoef_le hdI (abs_nonneg _) hM_inf_nn)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      nlinarith [ht.2, mul_nonneg hM_inf_nn hδ_pos.le]
    have hexp_le : Real.exp (∫ _ in (0 : ℝ)..t, cytLipConst K R_all) ≤
        Real.exp (cytLipConst K R_all * T) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hL0 : 0 ≤ cytLipConst K R_all := by rw [cytLipConst_def]; positivity
      exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t,
        ‖cytRHS K (infected (xStar s)) (projCytCLM (xSeq n s)) -
          cytRHS K (infected (xSeq n s)) (projCytCLM (xSeq n s))‖ :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
    have hprod_le : ‖projCytCLM (xStar t) - projCytCLM (xSeq n t)‖ ≤
        (ε / (2 * C_cyt)) * C_cyt := by
      calc ‖projCytCLM (xStar t) - projCytCLM (xSeq n t)‖
          ≤ (M_inf * (ε / (2 * C_cyt)) * T) * Real.exp (cytLipConst K R_all * T) :=
            hgr.trans (mul_le_mul hint_le hexp_le (Real.exp_nonneg _)
              (hint_nn.trans hint_le))
        _ = (ε / (2 * C_cyt)) * (C_cyt - 1) := by dsimp [C_cyt]; ring
        _ ≤ (ε / (2 * C_cyt)) * C_cyt := by nlinarith [hδ_pos]
    have hhalf : (ε / (2 * C_cyt)) * C_cyt = ε / 2 := by field_simp [hC_cyt_pos.ne']
    rw [dist_eq_norm]
    linarith
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hpk_unif (ε / 3) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp hsib_unif (ε / 3) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp hcyt_unif (ε / 3) (by positivity)]
    with n h1 h2 h3 t ht
  rw [dist_eq_norm]
  have hblk := norm_compartmentVec_le_blocks (xStar t - xSeq n t)
  rw [map_sub, map_sub, map_sub] at hblk
  have d1 : ‖projPkCLM (xStar t) - projPkCLM (xSeq n t)‖ < ε / 3 := by
    simpa only [dist_eq_norm] using h1 t ht
  have d2 : ‖projSibCLM (xStar t) - projSibCLM (xSeq n t)‖ < ε / 3 := by
    simpa only [dist_eq_norm] using h2 t ht
  have d3 : ‖projCytCLM (xStar t) - projCytCLM (xSeq n t)‖ < ε / 3 := by
    simpa only [dist_eq_norm] using h3 t ht
  linarith

/-! ### 2. Quadratic Control Penalties, Continuity, and Convexity -/

private lemma sq_convex_comb {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
  have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
      a * b * (x - y) ^ 2 + (1 - (a + b)) * (a * x ^ 2 + b * y ^ 2) := by ring
  have h0 : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  rw [hab, sub_self, zero_mul, add_zero] at hid
  linarith

/-- Quadratic MDT drug penalty $P D_1^2 + Q D_2^2 + R D_3^2$ of the single-dosage problem. -/
def singleControlPenalty (P Q R : ℝ) (u : SingleControlVec) : ℝ :=
  P * u.ofLp 0 ^ 2 + Q * u.ofLp 1 ^ 2 + R * u.ofLp 2 ^ 2

theorem singleControlPenalty_def (P Q R : ℝ) (u : SingleControlVec) :
    singleControlPenalty P Q R u =
      P * u.ofLp 0 ^ 2 + Q * u.ofLp 1 ^ 2 + R * u.ofLp 2 ^ 2 := by rfl

theorem singleDosageLagrangian_eq_add_penalty (P Q R : ℝ) (x : CompartmentVec)
    (u : SingleControlVec) :
    singleDosageLagrangian P Q R x u =
      (infected x + bacteria x) + singleControlPenalty P Q R u := by
  rw [singleDosageLagrangian_def, singleControlPenalty_def]
  ring

theorem continuous_singleControlPenalty (P Q R : ℝ) :
    Continuous (singleControlPenalty P Q R) := by
  have h0 := PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0
  have h1 := PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1
  have h2 := PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2
  exact ((continuous_const.mul (h0.pow 2)).add (continuous_const.mul (h1.pow 2))).add
    (continuous_const.mul (h2.pow 2))

/-- Convexity of `singleControlPenalty P Q R` on any convex subset of `SingleControlVec` when
$P, Q, R \ge 0$ (condition `F4` at `main.tex:397-408`). -/
theorem convexOn_singleControlPenalty {P Q R : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    {U : Set SingleControlVec} (hU : Convex ℝ U) :
    ConvexOn ℝ U (singleControlPenalty P Q R) := by
  refine ⟨hU, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [singleControlPenalty_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h0 := mul_le_mul_of_nonneg_left (sq_convex_comb ha hb hab (x := u.ofLp 0) (y := v.ofLp 0)) hP
  have h1 := mul_le_mul_of_nonneg_left (sq_convex_comb ha hb hab (x := u.ofLp 1) (y := v.ofLp 1)) hQ
  have h2 := mul_le_mul_of_nonneg_left (sq_convex_comb ha hb hab (x := u.ofLp 2) (y := v.ofLp 2)) hR
  linarith

/-- Quadratic MDT drug penalty $P(w_0^2 + w_3^2) + Q(w_1^2 + w_4^2) + R(w_2^2 + w_5^2)$ of the
two-dosage delay problem. -/
def delayControlPenalty (P Q R : ℝ) (w : DelayControlVec) : ℝ :=
  P * (w.ofLp 0 ^ 2 + w.ofLp 3 ^ 2) +
  Q * (w.ofLp 1 ^ 2 + w.ofLp 4 ^ 2) +
  R * (w.ofLp 2 ^ 2 + w.ofLp 5 ^ 2)

theorem delayControlPenalty_def (P Q R : ℝ) (w : DelayControlVec) :
    delayControlPenalty P Q R w =
      P * (w.ofLp 0 ^ 2 + w.ofLp 3 ^ 2) +
      Q * (w.ofLp 1 ^ 2 + w.ofLp 4 ^ 2) +
      R * (w.ofLp 2 ^ 2 + w.ofLp 5 ^ 2) := by rfl

theorem delayDosageLagrangian_eq_add_penalty (P Q R tau : ℝ) (x : CompartmentVec)
    (u : ℝ → DelayControlVec) (t : ℝ) :
    delayDosageLagrangian P Q R x (u (t - tau)) (u t) =
      (infected x + bacteria x) + delayControlPenalty P Q R (effectiveDelayControl tau u t) := by
  rw [delayDosageLagrangian_eq_effectiveDelayControl, delayDosageLagrangian_def,
    delayControlPenalty_def]
  ring

theorem continuous_delayControlPenalty (P Q R : ℝ) :
    Continuous (delayControlPenalty P Q R) := by
  have hc (j : Fin 6) := PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) j
  exact ((continuous_const.mul (((hc 0).pow 2).add ((hc 3).pow 2))).add
    (continuous_const.mul (((hc 1).pow 2).add ((hc 4).pow 2)))).add
    (continuous_const.mul (((hc 2).pow 2).add ((hc 5).pow 2)))

/-- Convexity of `delayControlPenalty P Q R` on any convex subset of `DelayControlVec` when
$P, Q, R \ge 0$. -/
theorem convexOn_delayControlPenalty {P Q R : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    {U : Set DelayControlVec} (hU : Convex ℝ U) :
    ConvexOn ℝ U (delayControlPenalty P Q R) := by
  refine ⟨hU, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [delayControlPenalty_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h0 := sq_convex_comb ha hb hab (x := u.ofLp 0) (y := v.ofLp 0)
  have h1 := sq_convex_comb ha hb hab (x := u.ofLp 1) (y := v.ofLp 1)
  have h2 := sq_convex_comb ha hb hab (x := u.ofLp 2) (y := v.ofLp 2)
  have h3 := sq_convex_comb ha hb hab (x := u.ofLp 3) (y := v.ofLp 3)
  have h4 := sq_convex_comb ha hb hab (x := u.ofLp 4) (y := v.ofLp 4)
  have h5 := sq_convex_comb ha hb hab (x := u.ofLp 5) (y := v.ofLp 5)
  nlinarith

theorem norm_projPkCLM_le (x : CompartmentVec) : ‖projPkCLM x‖ ≤ ‖x‖ := by
  have hle : ‖projPkCLM x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2]
    rw [Fin.sum_univ_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have i1 : (0 : Fin 10).succ = 1 := rfl
    simp only [i1, projPkCLM_apply_zero, projPkCLM_apply_one, concPlasma_def, concAction_def]
    have hrest : 0 ≤ ∑ i : Fin 9, ‖x.ofLp i.succ.succ‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  nlinarith [norm_nonneg (projPkCLM x), norm_nonneg x]

/-! ### 3. Single-Dosage Optimal Control Existence (Section 3) -/

/-- **Existence of an Optimal Single-Dosage Drug Regimen (`\label{th1}`, `main.tex:346-349`).**
For nonnegative biological rate parameters `K`, nonnegative quadratic weights $P, Q, R \ge 0$,
horizon $T \ge 0$, toxicity delay $\tau_d \ge 0$, nonnegative drug caps $D_{i,\max} \ge 0$,
nonnegative initial core compartments `x₀`, and continuous nonnegative pre-initial plasma history
`φ` on $[-\tau_d, 0]$ with $\varphi(0) = c_1(0)$, the admissible set `singleAdmissibleSolutions`
is nonempty and admits a Borel-measurable optimal control $u^* = (D_1^*, D_2^*, D_3^*)$ and state
trajectory $x^*$ attaining the global infimum of `singleDosageCost`. -/
theorem exists_optimal_singleDosage_control {K : LepraReactionKinetics} (hK : NonnegKinetics K)
    {P Q R T tauD : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hT : 0 ≤ T) (htauD : 0 ≤ tauD)
    {dMax : Fin 3 → ℝ} (hdMax : ∀ i : Fin 3, 0 ≤ dMax i)
    {x₀ : CompartmentVec} (hx₀ : NonnegCoreCompartments x₀)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc (-tauD) 0))
    (hφ0 : φ 0 = concPlasma x₀) (hφ_nn : ∀ s ∈ Icc (-tauD) 0, 0 ≤ φ s) :
    let Ω := singleAdmissibleSolutions K T tauD dMax x₀ φ
    Ω.Nonempty ∧
    ∃ (x_star : ℝ → CompartmentVec) (u_star : ℝ → SingleControlVec),
      Measurable u_star ∧
      (x_star, u_star) ∈ Ω ∧
      (∀ t ∈ Icc 0 T, NonnegCoreCompartments (x_star t)) ∧
      (∀ pair ∈ Ω, singleDosageCost P Q R T x_star u_star ≤
        singleDosageCost P Q R T pair.1 pair.2) ∧
      singleDosageCost P Q R T x_star u_star =
        sInf ((fun pair ↦ singleDosageCost P Q R T pair.1 pair.2) '' Ω) := by
  intro Ω
  let U := singleControlBox dMax
  let μ := volume.restrict (Icc 0 T)
  set mDrug : ℝ := dMax 0 + dMax 1 + dMax 2
  have hmDrug : 0 ≤ mDrug := add_nonneg (add_nonneg (hdMax 0) (hdMax 1)) (hdMax 2)
  set R_all : ℝ := max (max (compartmentNormBound K T mDrug x₀) mDrug) 0
  have hR_all : 0 ≤ R_all := le_max_right _ _
  have hu₀_adm : ODE.IsAdmissibleControlOn U 0 T (fun _ ↦ (0 : SingleControlVec)) :=
    ⟨aemeasurable_const, fun _ _ ↦ zero_mem_singleControlBox hdMax⟩
  obtain ⟨x_init, hx_init_traj, -, -, -⟩ :=
    existsUnique_singleDosageTrajectory hK hT htauD hdMax hx₀ hφ_cont hφ0 hφ_nn hu₀_adm
  have hΩ_ne : Ω.Nonempty := ⟨(x_init, fun _ ↦ 0), hu₀_adm, hx_init_traj⟩
  refine ⟨hΩ_ne, ?_⟩
  have htraj_props {x : ℝ → CompartmentVec} {u : ℝ → SingleControlVec} (hpair : (x, u) ∈ Ω) :
      ContinuousOn x (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, NonnegCoreCompartments (x t)) ∧
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ R_all) := by
    rcases mem_singleAdmissibleSolutions_iff.mp hpair with ⟨hu, hx_traj⟩
    obtain ⟨x_can, _, hx_nn, hx_norm, hx_uniq⟩ :=
      existsUnique_singleDosageTrajectory hK hT htauD hdMax hx₀ hφ_cont hφ0 hφ_nn hu
    have heq := hx_uniq x hx_traj
    refine ⟨uIcc_of_le hT ▸ hx_traj.2.1.continuousOn,
      fun t ht ↦ heq ht ▸ hx_nn t ht,
      fun t ht ↦ (heq ht ▸ hx_norm t ht).trans
        ((le_max_left (compartmentNormBound K T mDrug x₀) mDrug).trans (le_max_left _ 0))⟩
  obtain ⟨M_Ψ, hM_Ψ⟩ := (isCompact_singleControlBox dMax).exists_bound_of_continuousOn
    (continuous_singleControlPenalty P Q R).continuousOn
  obtain ⟨R_U0, hR_U0⟩ := isBounded_iff_forall_norm_le.mp (isBounded_singleControlBox dMax)
  set R_U : ℝ := max R_U0 0
  have hU_norm : ∀ w ∈ U, ‖w‖ ≤ R_U := fun w hw ↦ (hR_U0 w hw).trans (le_max_left _ _)
  have hIB_int {x : ℝ → CompartmentVec} (hx_cont : ContinuousOn x (Icc 0 T)) :
      IntervalIntegrable (fun t ↦ infected (x t) + bacteria (x t)) volume 0 T := by
    have hI_c : ContinuousOn (fun t ↦ infected (x t)) (Icc 0 T) := by
      simp_rw [infected_def]; exact (PiLp.continuous_apply 2 _ 3).comp_continuousOn hx_cont
    have hB_c : ContinuousOn (fun t ↦ bacteria (x t)) (Icc 0 T) := by
      simp_rw [bacteria_def]; exact (PiLp.continuous_apply 2 _ 4).comp_continuousOn hx_cont
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hI_c.add hB_c).integrableOn_Icc
  have hΨ_int {u : ℝ → SingleControlVec} (hu : ODE.IsAdmissibleControlOn U 0 T u) :
      IntervalIntegrable (fun t ↦ singleControlPenalty P Q R (u t)) volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      ((integrableOn_const (C := max M_Ψ 0) (hs := measure_Icc_lt_top.ne)).mono'
        ((continuous_singleControlPenalty P Q R).comp_aestronglyMeasurable
          hu.aestronglyMeasurable) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hM_Ψ _ (hu.2 t ht)).trans (le_max_left _ _)
  let V : Set ℝ := (fun pair ↦ singleDosageCost P Q R T pair.1 pair.2) '' Ω
  have hV_ne : V.Nonempty := hΩ_ne.image _
  have hV_bdd : BddBelow V := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨x, u⟩, hpair, rfl⟩
    obtain ⟨hx_cont, hx_nn, -⟩ := htraj_props hpair
    rcases mem_singleAdmissibleSolutions_iff.mp hpair with ⟨hu, -⟩
    dsimp only
    rw [singleDosageCost_def]
    refine intervalIntegral.integral_nonneg hT fun t ht ↦ ?_
    rw [singleDosageLagrangian_eq_add_penalty, singleControlPenalty_def]
    rcases (nonnegCoreCompartments_iff _).mp (hx_nn t ht) with ⟨-, -, -, hIt, hBt⟩
    have h0 := sq_nonneg ((u t).ofLp 0)
    have h1 := sq_nonneg ((u t).ofLp 1)
    have h2 := sq_nonneg ((u t).ofLp 2)
    nlinarith
  set I_opt : ℝ := sInf V
  have hex_seq (n : ℕ) : ∃ pair ∈ Ω,
      singleDosageCost P Q R T pair.1 pair.2 < I_opt + 1 / ((n : ℝ) + 1) := by
    have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨r, ⟨pair, hp, rfl⟩, hr⟩ :=
      exists_lt_of_csInf_lt hV_ne (lt_add_of_pos_right I_opt hpos_n)
    exact ⟨pair, hp, hr⟩
  choose p_seq hp_seq hcost_lt using hex_seq
  let x_seq : ℕ → ℝ → CompartmentVec := fun n ↦ (p_seq n).1
  let u_seq : ℕ → ℝ → SingleControlVec := fun n ↦ (p_seq n).2
  have hu_seq (n : ℕ) : ODE.IsAdmissibleControlOn U 0 T (u_seq n) :=
    (mem_singleAdmissibleSolutions_iff.mp (hp_seq n)).1
  have hx_traj_seq (n : ℕ) : IsSingleDosageTrajectory K T tauD x₀ φ (u_seq n) (x_seq n) :=
    (mem_singleAdmissibleSolutions_iff.mp (hp_seq n)).2
  have hx_cont_seq (n : ℕ) : ContinuousOn (x_seq n) (Icc 0 T) := (htraj_props (hp_seq n)).1
  have hx_nn_seq (n : ℕ) : ∀ t ∈ Icc 0 T, NonnegCoreCompartments (x_seq n t) :=
    (htraj_props (hp_seq n)).2.1
  have hx_norm_seq (n : ℕ) : ∀ t ∈ Icc 0 T, ‖x_seq n t‖ ≤ R_all :=
    (htraj_props (hp_seq n)).2.2
  have hcost_ge (n : ℕ) : I_opt ≤ singleDosageCost P Q R T (x_seq n) (u_seq n) :=
    csInf_le hV_bdd ⟨p_seq n, hp_seq n, rfl⟩
  have hcost_lim : Tendsto (fun n ↦ singleDosageCost P Q R T (x_seq n) (u_seq n))
      atTop (𝓝 I_opt) := by
    have hup : Tendsto (fun n : ℕ ↦ I_opt + 1 / ((n : ℝ) + 1)) atTop (𝓝 I_opt) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := I_opt)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hcost_ge
      fun n ↦ (hcost_lt n).le
  obtain ⟨v_raw, -, -, ψ, hψ, ⟨hm_seq, hv_raw_mem, hweak_ψ⟩, -⟩ :=
    TauCeti.exists_subseq_weakStar_of_ae_norm_le (μ := μ)
      (fun n ↦ (hu_seq n).aestronglyMeasurable) (fun n ↦ (hu_seq n).ae_norm_le hU_norm)
  obtain ⟨L_pk, hL_pk⟩ := lipschitzWith_pkDrift K
  have hpk_sol_seq (n : ℕ) : ∀ t ∈ Icc 0 T,
      projPkCLM (x_seq n t) = projPkCLM x₀ +
        ∫ s in (0 : ℝ)..t, (pkDrift K (projPkCLM (x_seq n s)) +
          singlePkInputCLM K (u_seq n s)) := by
    intro t ht
    have hy0 : x_seq n 0 = x₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using
        (hx_traj_seq n).2.2 0 (left_mem_Icc.mpr hT)
    have hyTox_cont : ContinuousOn (fun s ↦ concPlasma (x_seq n (s - tauD))) (Icc 0 T) :=
      continuousOn_shifted_concPlasma htauD le_rfl hφ_cont hφ0 (hx_cont_seq n) hy0
        (hx_traj_seq n).1
    obtain ⟨M_tn, hM_tn⟩ := isCompact_Icc.exists_bound_of_continuousOn hyTox_cont
    have hm_u := (hu_seq n).aestronglyMeasurable
    have hDrug_m : AEStronglyMeasurable
        (fun s ↦ (u_seq n s).ofLp 0 + (u_seq n s).ofLp 1 + (u_seq n s).ofLp 2) μ :=
      (((PiLp.continuous_apply 2 _ 0).comp_aestronglyMeasurable hm_u).add
        ((PiLp.continuous_apply 2 _ 1).comp_aestronglyMeasurable hm_u)).add
        ((PiLp.continuous_apply 2 _ 2).comp_aestronglyMeasurable hm_u)
    have hDrug_b : ∀ s ∈ Icc 0 T,
        |(u_seq n s).ofLp 0 + (u_seq n s).ofLp 1 + (u_seq n s).ofLp 2| ≤ mDrug := fun s hs ↦ by
      have hb := mem_singleControlBox_iff.mp ((hu_seq n).2 s hs)
      rw [abs_of_nonneg (add_nonneg (add_nonneg (hb 0).1 (hb 1).1) (hb 2).1)]
      exact add_le_add (add_le_add (hb 0).2 (hb 1).2) (hb 2).2
    have hvel_int := integrableOn_coreCompartmentRHS hK hDrug_m
      (hyTox_cont.aestronglyMeasurable measurableSet_Icc) hDrug_b hM_tn (hx_cont_seq n)
    have hvi : IntervalIntegrable
        (fun s ↦ singleDosageRHS K (concPlasma (x_seq n (s - tauD))) (x_seq n s) (u_seq n s))
        volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hvel_int.mono_set (Icc_subset_Icc_right ht.2))
    rw [(hx_traj_seq n).2.2 t ht, map_add, ← projPkCLM.intervalIntegral_comp_comm hvi]
    congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [singleDosageRHS_def, projPk_coreCompartmentRHS]; rfl
  obtain ⟨-, σ, zPk_star, u_star, hσ, hu_star_meas, hu_star_adm, hu_star_ae, -, -,
      hpk_unif0, hzPk_star_sol⟩ :=
    ODE.exists_subseq_tendstoUniformlyOn_controlAffine_of_tendsto_toWeakSpace_Lp hT
      (isCompact_closedBall (0 : PkVec) R_all) (singleControlBox_nonempty hdMax)
      (isClosed_singleControlBox dMax) (convex_singleControlBox dMax)
      (isBounded_singleControlBox dMax) hL_pk.continuous
      (continuous_const : Continuous fun _ : PkVec ↦ singlePkInputCLM K)
      (fun k ↦ hu_seq (ψ k)) ⟨fun k ↦ hm_seq (ψ k), hweak_ψ⟩
      (fun k ↦ projPkCLM.continuous.comp_continuousOn (hx_cont_seq (ψ k)))
      (fun k t ht ↦ mem_closedBall_zero_iff.mpr
        ((norm_projPkCLM_le _).trans (hx_norm_seq (ψ k) t ht)))
      (fun k ↦ hpk_sol_seq (ψ k))
  obtain ⟨x_star, hx_star_traj, hx_star_nn, hx_star_norm0, -⟩ :=
    existsUnique_singleDosageTrajectory hK hT htauD hdMax hx₀ hφ_cont hφ0 hφ_nn hu_star_adm
  have hx_star_cont : ContinuousOn x_star (Icc 0 T) := uIcc_of_le hT ▸ hx_star_traj.2.1.continuousOn
  have hx_star_norm : ∀ t ∈ Icc 0 T, ‖x_star t‖ ≤ R_all := fun t ht ↦
    (hx_star_norm0 t ht).trans
      ((le_max_left (compartmentNormBound K T mDrug x₀) mDrug).trans (le_max_left _ 0))
  let drugStar : ℝ → ℝ := fun s ↦ (u_star s).ofLp 0 + (u_star s).ofLp 1 + (u_star s).ofLp 2
  have hDrugStar_m : AEStronglyMeasurable drugStar μ := by
    have hm := hu_star_adm.aestronglyMeasurable
    exact (((PiLp.continuous_apply 2 _ 0).comp_aestronglyMeasurable hm).add
      ((PiLp.continuous_apply 2 _ 1).comp_aestronglyMeasurable hm)).add
      ((PiLp.continuous_apply 2 _ 2).comp_aestronglyMeasurable hm)
  have hDrugStar_b : ∀ s ∈ Icc 0 T, 0 ≤ drugStar s ∧ drugStar s ≤ mDrug := fun s hs ↦ by
    have hb := mem_singleControlBox_iff.mp (hu_star_adm.2 s hs)
    exact ⟨add_nonneg (add_nonneg (hb 0).1 (hb 1).1) (hb 2).1,
      add_le_add (add_le_add (hb 0).2 (hb 1).2) (hb 2).2⟩
  let toxStar : ℝ → ℝ := fun s ↦ concPlasma (x_star (s - tauD))
  have hx0_eq : x_star 0 = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using
      hx_star_traj.2.2 0 (left_mem_Icc.mpr hT)
  have hToxStar_cont : ContinuousOn toxStar (Icc 0 T) :=
    continuousOn_shifted_concPlasma htauD le_rfl hφ_cont hφ0 hx_star_cont hx0_eq hx_star_traj.1
  have hpk_star_eq : EqOn (fun t ↦ projPkCLM (x_star t)) zPk_star (Icc 0 T) := by
    rcases (nonnegCoreCompartments_iff x₀).mp hx₀ with ⟨hc1₀, hc2₀, -⟩
    obtain ⟨zPk_can, -, -, -, hzPk_uniq⟩ :=
      existsUnique_pk_sol hK hT hmDrug hDrugStar_m hDrugStar_b
        (z₀ := projPkCLM x₀) (by simp [hc1₀]) (by simp [hc2₀])
    obtain ⟨M_ts, hM_ts⟩ := isCompact_Icc.exists_bound_of_continuousOn hToxStar_cont
    have hvel_int := integrableOn_coreCompartmentRHS hK hDrugStar_m
      (hToxStar_cont.aestronglyMeasurable measurableSet_Icc)
      (fun s hs ↦ by rw [abs_of_nonneg (hDrugStar_b s hs).1]; exact (hDrugStar_b s hs).2)
      hM_ts hx_star_cont
    have h1 : EqOn (fun t ↦ projPkCLM (x_star t)) zPk_can (Icc 0 T) := by
      refine hzPk_uniq _ (projPkCLM.continuous.comp_continuousOn hx_star_cont) fun t ht ↦ ?_
      have hvi : IntervalIntegrable
          (fun s ↦ singleDosageRHS K (toxStar s) (x_star s) (u_star s)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hvel_int.mono_set (Icc_subset_Icc_right ht.2))
      rw [hx_star_traj.2.2 t ht, map_add, ← projPkCLM.intervalIntegral_comp_comm hvi]
      congr 1; refine intervalIntegral.integral_congr fun _ _ ↦ ?_
      rw [singleDosageRHS_def, projPk_coreCompartmentRHS]
    have h2 : EqOn zPk_star zPk_can (Icc 0 T) := by
      have hzPk_star_c : ContinuousOn zPk_star (Icc 0 T) :=
        hpk_unif0.continuousOn (Eventually.of_forall (f := atTop) fun k ↦
          projPkCLM.continuous.comp_continuousOn (hx_cont_seq (ψ (σ k)))).frequently
      refine hzPk_uniq _ hzPk_star_c fun t ht ↦ hzPk_star_sol t ht
    exact fun t ht ↦ (h1 ht).trans (h2 ht).symm
  have hpk_unif : TendstoUniformlyOn (fun j t ↦ projPkCLM (x_seq (ψ (σ j)) t))
      (fun t ↦ projPkCLM (x_star t)) atTop (Icc 0 T) :=
    hpk_unif0.congr_right hpk_star_eq.symm
  let toxSub : ℕ → ℝ → ℝ := fun j s ↦ concPlasma (x_seq (ψ (σ j)) (s - tauD))
  have htox_unif : TendstoUniformlyOn toxSub toxStar atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hpk_unif ε hε] with j hj s hs
    by_cases hlt : s - tauD < 0
    · have hmem : s - tauD ∈ Icc (-tauD) 0 := ⟨by linarith [hs.1], hlt.le⟩
      simp [toxSub, toxStar, (hx_traj_seq (ψ (σ j))).1 _ hmem, hx_star_traj.1 _ hmem, hε]
    · have hmem : s - tauD ∈ Icc 0 T := ⟨not_lt.mp hlt, by linarith [hs.2]⟩
      have hp := hj (s - tauD) hmem
      rw [dist_eq_norm] at hp
      rw [Real.dist_eq]
      refine (?_ : |toxStar s - toxSub j s| ≤
          ‖projPkCLM (x_star (s - tauD)) - projPkCLM (x_seq (ψ (σ j)) (s - tauD))‖).trans_lt hp
      simpa only [toxSub, toxStar, PiLp.sub_apply, projPkCLM_apply_zero] using
        abs_ofLp_le_norm
          (projPkCLM (x_star (s - tauD)) - projPkCLM (x_seq (ψ (σ j)) (s - tauD))) 0
  have hToxSub_cont (j : ℕ) : ContinuousOn (toxSub j) (Icc 0 T) := by
    have hy0 : x_seq (ψ (σ j)) 0 = x₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using
        (hx_traj_seq (ψ (σ j))).2.2 0 (left_mem_Icc.mpr hT)
    exact continuousOn_shifted_concPlasma htauD le_rfl hφ_cont hφ0 (hx_cont_seq (ψ (σ j))) hy0
      (hx_traj_seq (ψ (σ j))).1
  have hx_unif : TendstoUniformlyOn (fun j ↦ x_seq (ψ (σ j))) x_star atTop (Icc 0 T) := by
    refine tendstoUniformlyOn_downstream_of_pk hK hT hR_all
      (drugSeq := fun j s ↦
        (u_seq (ψ (σ j)) s).ofLp 0 + (u_seq (ψ (σ j)) s).ofLp 1 + (u_seq (ψ (σ j)) s).ofLp 2)
      (drugStar := drugStar) (toxSeq := toxSub) (toxStar := toxStar)
      (fun j ↦ by
        have hm := (hu_seq (ψ (σ j))).aestronglyMeasurable
        exact (((PiLp.continuous_apply 2 _ 0).comp_aestronglyMeasurable hm).add
          ((PiLp.continuous_apply 2 _ 1).comp_aestronglyMeasurable hm)).add
          ((PiLp.continuous_apply 2 _ 2).comp_aestronglyMeasurable hm))
      hDrugStar_m
      (fun j s hs ↦ by
        have hb := mem_singleControlBox_iff.mp ((hu_seq (ψ (σ j))).2 s hs)
        rw [abs_of_nonneg (add_nonneg (add_nonneg (hb 0).1 (hb 1).1) (hb 2).1)]
        exact (add_le_add (add_le_add (hb 0).2 (hb 1).2) (hb 2).2).trans
          ((le_max_right (compartmentNormBound K T mDrug x₀) mDrug).trans (le_max_left _ 0)))
      (fun s hs ↦ by
        rw [abs_of_nonneg (hDrugStar_b s hs).1]
        exact (hDrugStar_b s hs).2.trans
          ((le_max_right (compartmentNormBound K T mDrug x₀) mDrug).trans (le_max_left _ 0)))
      hToxSub_cont hToxStar_cont
      (fun j ↦ hx_cont_seq (ψ (σ j))) hx_star_cont
      (fun j t ht ↦ (hx_traj_seq (ψ (σ j))).2.2 t ht) hx_star_traj.2.2
      (fun j ↦ hx_nn_seq (ψ (σ j))) hx_star_nn
      (fun j ↦ hx_norm_seq (ψ (σ j))) hx_star_norm hpk_unif htox_unif
  have hIB_lim : Tendsto
      (fun j ↦ ∫ t in (0 : ℝ)..T,
        (infected (x_seq (ψ (σ j)) t) + bacteria (x_seq (ψ (σ j)) t))) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, (infected (x_star t) + bacteria (x_star t)))) := by
    simp_rw [intervalIntegral.integral_of_le hT]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * R_all)
      (fun j ↦ by
        have hc := hx_cont_seq (ψ (σ j))
        have hI : ContinuousOn (fun t ↦ infected (x_seq (ψ (σ j)) t)) (Icc 0 T) := by
          simp_rw [infected_def]; exact (PiLp.continuous_apply 2 _ 3).comp_continuousOn hc
        have hB : ContinuousOn (fun t ↦ bacteria (x_seq (ψ (σ j)) t)) (Icc 0 T) := by
          simp_rw [bacteria_def]; exact (PiLp.continuous_apply 2 _ 4).comp_continuousOn hc
        exact ((hI.add hB).aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun j ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have htI := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, infected_def, bacteria_def]
      have h1 := (abs_ofLp_le_norm (x_seq (ψ (σ j)) t) 3).trans (hx_norm_seq (ψ (σ j)) t htI)
      have h2 := (abs_ofLp_le_norm (x_seq (ψ (σ j)) t) 4).trans (hx_norm_seq (ψ (σ j)) t htI)
      linarith [abs_add_le ((x_seq (ψ (σ j)) t).ofLp 3) ((x_seq (ψ (σ j)) t).ofLp 4)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have htI := Ioc_subset_Icc_self ht
      have hlim_t := hx_unif.tendsto_at htI
      simp_rw [infected_def, bacteria_def]
      exact (((PiLp.continuous_apply 2 _ 3).tendsto _).comp hlim_t).add
        (((PiLp.continuous_apply 2 _ 4).tendsto _).comp hlim_t)
  have htot_sub : Tendsto
      (fun j ↦ singleDosageCost P Q R T (x_seq (ψ (σ j))) (u_seq (ψ (σ j))))
      atTop (𝓝 I_opt) := hcost_lim.comp (hψ.comp hσ).tendsto_atTop
  have hΨ_lim : Tendsto
      (fun j ↦ ∫ t in (0 : ℝ)..T,
        singleControlPenalty P Q R ((hm_seq (ψ (σ j))).toLp (u_seq (ψ (σ j))) t))
      atTop (𝓝 (I_opt - ∫ t in (0 : ℝ)..T, (infected (x_star t) + bacteria (x_star t)))) := by
    refine (htot_sub.sub hIB_lim).congr fun j ↦ ?_
    rw [singleDosageCost_def]
    simp_rw [singleDosageLagrangian_eq_add_penalty]
    rw [intervalIntegral.integral_add (hIB_int (hx_cont_seq (ψ (σ j))))
      (hΨ_int (hu_seq (ψ (σ j)))), add_sub_cancel_left]
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (hm_seq (ψ (σ j))).coeFn_toLp] with t ht htoc
    rw [ht (Ioc_subset_Icc_self htoc)]
  have hv_mem_sub (j : ℕ) : ∀ᵐ t ∂μ, (hm_seq (ψ (σ j))).toLp (u_seq (ψ (σ j))) t ∈ U := by
    filter_upwards [(hm_seq (ψ (σ j))).coeFn_toLp, ae_restrict_mem measurableSet_Icc] with t heq ht
    rw [heq]; exact (hu_seq (ψ (σ j))).2 t ht
  have hΨ_le := ODE.integral_le_of_tendsto_toWeakSpace_Lp_of_tendsto hT
    (isClosed_singleControlBox dMax) (isBounded_singleControlBox dMax)
    (continuous_singleControlPenalty P Q R).continuousOn
    (convexOn_singleControlPenalty hP hQ hR (convex_singleControlBox dMax))
    hv_mem_sub (hweak_ψ.comp hσ.tendsto_atTop) hΨ_lim
  have hΨ_star_eq : (∫ t in (0 : ℝ)..T, singleControlPenalty P Q R (u_star t)) =
      ∫ t in (0 : ℝ)..T, singleControlPenalty P Q R ((hv_raw_mem.toLp v_raw) t) := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_star_ae] with t ht htoc
    rw [ht (Ioc_subset_Icc_self htoc)]
  have hstar_mem : (x_star, u_star) ∈ Ω := ⟨hu_star_adm, hx_star_traj⟩
  have hstar_le_I : singleDosageCost P Q R T x_star u_star ≤ I_opt := by
    rw [singleDosageCost_def]
    simp_rw [singleDosageLagrangian_eq_add_penalty]
    rw [intervalIntegral.integral_add (hIB_int hx_star_cont) (hΨ_int hu_star_adm), hΨ_star_eq]
    linarith
  have hI_le_star : I_opt ≤ singleDosageCost P Q R T x_star u_star :=
    csInf_le hV_bdd ⟨(x_star, u_star), hstar_mem, rfl⟩
  have hstar_eq_I : singleDosageCost P Q R T x_star u_star = I_opt :=
    le_antisymm hstar_le_I hI_le_star
  exact ⟨x_star, u_star, hu_star_meas, hstar_mem, hx_star_nn,
    fun pair hp ↦ hstar_le_I.trans (csInf_le hV_bdd ⟨pair, hp, rfl⟩), hstar_eq_I⟩

/-- Specialization of `exists_optimal_singleDosage_control` to zero pre-initial drug concentration
(`concPlasma x₀ = 0`, `φ = 0`). -/
theorem exists_optimal_singleDosage_control_zero_history {K : LepraReactionKinetics}
    (hK : NonnegKinetics K) {P Q R T tauD : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hT : 0 ≤ T) (htauD : 0 ≤ tauD)
    {dMax : Fin 3 → ℝ} (hdMax : ∀ i : Fin 3, 0 ≤ dMax i)
    {x₀ : CompartmentVec} (hx₀ : NonnegCoreCompartments x₀) (hc1₀ : concPlasma x₀ = 0) :
    ∃ (x_star : ℝ → CompartmentVec) (u_star : ℝ → SingleControlVec),
      Measurable u_star ∧
      (x_star, u_star) ∈ singleAdmissibleSolutions K T tauD dMax x₀ (fun _ ↦ 0) ∧
      (∀ pair ∈ singleAdmissibleSolutions K T tauD dMax x₀ (fun _ ↦ 0),
        singleDosageCost P Q R T x_star u_star ≤ singleDosageCost P Q R T pair.1 pair.2) := by
  obtain ⟨-, x_star, u_star, hmeas, hmem, -, hopt, -⟩ :=
    exists_optimal_singleDosage_control hK hP hQ hR hT htauD hdMax hx₀ continuousOn_const
      hc1₀.symm (fun _ _ ↦ le_rfl)
  exact ⟨x_star, u_star, hmeas, hmem, hopt⟩

/-- Specialization of `exists_optimal_singleDosage_control` to zero toxicity delay (`tauD = 0`). -/
theorem exists_optimal_singleDosage_control_zero_delay {K : LepraReactionKinetics}
    (hK : NonnegKinetics K) {P Q R T : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hT : 0 ≤ T)
    {dMax : Fin 3 → ℝ} (hdMax : ∀ i : Fin 3, 0 ≤ dMax i)
    {x₀ : CompartmentVec} (hx₀ : NonnegCoreCompartments x₀) :
    ∃ (x_star : ℝ → CompartmentVec) (u_star : ℝ → SingleControlVec),
      Measurable u_star ∧
      (x_star, u_star) ∈ singleAdmissibleSolutions K T 0 dMax x₀ (fun _ ↦ concPlasma x₀) ∧
      (∀ pair ∈ singleAdmissibleSolutions K T 0 dMax x₀ (fun _ ↦ concPlasma x₀),
        singleDosageCost P Q R T x_star u_star ≤ singleDosageCost P Q R T pair.1 pair.2) := by
  obtain ⟨-, x_star, u_star, hmeas, hmem, -, hopt, -⟩ :=
    exists_optimal_singleDosage_control hK hP hQ hR hT le_rfl hdMax hx₀ continuousOn_const rfl
      fun _ _ ↦ ((nonnegCoreCompartments_iff x₀).mp hx₀).1
  exact ⟨x_star, u_star, hmeas, hmem, hopt⟩

/-- Concrete instantiation of `exists_optimal_singleDosage_control` on the clinical simulation
parameters of Section 4.3 (`T = 30`, `tauD = 30`, `P = Q = R = 3/2`,
`dMax = ![600, 3000, 300]`). -/
theorem exists_optimal_clinical_singleDosage :
    ∃ (x_star : ℝ → CompartmentVec) (u_star : ℝ → SingleControlVec),
      Measurable u_star ∧
      (x_star, u_star) ∈ singleAdmissibleSolutions clinicalLepraKinetics 30 30
        ![600, 3000, 300] clinicalInitialVec (fun _ ↦ 0) ∧
      (∀ pair ∈ singleAdmissibleSolutions clinicalLepraKinetics 30 30
          ![600, 3000, 300] clinicalInitialVec (fun _ ↦ 0),
        singleDosageCost (3 / 2) (3 / 2) (3 / 2) 30 x_star u_star ≤
          singleDosageCost (3 / 2) (3 / 2) (3 / 2) 30 pair.1 pair.2) := by
  refine exists_optimal_singleDosage_control_zero_history nonnegKinetics_clinicalLepraKinetics
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) nonnegCoreCompartments_clinicalInitialVec
    concPlasma_clinicalInitialVec

end Papers.arxiv_2405_07183
