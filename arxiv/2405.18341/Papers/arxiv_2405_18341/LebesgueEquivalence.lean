module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Jacob Glidewell, "The
   Ross-Darboux-Stieltjes Integral", arXiv:2405.18341, https://arxiv.org/abs/2405.18341.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, OFS and Jacob Glidewell,
"The Ross-Darboux-Stieltjes Integral", arXiv:2405.18341 (v1), https://arxiv.org/abs/2405.18341.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2405_18341/README.md.
-/

public import Papers.arxiv_2405_18341.LebesgueMeasure

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Lebesgue-Stieltjes Equivalence and the Continuous Monotone Lebesgue Criterion

This module proves monotone best-fit step-function sandwich approximation, establishes agreement of
the Ross-Darboux-Stieltjes integral with the Borel Lebesgue-Stieltjes integral for monotone and
bounded-variation integrators, and proves the Lebesgue integrability criterion for continuous
monotone integrators on `[a, b]`, following Sections 7 and 9 of David Cruz-Uribe, OFS and Jacob
Glidewell, *The Ross-Darboux-Stieltjes Integral* (`arXiv:2405.18341v1`), proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.RDSIntegrableOn.exists_monotone_step_approx`,
  `Papers.arxiv_2405_18341.RDSIntegrableOn.integrableOn_stieltjesMeasureMono`,
  `Papers.arxiv_2405_18341.rdsIntegral_eq_setIntegral_stieltjesMeasureMono`,
  `Papers.arxiv_2405_18341.RDSIntegrableOn.integrableOn_stieltjesVectorMeasure`,
  `Papers.arxiv_2405_18341.rdsIntegral_eq_setIntegral_stieltjesVectorMeasure`: monotone step
  approximation and agreement of the RDS and Lebesgue-Stieltjes integrals.
* `Papers.arxiv_2405_18341.rdsIntegrableOn_of_hasAlphaMeasureZero`,
  `Papers.arxiv_2405_18341.RDSIntegrableOn.hasAlphaMeasureZero_of_continuousOn`,
  `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_hasAlphaMeasureZero_of_continuousOn`: continuous
  monotone Lebesgue integrability criterion.

## Source correspondence

* Section 7 (`[TSI, Proposition 5.25]`, lines 1421–1451):
  `rdsIntegrableOn_iff_hasAlphaMeasureZero_of_continuousOn`.
* Section 9, Theorem 9.16 and Lemma 9.17: `RDSIntegrableOn.exists_monotone_step_approx`,
  `RDSIntegrableOn.integrableOn_stieltjesMeasureMono`,
  `rdsIntegral_eq_setIntegral_stieltjesMeasureMono`,
  `RDSIntegrableOn.integrableOn_stieltjesVectorMeasure`,
  `rdsIntegral_eq_setIntegral_stieltjesVectorMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

open MeasureTheory Filter Set
open scoped MeasureTheory Topology ENNReal NNReal

private lemma bvOn_of_monoOn_Icc {a b : ℝ} {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) : BoundedVariationOn α (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · refine hα.boundedVariationOn (C := max |α a| |α b|) fun x hx ↦ abs_le.mpr ⟨?_, ?_⟩
    · exact ((neg_le_neg (le_max_left |α a| |α b|)).trans (neg_abs_le (α a))).trans
        (hα (Set.left_mem_Icc.mpr hab) hx hx.1)
    · exact (hα hx (Set.right_mem_Icc.mpr hab) hx.2).trans
        ((le_abs_self (α b)).trans (le_max_right _ _))
  · exact BoundedVariationOn.of_subsingleton (Set.subsingleton_Icc_of_ge hba.le)

private lemma alphaLengthIoo_nonneg_of_lt {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) {c d : ℝ} (hcd : c < d) :
    0 ≤ alphaLengthIoo a b α c d := by
  rw [alphaLengthIoo_def]
  exact sub_nonneg.mpr ((monotone_iccExtendFun hab hα).rightLim_le_leftLim hcd)


/-! ### Monotone step approximation and Lebesgue-Stieltjes equivalence -/

/-- For a monotone integrator `α` on `[a, b]` and `f ∈ RDS_α[a, b]`, there exist a decreasing
sequence `u` of upper step functions and an increasing sequence `v` of lower step functions
bracketing `f` on `[a, b]` whose RDS integrals converge to `rdsIntegral a b f α`. -/
theorem RDSIntegrableOn.exists_monotone_step_approx {a b : ℝ} {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : RDSIntegrableOn f α a b) :
    ∃ u v : ℕ → ℝ → ℝ,
      (∀ n, IsStepFun a b (u n) ∧ IsStepFun a b (v n)) ∧
      (∀ n, ∀ x ∈ Set.Icc a b,
        v n x ≤ v (n + 1) x ∧ v (n + 1) x ≤ f x ∧ f x ≤ u (n + 1) x ∧ u (n + 1) x ≤ u n x) ∧
      Filter.Tendsto (fun n ↦ rdsIntegral a b (u n) α) Filter.atTop (nhds (rdsIntegral a b f α)) ∧
      Filter.Tendsto (fun n ↦ rdsIntegral a b (v n) α) Filter.atTop (nhds (rdsIntegral a b f α)) :=
  by
  have hab := hf.lt_endpoints; have hbdd := hf.isBounded_image; have hbv := hf.boundedVariationOn
  choose Q hQ using fun k : ℕ ↦ (rdsIntegrableOn_iff_exists_bestFit hab hα hbdd).mp hf
    (1 / ((k : ℝ) + 1)) (by positivity)
  let P : ℕ → IntervalPartition a b := fun n ↦
    Nat.rec (Q 0) (fun k Pk ↦ Pk.commonRefinement (Q (k + 1))) n
  have hPref : ∀ n, (P (n + 1)).IsRefinement (P n) :=
    fun n ↦ ((P n).isCommonRefinement_commonRefinement (Q (n + 1))).1
  have hPQ : ∀ n, (P n).IsRefinement (Q n) := fun n ↦ by
    cases n with
    | zero => exact (Q 0).isRefinement_refl
    | succ k => exact ((P k).isCommonRefinement_commonRefinement (Q (k + 1))).2
  let u : ℕ → ℝ → ℝ := fun n ↦ bestFitUpper (P n) f
  let v : ℕ → ℝ → ℝ := fun n ↦ bestFitLower (P n) f
  have hu : ∀ n, IsStepFun a b (u n) := fun n ↦ isStepFun_bestFitUpper (P n) f
  have hv : ∀ n, IsStepFun a b (v n) := fun n ↦ isStepFun_bestFitLower (P n) f
  have hgap : ∀ n, rdsStepIntegral a b (u n - v n) α < 1 / ((n : ℝ) + 1) := fun n ↦
    (rdsStepIntegral_mono hα
      ((isStepFun_bestFitUpper (Q n) f).sub (isStepFun_bestFitLower (Q n) f)) ((hu n).sub (hv n))
      fun _ hx ↦ sub_le_sub (bestFitUpper_le_of_isRefinement hbdd (hPQ n) hx)
        (bestFitLower_le_of_isRefinement hbdd (hPQ n) hx)).trans_lt (hQ n)
  have hsand : ∀ n, rdsStepIntegral a b (v n) α ≤ rdsIntegral a b f α ∧
      rdsIntegral a b f α ≤ rdsStepIntegral a b (u n) α := fun n ↦
    rdsStepIntegral_le_rdsIntegral_le_rdsStepIntegral hα hf (isStepBracket_bestFit (P n) hbdd)
  have hlim0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨u, v, fun n ↦ ⟨hu n, hv n⟩, fun n x hx ↦
    ⟨bestFitLower_le_of_isRefinement hbdd (hPref n) hx,
      (bestFitLower_mem_lowerStepSet (P (n + 1)) hbdd).2 x hx,
      (bestFitUpper_mem_upperStepSet (P (n + 1)) hbdd).2 x hx,
      bestFitUpper_le_of_isRefinement hbdd (hPref n) hx⟩, ?_, ?_⟩
  · have hhi : Filter.Tendsto (fun n : ℕ ↦ rdsIntegral a b f α + 1 / ((n : ℝ) + 1)) Filter.atTop
        (nhds (rdsIntegral a b f α)) := by simpa using tendsto_const_nhds.add hlim0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (fun n ↦ (rdsStepIntegral_eq_rdsIntegral hbv (hu n)) ▸ (hsand n).2) fun n ↦ ?_
    rw [← rdsStepIntegral_eq_rdsIntegral hbv (hu n)]
    linarith [rdsStepIntegral_sub hbv (hu n) (hv n), (hsand n).1, hgap n]
  · have hlo : Filter.Tendsto (fun n : ℕ ↦ rdsIntegral a b f α - 1 / ((n : ℝ) + 1)) Filter.atTop
        (nhds (rdsIntegral a b f α)) := by simpa using tendsto_const_nhds.sub hlim0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n ↦ ?_)
      (fun n ↦ (rdsStepIntegral_eq_rdsIntegral hbv (hv n)) ▸ (hsand n).1)
    rw [← rdsStepIntegral_eq_rdsIntegral hbv (hv n)]
    linarith [rdsStepIntegral_sub hbv (hu n) (hv n), (hsand n).2, hgap n]
private lemma stepSequenceDCT {a b M : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) {w : ℕ → ℝ → ℝ} (hw : ∀ n, IsStepFun a b (w n))
    {wLim : ℝ → ℝ} (hbound : ∀ n x, |(Set.Icc a b).indicator (w n) x| ≤ M)
    (htend : ∀ x, Filter.Tendsto (fun n ↦ (Set.Icc a b).indicator (w n) x) Filter.atTop
      (nhds (wLim x)))
    (hmeas : Measurable wLim) {I : ℝ}
    (hlim : Filter.Tendsto (fun n ↦ rdsIntegral a b (w n) α) Filter.atTop (nhds I)) :
    Integrable wLim (stieltjesMeasureMono hab hα) ∧
      ∫ x, wLim x ∂(stieltjesMeasureMono hab hα) = I := by
  let μ := stieltjesMeasureMono hab hα
  have hbv := bvOn_of_monoOn_Icc hα
  have hint : Integrable wLim μ := Integrable.of_bound hmeas.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using
        le_of_tendsto ((htend x).abs) (Eventually.of_forall fun n ↦ hbound n x))
  have hdct : Filter.Tendsto (fun n ↦ ∫ x, (Set.Icc a b).indicator (w n) x ∂μ) Filter.atTop
      (nhds (∫ x, wLim x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ (measurable_indicator_Icc_of_isStepFun (hw n)).aestronglyMeasurable)
      (integrable_const M)
      (fun n ↦ Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbound n x)
      (Eventually.of_forall htend)
  have heq : ∀ n, ∫ x, (Set.Icc a b).indicator (w n) x ∂μ = rdsIntegral a b (w n) α := fun n ↦ by
    rw [integral_indicator measurableSet_Icc,
      ← rdsStepIntegral_eq_setIntegral_stieltjesMeasureMono hα (hw n),
      rdsStepIntegral_eq_rdsIntegral hbv (hw n)]
  exact ⟨hint, tendsto_nhds_unique (by simpa only [heq] using hdct) hlim⟩

private lemma exists_pos_abs_bound_on_Icc {a b : ℝ} {g : ℝ → ℝ}
    (hg : Bornology.IsBounded (g '' Set.Icc a b)) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Set.Icc a b, |g x| ≤ M := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hg
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right B 1), fun x hx ↦ ?_⟩
  have hm : g x ∈ Metric.closedBall (0 : ℝ) B := hB ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
  exact hm.trans (le_max_left B 1)
private lemma monotone_step_approx_ae_eq {a b : ℝ} {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : RDSIntegrableOn f α a b) {u v : ℕ → ℝ → ℝ}
    (hstep : ∀ n, IsStepFun a b (u n) ∧ IsStepFun a b (v n))
    (hchain : ∀ n, ∀ x ∈ Set.Icc a b,
      v n x ≤ v (n + 1) x ∧ v (n + 1) x ≤ f x ∧ f x ≤ u (n + 1) x ∧ u (n + 1) x ≤ u n x)
    (hu_lim : Filter.Tendsto (fun n ↦ rdsIntegral a b (u n) α) Filter.atTop
      (nhds (rdsIntegral a b f α)))
    (hv_lim : Filter.Tendsto (fun n ↦ rdsIntegral a b (v n) α) Filter.atTop
      (nhds (rdsIntegral a b f α))) :
    let μ := stieltjesMeasureMono hf.lt_endpoints.le hα
    let uLim := fun x ↦ ⨅ n, (Set.Icc a b).indicator (u n) x
    let vLim := fun x ↦ ⨆ n, (Set.Icc a b).indicator (v n) x
    Integrable uLim μ ∧ ∫ x, uLim x ∂μ = rdsIntegral a b f α ∧
      (∀ᵐ x ∂μ, uLim x = vLim x) ∧ ((Set.Icc a b).indicator f =ᵐ[μ] uLim) := by
  intro μ uLim vLim
  let uInd : ℕ → ℝ → ℝ := fun n x ↦ (Set.Icc a b).indicator (u n) x
  let vInd : ℕ → ℝ → ℝ := fun n x ↦ (Set.Icc a b).indicator (v n) x
  have hv_mono : ∀ x, Monotone (fun n ↦ vInd n x) := fun x ↦ monotone_nat_of_le_succ fun n ↦ by
    by_cases hx : x ∈ Set.Icc a b <;> simp [vInd, hx, (hchain n x · |>.1)]
  have hu_anti : ∀ x, Antitone (fun n ↦ uInd n x) := fun x ↦ antitone_nat_of_succ_le fun n ↦ by
    by_cases hx : x ∈ Set.Icc a b <;> simp [uInd, hx, (hchain n x · |>.2.2.2)]
  have hvf_fu : ∀ n x, vInd n x ≤ (Set.Icc a b).indicator f x ∧
      (Set.Icc a b).indicator f x ≤ uInd n x := fun n x ↦ by
    by_cases hx : x ∈ Set.Icc a b
    · simp only [uInd, vInd, Set.indicator_of_mem hx]
      cases n with
      | zero => exact ⟨(hchain 0 x hx).1.trans (hchain 0 x hx).2.1,
          (hchain 0 x hx).2.2.1.trans (hchain 0 x hx).2.2.2⟩
      | succ k => exact ⟨(hchain k x hx).2.1, (hchain k x hx).2.2.1⟩
    · simp [uInd, vInd, hx]
  obtain ⟨Bu, hBu_pos, hBu⟩ := exists_pos_abs_bound_on_Icc (hstep 0).1.1
  obtain ⟨Bv, _, hBv⟩ := exists_pos_abs_bound_on_Icc (hstep 0).2.1
  let M : ℝ := max Bu Bv
  have hM_nn : 0 ≤ M := hBu_pos.le.trans (le_max_left _ _)
  have hbound : ∀ n x, |uInd n x| ≤ M ∧ |vInd n x| ≤ M := fun n x ↦ by
    by_cases hx : x ∈ Set.Icc a b
    · simp only [uInd, vInd, Set.indicator_of_mem hx]
      have hu0 : |u 0 x| ≤ M := (hBu x hx).trans (le_max_left _ _)
      have hv0 : |v 0 x| ≤ M := (hBv x hx).trans (le_max_right _ _)
      have hv_le_u : v n x ≤ u n x := by
        have h := hvf_fu n x; simp only [uInd, vInd, Set.indicator_of_mem hx] at h
        exact h.1.trans h.2
      have hv0_n : v 0 x ≤ v n x := by
        simpa only [vInd, Set.indicator_of_mem hx] using hv_mono x (Nat.zero_le n)
      have hun_0 : u n x ≤ u 0 x := by
        simpa only [uInd, Set.indicator_of_mem hx] using hu_anti x (Nat.zero_le n)
      exact ⟨abs_le.mpr ⟨by linarith [(abs_le.mp hv0).1], by linarith [(abs_le.mp hu0).2]⟩,
        abs_le.mpr ⟨by linarith [(abs_le.mp hv0).1], by linarith [(abs_le.mp hu0).2]⟩⟩
    · simp [uInd, vInd, hx, hM_nn]
  have hu_tend : ∀ x, Filter.Tendsto (fun n ↦ uInd n x) Filter.atTop (nhds (uLim x)) := fun x ↦
    tendsto_atTop_ciInf (hu_anti x) ⟨-M, by rintro _ ⟨n, rfl⟩; exact (abs_le.mp (hbound n x).1).1⟩
  have hv_tend : ∀ x, Filter.Tendsto (fun n ↦ vInd n x) Filter.atTop (nhds (vLim x)) := fun x ↦
    tendsto_atTop_ciSup (hv_mono x) ⟨M, by rintro _ ⟨n, rfl⟩; exact (abs_le.mp (hbound n x).2).2⟩
  obtain ⟨huLim_int, huLim_val⟩ := stepSequenceDCT hf.lt_endpoints.le hα (fun n ↦ (hstep n).1)
    (fun n x ↦ (hbound n x).1) hu_tend
    (Measurable.iInf fun n ↦ measurable_indicator_Icc_of_isStepFun (hstep n).1) hu_lim
  obtain ⟨hvLim_int, hvLim_val⟩ := stepSequenceDCT hf.lt_endpoints.le hα (fun n ↦ (hstep n).2)
    (fun n x ↦ (hbound n x).2) hv_tend
    (Measurable.iSup fun n ↦ measurable_indicator_Icc_of_isStepFun (hstep n).2) hv_lim
  have hsand_lim : ∀ x, vLim x ≤ (Set.Icc a b).indicator f x ∧
      (Set.Icc a b).indicator f x ≤ uLim x := fun x ↦
    ⟨le_of_tendsto (hv_tend x) (Eventually.of_forall fun n ↦ (hvf_fu n x).1),
      ge_of_tendsto (hu_tend x) (Eventually.of_forall fun n ↦ (hvf_fu n x).2)⟩
  have hdiff_nn : 0 ≤ uLim - vLim := fun x ↦ sub_nonneg.mpr ((hsand_lim x).1.trans (hsand_lim x).2)
  have hdiff_int0 : ∫ x, (uLim - vLim) x ∂μ = 0 := by
    simp only [Pi.sub_apply]; rw [integral_sub huLim_int hvLim_int, huLim_val, hvLim_val, sub_self]
  have hae_uv : ∀ᵐ x ∂μ, uLim x = vLim x := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg hdiff_nn (huLim_int.sub hvLim_int)).mp
      hdiff_int0] with x hx using sub_eq_zero.mp hx
  refine ⟨huLim_int, huLim_val, hae_uv, ?_⟩
  filter_upwards [hae_uv] with x hx using le_antisymm (hsand_lim x).2 (hx.symm ▸ (hsand_lim x).1)

/-- For a monotone integrator `α` on `[a, b]`, every `f ∈ RDS_α[a, b]` is Lebesgue-Stieltjes
integrable on `[a, b]` with respect to `stieltjesMeasureMono hf.lt_endpoints.le hα`. -/
theorem RDSIntegrableOn.integrableOn_stieltjesMeasureMono {a b : ℝ} {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : RDSIntegrableOn f α a b) :
    IntegrableOn f (Set.Icc a b) (stieltjesMeasureMono hf.lt_endpoints.le hα) := by
  obtain ⟨u, v, hstep, hchain, hu_lim, hv_lim⟩ := hf.exists_monotone_step_approx hα
  obtain ⟨huLim_int, -, -, hae_f⟩ := monotone_step_approx_ae_eq hα hf hstep hchain hu_lim hv_lim
  exact (integrable_indicator_iff measurableSet_Icc).mp (huLim_int.congr hae_f.symm)
/-- For a monotone integrator `α` on `[a, b]` and `f ∈ RDS_α[a, b]`, the RDS integral equals the
Lebesgue-Stieltjes set integral over `[a, b]`. -/
theorem rdsIntegral_eq_setIntegral_stieltjesMeasureMono {a b : ℝ} {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : RDSIntegrableOn f α a b) :
    rdsIntegral a b f α =
      ∫ x in Set.Icc a b, f x ∂(stieltjesMeasureMono hf.lt_endpoints.le hα) := by
  obtain ⟨u, v, hstep, hchain, hu_lim, hv_lim⟩ := hf.exists_monotone_step_approx hα
  obtain ⟨-, huLim_val, -, hae_f⟩ := monotone_step_approx_ae_eq hα hf hstep hchain hu_lim hv_lim
  rw [← integral_indicator measurableSet_Icc, integral_congr_ae hae_f, huLim_val]
private lemma integrableOn_toSignedMeasure_iff {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s) :
    μ.toSignedMeasure.IntegrableOn f s ↔ IntegrableOn f s μ := by
  rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
    VectorMeasure.restrict_toSignedMeasure hs, Measure.variation_toSignedMeasure, IntegrableOn]
/-- Every `f ∈ RDS_α[a, b]` is integrable on `[a, b]` with respect to the signed Lebesgue-Stieltjes
measure `stieltjesVectorMeasure hf.lt_endpoints.le hf.boundedVariationOn`. -/
theorem RDSIntegrableOn.integrableOn_stieltjesVectorMeasure {a b : ℝ} {f α : ℝ → ℝ}
    (hf : RDSIntegrableOn f α a b) :
    (stieltjesVectorMeasure hf.lt_endpoints.le hf.boundedVariationOn).IntegrableOn
      f (Set.Icc a b) := by
  have hab := hf.lt_endpoints.le; have hα := hf.boundedVariationOn
  obtain ⟨hp, hn⟩ := (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mp hf
  have hP := monotoneOn_posVariationFun hab hα; have hN := monotoneOn_negVariationFun hab hα
  rw [stieltjesVectorMeasure_eq_pos_sub_neg hab hα, VectorMeasure.IntegrableOn,
    VectorMeasure.restrict_sub]
  exact ((integrableOn_toSignedMeasure_iff measurableSet_Icc).mpr
    (hp.integrableOn_stieltjesMeasureMono hP)).sub_vectorMeasure
    ((integrableOn_toSignedMeasure_iff measurableSet_Icc).mpr
      (hn.integrableOn_stieltjesMeasureMono hN))
/-- For any `α ∈ BV[a, b]` and `f ∈ RDS_α[a, b]`, the Ross-Darboux-Stieltjes integral agrees with
the signed Lebesgue-Stieltjes integral over `[a, b]`. -/
theorem rdsIntegral_eq_setIntegral_stieltjesVectorMeasure {a b : ℝ} {f α : ℝ → ℝ}
    (hf : RDSIntegrableOn f α a b) :
    rdsIntegral a b f α =
      ∫ᵛ x in Set.Icc a b, f x ∂<•
        (stieltjesVectorMeasure hf.lt_endpoints.le hf.boundedVariationOn) := by
  have hab := hf.lt_endpoints.le; have hα := hf.boundedVariationOn
  obtain ⟨hp, hn⟩ := (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mp hf
  have hP := monotoneOn_posVariationFun hab hα; have hN := monotoneOn_negVariationFun hab hα
  rw [stieltjesVectorMeasure_eq_pos_sub_neg hab hα, VectorMeasure.restrict_sub,
    VectorMeasure.integral_sub_vectorMeasure
      ((integrableOn_toSignedMeasure_iff measurableSet_Icc).mpr
        (hp.integrableOn_stieltjesMeasureMono hP))
      ((integrableOn_toSignedMeasure_iff measurableSet_Icc).mpr
        (hn.integrableOn_stieltjesMeasureMono hN)),
    VectorMeasure.setIntegral_toSignedMeasure measurableSet_Icc,
    VectorMeasure.setIntegral_toSignedMeasure measurableSet_Icc,
    ← rdsIntegral_eq_setIntegral_stieltjesMeasureMono hP hp,
    ← rdsIntegral_eq_setIntegral_stieltjesMeasureMono hN hn,
    rdsIntegral_eq_posVariationFun_sub_negVariationFun hf]

/-! ### Continuous monotone Lebesgue criterion -/

private lemma stieltjesMeasureMono_singleton_eq_zero_of_continuousOn {a b : ℝ} (hab : a ≤ b)
    {α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b)) (hcont : ContinuousOn α (Set.Icc a b))
    (x : ℝ) : stieltjesMeasureMono hab hα {x} = 0 := by
  by_cases hx : x ∈ Set.Icc a b
  · rw [stieltjesMeasureMono_singleton hab hα x,
      alphaLengthSingleton_eq_zero_of_continuousWithinAt (bvOn_of_monoOn_Icc hα) hx (hcont x hx),
      ENNReal.ofReal_zero]
  · exact measure_mono_null (Set.singleton_subset_iff.mpr hx)
      (stieltjesMeasureMono_compl_Icc hab hα)

/-- If `α` is monotone and continuous on `[a, b]` and `f ∈ RDS_α[a, b]`, then the discontinuity
set of `f` within `[a, b]` has `α`-measure zero. -/
theorem RDSIntegrableOn.hasAlphaMeasureZero_of_continuousOn {a b : ℝ} {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hcont : ContinuousOn α (Set.Icc a b))
    (hf : RDSIntegrableOn f α a b) :
    HasAlphaMeasureZero a b α (discontSet a b f) := by
  have hab := hf.lt_endpoints.le; let μ := stieltjesMeasureMono hab hα
  rw [hasAlphaMeasureZero_iff_stieltjesMeasureMono_eq_zero hab hα (discontSet_subset_Icc a b f)]
  obtain ⟨u, v, hstep, hchain, hu_lim, hv_lim⟩ := hf.exists_monotone_step_approx hα
  obtain ⟨-, -, hae_uv, -⟩ := monotone_step_approx_ae_eq hα hf hstep hchain hu_lim hv_lim
  choose P huP hvP using fun n ↦ (hstep n).1.exists_common_partition (hstep n).2
  let N₁ : Set ℝ := ⋃ n : ℕ, ((P n).pointSet : Set ℝ)
  let N₂ : Set ℝ := {x | (⨅ n, (Set.Icc a b).indicator (u n) x) ≠
    (⨆ n, (Set.Icc a b).indicator (v n) x)}
  have hμN₁ : μ N₁ = 0 := measure_iUnion_null fun n ↦ by
    have hset : ((P n).pointSet : Set ℝ) = ⋃ x ∈ (P n).pointSet, ({x} : Set ℝ) := by ext y; simp
    rw [hset]
    exact nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le (P n).pointSet _).trans_eq
      (Finset.sum_eq_zero fun x _ ↦
        stieltjesMeasureMono_singleton_eq_zero_of_continuousOn hab hα hcont x))
  refine measure_mono_null (fun x ⟨hxIcc, hxdisc⟩ ↦ ?_) (measure_union_null hμN₁ (ae_iff.mp hae_uv))
  by_contra hxnot
  rw [Set.mem_union, not_or] at hxnot; obtain ⟨hxN₁, hxN₂⟩ := hxnot
  have heq_lim : (⨅ n, u n x) = (⨆ n, v n x) := by
    simpa only [Set.indicator_of_mem hxIcc] using not_not.mp hxN₂
  have hv_mono : Monotone (fun n ↦ v n x) := monotone_nat_of_le_succ fun n ↦ (hchain n x hxIcc).1
  have hu_anti : Antitone (fun n ↦ u n x) :=
    antitone_nat_of_succ_le fun n ↦ (hchain n x hxIcc).2.2.2
  have hvf : ∀ n, ∀ z ∈ Set.Icc a b, v n z ≤ f z ∧ f z ≤ u n z := fun n z hz ↦ by
    cases n with
    | zero => exact ⟨(hchain 0 z hz).1.trans (hchain 0 z hz).2.1,
        (hchain 0 z hz).2.2.1.trans (hchain 0 z hz).2.2.2⟩
    | succ k => exact ⟨(hchain k z hz).2.1, (hchain k z hz).2.2.1⟩
  have hsup_eq : (⨆ n, v n x) = f x := le_antisymm (ciSup_le fun n ↦ (hvf n x hxIcc).1)
    (heq_lim ▸ le_ciInf fun n ↦ (hvf n x hxIcc).2)
  have hinf_eq : (⨅ n, u n x) = f x := heq_lim.trans hsup_eq
  refine hxdisc (Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨n₁, hn₁⟩ := exists_lt_of_lt_ciSup (f := fun n ↦ v n x)
    (show f x - ε / 2 < ⨆ n, v n x by linarith [hsup_eq])
  obtain ⟨n₂, hn₂⟩ := exists_lt_of_ciInf_lt (f := fun n ↦ u n x)
    (show (⨅ n, u n x) < f x + ε / 2 by linarith [hinf_eq])
  let N := max n₁ n₂
  have hvN : f x - ε / 2 < v N x := hn₁.trans_le (hv_mono (le_max_left n₁ n₂))
  have huN : u N x < f x + ε / 2 := (hu_anti (le_max_right n₁ n₂)).trans_lt hn₂
  obtain ⟨j, hj, -⟩ := (P N).existsUnique_mem_openCell_of_notMem_pointSet hxIcc
    (fun hm ↦ hxN₁ (Set.mem_iUnion.mpr ⟨N, hm⟩))
  let δ := min (x - (P N).pts j.castSucc) ((P N).pts j.succ - x)
  refine ⟨δ, lt_min (sub_pos.mpr hj.1) (sub_pos.mpr hj.2), fun y hyIcc hydist ↦ ?_⟩
  have hy_lt := abs_lt.mp (by simpa [Real.dist_eq] using hydist : |y - x| < δ)
  have hy_cell : y ∈ (P N).openCell j :=
    ⟨by linarith [min_le_left (x - (P N).pts j.castSucc) ((P N).pts j.succ - x), hy_lt.1],
      by linarith [min_le_right (x - (P N).pts j.castSucc) ((P N).pts j.succ - x), hy_lt.2]⟩
  have hu_eq : u N y = u N x := (huP N j y hy_cell).trans (huP N j x hj).symm
  have hv_eq : v N y = v N x := (hvP N j y hy_cell).trans (hvP N j x hj).symm
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(hvf N y hyIcc).1], by linarith [(hvf N y hyIcc).2]⟩
private lemma exists_partition_of_open_Ioo_cover {ι : Type*} {a b : ℝ} (hab : a < b)
    (l r : ι → ℝ) (hcov : Set.Icc a b ⊆ ⋃ s : ι, Set.Ioo (l s) (r s)) :
    ∃ (t : Finset ι) (P : IntervalPartition a b),
      ∀ j : Fin P.n, ∃ s ∈ t, P.openCell j ⊆ Set.Ioo (l s) (r s) := by
  classical
  obtain ⟨t, ht_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun s ↦ Set.Ioo (l s) (r s)) (fun _ ↦ isOpen_Ioo) hcov
  let clamp : ℝ → ℝ := fun x ↦ max a (min b x)
  have hclamp_mem : ∀ x, clamp x ∈ Set.Icc a b :=
    fun x ↦ ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ {x}, x ∈ Set.Icc a b → clamp x = x := fun hx ↦ by
    dsimp only [clamp]; rw [min_eq_right hx.2, max_eq_right hx.1]
  let S : Finset ℝ := ({a, b} : Finset ℝ) ∪ t.image (clamp ∘ l) ∪ t.image (clamp ∘ r)
  have hS_sub : (S : Set ℝ) ⊆ Set.Icc a b := by
    intro x hx
    simp only [S, Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Finset.coe_image,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
      Function.comp_apply] at hx
    rcases hx with ((rfl | rfl) | ⟨s, _, rfl⟩) | ⟨s, _, rfl⟩
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact hclamp_mem _
    · exact hclamp_mem _
  let P := IntervalPartition.ofFinset hab S hS_sub (by simp [S]) (by simp [S])
  refine ⟨t, P, fun j ↦ ?_⟩
  have hmid_cell := P.cellMid_mem_openCell j
  have hmid_Icc := Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo j hmid_cell)
  obtain ⟨s, hst, hmids⟩ := Set.mem_iUnion₂.mp (ht_cov hmid_Icc)
  refine ⟨s, hst, fun x hx ↦ ⟨?_, ?_⟩⟩
  · suffices l s ≤ P.pts j.castSucc from this.trans_lt hx.1
    by_contra! hlt
    have hl_mem : l s ∈ Set.Icc a b :=
      ⟨(P.pts_mem_Icc j.castSucc).1.trans hlt.le, hmids.1.le.trans hmid_Icc.2⟩
    have hlP : l s ∈ P.pointSet := by
      rw [IntervalPartition.pointSet_ofFinset, ← hclamp_eq hl_mem]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨s, hst, rfl⟩))
    exact P.notMem_openCell_of_mem_pointSet hlP j ⟨hlt, hmids.1.trans hmid_cell.2⟩
  · suffices P.pts j.succ ≤ r s from hx.2.trans_le this
    by_contra! hgt
    have hr_mem : r s ∈ Set.Icc a b :=
      ⟨hmid_Icc.1.trans hmids.2.le, hgt.le.trans (P.pts_mem_Icc j.succ).2⟩
    have hrP : r s ∈ P.pointSet := by
      rw [IntervalPartition.pointSet_ofFinset, ← hclamp_eq hr_mem]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hst, rfl⟩)
    exact P.notMem_openCell_of_mem_pointSet hrP j ⟨hmid_cell.1.trans hmids.2, hgt⟩

/-- If `f` is bounded on `[a, b]` (`a < b`), `α` is monotone on `[a, b]`, and the discontinuity set
of `f` within `[a, b]` has `α`-measure zero, then `f` is `RDS_α`-integrable on `[a, b]`. -/
theorem rdsIntegrableOn_of_hasAlphaMeasureZero {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : Bornology.IsBounded (f '' Set.Icc a b))
    (hD : HasAlphaMeasureZero a b α (discontSet a b f)) :
    RDSIntegrableOn f α a b := by
  classical
  have hbv := bvOn_of_monoOn_Icc hα; let μ := stieltjesMeasureMono hab.le hα
  obtain ⟨M, hM_pos, hfM⟩ := exists_pos_abs_bound_on_Icc hf
  refine (rdsIntegrableOn_iff_exists_bestFit hab hα hf).mpr fun ε hε ↦ ?_
  have hα_sub_nn : 0 ≤ α b - α a := sub_nonneg.mpr (hα ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le)
  let L : ℝ := α b - α a + 1
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  let η : ℝ := ε / (2 * L)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨c, d, hcd, hDcov, hsum, htsum_lt⟩ := hD.2 (ε / (4 * M)) (div_pos hε (by positivity))
  let Kcont : Set ℝ := Set.Icc a b \ discontSet a b f
  have hcont_pt : ∀ p : Kcont, ∃ δ > 0, ∀ y ∈ Set.Icc a b, |y - p.1| < δ →
      |f y - f p.1| < η / 3 := fun p ↦ by
    have hc : ContinuousWithinAt f (Set.Icc a b) p.1 :=
      Classical.byContradiction fun hnc ↦ p.2.2 ⟨p.2.1, hnc⟩
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp hc (η / 3) (by positivity)
    exact ⟨δ, hδ, fun y hy hyd ↦ by
      simpa [Real.dist_eq] using h hy (by simpa [Real.dist_eq] using hyd)⟩
  choose δ hδ_pos hδ_osc using hcont_pt
  let leftEnd : ℕ ⊕ Kcont → ℝ := Sum.elim c (fun p ↦ p.1 - δ p)
  let rightEnd : ℕ ⊕ Kcont → ℝ := Sum.elim d (fun p ↦ p.1 + δ p)
  have hcov : Set.Icc a b ⊆ ⋃ s : ℕ ⊕ Kcont, Set.Ioo (leftEnd s) (rightEnd s) := fun x hx ↦ by
    by_cases hxd : x ∈ discontSet a b f
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hDcov hxd)
      exact Set.mem_iUnion.mpr ⟨Sum.inl k, hk⟩
    · let p : Kcont := ⟨x, hx, hxd⟩
      refine Set.mem_iUnion.mpr ⟨Sum.inr p, ?_⟩
      change x - δ p < x ∧ x < x + δ p
      exact ⟨by linarith [hδ_pos p], by linarith [hδ_pos p]⟩
  obtain ⟨t, P, hcell_sub⟩ := exists_partition_of_open_Ioo_cover hab leftEnd rightEnd hcov
  let osc : Fin P.n → ℝ := fun j ↦ sSup (f '' P.openCell j) - sInf (f '' P.openCell j)
  let alen : Fin P.n → ℝ := fun j ↦ alphaLengthIoo a b α (P.pts j.castSucc) (P.pts j.succ)
  have hosc_le : ∀ {j : Fin P.n} {K : ℝ},
      (∀ x ∈ P.openCell j, ∀ y ∈ P.openCell j, f x - f y ≤ K) → osc j ≤ K := fun {j K} hxy ↦ by
    dsimp only [osc]; rw [sub_le_iff_le_add]
    refine csSup_le ((P.openCell_nonempty j).image f) fun _ ⟨x, hx, hfx⟩ ↦ ?_
    rw [← hfx, ← sub_le_iff_le_add']
    refine le_csInf ((P.openCell_nonempty j).image f) fun _ ⟨y, hy, hfy⟩ ↦ ?_
    rw [← hfy]; linarith [hxy x hx y hy]
  have hosc_le_2M : ∀ j : Fin P.n, osc j ≤ 2 * M := fun j ↦ hosc_le fun x hx y hy ↦ by
    have hxIcc := Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo j hx)
    have hyIcc := Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo j hy)
    linarith [(abs_le.mp (hfM x hxIcc)).2, (abs_le.mp (hfM y hyIcc)).1]
  have halen_nn : ∀ j : Fin P.n, 0 ≤ alen j := fun j ↦
    alphaLengthIoo_nonneg hα (P.pts_mem_Icc _) (P.pts_mem_Icc _) (P.pts_castSucc_lt_succ j)
  let Jgood : Finset (Fin P.n) := Finset.univ.filter fun j ↦ osc j ≤ η
  let Jbad : Finset (Fin P.n) := Finset.univ.filter fun j ↦ ¬ osc j ≤ η
  let Fbad : Finset ℕ := t.preimage Sum.inl Sum.inl_injective.injOn
  have hbad_sub : (⋃ j ∈ Jbad, P.openCell j) ⊆ ⋃ k ∈ Fbad, Set.Ioo (c k) (d k) := by
    refine Set.iUnion₂_subset fun j hj ↦ ?_
    obtain ⟨s, hst, hsub⟩ := hcell_sub j
    cases s with
    | inl k => exact fun z hz ↦ Set.mem_iUnion₂.mpr ⟨k, Finset.mem_preimage.mpr hst, hsub hz⟩
    | inr p =>
      refine ((Finset.mem_filter.mp hj).2 (hosc_le fun x hx y hy ↦ ?_)).elim
      have hxIcc := Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo j hx)
      have hyIcc := Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo j hy)
      have hxp : |x - p.1| < δ p := by
        have h := hsub hx; dsimp only [leftEnd, rightEnd] at h
        simp only [Sum.elim_inr, Set.mem_Ioo] at h; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hyp : |y - p.1| < δ p := by
        have h := hsub hy; dsimp only [leftEnd, rightEnd] at h
        simp only [Sum.elim_inr, Set.mem_Ioo] at h; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith [(abs_lt.mp (hδ_osc p x hxIcc hxp)).2, (abs_lt.mp (hδ_osc p y hyIcc hyp)).1]
  have hsum_bad_alen : ∑ j ∈ Jbad, alen j < ε / (4 * M) := by
    have hck_nn : ∀ k, 0 ≤ alphaLengthIoo a b α (c k) (d k) :=
      fun k ↦ alphaLengthIoo_nonneg_of_lt hab.le hα (hcd k)
    have henn : ENNReal.ofReal (∑ j ∈ Jbad, alen j) ≤
        ENNReal.ofReal (∑ k ∈ Fbad, alphaLengthIoo a b α (c k) (d k)) := calc
      ENNReal.ofReal (∑ j ∈ Jbad, alen j) = ∑ j ∈ Jbad, μ (P.openCell j) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ halen_nn j]
            exact Finset.sum_congr rfl fun j _ ↦ (stieltjesMeasureMono_Ioo hab.le hα _ _).symm
      _ = μ (⋃ j ∈ Jbad, P.openCell j) := (measure_biUnion_finset
            (P.pairwiseDisjoint_openCell.subset (Set.subset_univ _))
            fun j _ ↦ by rw [P.openCell_def]; exact isOpen_Ioo.measurableSet).symm
      _ ≤ ∑ k ∈ Fbad, μ (Set.Ioo (c k) (d k)) :=
            (measure_mono hbad_sub).trans (measure_biUnion_finset_le Fbad _)
      _ = ENNReal.ofReal (∑ k ∈ Fbad, alphaLengthIoo a b α (c k) (d k)) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hck_nn k]
            exact Finset.sum_congr rfl fun k _ ↦ stieltjesMeasureMono_Ioo hab.le hα (c k) (d k)
    exact ((ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun k _ ↦ hck_nn k)).mp henn).trans_lt
      ((hsum.sum_le_tsum Fbad fun k _ ↦ hck_nn k).trans_lt htsum_lt)
  have hbad_bound : ∑ j ∈ Jbad, osc j * alen j < ε / 2 := calc
    ∑ j ∈ Jbad, osc j * alen j ≤ ∑ j ∈ Jbad, (2 * M) * alen j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hosc_le_2M j) (halen_nn j)
    _ = (2 * M) * ∑ j ∈ Jbad, alen j := (Finset.mul_sum Jbad _ (2 * M)).symm
    _ < (2 * M) * (ε / (4 * M)) := mul_lt_mul_of_pos_left hsum_bad_alen (by positivity)
    _ = ε / 2 := by field_simp; ring
  have hsum_all_alen : ∑ j : Fin P.n, η * alen j ≤ η * (α b - α a) := by
    have hconst := rdsStepIntegral_const_eq_mul_sub hab hbv η
    rw [rdsStepIntegral_eq_with hbv (isStepOnPartition_const P η),
      rdsStepIntegralWith_def] at hconst
    have hsing_nn : 0 ≤ ∑ i : Fin (P.n + 1), η * alphaLengthSingleton a b α (P.pts i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg hη_pos.le (alphaLengthSingleton_nonneg hab.le hα _)
    have hcell : (∑ j : Fin P.n, P.cellVal (fun _ ↦ η) j * alen j) = ∑ j : Fin P.n, η * alen j :=
      rfl
    linarith
  have hgood_bound : ∑ j ∈ Jgood, osc j * alen j < ε / 2 := calc
    ∑ j ∈ Jgood, osc j * alen j ≤ ∑ j ∈ Jgood, η * alen j :=
      Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hj).2 (halen_nn j)
    _ ≤ ∑ j : Fin P.n, η * alen j :=
      Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg hη_pos.le (halen_nn j)
    _ < η * L := hsum_all_alen.trans_lt
      (mul_lt_mul_of_pos_left (by dsimp only [L]; linarith) hη_pos)
    _ = ε / 2 := by dsimp only [η]; field_simp
  refine ⟨P, ?_⟩
  rw [rdsStepIntegral_eq_with hbv
      ((isStepOnPartition_bestFitUpper P f).sub (isStepOnPartition_bestFitLower P f)),
    rdsStepIntegralWith_def]
  have hsing_zero : (∑ i : Fin (P.n + 1), (bestFitUpper P f - bestFitLower P f) (P.pts i) *
      alphaLengthSingleton a b α (P.pts i)) = 0 := Finset.sum_eq_zero fun i _ ↦ by simp
  have hcells_eq : (∑ j : Fin P.n, P.cellVal (bestFitUpper P f - bestFitLower P f) j * alen j) =
      (∑ j ∈ Jgood, osc j * alen j) + (∑ j ∈ Jbad, osc j * alen j) := by
    have hcongr : (∑ j : Fin P.n, P.cellVal (bestFitUpper P f - bestFitLower P f) j * alen j) =
        ∑ j : Fin P.n, osc j * alen j := Finset.sum_congr rfl fun j _ ↦ by
      have hm := P.cellMid_mem_openCell j
      simp only [IntervalPartition.cellVal_apply, Pi.sub_apply,
        bestFitUpper_of_mem_openCell P f hm, bestFitLower_of_mem_openCell P f hm, osc]
    rw [hcongr, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin P.n ↦ osc j ≤ η)]
  change (∑ i : Fin (P.n + 1), (bestFitUpper P f - bestFitLower P f) (P.pts i) *
      alphaLengthSingleton a b α (P.pts i)) +
      (∑ j : Fin P.n, P.cellVal (bestFitUpper P f - bestFitLower P f) j * alen j) < ε
  rw [hsing_zero, zero_add, hcells_eq]; linarith

/-- Continuous monotone RDS-Lebesgue integrability criterion: when `a < b`, `α` is monotone and
continuous on `[a, b]`, and `f` is bounded on `[a, b]`, `f` is `RDS_α`-integrable on `[a, b]` if
and only if the discontinuity set of `f` within `[a, b]` has `α`-measure zero. -/
theorem rdsIntegrableOn_iff_hasAlphaMeasureZero_of_continuousOn {a b : ℝ} (hab : a < b)
    {f α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b)) (hcont : ContinuousOn α (Set.Icc a b))
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    RDSIntegrableOn f α a b ↔ HasAlphaMeasureZero a b α (discontSet a b f) :=
  ⟨fun h ↦ h.hasAlphaMeasureZero_of_continuousOn hα hcont,
    rdsIntegrableOn_of_hasAlphaMeasureZero hab hα hf⟩


end Papers.arxiv_2405_18341
