module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Barski, Rafał Łochowski, "Affine
   term structure models driven by independent L\'evy processes", arXiv:2402.07503,
   https://arxiv.org/abs/2402.07503. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2402_07503.LevyProjection

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Generator Regularity, Proposition 5.1, and CBI-SDE Generator Equivalence

This module formalizes in Lean with standard Lean axioms the analytical core underlying
Appendix Section 5.1 and Proposition 2.1(A)–(B) of Barski–Łochowski (`arXiv:2402.07503v1`):

- Generator regularity, boundedness on compactly supported $C^2$ functions (`atsCompactC2`),
  and time-average martingale-problem convergence (`tendsto_martingale_timeAverage`).
- `jumps_nonneg_of_isAutonomousLevyMartingaleSDESolution`: Proposition 5.1 (nonnegative solutions
  imply $\nu(\{y : x + \langle G(x), y \rangle < 0\}) = 0$ and $\nu_{G(x)}((-\infty, -x)) = 0$).
- `HasCBILevySDECoefficients.toCBIParams`, generator agreement with `sdeGenerator` on
  `atsTestDomain`, uniqueness (`toCBIParams_eq_of_cbiGenerator_eq`), `affineSDEFormulaGenerator`
  equivalence with `cbiGenerator`, and positive-half-line measure restriction helpers
  (`restrict_Ioi_idem`, `restrict_Ioi_eq_self_of_Iic_zero`).

## Source correspondence

Corresponds to `CIR_independent_new12022024.tex`
(`arXiv:2402.07503v1`, lines `357–420`, `1680–1838`).
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open ProbabilityTheory (CBIParams IsContDiffTwoBounded IsLevyMeasure IsMartingaleProblemSolution
  IsNonnegCadlagMarkovFamily atsCompactC2 atsExpHull atsTestDomain cbiGenerator cbiGenerator_def
  contDiff_expNegTest contDiff_two_of_mem_atsTestDomain deriv_expNegTest expNegTest expNegTest_apply
  isContDiffTwoBounded_of_mem_atsCompactC2 isSpectrallyPositiveLevyMeasure_iff_Ioi)
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2402_07503

/-! ### 1. Generator Regularity, Time-Average Convergence, and Proposition 5.1 -/

theorem eq_zero_deriv_of_eventuallyEq {f : ℝ → ℝ} {u : ℝ} (hev : f =ᶠ[𝓝 u] fun _ ↦ 0) :
    f u = 0 ∧ deriv f u = 0 ∧ deriv (deriv f) u = 0 :=
  have hd : deriv f =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := hev.deriv.trans (by simp)
  ⟨hev.eq_of_nhds, hd.eq_of_nhds, hd.deriv_eq.trans (by simp)⟩

private lemma abs_taylor2_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {C₂ : ℝ}
    (h₂ : ∀ w : ℝ, |deriv (deriv f) w| ≤ C₂) (z u : ℝ) :
    |f (z + u) - f z - deriv f z * u| ≤ C₂ * u ^ 2 := by
  have hdf := (hf.of_le one_le_two).differentiable one_ne_zero
  have hddf := ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable one_ne_zero
  let h : ℝ → ℝ := fun r ↦ f (z + r) - f z - deriv f z * r
  have hh_d : ∀ r, HasDerivAt h (deriv f (z + r) - deriv f z) r := fun r ↦
    (((hdf (z + r)).hasDerivAt.comp r ((hasDerivAt_id' r).const_add z)).congr_deriv (by ring)
      |>.sub_const (f z)).sub (((hasDerivAt_id' r).const_mul (deriv f z)).congr_deriv (by ring))
  have hh_lip : ∀ r ∈ segment ℝ 0 u, ‖deriv h r‖ ≤ C₂ * |u| := fun r hr ↦ by
    rw [(hh_d r).deriv, Real.norm_eq_abs]; rw [segment_eq_image] at hr
    obtain ⟨t, ht, rfl⟩ := hr; simp only [smul_eq_mul, mul_zero, zero_add] at *
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le (s := segment ℝ z (z + t * u))
      (fun w _ ↦ hddf w) (fun w _ ↦ by simpa [Real.norm_eq_abs] using h₂ w)
      (convex_segment _ _) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    simp only [Real.norm_eq_abs, add_sub_cancel_left] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (by
      rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (abs_nonneg _) ht.2)
      ((abs_nonneg _).trans (h₂ 0)))
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := segment ℝ 0 u)
    (fun r _ ↦ (hh_d r).differentiableAt) hh_lip (convex_segment _ _)
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  simp only [h, add_zero, mul_zero, sub_zero, sub_self, Real.norm_eq_abs] at hmvt
  exact hmvt.trans_eq (by rw [mul_assoc, ← sq, sq_abs])

private lemma sdeGenerator_kernel_bound {d : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {C₀ C₁ C₂ : ℝ} (h₀ : ∀ w, |f w| ≤ C₀) (h₁ : ∀ w, |deriv f w| ≤ C₁)
    (h₂ : ∀ w, |deriv (deriv f) w| ≤ C₂) {z M : ℝ} {g : EuclideanSpace ℝ (Fin d)}
    (hg : ‖g‖ ≤ M) (y : EuclideanSpace ℝ (Fin d)) :
    ‖f (z + ⟪g, y⟫) - f z - deriv f z * ⟪g, y⟫‖ ≤ C₂ * M ^ 2 * min 1 (‖y‖ ^ 2) +
      (2 * C₀ + C₁ * M) * (({y : EuclideanSpace ℝ (Fin d) | 1 < ‖y‖}).indicator norm y) := by
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (h₀ 0)
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (h₁ 0)
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans (h₂ 0)
  have h_in : |⟪g, y⟫| ≤ M * ‖y‖ :=
    (abs_real_inner_le_norm g y).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg y))
  rw [Real.norm_eq_abs]
  by_cases hy : ‖y‖ ≤ 1
  · rw [min_eq_right (by nlinarith [norm_nonneg y] : ‖y‖ ^ 2 ≤ 1),
      indicator_of_notMem (not_lt.mpr hy), mul_zero, add_zero]
    exact (abs_taylor2_le hf h₂ z ⟪g, y⟫).trans ((mul_le_mul_of_nonneg_left
      (by nlinarith [sq_abs ⟪g, y⟫, abs_nonneg ⟪g, y⟫] : ⟪g, y⟫ ^ 2 ≤ (M * ‖y‖) ^ 2)
      hC₂).trans_eq (by ring))
  · rw [indicator_of_mem (not_le.mp hy)]
    have h3 : |deriv f z * ⟪g, y⟫| ≤ C₁ * M * ‖y‖ := by
      rw [abs_mul, mul_assoc]; exact mul_le_mul (h₁ z) h_in (abs_nonneg _) hC₁
    have hbd : |f (z + ⟪g, y⟫) - f z - deriv f z * ⟪g, y⟫| ≤ 2 * C₀ + C₁ * M * ‖y‖ := by
      linarith [abs_sub (f (z + ⟪g, y⟫) - f z) (deriv f z * ⟪g, y⟫),
        abs_sub (f (z + ⟪g, y⟫)) (f z), h₀ (z + ⟪g, y⟫), h₀ z]
    have hnn : 0 ≤ C₂ * M ^ 2 * min 1 (‖y‖ ^ 2) :=
      mul_nonneg (mul_nonneg hC₂ (sq_nonneg M)) (le_min zero_le_one (sq_nonneg _))
    nlinarith

theorem integrable_sdeGenerator_dom {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν) (A B : ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ A * min 1 (‖y‖ ^ 2) +
      B * (({y : EuclideanSpace ℝ (Fin d) | 1 < ‖y‖}).indicator norm y)) ν :=
  (hν.integrable_min_one_norm_sq.const_mul A).add
    (((integrable_indicator_iff (measurableSet_lt measurable_const measurable_norm)).mpr
      hmom).const_mul B)

private lemma continuous_sdeKernel {d : ℕ} {f : ℝ → ℝ} (hf : Continuous f) (z : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      f (z + ⟪g, y⟫) - f z - deriv f z * ⟪g, y⟫) :=
  ((hf.comp (continuous_const.add (continuous_const.inner continuous_id))).sub
    continuous_const).sub (continuous_const.mul (continuous_const.inner continuous_id))

theorem integrable_sdeGenerator_kernel {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    {f : ℝ → ℝ} (hf : IsContDiffTwoBounded f) (z : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      f (z + ⟪g, y⟫) - f z - deriv f z * ⟪g, y⟫) ν := by
  obtain ⟨C₀, h₀⟩ := hf.2.1; obtain ⟨C₁, h₁⟩ := hf.2.2.1; obtain ⟨C₂, h₂⟩ := hf.2.2.2
  exact (integrable_sdeGenerator_dom hν hmom (C₂ * ‖g‖ ^ 2) (2 * C₀ + C₁ * ‖g‖)).mono'
    (continuous_sdeKernel hf.continuous z g).aestronglyMeasurable
    (ae_of_all _ fun y ↦ sdeGenerator_kernel_bound hf.1 h₀ h₁ h₂ le_rfl y)

theorem continuous_sdeGenerator_of_mem_atsCompactC2 {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0)) {G : ℝ → EuclideanSpace ℝ (Fin d)}
    (hG_cont : ContinuousOn G (Ici 0)) {f : ℝ → ℝ} (hf : f ∈ atsCompactC2) :
    Continuous (sdeGenerator Q ν F G f) := by
  have hcb := isContDiffTwoBounded_of_mem_atsCompactC2 hf
  obtain ⟨C₀, h₀⟩ := hcb.2.1; obtain ⟨C₁, h₁⟩ := hcb.2.2.1; obtain ⟨C₂, h₂⟩ := hcb.2.2.2
  have hF_m := hF_cont.comp_continuous (continuous_id.max continuous_const) fun z ↦ le_max_right z 0
  have hG_m := hG_cont.comp_continuous (continuous_id.max continuous_const) fun z ↦ le_max_right z 0
  have hmv : Continuous (fun z : ℝ ↦
      (EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G (max z 0)))) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]; exact continuous_finsetSum _ fun j _ ↦
        continuous_const.mul ((PiLp.continuous_apply 2 _ j).comp hG_m))
  have h3 : Continuous (fun z : ℝ ↦
      ∫ y, (f (z + ⟪G (max z 0), y⟫) - f z - deriv f z * ⟪G (max z 0), y⟫) ∂ν) := by
    refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
    obtain ⟨Mr, hMr⟩ := (isCompact_Icc (a := z₀ - 1) (b := z₀ + 1)).exists_bound_of_continuousOn
      hG_m.continuousOn
    refine MeasureTheory.continuousAt_of_dominated
      (Eventually.of_forall fun z ↦ (continuous_sdeKernel hcb.continuous z _).aestronglyMeasurable)
      ?_ (integrable_sdeGenerator_dom hν hmom (C₂ * (max Mr 0) ^ 2) (2 * C₀ + C₁ * max Mr 0))
      (ae_of_all _ fun y ↦ (((hcb.continuous.comp (continuous_id.add
        (hG_m.inner continuous_const))).sub hcb.continuous).sub
        (hcb.continuous_deriv.mul (hG_m.inner continuous_const))).continuousAt)
    filter_upwards [Ioo_mem_nhds (by linarith : z₀ - 1 < z₀) (by linarith : z₀ < z₀ + 1)]
      with z hz
    exact ae_of_all _ fun y ↦ sdeGenerator_kernel_bound hcb.1 h₀ h₁ h₂
      ((hMr z ⟨hz.1.le, hz.2.le⟩).trans (le_max_left _ _)) y
  rw [funext (sdeGenerator_def Q ν F G f)]
  exact ((hF_m.mul hcb.continuous_deriv).add
    ((continuous_const.mul (hmv.inner hG_m)).mul hcb.continuous_deriv_deriv)).add h3

private lemma exists_bddAbove_tsupport {f : ℝ → ℝ} (hf : f ∈ atsCompactC2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, B ≤ u → f u = 0 ∧ deriv f u = 0 ∧ deriv (deriv f) u = 0 :=
  let ⟨B₀, hB₀⟩ := hf.2.bddAbove
  ⟨max B₀ 0 + 1, by positivity, fun _ hu ↦ eq_zero_deriv_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ by linarith [hB₀ hm, le_max_left B₀ 0])⟩

theorem sdeGenerator_eq_integral_of_deriv_zero {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (F : ℝ → ℝ) (G : ℝ → EuclideanSpace ℝ (Fin d)) {f : ℝ → ℝ} {z : ℝ} (hz : 0 ≤ z)
    (hf0 : f z = 0) (hf1 : deriv f z = 0) (hf2 : deriv (deriv f) z = 0) :
    sdeGenerator Q ν F G f z = ∫ y, f (z + ⟪G z, y⟫) ∂ν := by
  rw [sdeGenerator_of_nonneg Q ν F G f hz, hf1, hf2, mul_zero, mul_zero, zero_add, zero_add]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [hf0])

private lemma bdd_on_Ici_of_eq_zero_gt {g : ℝ → ℝ} (hg : Continuous g) {B : ℝ}
    (hgt : ∀ ⦃z : ℝ⦄, 0 ≤ z → B < z → g z = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ⦃z : ℝ⦄, 0 ≤ z → |g z| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z hz ↦ ?_⟩
  rcases le_or_gt z B with hzB | hzB
  · simpa [Real.norm_eq_abs] using (hM z ⟨hz, hzB⟩).trans (le_max_left M 0)
  · rw [hgt hz hzB, abs_zero]; exact le_max_right M 0

theorem sdeGenerator_bddBelow_of_nonneg {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0)) {G : ℝ → EuclideanSpace ℝ (Fin d)}
    (hG_cont : ContinuousOn G (Ici 0)) {f : ℝ → ℝ} (hf : f ∈ atsCompactC2)
    (hf_nn : ∀ u, 0 ≤ f u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃z : ℝ⦄, 0 ≤ z → -C ≤ sdeGenerator Q ν F G f z := by
  obtain ⟨B, _, hB⟩ := exists_bddAbove_tsupport hf
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).exists_bound_of_continuousOn
    (continuous_sdeGenerator_of_mem_atsCompactC2 Q hν hmom hF_cont hG_cont hf).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z hz ↦ ?_⟩
  rcases le_or_gt z B with hzB | hzB
  · have hm := hM z ⟨hz, hzB⟩; rw [Real.norm_eq_abs] at hm
    linarith [neg_abs_le (sdeGenerator Q ν F G f z), le_max_left M 0]
  · obtain ⟨h0, h1, h2⟩ := hB z hzB.le
    rw [sdeGenerator_eq_integral_of_deriv_zero Q ν F G hz h0 h1 h2]
    exact le_trans (by linarith [le_max_right M 0]) (integral_nonneg fun y ↦ hf_nn _)

theorem sdeGenerator_bdd_on_Ici_of_no_neg_jumps {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0)) {G : ℝ → EuclideanSpace ℝ (Fin d)}
    (hG_cont : ContinuousOn G (Ici 0))
    (hno : ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν (G x) (Iio 0) = 0)
    {f : ℝ → ℝ} (hf : f ∈ atsCompactC2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ⦃z : ℝ⦄, 0 ≤ z → |sdeGenerator Q ν F G f z| ≤ M := by
  obtain ⟨B, _, hB⟩ := exists_bddAbove_tsupport hf
  refine bdd_on_Ici_of_eq_zero_gt (B := B)
    (continuous_sdeGenerator_of_mem_atsCompactC2 Q hν hmom hF_cont hG_cont hf) fun z hz hzB ↦ ?_
  obtain ⟨h0, h1, h2⟩ := hB z hzB.le
  rw [sdeGenerator_eq_integral_of_deriv_zero Q ν F G hz h0 h1 h2]
  have hae : ∀ᵐ y ∂ν, 0 ≤ ⟪G z, y⟫ := by
    rw [ae_iff]; simp only [not_le]
    exact (projectedJumpMeasure_apply_of_notMem_zero ν (G z) measurableSet_Iio
      (lt_irrefl 0)).symm.trans (hno hz)
  exact integral_eq_zero_of_ae (hae.mono fun y hy ↦ (hB (z + ⟪G z, y⟫) (by linarith)).1)

theorem continuous_cbiGenerator_of_mem_atsCompactC2 (params : CBIParams)
    {f : ℝ → ℝ} (hf : f ∈ atsCompactC2) : Continuous (cbiGenerator params f) := by
  have hcb := isContDiffTwoBounded_of_mem_atsCompactC2 hf
  obtain ⟨C₀, h₀⟩ := hcb.2.1; obtain ⟨C₁, h₁⟩ := hcb.2.2.1; obtain ⟨C₂, h₂⟩ := hcb.2.2.2
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (h₀ 0)
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (h₁ 0)
  have hdf := (hcb.1.of_le one_le_two).differentiable one_ne_zero
  have himm : Continuous (fun z : ℝ ↦
      ∫ y in Ioi (0 : ℝ), (f (z + y) - f z) ∂params.immMeasure) := by
    refine MeasureTheory.continuous_of_dominated (bound := fun y ↦ max C₁ (2 * C₀) * min 1 y)
      (fun _ ↦ ((hcb.continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const).aestronglyMeasurable) (fun z ↦ ?_)
      (params.integrableOn_imm_min.const_mul _)
      (ae_of_all _ fun y ↦ (hcb.continuous.comp (continuous_id.add continuous_const)).sub
        hcb.continuous)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [Real.norm_eq_abs]; rcases le_total y 1 with hy1 | hy1
    · rw [min_eq_right hy1]
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc z (z + y))
        (fun w _ ↦ hdf w) (fun w _ ↦ by simpa [Real.norm_eq_abs] using h₁ w) (convex_Icc _ _)
        (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
      simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hy] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy.le)
    · rw [min_eq_left hy1, mul_one]
      exact le_trans (by linarith [abs_sub (f (z + y)) (f z), h₀ (z + y), h₀ z]) (le_max_right _ _)
  have hbr : Continuous (fun z : ℝ ↦
      ∫ y in Ioi (0 : ℝ), (f (z + y) - f z - deriv f z * min 1 y) ∂params.branchMeasure) := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun y ↦ (C₂ + C₁ + 2 * C₀) * min 1 (y ^ 2))
      (fun _ ↦ (((hcb.continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const).sub (continuous_const.mul
          (continuous_const.min continuous_id))).aestronglyMeasurable) (fun z ↦ ?_)
      (params.integrableOn_branch_min.const_mul _)
      (ae_of_all _ fun y ↦ ((hcb.continuous.comp (continuous_id.add continuous_const)).sub
        hcb.continuous).sub (hcb.continuous_deriv.mul continuous_const))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [Real.norm_eq_abs]; rcases le_total y 1 with hy1 | hy1
    · rw [min_eq_right hy1, min_eq_right (by nlinarith : y ^ 2 ≤ 1)]
      nlinarith [abs_taylor2_le hcb.1 h₂ z y, sq_nonneg y, hC₀, hC₁]
    · rw [min_eq_left hy1, min_eq_left (by nlinarith : 1 ≤ y ^ 2), mul_one, mul_one]
      nlinarith [abs_sub (f (z + y)) (f z), h₀ (z + y), h₀ z,
        abs_sub (f (z + y) - f z) (deriv f z), h₁ z, (abs_nonneg _).trans (h₂ 0)]
  rw [funext (cbiGenerator_def params f)]
  exact ((((continuous_const.mul continuous_id).mul hcb.continuous_deriv_deriv).add
    (((continuous_const.mul continuous_id).add continuous_const).mul
      hcb.continuous_deriv)).add himm).add (continuous_id.mul hbr)

theorem cbiGenerator_eq_zero_of_ge (params : CBIParams) {f : ℝ → ℝ} {z : ℝ}
    (h0 : f z = 0) (h1 : deriv f z = 0) (h2 : deriv (deriv f) z = 0)
    (hgt : ∀ y : ℝ, 0 < y → f (z + y) = 0) : cbiGenerator params f z = 0 := by
  rw [cbiGenerator_def,
    setIntegral_eq_zero_of_forall_eq_zero (fun y hy ↦ by rw [hgt y hy, h0, sub_self]),
    setIntegral_eq_zero_of_forall_eq_zero (fun y hy ↦ by
      rw [hgt y hy, h0, h1, sub_self, zero_mul, sub_zero]), h1, h2]; simp

theorem cbiGenerator_bdd_on_Ici (params : CBIParams) {f : ℝ → ℝ} (hf : f ∈ atsCompactC2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ⦃z : ℝ⦄, 0 ≤ z → |cbiGenerator params f z| ≤ M :=
  let ⟨B, _, hB⟩ := exists_bddAbove_tsupport hf
  bdd_on_Ici_of_eq_zero_gt (B := B) (continuous_cbiGenerator_of_mem_atsCompactC2 params hf)
    fun z _ hzB ↦ let ⟨h0, h1, h2⟩ := hB z hzB.le
      cbiGenerator_eq_zero_of_ge params h0 h1 h2 fun y hy ↦ (hB (z + y) (by linarith)).1

theorem tendsto_process_nhdsGT_init {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R) {x : ℝ} {ω : Ω}
    (hω_nn : ∀ t : ℝ≥0, 0 ≤ R t ω) (hω_init : R 0 ω = x) :
    Tendsto (fun s : ℝ ↦ R s.toNNReal ω) (𝓝[>] 0) (𝓝[Ici 0] x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_of_mem self_mem_nhdsWithin fun s _ ↦ hω_nn _⟩
  have h1 : Tendsto (fun t : ℝ≥0 ↦ R t ω) (𝓝[>] 0) (𝓝 x) := by
    have hrc := (hM.isCadlag ω).isRightContinuous 0; rwa [ContinuousWithinAt, hω_init] at hrc
  exact h1.comp (tendsto_nhdsWithin_iff.mpr ⟨by simpa using
    (continuous_real_toNNReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
    eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ Real.toNNReal_pos.mpr hs⟩)

theorem tendsto_timeAverage_nhdsGT_zero {h : ℝ → ℝ} {L : ℝ}
    (htend : Tendsto h (𝓝[>] 0) (𝓝 L)) (hint : IntervalIntegrable h volume 0 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ∫ s in (0 : ℝ)..(1 / ((n : ℝ) + 1)), h s)
      atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
    (htend.eventually (Metric.ball_mem_nhds L (half_pos hε)))
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (lt_min hδ_pos one_pos))] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ht_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos one_pos hn_pos
  have hint_n := hint.mono_set (uIcc_subset_uIcc_left (by
    rw [uIcc_of_le zero_le_one]; exact ⟨ht_pos.le, (hn.trans_le (min_le_right _ _)).le⟩))
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := 1 / ((n : ℝ) + 1)) (f := fun s ↦ h s - L) (C := ε / 2) fun s hs ↦ by
      rw [uIoc_of_le ht_pos.le] at hs
      have hlt := hδ ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
        exact hs.2.trans_lt (hn.trans_le (min_le_left _ _)), hs.1⟩
      change dist (h s) L < ε / 2 at hlt
      rw [Real.dist_eq, ← Real.norm_eq_abs] at hlt
      exact hlt.le
  simp only [Real.norm_eq_abs, sub_zero, abs_of_pos ht_pos] at hbd
  rw [Real.dist_eq, show ((n : ℝ) + 1) * (∫ s in (0 : ℝ)..(1 / ((n : ℝ) + 1)), h s) - L =
      ((n : ℝ) + 1) * ∫ s in (0 : ℝ)..(1 / ((n : ℝ) + 1)), h s - L by
    rw [intervalIntegral.integral_sub hint_n intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [hn_pos.ne'],
    abs_mul, abs_of_pos hn_pos]
  calc ((n : ℝ) + 1) * |∫ s in (0 : ℝ)..(1 / ((n : ℝ) + 1)), h s - L|
      ≤ ((n : ℝ) + 1) * ((ε / 2) * (1 / ((n : ℝ) + 1))) := mul_le_mul_of_nonneg_left hbd hn_pos.le
    _ = ε / 2 := by field_simp [hn_pos.ne']
    _ < ε := half_lt_self hε

theorem tendsto_martingale_timeAverage {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R) (L : (ℝ → ℝ) → ℝ → ℝ) {𝒟 : Set (ℝ → ℝ)} {f : ℝ → ℝ}
    (hf : f ∈ 𝒟) (hL_cont : ContinuousOn (L f) (Ici 0))
    (hL_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ ⦃z : ℝ⦄, 0 ≤ z → |L f z| ≤ M) {x : ℝ} (hx : 0 ≤ x)
    (hmp : IsMartingaleProblemSolution L 𝒟 ℱ R (P x))
    (hint_f : ∀ t : ℝ≥0, Integrable (fun ω ↦ f (R t ω)) (P x)) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) *
      ((∫ ω, f (R (1 / ((n : ℝ≥0) + 1)) ω) ∂(P x)) - ∫ ω, f (R 0 ω) ∂(P x)))
      atTop (𝓝 (L f x)) := by
  let _ : IsProbabilityMeasure (P x) := hM.isProbabilityMeasure hx
  obtain ⟨M, _, hM_bd⟩ := hL_bdd; let tn : ℕ → ℝ≥0 := fun n ↦ 1 / ((n : ℝ≥0) + 1)
  have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun n ↦ ((hmp.integrable_intervalIntegral hf (hint_f (tn n)) (hint_f 0)).const_mul
      ((n : ℝ) + 1)).aestronglyMeasurable) (integrable_const M) (fun n ↦ by
      filter_upwards [hM.ae_nonneg hx] with ω hω
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
        (b := (tn n : ℝ)) (f := fun s ↦ L f (R s.toNNReal ω)) (C := M)
        (fun s _ ↦ by rw [Real.norm_eq_abs]; exact hM_bd (hω s.toNNReal))
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (tn n).coe_nonneg] at hbd
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have hmul : ((n : ℝ) + 1) * (M * (tn n : ℝ)) = M := by
        simp only [tn, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast]
        field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
      exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq hmul)
    (by
      filter_upwards [hM.ae_nonneg hx, hM.ae_init hx, hmp.intervalIntegrable hf 1] with
        ω hω_nn hω_init hω_int
      exact (tendsto_timeAverage_nhdsGT_zero
        ((hL_cont x hx).tendsto.comp (tendsto_process_nhdsGT_init hM hω_nn hω_init)) hω_int).congr
        fun n ↦ by simp [tn, one_div])
  rw [integral_const, probReal_univ, one_smul] at hlim
  exact hlim.congr fun n ↦ by
    rw [hmp.integral_comp_sub_eq hf (hint_f (tn n)) (hint_f 0), ← integral_const_mul]

theorem exists_bump_of_measure_lt_pos {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν) {x r : ℝ} (hr : r ≤ x)
    (g : EuclideanSpace ℝ (Fin d))
    (hpos : ν {y : EuclideanSpace ℝ (Fin d) | x + ⟪g, y⟫ < r} ≠ 0) :
    ∃ (n : ℕ) (φ : ContDiffBump (r - ((n : ℝ) + 1))),
      (∀ v : ℝ, r ≤ v → φ v = 0 ∧ deriv φ v = 0 ∧ deriv (deriv φ) v = 0) ∧
      0 < ∫ y, φ (x + ⟪g, y⟫) ∂ν := by
  let c (n : ℕ) : ℝ := r - ((n : ℝ) + 1)
  let rIn (n : ℕ) : ℝ := (n : ℝ) + 1 - 1 / ((n : ℝ) + 2)
  let rOut (n : ℕ) : ℝ := (n : ℝ) + 1 - 1 / (2 * ((n : ℝ) + 2))
  have hrIn_pos : ∀ n : ℕ, 0 < rIn n := fun n ↦ by
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
    dsimp [rIn]; linarith [n.cast_nonneg (α := ℝ)]
  have hrIn_lt : ∀ n : ℕ, rIn n < rOut n := fun n ↦ by
    have : 1 / (2 * ((n : ℝ) + 2)) < 1 / ((n : ℝ) + 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])
    dsimp [rIn, rOut]; linarith
  have hcover : {y : EuclideanSpace ℝ (Fin d) | x + ⟪g, y⟫ < r} ⊆
      ⋃ n : ℕ, {y : EuclideanSpace ℝ (Fin d) | x + ⟪g, y⟫ ∈ Metric.closedBall (c n) (rIn n)} := by
    intro y (hy : x + ⟪g, y⟫ < r)
    obtain ⟨n₁, hn₁⟩ := exists_nat_ge (r - (x + ⟪g, y⟫))
    obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
    refine mem_iUnion.mpr ⟨max n₁ n₂, ?_⟩
    rw [mem_ofPred_eq, Metric.mem_closedBall, Real.dist_eq, abs_le]
    have hk1 : (n₁ : ℝ) ≤ max n₁ n₂ := by exact_mod_cast le_max_left n₁ n₂
    have hk2 : (n₂ : ℝ) ≤ max n₁ n₂ := by exact_mod_cast le_max_right n₁ n₂
    have h2 : 1 / (((max n₁ n₂ : ℕ) : ℝ) + 2) < r - (x + ⟪g, y⟫) :=
      (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hn₂
    dsimp [c, rIn]; constructor <;> linarith [(max n₁ n₂).cast_nonneg (α := ℝ)]
  obtain ⟨n, hn_ne⟩ : ∃ n : ℕ,
      ν {y : EuclideanSpace ℝ (Fin d) | x + ⟪g, y⟫ ∈ Metric.closedBall (c n) (rIn n)} ≠ 0 := by
    by_contra hall; push Not at hall
    exact hpos (measure_mono_null hcover (measure_iUnion_null hall))
  let φ : ContDiffBump (c n) := ⟨rIn n, rOut n, hrIn_pos n, hrIn_lt n⟩
  have hφ_zero : ∀ v : ℝ, r - 1 / (2 * ((n : ℝ) + 2)) ≤ v → φ v = 0 := fun v hv ↦ by
    apply φ.zero_of_le_dist; rw [Real.dist_eq]
    exact (show rOut n ≤ v - c n by dsimp [c, rOut] at hv ⊢; linarith).trans (le_abs_self _)
  have hφ_deriv : ∀ v : ℝ, r ≤ v → φ v = 0 ∧ deriv φ v = 0 ∧ deriv (deriv φ) v = 0 :=
    fun v hv ↦ eq_zero_deriv_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds (by
      linarith [(by positivity : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 2)))])) fun w hw ↦ hφ_zero w hw.le)
  let ε : ℝ := (1 / (2 * ((n : ℝ) + 2))) / (‖g‖ + 1)
  have hε_pos : 0 < ε := by positivity
  have hsupp : Function.support (fun y : EuclideanSpace ℝ (Fin d) ↦ φ (x + ⟪g, y⟫)) ⊆
      {y : EuclideanSpace ℝ (Fin d) | ε ≤ ‖y‖} := fun y hy ↦ by
    by_contra hlt
    have hmul : ‖g‖ * ‖y‖ < 1 / (2 * ((n : ℝ) + 2)) := calc
      ‖g‖ * ‖y‖ ≤ ‖g‖ * ε := mul_le_mul_of_nonneg_left (not_le.mp hlt).le (norm_nonneg _)
      _ < (‖g‖ + 1) * ε := by nlinarith
      _ = 1 / (2 * ((n : ℝ) + 2)) := by dsimp [ε]; field_simp [(by positivity : ‖g‖ + 1 ≠ 0)]
    exact hy (hφ_zero _ (by linarith [neg_abs_le ⟪g, y⟫, abs_real_inner_le_norm g y]))
  have _ := hν.isFiniteMeasure_restrict_norm_ge hε_pos
  have hm : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ε ≤ ‖y‖} :=
    measurableSet_le measurable_const measurable_norm
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ φ (x + ⟪g, y⟫)) ν := by
    refine ((integrable_indicator_iff (f := fun _ ↦ (1 : ℝ)) hm).mpr
      (integrable_const (1 : ℝ))).mono' ((φ.continuous.comp (continuous_const.add
        (continuous_const.inner continuous_id))).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg φ.nonneg]
    by_cases hy : y ∈ {y : EuclideanSpace ℝ (Fin d) | ε ≤ ‖y‖}
    · rw [indicator_of_mem hy]; exact φ.le_one
    · rw [indicator_of_notMem hy, notMem_support.mp fun hm' ↦ hy (hsupp hm')]
  let A : Set (EuclideanSpace ℝ (Fin d)) :=
    {y : EuclideanSpace ℝ (Fin d) | x + ⟪g, y⟫ ∈ Metric.closedBall (c n) (rIn n)}
  have hA_pos : 0 < (ν A).toReal := ENNReal.toReal_pos hn_ne ((measure_mono fun y hy ↦ hsupp (by
    change φ (x + ⟪g, y⟫) ≠ 0; rw [φ.one_of_mem_closedBall hy]; exact one_ne_zero)).trans_lt
    (hν.measure_norm_ge_lt_top hε_pos)).ne
  have hA_int : (ν A).toReal ≤ ∫ y, φ (x + ⟪g, y⟫) ∂ν := calc
    (ν A).toReal = ∫ _ in A, (1 : ℝ) ∂ν := by simp [measureReal_def]
    _ = ∫ y in A, φ (x + ⟪g, y⟫) ∂ν := setIntegral_congr_fun (measurableSet_closedBall.preimage
        (measurable_const.add (continuous_const.inner continuous_id).measurable))
        fun y hy ↦ (φ.one_of_mem_closedBall hy).symm
    _ ≤ ∫ y, φ (x + ⟪g, y⟫) ∂ν := setIntegral_le_integral hint (ae_of_all _ fun _ ↦ φ.nonneg)
  exact ⟨n, φ, hφ_deriv, hA_pos.trans_le hA_int⟩

theorem integrable_comp_of_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R) {x : ℝ} (hx : 0 ≤ x)
    {f : ℝ → ℝ} (hfc : Continuous f) {C₀ : ℝ} (hC₀ : ∀ w, |f w| ≤ C₀) (t : ℝ≥0) :
    Integrable (fun ω ↦ f (R t ω)) (P x) :=
  have _ := hM.isProbabilityMeasure hx
  Integrable.of_bound (hfc.comp_stronglyMeasurable
    ((hM.stronglyAdapted t).mono (ℱ.le t))).aestronglyMeasurable (max C₀ 0)
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact (hC₀ _).trans (le_max_left _ _))

/-- **Proposition 5.1 (`\label{prop o skokach z dodatniosci rozwiazania}`):**
If `R` is a nonnegative càdlàg Markov solution to the autonomous Lévy-martingale SDE with
continuous diffusion profile `G` on `[0, ∞)`, then for every `x ≥ 0`,
`ν {y | x + ⟪G x, y⟫ < 0} = 0` and `projectedJumpMeasure ν (G x) (Iio (-x)) = 0`. -/
theorem jumps_nonneg_of_isAutonomousLevyMartingaleSDESolution {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ} (hν : IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    (hG_cont : ContinuousOn G (Ici 0))
    (hsol : IsAutonomousLevyMartingaleSDESolution Q ν F G ℱ P R) :
    (∀ ⦃x : ℝ⦄, 0 ≤ x → ν {y : EuclideanSpace ℝ (Fin d) | x + ⟪G x, y⟫ < 0} = 0) ∧
      (∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν (G x) (Iio (-x)) = 0) := by
  have hfirst : ∀ ⦃x : ℝ⦄, 0 ≤ x → ν {y : EuclideanSpace ℝ (Fin d) | x + ⟪G x, y⟫ < 0} = 0 := by
    intro x hx; by_contra hpos
    obtain ⟨n, φ, hφ_deriv, hφ_pos⟩ := exists_bump_of_measure_lt_pos hν hx (G x) hpos
    have hφ_mem : (φ : ℝ → ℝ) ∈ atsCompactC2 :=
      ⟨(φ.contDiff : ContDiff ℝ 2 (φ : ℝ → ℝ)), φ.hasCompactSupport⟩
    have hgen_eq : ∀ ⦃z : ℝ⦄, 0 ≤ z → sdeGenerator Q ν F G φ z = ∫ y, φ (z + ⟪G z, y⟫) ∂ν :=
      fun z hz ↦ sdeGenerator_eq_integral_of_deriv_zero Q ν F G hz (hφ_deriv z hz).1
        (hφ_deriv z hz).2.1 (hφ_deriv z hz).2.2
    have hgen_cont : ContinuousOn (sdeGenerator Q ν F G φ) (Ici 0) :=
      (continuous_sdeGenerator_of_mem_atsCompactC2 Q hν hmom (F := fun _ ↦ 0)
        continuousOn_const hG_cont hφ_mem).continuousOn.congr fun z hz ↦ by
          have h0 := hφ_deriv z hz
          rw [sdeGenerator_eq_integral_of_deriv_zero Q ν F G hz h0.1 h0.2.1 h0.2.2,
            sdeGenerator_eq_integral_of_deriv_zero Q ν (fun _ ↦ 0) G hz h0.1 h0.2.1 h0.2.2]
    have _ := hsol.markov.isProbabilityMeasure hx; have hmp := hsol.martingaleProblem_compactC2 hx
    have hint_φ := integrable_comp_of_bounded hsol.markov hx φ.continuous fun w ↦ by
      rw [abs_of_nonneg φ.nonneg]; exact φ.le_one
    have hd := hmp.integral_comp_sub_eq hφ_mem (hint_φ 1) (hint_φ 0)
    have h0_at : ∀ t : ℝ≥0, ∫ ω, φ (R t ω) ∂(P x) = 0 := fun t ↦ integral_eq_zero_of_ae <|
      (hsol.markov.ae_nonneg hx).mono fun ω hω ↦ (hφ_deriv _ (hω t)).1
    rw [h0_at 1, h0_at 0, sub_self] at hd
    have hI_ae := (integral_eq_zero_iff_of_nonneg_ae
      ((hsol.markov.ae_nonneg hx).mono fun ω hω ↦ intervalIntegral.integral_nonneg zero_le_one
        fun s _ ↦ by rw [hgen_eq (hω s.toNNReal)]; exact integral_nonneg fun _ ↦ φ.nonneg)
      (hmp.integrable_intervalIntegral hφ_mem (hint_φ 1) (hint_φ 0))).mp hd.symm
    obtain ⟨ω, hω_nn, hω_init, hω_int, hω_zero⟩ := ((hsol.markov.ae_nonneg hx).and
      ((hsol.markov.ae_init hx).and ((hmp.intervalIntegrable hφ_mem 1).and hI_ae))).exists
    simp only [NNReal.coe_one] at hω_int; dsimp only [Pi.zero_apply] at hω_zero
    have hgen_x : 0 < sdeGenerator Q ν F G φ x := by rwa [hgen_eq hx]
    obtain ⟨δ', hδ'_pos, hδ'_mem⟩ := Metric.mem_nhdsWithin_iff.mp
      (((hgen_cont x hx).tendsto.comp (tendsto_process_nhdsGT_init hsol.markov hω_nn
        hω_init)).eventually (lt_mem_nhds (half_lt_self hgen_x)))
    let t₀ : ℝ := min 1 (δ' / 2); have ht₀_pos : 0 < t₀ := lt_min one_pos (half_pos hδ'_pos)
    have hi1 := hω_int.mono_set (uIcc_subset_uIcc_left (by
      rw [uIcc_of_le zero_le_one]; exact ⟨ht₀_pos.le, min_le_left _ _⟩))
    have hi2 := hω_int.mono_set (uIcc_subset_uIcc_right (by
      rw [uIcc_of_le zero_le_one]; exact ⟨ht₀_pos.le, min_le_left _ _⟩))
    have h1 := intervalIntegral.integral_mono_on ht₀_pos.le
      (show IntervalIntegrable (fun _ ↦ sdeGenerator Q ν F G φ x / 2) volume 0 t₀ from
        intervalIntegrable_const) hi1 fun s hs ↦ by
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · simp only [Real.toNNReal_zero, hω_init]; linarith
      · exact (hδ'_mem ⟨by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
          exact hs.2.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ'_pos)),
          hs_pos⟩).le
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    have h2 : 0 ≤ ∫ s in t₀..1, sdeGenerator Q ν F G φ (R s.toNNReal ω) :=
      intervalIntegral.integral_nonneg (min_le_left _ _) fun s _ ↦ by
        rw [hgen_eq (hω_nn s.toNNReal)]; exact integral_nonneg fun _ ↦ φ.nonneg
    have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    linarith [mul_pos ht₀_pos (half_pos hgen_x)]
  refine ⟨hfirst, fun x hx ↦ ?_⟩
  rw [projectedJumpMeasure_apply_of_notMem_zero ν (G x) measurableSet_Iio
    (not_lt.mpr (neg_nonpos.mpr hx))]
  simpa [Set.mem_Iio, add_comm, ← lt_neg_iff_add_neg'] using hfirst hx

/-! ### 2. `HasCBILevySDECoefficients.toCBIParams` and Generator Equivalence -/

/-- Canonical `CBIParams` associated to `HasCBILevySDECoefficients`:
$c$ as `diffCoeff`, $a - \int_{(1,\infty)}(v-1)\,\mu(\mathrm{d}v)$ as `linDrift`,
$b - \int_{(0,\infty)} v\,\nu_{G(0)}(\mathrm{d}v)$ as `immDrift`, $\nu_{G(0)}|_{(0,\infty)}$ as
`immMeasure`, and $\mu$ as `branchMeasure`. -/
def HasCBILevySDECoefficients.toCBIParams {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : HasCBILevySDECoefficients Q ν F G) : CBIParams :=
  let hc_ex := Classical.choose_spec h.generatingPair.exists_linear_triplet
  let μ := Classical.choose hc_ex; let hμ_spec := Classical.choose_spec hc_ex
  let ha_ex := Classical.choose_spec h.exists_affine_drift
  { diffCoeff := Classical.choose h.generatingPair.exists_linear_triplet
    diffCoeff_nonneg := hμ_spec.1
    linDrift := Classical.choose h.exists_affine_drift - ∫ v in Ioi 1, (v - 1) ∂μ
    immDrift := Classical.choose ha_ex - ∫ v in Ioi 0, v ∂(projectedJumpMeasure ν (G 0))
    immDrift_nonneg := sub_nonneg.mpr (Classical.choose_spec ha_ex).2
    immMeasure := (projectedJumpMeasure ν (G 0)).restrict (Ioi 0), branchMeasure := μ
    isSubordinator_imm := h.generatingPair.isSubordinator_boundary
    isSpectrallyPositive_branch :=
      (isPosMartingaleJumpMeasure_iff_spectrallyPositive_integrableOn_Ioi_one.mp hμ_spec.2.1).1 }

@[simp, grind =]
theorem HasCBILevySDECoefficients.toCBIParams_immMeasure {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : HasCBILevySDECoefficients Q ν F G) :
    h.toCBIParams.immMeasure = (projectedJumpMeasure ν (G 0)).restrict (Ioi 0) := by rfl

theorem HasCBILevySDECoefficients.toCBIParams_diffCoeff_mul {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : HasCBILevySDECoefficients Q ν F G) {x : ℝ} (hx : 0 ≤ x) :
    h.toCBIParams.diffCoeff * x =
      (1 / 2 : ℝ) * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G x)), G x⟫ :=
  ((Classical.choose_spec (Classical.choose_spec h.generatingPair.exists_linear_triplet)).2.2.1
    hx).symm

theorem HasCBILevySDECoefficients.toCBIParams_branchMeasure_add {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {F : ℝ → ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin d)} (h : HasCBILevySDECoefficients Q ν F G) {x : ℝ}
    (hx : 0 ≤ x) :
    (projectedJumpMeasure ν (G x)).restrict (Ioi 0) =
      h.toCBIParams.immMeasure + ENNReal.ofReal x • h.toCBIParams.branchMeasure :=
  (Classical.choose_spec (Classical.choose_spec h.generatingPair.exists_linear_triplet)).2.2.2 hx

theorem HasCBILevySDECoefficients.toCBIParams_isPosMartingaleJumpMeasure_branchMeasure {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {F : ℝ → ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin d)} (h : HasCBILevySDECoefficients Q ν F G) :
    IsPosMartingaleJumpMeasure h.toCBIParams.branchMeasure :=
  (Classical.choose_spec (Classical.choose_spec h.generatingPair.exists_linear_triplet)).2.1

theorem HasCBILevySDECoefficients.toCBIParams_drift_eq {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : HasCBILevySDECoefficients Q ν F G) {x : ℝ} (hx : 0 ≤ x) :
    (h.toCBIParams.linDrift + ∫ v in Ioi 1, (v - 1) ∂h.toCBIParams.branchMeasure) * x +
        (h.toCBIParams.immDrift + ∫ v in Ioi 0, v ∂(projectedJumpMeasure ν (G 0))) = F x := by
  let ha_ex := Classical.choose_spec h.exists_affine_drift
  rw [(Classical.choose_spec ha_ex).1 hx]
  change (Classical.choose h.exists_affine_drift - ∫ v in Ioi 1, (v - 1)
      ∂h.toCBIParams.branchMeasure + ∫ v in Ioi 1, (v - 1) ∂h.toCBIParams.branchMeasure) * x +
      (Classical.choose ha_ex - ∫ v in Ioi 0, v ∂(projectedJumpMeasure ν (G 0)) +
      ∫ v in Ioi 0, v ∂(projectedJumpMeasure ν (G 0))) =
    Classical.choose h.exists_affine_drift * x + Classical.choose ha_ex; ring

/-- Conservativeness of `h.toCBIParams` via integrability of large branching jumps on `(1, ∞)`. -/
theorem HasCBILevySDECoefficients.isConservative_toCBIParams {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {F : ℝ → ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin d)} (h : HasCBILevySDECoefficients Q ν F G) :
    h.toCBIParams.IsConservative :=
  CBIParams.isConservative_of_integrableOn_Ioi_one h.toCBIParams
    (isPosMartingaleJumpMeasure_iff_spectrallyPositive_integrableOn_Ioi_one.mp
      h.toCBIParams_isPosMartingaleJumpMeasure_branchMeasure).2

theorem restrict_Ioi_idem (ρ : Measure ℝ) :
    (ρ.restrict (Ioi 0)).restrict (Ioi 0) = ρ.restrict (Ioi 0) := by
  rw [Measure.restrict_restrict measurableSet_Ioi, inter_self]

theorem projectedJumpMeasure_Iio_zero_eq {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d)) :
    projectedJumpMeasure ν g (Iio 0) = ν {y : EuclideanSpace ℝ (Fin d) | ⟪g, y⟫ < 0} :=
  projectedJumpMeasure_apply_of_notMem_zero ν g measurableSet_Iio (lt_irrefl 0)

theorem restrict_Ioi_eq_self_of_Iic_zero {ρ : Measure ℝ} (h0 : ρ (Iic 0) = 0) :
    ρ.restrict (Ioi 0) = ρ := by
  ext s hs; rw [Measure.restrict_apply hs,
    show s ∩ Ioi (0 : ℝ) = s \ Iic 0 from by ext v; simp [not_le], measure_sdiff_null h0]

theorem restrict_Ioi_projectedJumpMeasure_eq_self {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d)}
    (hno : projectedJumpMeasure ν g (Iio 0) = 0) :
    (projectedJumpMeasure ν g).restrict (Ioi 0) = projectedJumpMeasure ν g :=
  restrict_Ioi_eq_self_of_Iic_zero (by
    rw [show Iic (0 : ℝ) = Iio 0 ∪ {0} from Iio_union_right.symm, measure_union
      (disjoint_singleton_right.mpr (lt_irrefl 0)) (MeasurableSet.singleton 0),
      hno, projectedJumpMeasure_singleton_zero, add_zero])

private lemma integral_projectedJumpMeasure_eq_add {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (G : ℝ → EuclideanSpace ℝ (Fin d))
    (hno : ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν (G x) (Iio 0) = 0) (m μ : Measure ℝ)
    (hdecomp : ∀ ⦃x : ℝ⦄, 0 ≤ x →
      (projectedJumpMeasure ν (G x)).restrict (Ioi 0) = m + ENNReal.ofReal x • μ)
    {x : ℝ} (hx : 0 ≤ x) {φ : ℝ → ℝ}
    (hφ_m : IntegrableOn φ (Ioi 0) m) (hφ_μ : IntegrableOn φ (Ioi 0) μ) :
    ∫ v, φ v ∂(projectedJumpMeasure ν (G x)) =
      (∫ v in Ioi 0, φ v ∂m) + x * ∫ v in Ioi 0, φ v ∂μ := by
  rw [IntegrableOn] at hφ_m hφ_μ
  have hres : projectedJumpMeasure ν (G x) = (m + ENNReal.ofReal x • μ).restrict (Ioi 0) := by
    rw [← restrict_Ioi_projectedJumpMeasure_eq_self (hno hx), ← hdecomp hx, restrict_Ioi_idem]
  rw [hres, Measure.restrict_add, Measure.restrict_smul, integral_add_measure hφ_m
      (hφ_μ.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    ENNReal.toReal_ofReal hx, smul_eq_mul]

private lemma exp_neg_sub_one_add_le_min {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) - 1 + t ≤ min (t ^ 2) t := by
  refine le_min ?_ (by linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)])
  have hmul : Real.exp (-t) * (1 + t) ≤ (1 - t + t ^ 2) * (1 + t) := calc
    Real.exp (-t) * (1 + t) ≤ Real.exp (-t) * Real.exp t :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp t]) (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add]; simp
    _ ≤ (1 - t + t ^ 2) * (1 + t) := by nlinarith [pow_nonneg ht 3]
  linarith [le_of_mul_le_mul_right hmul (by linarith : 0 < 1 + t)]

private lemma integrable_sdeGenerator_expNegTest {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    (G : ℝ → EuclideanSpace ℝ (Fin d))
    (hno : ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν (G x) (Iio 0) = 0)
    {x : ℝ} (hx : 0 ≤ x) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun y ↦ expNegTest lam (x + ⟪G x, y⟫) - expNegTest lam x -
      deriv (expNegTest lam) x * ⟪G x, y⟫) ν := by
  have hae : ∀ᵐ y ∂ν, 0 ≤ ⟪G x, y⟫ := by
    rw [ae_iff]; simp only [not_le]; rw [← projectedJumpMeasure_Iio_zero_eq]; exact hno hx
  have hc : Continuous (fun y ↦ expNegTest lam (x + ⟪G x, y⟫) - expNegTest lam x -
      deriv (expNegTest lam) x * ⟪G x, y⟫) := by
    have he := (contDiff_expNegTest lam (n := 2)).continuous; rw [deriv_expNegTest]
    exact ((he.comp (continuous_const.add (continuous_const.inner continuous_id))).sub
      continuous_const).sub (continuous_const.mul (continuous_const.inner continuous_id))
  refine (integrable_sdeGenerator_dom hν hmom ((lam * ‖G x‖) ^ 2)
    (lam * ‖G x‖)).mono' hc.aestronglyMeasurable ?_
  filter_upwards [hae] with y hy
  rw [show expNegTest lam (x + ⟪G x, y⟫) - expNegTest lam x -
        deriv (expNegTest lam) x * ⟪G x, y⟫ =
      expNegTest lam x * (Real.exp (-(lam * ⟪G x, y⟫)) - 1 + lam * ⟪G x, y⟫) from by
      rw [deriv_expNegTest]; simp only [expNegTest_apply, mul_add, neg_mul, Real.exp_add]; ring,
    Real.norm_eq_abs, abs_mul]
  have hexp_le : |expNegTest lam x| ≤ 1 := by
    rw [expNegTest_apply, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith
  have ht_nn : 0 ≤ lam * ⟪G x, y⟫ := mul_nonneg hlam.le hy
  have hmul : lam * ⟪G x, y⟫ ≤ lam * ‖G x‖ * ‖y‖ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (real_inner_le_norm (G x) y) hlam.le
  have hstep : |expNegTest lam x| * |Real.exp (-(lam * ⟪G x, y⟫)) - 1 + lam * ⟪G x, y⟫| ≤
      min ((lam * ‖G x‖ * ‖y‖) ^ 2) (lam * ‖G x‖ * ‖y‖) :=
    (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)).trans (by
      rw [one_mul, abs_of_nonneg (by linarith [Real.add_one_le_exp (-(lam * ⟪G x, y⟫))])]
      exact (exp_neg_sub_one_add_le_min ht_nn).trans
        (min_le_min (pow_le_pow_left₀ ht_nn hmul 2) hmul))
  refine hstep.trans ?_; by_cases hy1 : ‖y‖ ≤ 1
  · rw [min_eq_right (by nlinarith [norm_nonneg y] : ‖y‖ ^ 2 ≤ 1),
      indicator_of_notMem (not_lt.mpr hy1), mul_zero, add_zero]
    exact (min_le_left _ _).trans_eq (by ring)
  · rw [indicator_of_mem (not_le.mp hy1)]; exact (min_le_right _ _).trans (by
      linarith [mul_nonneg (sq_nonneg (lam * ‖G x‖)) (le_min zero_le_one (sq_nonneg ‖y‖))])

private lemma integrable_atsExpHull_diff_kernel {α : Type*} [MeasurableSpace α]
    (D : Set ℝ) (μ : ℝ → Measure α) (ψ φ : ℝ → α → ℝ)
    (hlam : ∀ ⦃z : ℝ⦄, z ∈ D → ∀ ⦃lam : ℝ⦄, 0 < lam → Integrable (fun y ↦
      expNegTest lam (z + ψ z y) - expNegTest lam z - deriv (expNegTest lam) z * φ z y) (μ z))
    {f : ℝ → ℝ} (hf : f ∈ atsExpHull) {x : ℝ} (hx : x ∈ D) :
    Integrable (fun y ↦ f (x + ψ x y) - f x - deriv f x * φ x y) (μ x) := by
  refine (Submodule.span_induction (p := fun g _ ↦ ContDiff ℝ 2 g ∧ ∀ ⦃z : ℝ⦄, z ∈ D →
      Integrable (fun y ↦ g (z + ψ z y) - g z - deriv g z * φ z y) (μ z))
    ?_ ?_ ?_ ?_ hf).2 hx
  · rintro _ ⟨lam, hpos, rfl⟩; exact ⟨contDiff_expNegTest lam, fun _ hz ↦ hlam hz hpos⟩
  · exact ⟨contDiff_const, fun _ _ ↦ by
      simp [show deriv (0 : ℝ → ℝ) = 0 from funext fun _ ↦ deriv_const _ 0]⟩
  · rintro u v _ _ ⟨hu2, hu⟩ ⟨hv2, hv⟩; refine ⟨hu2.add hv2, fun z hz ↦ ?_⟩
    have hd1 := deriv_add ((hu2.of_le one_le_two).differentiable one_ne_zero z)
      ((hv2.of_le one_le_two).differentiable one_ne_zero z)
    rw [show (fun y ↦ (u + v) (z + ψ z y) - (u + v) z - deriv (u + v) z * φ z y) =
      (fun y ↦ u (z + ψ z y) - u z - deriv u z * φ z y) +
      (fun y ↦ v (z + ψ z y) - v z - deriv v z * φ z y) from
      funext fun y ↦ by simp only [Pi.add_apply, hd1]; ring]; exact (hu hz).add (hv hz)
  · rintro r u _ ⟨hu2, hu⟩; refine ⟨hu2.const_smul r, fun z hz ↦ ?_⟩
    have hd1 : deriv (r • u) z = r * deriv u z := by
      simpa [smul_eq_mul] using
        deriv_const_smul r ((hu2.of_le one_le_two).differentiable one_ne_zero z)
    rw [show (fun y ↦ (r • u) (z + ψ z y) - (r • u) z - deriv (r • u) z * φ z y) =
      fun y ↦ r * (u (z + ψ z y) - u z - deriv u z * φ z y) from
      funext fun y ↦ by simp only [Pi.smul_apply, smul_eq_mul, hd1]; ring]
    exact (hu hz).const_mul r

private lemma integrableOn_cbi_of_mem_atsTestDomain (params : CBIParams)
    {f : ℝ → ℝ} (hf : f ∈ atsTestDomain) (x : ℝ) :
    IntegrableOn (fun v : ℝ ↦ f (x + v) - f x) (Ioi 0) params.immMeasure ∧
      IntegrableOn (fun v : ℝ ↦ f (x + v) - f x - deriv f x * min 1 v)
        (Ioi 0) params.branchMeasure := by
  rcases hf with hexp | hc2
  · refine ⟨?_, ?_⟩
    · rw [IntegrableOn]; simpa using integrable_atsExpHull_diff_kernel univ
        (fun _ ↦ params.immMeasure.restrict (Ioi 0)) (fun _ v ↦ v) (fun _ _ ↦ 0)
        (fun z _ lam hlam ↦ by
          rw [Integrable, show (fun v ↦ expNegTest lam (z + v) - expNegTest lam z -
              deriv (expNegTest lam) z * 0) = fun v ↦
              -expNegTest lam z * (1 - Real.exp (-lam * v)) from by
            ext v; simp only [expNegTest_apply, mul_add, Real.exp_add]; ring]
          exact (params.integrableOn_one_sub_exp hlam.le).const_mul _) hexp (mem_univ x)
    · exact integrable_atsExpHull_diff_kernel univ
        (fun _ ↦ params.branchMeasure.restrict (Ioi 0)) (fun _ v ↦ v) (fun _ v ↦ min 1 v)
        (fun z _ lam hlam ↦ by
          rw [Integrable, show (fun v ↦ expNegTest lam (z + v) - expNegTest lam z -
              deriv (expNegTest lam) z * min 1 v) = fun v ↦
              -expNegTest lam z * (1 - Real.exp (-lam * v) - lam * min 1 v) from by
            ext v; rw [deriv_expNegTest]
            simp only [expNegTest_apply, mul_add, Real.exp_add]; ring]
          exact (params.integrableOn_branchingKernel hlam.le).const_mul _) hexp (mem_univ x)
  · have hcb := isContDiffTwoBounded_of_mem_atsCompactC2 hc2
    exact ⟨params.integrableOn_imm_diff_of_c2b hcb x,
      params.integrableOn_branch_diff_of_c2b hcb x⟩

private lemma integrable_sdeGenerator_atsTestDomain {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    (G : ℝ → EuclideanSpace ℝ (Fin d))
    (hno : ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν (G x) (Iio 0) = 0)
    {f : ℝ → ℝ} (hf : f ∈ atsTestDomain) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun y ↦ f (x + ⟪G x, y⟫) - f x - deriv f x * ⟪G x, y⟫) ν := by
  rcases hf with hexp | hc2
  · exact integrable_atsExpHull_diff_kernel (Ici 0) (fun _ ↦ ν) (fun z y ↦ ⟪G z, y⟫)
      (fun z y ↦ ⟪G z, y⟫)
      (fun _ hz _ hlam ↦ integrable_sdeGenerator_expNegTest hν hmom G hno hz hlam) hexp hx
  · exact integrable_sdeGenerator_kernel hν hmom
      (isContDiffTwoBounded_of_mem_atsCompactC2 hc2) x (G x)

theorem sdeGenerator_sub_cbiGenerator_of_add {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)}
    (hno : ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν (G x) (Iio 0) = 0)
    (hbnd : IntegrableOn (fun v : ℝ ↦ v) (Ioi 0) (projectedJumpMeasure ν (G 0)))
    (params : CBIParams)
    (himm : params.immMeasure = (projectedJumpMeasure ν (G 0)).restrict (Ioi 0))
    (hmom_μ : IntegrableOn (fun v : ℝ ↦ v) (Ioi 1) params.branchMeasure)
    (hbr : ∀ ⦃x : ℝ⦄, 0 ≤ x → (projectedJumpMeasure ν (G x)).restrict (Ioi 0) =
      params.immMeasure + ENNReal.ofReal x • params.branchMeasure)
    {f : ℝ → ℝ} (hf_cont : Continuous f) {x : ℝ} (hx : 0 ≤ x)
    (hint_ν : Integrable (fun y ↦ f (x + ⟪G x, y⟫) - f x - deriv f x * ⟪G x, y⟫) ν)
    (hint_m : IntegrableOn (fun v : ℝ ↦ f (x + v) - f x) (Ioi 0) params.immMeasure)
    (hint_μ : IntegrableOn (fun v : ℝ ↦ f (x + v) - f x - deriv f x * min 1 v)
      (Ioi 0) params.branchMeasure) :
    sdeGenerator Q ν F G f x - cbiGenerator params f x =
      (F x - ((params.linDrift + ∫ v in Ioi 1, (v - 1) ∂params.branchMeasure) * x +
        (params.immDrift + ∫ v in Ioi 0, v ∂(projectedJumpMeasure ν (G 0))))) * deriv f x +
      ((1 / 2 : ℝ) * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G x)), G x⟫ -
        params.diffCoeff * x) * deriv (deriv f) x := by
  have hint_imm_val : ∫ v in Ioi 0, v ∂params.immMeasure =
      ∫ v in Ioi 0, v ∂(projectedJumpMeasure ν (G 0)) := by rw [himm, restrict_Ioi_idem]
  have hint_id_m : IntegrableOn (fun v : ℝ ↦ v) (Ioi 0) params.immMeasure := by
    rw [himm, IntegrableOn, restrict_Ioi_idem]; exact hbnd
  obtain ⟨hsub_int, hsub_val⟩ := params.integrableOn_branch_sub_min hmom_μ
  let φ : ℝ → ℝ := fun v ↦ f (x + v) - f x - deriv f x * v
  have hφ_sub : φ = fun v ↦ (f (x + v) - f x - deriv f x * min 1 v) -
      deriv f x * (v - min 1 v) := funext fun v ↦ by dsimp [φ]; ring
  have hjump : ∫ y, φ ⟪G x, y⟫ ∂ν =
      (∫ v in Ioi 0, φ v ∂params.immMeasure) + x * ∫ v in Ioi 0, φ v ∂params.branchMeasure := by
    rw [integral_comp_inner_eq_projectedJumpMeasure (φ := φ)
      (((hf_cont.comp (continuous_const.add continuous_id)).sub continuous_const |>.sub
        (continuous_const.mul continuous_id)).measurable) (by dsimp [φ]; simp) hint_ν]
    exact integral_projectedJumpMeasure_eq_add ν G hno params.immMeasure params.branchMeasure
      hbr hx (hint_m.sub (hint_id_m.const_mul _)) (hφ_sub ▸ hint_μ.sub (hsub_int.const_mul _))
  have hbr_lin : ∫ v in Ioi 0, φ v ∂params.branchMeasure =
      (∫ v in Ioi 0, (f (x + v) - f x - deriv f x * min 1 v) ∂params.branchMeasure) -
        deriv f x * ∫ v in Ioi 1, (v - 1) ∂params.branchMeasure := by
    rw [hφ_sub, integral_sub hint_μ (hsub_int.const_mul _), integral_const_mul, hsub_val]
  have himm_lin : ∫ v in Ioi 0, φ v ∂params.immMeasure =
      (∫ v in Ioi 0, (f (x + v) - f x) ∂params.immMeasure) -
        deriv f x * ∫ v in Ioi 0, v ∂(projectedJumpMeasure ν (G 0)) := by
    rw [show φ = fun v ↦ (f (x + v) - f x) - deriv f x * v from rfl,
      integral_sub hint_m (hint_id_m.const_mul _), integral_const_mul, hint_imm_val]
  rw [sdeGenerator_of_nonneg Q ν F G f hx]
  change F x * deriv f x + ((1 / 2 : ℝ) *
      ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G x)), G x⟫) * deriv (deriv f) x +
    ∫ y, φ ⟪G x, y⟫ ∂ν - cbiGenerator params f x = _
  rw [hjump, hbr_lin, himm_lin, cbiGenerator_def]; ring

theorem cbiGenerator_eq_sdeGenerator_of_witness {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure ν)
    (hmom_ν : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    (hno : ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν (G x) (Iio 0) = 0)
    (hbnd : IntegrableOn (fun v : ℝ ↦ v) (Ioi 0) (projectedJumpMeasure ν (G 0)))
    (params : CBIParams)
    (himm : params.immMeasure = (projectedJumpMeasure ν (G 0)).restrict (Ioi 0))
    (hμ : IsPosMartingaleJumpMeasure params.branchMeasure)
    (hdiff : ∀ ⦃x : ℝ⦄, 0 ≤ x → params.diffCoeff * x =
      (1 / 2 : ℝ) * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G x)), G x⟫)
    (hbr : ∀ ⦃x : ℝ⦄, 0 ≤ x → (projectedJumpMeasure ν (G x)).restrict (Ioi 0) =
      params.immMeasure + ENNReal.ofReal x • params.branchMeasure)
    (hdrift : ∀ ⦃x : ℝ⦄, 0 ≤ x →
      (params.linDrift + ∫ v in Ioi 1, (v - 1) ∂params.branchMeasure) * x +
        (params.immDrift + ∫ v in Ioi 0, v ∂(projectedJumpMeasure ν (G 0))) = F x)
    {f : ℝ → ℝ} (hf : f ∈ atsTestDomain) {x : ℝ} (hx : 0 ≤ x) :
    cbiGenerator params f x = sdeGenerator Q ν F G f x := by
  obtain ⟨hm, hμ_int⟩ := integrableOn_cbi_of_mem_atsTestDomain params hf x
  have hsub := sdeGenerator_sub_cbiGenerator_of_add (Q := Q) (F := F) hno hbnd params himm
    (isPosMartingaleJumpMeasure_iff_spectrallyPositive_integrableOn_Ioi_one.mp hμ).2 hbr
    ((contDiff_two_of_mem_atsTestDomain hf).of_le one_le_two).continuous hx
    (integrable_sdeGenerator_atsTestDomain hν hmom_ν G hno hf hx) hm hμ_int
  rw [hdrift hx, hdiff hx, sub_self, sub_self, zero_mul, zero_mul, add_zero] at hsub; linarith

/-- Agreement of `cbiGenerator h.toCBIParams` and `sdeGenerator Q ν F G` on the entire Filipović
core `atsTestDomain` for every `x ≥ 0`. -/
theorem HasCBILevySDECoefficients.cbiGenerator_toCBIParams_eq_sdeGenerator {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {F : ℝ → ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin d)} (h : HasCBILevySDECoefficients Q ν F G) {f : ℝ → ℝ}
    (hf : f ∈ atsTestDomain) {x : ℝ} (hx : 0 ≤ x) :
    cbiGenerator h.toCBIParams f x = sdeGenerator Q ν F G f x :=
  cbiGenerator_eq_sdeGenerator_of_witness h.generatingPair.isLevyMeasure_ν
    h.generatingPair.integrableOn_largeJumps h.generatingPair.no_neg_jumps
    h.generatingPair.integrableOn_boundary_jumps h.toCBIParams h.toCBIParams_immMeasure
    h.toCBIParams_isPosMartingaleJumpMeasure_branchMeasure
    (fun _ hx' ↦ h.toCBIParams_diffCoeff_mul hx')
    (fun _ hx' ↦ h.toCBIParams_branchMeasure_add hx')
    (fun _ hx' ↦ h.toCBIParams_drift_eq hx') hf hx

/-- Uniqueness of `h.toCBIParams`: any admissible `CBIParams` matching
`sdeGenerator Q ν F G` on `atsTestDomain × [0, ∞)` equals `h.toCBIParams`. -/
theorem HasCBILevySDECoefficients.toCBIParams_eq_of_cbiGenerator_eq {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {F : ℝ → ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin d)} (h : HasCBILevySDECoefficients Q ν F G)
    (params : CBIParams) (hgen : ∀ f ∈ atsTestDomain, ∀ x ≥ 0,
      cbiGenerator params f x = sdeGenerator Q ν F G f x) : h.toCBIParams = params :=
  CBIParams.ext_of_cbiGenerator_eq fun f hf x hx ↦
    (h.cbiGenerator_toCBIParams_eq_sdeGenerator hf hx).trans (hgen f hf x hx).symm

/-- Formula `(2.17)` of Proposition 2.1(B) for the infinitesimal generator on `atsTestDomain` in
terms of `(a, b, c)` and the jump measures `(m, μ)`:
$\mathcal{A} f(x) = c x f''(x) + (a x + b + \int_{(1, \infty)} (1 - v)\,(m + x\mu)(\mathrm{d}v))
f'(x) + \int_{(0, \infty)} (f(x + v) - f(x) - f'(x)(1 \wedge v))\,(m + x\mu)(\mathrm{d}v)$. -/
def affineSDEFormulaGenerator (a b c : ℝ) (m μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  c * x * deriv (deriv f) x +
    (a * x + b + ∫ v in Ioi 1, (1 - v) ∂(m + ENNReal.ofReal x • μ)) * deriv f x +
    ∫ v in Ioi 0, (f (x + v) - f x - deriv f x * min 1 v) ∂(m + ENNReal.ofReal x • μ)

theorem affineSDEFormulaGenerator_def (a b c : ℝ) (m μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) :
    affineSDEFormulaGenerator a b c m μ f x =
      c * x * deriv (deriv f) x +
        (a * x + b + ∫ v in Ioi 1, (1 - v) ∂(m + ENNReal.ofReal x • μ)) * deriv f x +
        ∫ v in Ioi 0, (f (x + v) - f x - deriv f x * min 1 v) ∂(m + ENNReal.ofReal x • μ) := by
  rfl

private lemma isFiniteMeasure_imm_Ioi_one (params : CBIParams) :
    IsFiniteMeasure (params.immMeasure.restrict (Ioi 1)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (show Ioi (1 : ℝ) ⊆ {v : ℝ | 1 ≤ ‖v‖} from fun v hv ↦ by
      rw [mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hv)]
      exact hv.le)).trans_lt (params.isSubordinator_imm.1.1.measure_norm_ge_lt_top zero_lt_one)⟩

private lemma isFiniteMeasure_branch_Ioi_one (params : CBIParams) :
    IsFiniteMeasure (params.branchMeasure.restrict (Ioi 1)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact params.branchMeasure_Ioi_one_lt_top⟩

private lemma affineSDEFormulaGenerator_eq_split (params : CBIParams) (a b : ℝ)
    (hbnd : IntegrableOn (fun v : ℝ ↦ v) (Ioi 0) params.immMeasure)
    (hmom : IntegrableOn (fun v : ℝ ↦ v) (Ioi 1) params.branchMeasure)
    {f : ℝ → ℝ} (hf : f ∈ atsTestDomain) (x : ℝ) :
    affineSDEFormulaGenerator a b params.diffCoeff params.immMeasure params.branchMeasure f x =
      params.diffCoeff * x * deriv (deriv f) x +
        (a * x + b + (∫ v in Ioi 1, (1 - v) ∂params.immMeasure) +
          max x 0 * ∫ v in Ioi 1, (1 - v) ∂params.branchMeasure) * deriv f x +
        (∫ v in Ioi 0, (f (x + v) - f x - deriv f x * min 1 v) ∂params.immMeasure) +
        max x 0 *
          ∫ v in Ioi 0, (f (x + v) - f x - deriv f x * min 1 v) ∂params.branchMeasure := by
  have _ := isFiniteMeasure_imm_Ioi_one params; have _ := isFiniteMeasure_branch_Ioi_one params
  obtain ⟨hf_m, hf_μ⟩ := integrableOn_cbi_of_mem_atsTestDomain params hf x
  have h1m : Integrable (fun v : ℝ ↦ 1 - v) (params.immMeasure.restrict (Ioi 1)) :=
    (integrable_const 1).sub (hbnd.mono_set (Ioi_subset_Ioi zero_le_one))
  have h1μ : Integrable (fun v : ℝ ↦ 1 - v) (params.branchMeasure.restrict (Ioi 1)) :=
    (integrable_const 1).sub hmom
  have h2m : Integrable (fun v : ℝ ↦ f (x + v) - f x - deriv f x * min 1 v)
      (params.immMeasure.restrict (Ioi 0)) := hf_m.sub (params.integrableOn_imm_min.const_mul _)
  have h1 : ∫ v in Ioi 1, (1 - v) ∂(params.immMeasure + ENNReal.ofReal x • params.branchMeasure) =
      (∫ v in Ioi 1, (1 - v) ∂params.immMeasure) +
        max x 0 * ∫ v in Ioi 1, (1 - v) ∂params.branchMeasure := by
    rw [Measure.restrict_add, Measure.restrict_smul, integral_add_measure h1m
      (h1μ.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, ENNReal.toReal_ofReal',
      smul_eq_mul]
  have h2 : ∫ v in Ioi 0, (f (x + v) - f x - deriv f x * min 1 v)
        ∂(params.immMeasure + ENNReal.ofReal x • params.branchMeasure) =
      (∫ v in Ioi 0, (f (x + v) - f x - deriv f x * min 1 v) ∂params.immMeasure) +
        max x 0 * ∫ v in Ioi 0, (f (x + v) - f x - deriv f x * min 1 v) ∂params.branchMeasure := by
    rw [Measure.restrict_add, Measure.restrict_smul, integral_add_measure h2m
      (hf_μ.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, ENNReal.toReal_ofReal',
      smul_eq_mul]
  rw [affineSDEFormulaGenerator_def, h1, h2]; ring

theorem affineSDEFormulaGenerator_eq_cbiGenerator (params : CBIParams)
    (hbnd : IntegrableOn (fun v : ℝ ↦ v) (Ioi 0) params.immMeasure)
    (hmom : IntegrableOn (fun v : ℝ ↦ v) (Ioi 1) params.branchMeasure)
    {f : ℝ → ℝ} (hf : f ∈ atsTestDomain) {x : ℝ} (hx : 0 ≤ x) :
    affineSDEFormulaGenerator (params.linDrift + ∫ v in Ioi 1, (v - 1) ∂params.branchMeasure)
        (params.immDrift + ∫ v in Ioi 0, v ∂params.immMeasure)
        params.diffCoeff params.immMeasure params.branchMeasure f x =
      cbiGenerator params f x := by
  have _ := isFiniteMeasure_imm_Ioi_one params; have _ := isFiniteMeasure_branch_Ioi_one params
  have hm_1mv : Integrable (fun v : ℝ ↦ 1 - v) (params.immMeasure.restrict (Ioi 1)) :=
    (integrable_const 1).sub (hbnd.mono_set (Ioi_subset_Ioi zero_le_one))
  have hm_min := params.integrableOn_imm_min
  obtain ⟨hf_m, _⟩ := integrableOn_cbi_of_mem_atsTestDomain params hf x
  have hm_cancel : (∫ v in Ioi 1, (1 - v) ∂params.immMeasure) -
      (∫ v in Ioi 0, min 1 v ∂params.immMeasure) = -∫ v in Ioi 0, v ∂params.immMeasure := by
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    have hid_sub : (∫ v in Ioi 1, (1 - v) ∂params.immMeasure) -
        ∫ _ in Ioi 1, (1 : ℝ) ∂params.immMeasure = -∫ v in Ioi 1, v ∂params.immMeasure := by
      rw [← integral_sub hm_1mv (integrable_const 1),
        show (fun v : ℝ ↦ (1 - v) - 1) = fun v ↦ -v from funext fun v ↦ by ring, integral_neg]
    rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
      setIntegral_union hdisj measurableSet_Ioi (hm_min.mono_set Ioc_subset_Ioi_self)
        (hm_min.mono_set (Ioi_subset_Ioi zero_le_one)),
      setIntegral_union hdisj measurableSet_Ioi (hbnd.mono_set Ioc_subset_Ioi_self)
        (hbnd.mono_set (Ioi_subset_Ioi zero_le_one)),
      setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ min_eq_right hv.2,
      setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ min_eq_left hv.le]; linarith
  have hm_split : ∫ v in Ioi 0, (f (x + v) - f x - deriv f x * min 1 v) ∂params.immMeasure =
      (∫ v in Ioi 0, (f (x + v) - f x) ∂params.immMeasure) -
        deriv f x * ∫ v in Ioi 0, min 1 v ∂params.immMeasure := by
    rw [integral_sub hf_m (hm_min.const_mul _), integral_const_mul]
  have hμ_cancel : (∫ v in Ioi 1, (v - 1) ∂params.branchMeasure) +
      (∫ v in Ioi 1, (1 - v) ∂params.branchMeasure) = 0 :=
    (integral_add (hmom.sub (integrable_const 1)) ((integrable_const 1).sub hmom)).symm.trans
      (setIntegral_eq_zero_of_forall_eq_zero fun v _ ↦ by dsimp; ring)
  rw [affineSDEFormulaGenerator_eq_split params _ _ hbnd hmom hf x, max_eq_left hx, hm_split,
    cbiGenerator_def]; linear_combination (deriv f x) * hm_cancel + (x * deriv f x) * hμ_cancel

theorem stronglyMeasurable_affineSDEFormulaGenerator (params : CBIParams) (a b : ℝ)
    (hbnd : IntegrableOn (fun v : ℝ ↦ v) (Ioi 0) params.immMeasure)
    (hmom : IntegrableOn (fun v : ℝ ↦ v) (Ioi 1) params.branchMeasure)
    {f : ℝ → ℝ} (hf : f ∈ atsTestDomain) :
    StronglyMeasurable (affineSDEFormulaGenerator a b params.diffCoeff
      params.immMeasure params.branchMeasure f) := by
  have _ := (params.isSubordinator_imm.1.1.restrict (Ioi 0)).sigmaFinite
  have _ := (params.isSpectrallyPositive_branch.1.restrict (Ioi 0)).sigmaFinite
  rw [funext (affineSDEFormulaGenerator_eq_split params a b hbnd hmom hf)]
  have hf2 := contDiff_two_of_mem_atsTestDomain hf
  have hfc := (hf2.of_le one_le_two).continuous
  have hd1 := ((contDiff_succ_iff_deriv (n := 1)).mp hf2).2.2; have hfd := hd1.continuous
  have hfdd := ((contDiff_succ_iff_deriv (n := 0)).mp hd1).2.2.continuous
  have hm_c : Continuous (max · (0 : ℝ)) := continuous_id.max continuous_const
  have hkern : StronglyMeasurable (fun p : ℝ × ℝ ↦
      f (p.2 + p.1) - f p.2 - deriv f p.2 * min 1 p.1) := by fun_prop
  have hpoly : Continuous (fun x : ℝ ↦ params.diffCoeff * x * deriv (deriv f) x +
      (a * x + b + (∫ v in Ioi 1, (1 - v) ∂params.immMeasure) +
        max x 0 * ∫ v in Ioi 1, (1 - v) ∂params.branchMeasure) * deriv f x) := by fun_prop
  exact (hpoly.stronglyMeasurable.add hkern.integral_prod_left').add
    (hm_c.stronglyMeasurable.mul hkern.integral_prod_left')

end Papers.arxiv_2402_07503
