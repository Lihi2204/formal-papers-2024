module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Li, "Analysis of The Limiting
   Spectral Distribution of Large Random Matrices of The Marčenko-Pastur Type",
   arXiv:2408.10068, https://arxiv.org/abs/2408.10068, DOI:
   https://doi.org/10.1142/S2010326325500078. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Probability.CDF
public import Papers.arxiv_2408_10068.Defs
public import Papers.arxiv_2408_10068.SupportCharacterization
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2408_10068.Density
import Papers.arxiv_2408_10068.PointMasses
import Papers.arxiv_2408_10068.SupportProperties
import Papers.arxiv_2408_10068.TechnicalLemmas
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Square-Root Boundary Behavior Near Spectral Support Endpoints

Formalization of Section 5 of `arXiv:2408.10068`,
establishing second-derivative non-degeneracy, left/right support-endpoint properties, and
real-analytic square-root density asymptotics for `limitingMeasure γ A B` near local extrema of
`xMap γ A B` inside `supportDomainH A B`, together with concrete joint intended-domain
non-vacuity witnesses.

The square-root continuation `m_B(Φ(√(z - x₀)))` maps a complex upper-half-plane neighborhood of
`x₀ ± δ` directly into `ℂ⁺`, bypassing `B.support` without needing `x₀ ∈ nonsigSet B` (removing
an unneeded condition written in the source text).

## Main declarations & source correspondence

* `\label{thm:behavior_near_boundary}` (`draft.tex:825-832`):
  `behavior_near_boundary_localMax`, `behavior_near_boundary_localMin`,
  `behavior_near_boundary`.
* Joint intended-domain non-vacuity witnesses:
  `nonvacuity_standing_and_support_witness`, `nonvacuity_boundary_behavior_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_10068

open Filter MeasureTheory ProbabilityTheory Complex Set
open scoped Topology ComplexConjugate NNReal ENNReal

/-! ### Local analytic, support-bound, and monotonicity helpers -/

private theorem ball_ofReal_subset_compl_support {μ : Measure ℝ} {x₀ : ℝ}
    (hx₀ : x₀ ∉ μ.support) :
    ∃ δ > 0, Metric.ball (x₀ : ℂ) δ ⊆ (algebraMap ℝ ℂ '' μ.support)ᶜ ∧
      ∀ τ ∈ μ.support, ∀ w ∈ Metric.ball (x₀ : ℂ) (δ / 2), δ / 2 ≤ ‖(τ : ℂ) - w‖ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp Measure.isClosed_support.isOpen_compl x₀ hx₀
  refine ⟨δ, hδ, fun z hz ⟨r, hr, hrz⟩ ↦ hball (by
    have h1 : (r : ℂ) = z := by simpa [Complex.coe_algebraMap] using hrz
    simpa [Metric.mem_ball, Real.dist_eq, Complex.dist_eq, ← h1, ← Complex.ofReal_sub] using hz)
    hr, fun τ hτ w hw ↦ ?_⟩
  have hτx : δ ≤ |τ - x₀| := not_lt.mp fun hlt ↦ hball (by rwa [Metric.mem_ball, Real.dist_eq]) hτ
  have htri := norm_add_le ((τ : ℂ) - w) (w - (x₀ : ℂ))
  rw [sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htri
  linarith [Metric.mem_ball.mp hw, dist_eq_norm w (x₀ : ℂ)]

private theorem analyticAt_resolvent_of_notMem_support {μ : Measure ℝ} [IsFiniteMeasure μ]
    {x₀ : ℝ} (hx₀ : x₀ ∉ μ.support) : AnalyticAt ℂ (resolventTransform μ) (x₀ : ℂ) := by
  obtain ⟨δ, hδ, hsub, _⟩ := ball_ofReal_subset_compl_support hx₀
  exact DifferentiableOn.analyticAt (fun z hz ↦ (MeasureTheory.hasDerivAt_resolventTransform z
    (hsub hz)).differentiableAt.differentiableWithinAt) (Metric.ball_mem_nhds (x₀ : ℂ) hδ)

private theorem hasDerivAt_resolvent_of_notMem_support {B : Measure ℝ} [IsFiniteMeasure B]
    {h₀ : ℝ} (hh₀ : h₀ ∉ B.support) :
    HasDerivAt (resolventTransform B) ((auxQ B 2 h₀ : ℝ) : ℂ) (h₀ : ℂ) := by
  obtain ⟨δ, hδ, hsub, _⟩ := ball_ofReal_subset_compl_support hh₀
  refine (MeasureTheory.hasDerivAt_resolventTransform (h₀ : ℂ)
    (hsub (Metric.mem_ball_self hδ))).congr_deriv ?_
  rw [auxQ_apply]; exact (integral_congr_ae (ae_of_all _ fun τ ↦ by
    simp [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, inv_pow])).trans
    _root_.integral_ofReal

private theorem integral_inv_sq_pos_of_notMem_support_aux {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {x₀ : ℝ} (hx₀ : x₀ ∉ μ.support) :
    0 < ∫ τ : ℝ, ((τ - x₀) ^ 2)⁻¹ ∂μ := by
  obtain ⟨δ, hδ, _, hdist⟩ := ball_ofReal_subset_compl_support hx₀
  have hint : Integrable (fun τ : ℝ ↦ ((τ - x₀) ^ 2)⁻¹) μ := Integrable.mono'
    (integrable_const (((δ / 2) ^ 2)⁻¹))
    (((measurable_id.sub_const x₀).pow_const 2).inv).aestronglyMeasurable
    ((ae_iff.mpr (Measure.support_mem_ae (μ := μ))).mono fun τ hτ ↦ by
      have hle : δ / 2 ≤ |τ - x₀| := by
        simpa [← Complex.ofReal_sub] using hdist τ hτ (x₀ : ℂ) (Metric.mem_ball_self (half_pos hδ))
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity)
        ((pow_le_pow_left₀ (by positivity) hle 2).trans_eq (sq_abs _)))
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity) hint]
  have hadd := measure_add_measure_compl (μ := μ) (s := μ.support)
    Measure.isClosed_support.measurableSet
  rw [Measure.measure_compl_support, add_zero, measure_univ] at hadd
  exact (show (0 : ENNReal) < μ μ.support by rw [hadd]; exact zero_lt_one).trans_le
    (measure_mono fun τ hτ ↦ Function.mem_support.mpr
      (inv_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr fun h ↦ hx₀ (h ▸ hτ)))))

private theorem exists_ball_bound_extDomainA {A : Measure ℝ} {m₀ : ℝ} (hm₀ : m₀ ∈ extDomainA A) :
    ∃ r > 0, ∃ M > 0, ∀ w ∈ Metric.ball (m₀ : ℂ) r, ∀ u ∈ A.support,
      ‖(u : ℂ) / (1 + (u : ℂ) * w)‖ ≤ M ∧ 1 + (u : ℂ) * w ≠ 0 := by
  rcases mem_extDomainA_iff.mp hm₀ with ⟨rfl, hcomp⟩ | ⟨hne, hnotMem⟩
  · obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.subset_closedBall 0
    set R : ℝ := max R₀ 1; have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
    refine ⟨1 / (2 * R), by positivity, 2 * R, by positivity, fun w hw u hu ↦ ?_⟩
    have huR : |u| ≤ R := (by simpa [Real.dist_eq] using
      Metric.mem_closedBall.mp (hR₀ hu) : |u| ≤ R₀).trans (le_max_left _ _)
    rw [Complex.ofReal_zero, Metric.mem_ball, dist_zero_right] at hw
    have hmul : ‖(u : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul huR hw.le (norm_nonneg _) hR.le).trans_eq (by field_simp [hR.ne'])
    have htri := norm_sub_norm_le (1 : ℂ) (-((u : ℂ) * w))
    rw [sub_neg_eq_add, norm_one, norm_neg] at htri
    exact ⟨by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by linarith)]
              exact huR.trans (by nlinarith only [htri, hmul, hR]), norm_pos_iff.mp (by linarith)⟩
  have hm₀_pos : 0 < |m₀| := abs_pos.mpr hne
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp Measure.isClosed_support.isOpen_compl (-m₀⁻¹) hnotMem
  refine ⟨min (|m₀| / 4) (|m₀| ^ 2 * δ / 4), lt_min (by positivity) (by positivity),
    max (4 / |m₀|) (4 / (|m₀| ^ 2 * δ)),
    (div_pos (by positivity) hm₀_pos).trans_le (le_max_left _ _), fun w hw u hu ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hw_norm : 3 * |m₀| / 4 ≤ ‖w‖ := by
    have h := norm_sub_norm_le (m₀ : ℂ) ((m₀ : ℂ) - w)
    rw [sub_sub_cancel, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at h
    linarith [hw.trans_le (min_le_left _ _)]
  have hquot : ∀ {c K : ℝ}, 0 < c → 0 ≤ K → c ≤ ‖1 + (u : ℂ) * w‖ → |u| ≤ K * c →
      ‖(u : ℂ) / (1 + (u : ℂ) * w)‖ ≤ K ∧ 1 + (u : ℂ) * w ≠ 0 := fun hc hK hden hle ↦
    ⟨by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (hc.trans_le hden)]
        exact hle.trans (mul_le_mul_of_nonneg_left hden hK), norm_pos_iff.mp (hc.trans_le hden)⟩
  by_cases hu_big : 2 / |m₀| ≤ |u|
  · have hu_pos : 0 < |u| := lt_of_lt_of_le (by positivity) hu_big
    have h := norm_sub_norm_le ((u : ℂ) * w) (-1 : ℂ)
    rw [sub_neg_eq_add, add_comm, norm_neg, norm_one, norm_mul, Complex.norm_real,
      Real.norm_eq_abs] at h
    have hden : |u| * (|m₀| / 4) ≤ ‖1 + (u : ℂ) * w‖ := by
      calc |u| * (|m₀| / 4) = |u| * (3 * |m₀| / 4) - |u| * (|m₀| / 2) := by ring
        _ ≤ |u| * ‖w‖ - 1 := sub_le_sub (mul_le_mul_of_nonneg_left hw_norm hu_pos.le)
          (by linarith [(div_le_iff₀ hm₀_pos).mp hu_big])
        _ ≤ ‖1 + (u : ℂ) * w‖ := by linarith only [h]
    have hq := hquot (K := 4 / |m₀|) (by positivity) (by positivity) hden
      (le_of_eq (by field_simp [hm₀_pos.ne']))
    exact ⟨hq.1.trans (le_max_left _ _), hq.2⟩
  · push Not at hu_big
    have hu_dist : δ ≤ |u + m₀⁻¹| :=
      not_lt.mp fun hlt ↦ hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_neg_eq_add]) hu
    have hbase : |m₀| * δ ≤ ‖1 + (u : ℂ) * (m₀ : ℂ)‖ := by
      rw [show (1 : ℂ) + (u : ℂ) * (m₀ : ℂ) = ((m₀ * (u + m₀⁻¹) : ℝ) : ℂ) by
        push_cast; field_simp [hne]; ring, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left hu_dist hm₀_pos.le
    have hpert : ‖(u : ℂ) * (w - (m₀ : ℂ))‖ ≤ |m₀| * δ / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul hu_big.le (hw.le.trans (min_le_right _ _)) (norm_nonneg _)
        (by positivity)).trans_eq (by field_simp [hm₀_pos.ne']; ring)
    have htri := norm_sub_norm_le (1 + (u : ℂ) * (m₀ : ℂ)) (-((u : ℂ) * (w - (m₀ : ℂ))))
    rw [show 1 + (u : ℂ) * (m₀ : ℂ) - -((u : ℂ) * (w - (m₀ : ℂ))) = 1 + (u : ℂ) * w by ring,
      norm_neg] at htri
    have hq := hquot (K := 4 / (|m₀| ^ 2 * δ)) (by positivity : 0 < |m₀| * δ / 2)
      (by positivity) (by linarith only [htri, hbase, hpert])
      (hu_big.le.trans_eq (by field_simp [hm₀_pos.ne', hδ.ne']; ring))
    exact ⟨hq.1.trans (le_max_right _ _), hq.2⟩

private theorem side_mono_xMap_of_deriv_pos {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 ≤ γ) {s h₁ h₂ : ℝ}
    (hs : s = 1 ∨ s = -1) (hh₁ : h₁ ∈ supportDomainH A B) (hh₂ : h₂ ∈ supportDomainH A B)
    (hlt : 0 < s * (h₂ - h₁)) (hd₁ : 0 < deriv (xMap γ A B) h₁)
    (hd₂ : 0 < deriv (xMap γ A B) h₂) : 0 < s * (xMap γ A B h₂ - xMap γ A B h₁) := by
  rcases hs with rfl | rfl
  · simpa using xMap_lt_xMap_of_deriv_pos hγ hh₁ hh₂ (by linarith) hd₁ hd₂
  · have h := xMap_lt_xMap_of_deriv_pos hγ hh₂ hh₁ (by linarith) hd₂ hd₁; linarith

/-! ### Complex analytic continuation `zC` and its derivatives at `h₀` -/

private noncomputable def complexAuxP1 (A : Measure ℝ) (w : ℂ) : ℂ :=
  ∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * w) ∂A

private theorem analyticAt_complexAuxP1 {A : Measure ℝ} [IsFiniteMeasure A] {m₀ : ℝ}
    (hm₀ : m₀ ∈ extDomainA A) : AnalyticAt ℂ (complexAuxP1 A) (m₀ : ℂ) := by
  obtain ⟨r, hr, M, _, hbd⟩ := exists_ball_bound_extDomainA hm₀
  refine DifferentiableOn.analyticAt (fun w₀ hw₀ ↦ ?_) (Metric.ball_mem_nhds (m₀ : ℂ) hr)
  have hm : ∀ w : ℂ, AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) / (1 + (u : ℂ) * w)) A := fun w ↦
    (Complex.measurable_ofReal.div
      (measurable_const.add (Complex.measurable_ofReal.mul_const w))).aestronglyMeasurable
  have hint : Integrable (fun u : ℝ ↦ (u : ℂ) / (1 + (u : ℂ) * w₀)) A :=
    Integrable.mono' (integrable_const M) (hm w₀)
      ((ae_iff.mpr (Measure.support_mem_ae (μ := A))).mono fun u hu ↦ (hbd w₀ hw₀ u hu).1)
  have hbound : ∀ᵐ (u : ℝ) ∂A, ∀ w ∈ Metric.ball (m₀ : ℂ) r,
      ‖-((u : ℂ) ^ 2 / (1 + (u : ℂ) * w) ^ 2)‖ ≤ M ^ 2 :=
    (ae_iff.mpr (Measure.support_mem_ae (μ := A))).mono fun u hu w hw ↦ by
      rw [norm_neg, ← div_pow, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hbd w hw u hu).1 2
  have hpt : ∀ᵐ (u : ℝ) ∂A, ∀ w ∈ Metric.ball (m₀ : ℂ) r, HasDerivAt
      (fun w : ℂ ↦ (u : ℂ) / (1 + (u : ℂ) * w)) (-((u : ℂ) ^ 2 / (1 + (u : ℂ) * w) ^ 2)) w :=
    (ae_iff.mpr (Measure.support_mem_ae (μ := A))).mono fun u hu w hw ↦ by
      have hne := (hbd w hw u hu).2
      refine ((hasDerivAt_const w (u : ℂ)).div
        (by simpa using ((hasDerivAt_id w).const_mul (u : ℂ)).const_add 1) hne).congr_deriv ?_
      field_simp [hne]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.isOpen_ball.mem_nhds hw₀)
    (Eventually.of_forall hm) hint (((Complex.measurable_ofReal.pow_const 2).div
      ((measurable_const.add (Complex.measurable_ofReal.mul_const w₀)).pow_const
        2)).neg.aestronglyMeasurable)
    hbound (integrable_const (M ^ 2)) hpt).2.differentiableAt.differentiableWithinAt

private noncomputable def zC (γ : ℝ) (A B : Measure ℝ) (h : ℂ) : ℂ :=
  h + (γ : ℂ) * complexAuxP1 A (resolventTransform B h)

private theorem analyticAt_zC {γ : ℝ} {A B : Measure ℝ} [IsFiniteMeasure A] [IsFiniteMeasure B]
    {h₀ : ℝ} (hh₀ : h₀ ∈ supportDomainH A B) : AnalyticAt ℂ (zC γ A B) (h₀ : ℂ) := by
  obtain ⟨hh₀_B, hm₀_A⟩ := mem_supportDomainH_iff.mp hh₀
  exact analyticAt_id.add (analyticAt_const.mul
    (((ofReal_realStieltjesB_eq_resolventTransform B h₀).symm ▸
      analyticAt_complexAuxP1 hm₀_A).comp (analyticAt_resolvent_of_notMem_support hh₀_B)))

private theorem zC_ofReal (γ : ℝ) (A B : Measure ℝ) (h : ℝ) :
    zC γ A B (h : ℂ) = (xMap γ A B h : ℂ) := by
  dsimp [zC, complexAuxP1]; rw [← ofReal_realStieltjesB_eq_resolventTransform, xMap_apply]
  rw [(integral_congr_ae (ae_of_all _ fun u ↦ by
    change _ = ((u / (1 + u * realStieltjesB B h) : ℝ) : ℂ); push_cast; rfl)).trans
    _root_.integral_ofReal]
  push_cast; rfl

private theorem hasDerivAt_im_comp_ofReal {f_C : ℂ → ℂ} {d : ℂ} {h₀ : ℝ}
    (hC : HasDerivAt f_C d (h₀ : ℂ)) : HasDerivAt (fun h : ℝ ↦ (f_C (h : ℂ)).im) d.im h₀ :=
  (by simpa using ((Complex.imCLM.hasFDerivAt.comp (h₀ : ℂ)
    (hC.hasFDerivAt.restrictScalars ℝ)).comp h₀ Complex.ofRealCLM.hasFDerivAt).hasDerivAt :
    HasDerivAt ((Complex.imCLM ∘ f_C) ∘ Complex.ofReal) d.im h₀)

private theorem deriv_ofReal_eq_of_analyticAt {f_C : ℂ → ℂ} {f_R : ℝ → ℝ} {h₀ : ℝ}
    (hfC : DifferentiableAt ℂ f_C (h₀ : ℂ)) (hfR : DifferentiableAt ℝ f_R h₀)
    (heq : ∀ᶠ h : ℝ in 𝓝 h₀, f_C (h : ℂ) = (f_R h : ℂ)) :
    deriv f_C (h₀ : ℂ) = ((deriv f_R h₀ : ℝ) : ℂ) :=
  have hre : HasDerivAt (fun h : ℝ ↦ (f_C (h : ℂ)).re) (deriv f_C (h₀ : ℂ)).re h₀ :=
    (by simpa using ((Complex.reCLM.hasFDerivAt.comp (h₀ : ℂ)
      (hfC.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).comp h₀
        Complex.ofRealCLM.hasFDerivAt).hasDerivAt :
      HasDerivAt ((Complex.reCLM ∘ f_C) ∘ Complex.ofReal) (deriv f_C (h₀ : ℂ)).re h₀)
  Complex.ext
    (by simp [(hre.congr_of_eventuallyEq (heq.mono fun _ hh ↦ by simp [hh])).unique hfR.hasDerivAt])
    (by simp [((hasDerivAt_im_comp_ofReal hfC.hasDerivAt).congr_of_eventuallyEq
      (heq.mono fun _ hh ↦ by simp [hh])).unique (hasDerivAt_const h₀ 0)])

private theorem deriv_zC_eq {γ : ℝ} {A B : Measure ℝ} [IsFiniteMeasure A] [IsFiniteMeasure B]
    {h₀ : ℝ} (hh₀ : h₀ ∈ supportDomainH A B) :
    deriv (zC γ A B) (h₀ : ℂ) = ((deriv (xMap γ A B) h₀ : ℝ) : ℂ) :=
  deriv_ofReal_eq_of_analyticAt (analyticAt_zC hh₀).differentiableAt
    (hasDerivAt_xMap hh₀).differentiableAt (Eventually.of_forall (zC_ofReal γ A B))

private theorem iteratedDeriv_two_zC_eq {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] {h₀ : ℝ} (hh₀ : h₀ ∈ supportDomainH A B) :
    iteratedDeriv 2 (zC γ A B) (h₀ : ℂ) = ((iteratedDeriv 2 (xMap γ A B) h₀ : ℝ) : ℂ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  exact deriv_ofReal_eq_of_analyticAt (analyticAt_zC hh₀).deriv.differentiableAt
    (analyticOnNhd_xMap γ h₀ hh₀).deriv.differentiableAt
    (((isOpen_supportDomainH A B).eventually_mem hh₀).mono fun _ hh ↦ deriv_zC_eq hh)

/-! ### Second-derivative non-degeneracy at local extrema (`x''(h₀) < 0` / `x''(h₀) > 0`) -/

private theorem sign_near_root_of_hasDerivAt {g : ℝ → ℝ} {h₀ d : ℝ}
    (hg : HasDerivAt g d h₀) (hg0 : g h₀ = 0) (hd : d ≠ 0) :
    ∃ δ > 0, ∀ h ∈ Metric.ball h₀ δ, h ≠ h₀ → 0 < (h - h₀) * g h * d := by
  have htend := hg.tendsto_slope_zero; simp_rw [smul_eq_mul, hg0, sub_zero] at htend
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((tendsto_order.mp (by simpa [sq] using htend.mul_const d :
      Tendsto (fun t : ℝ ↦ t⁻¹ * g (h₀ + t) * d) (𝓝[≠] 0) (𝓝 (d ^ 2)))).1 0
      (sq_pos_of_ne_zero hd)))
  refine ⟨δ, hδ, fun h hh hne ↦ ?_⟩
  have ht_ne := sub_ne_zero.mpr hne
  have hpos := hball (by simpa [Metric.mem_ball, Real.dist_eq] using hh) ht_ne
  rw [add_sub_cancel] at hpos
  exact mul_pos (sq_pos_of_ne_zero ht_ne) hpos |>.trans_eq (by field_simp [ht_ne])

private theorem not_isLocalExtr_of_deriv_sign {f : ℝ → ℝ} {h₀ : ℝ}
    (hcont : ∀ᶠ h in 𝓝 h₀, ContinuousAt f h) :
    ((∀ᶠ h in 𝓝 h₀, h₀ < h → 0 < deriv f h) → ¬IsLocalMax f h₀) ∧
    ((∀ᶠ h in 𝓝 h₀, h < h₀ → deriv f h < 0) → ¬IsLocalMax f h₀) ∧
    ((∀ᶠ h in 𝓝 h₀, h₀ < h → deriv f h < 0) → ¬IsLocalMin f h₀) := by
  have hR : ∀ {g : ℝ → ℝ}, (∀ᶠ h in 𝓝 h₀, ContinuousAt g h) →
      (∀ᶠ h in 𝓝 h₀, h₀ < h → 0 < deriv g h) → ¬IsLocalMax g h₀ := fun hc hp hm ↦ by
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (hc.and (hp.and hm))
    have mk : ∀ {h : ℝ}, h ∈ Set.Icc h₀ (h₀ + δ / 2) → h ∈ Metric.ball h₀ δ := fun hh ↦
      Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hh.1, hh.2])
    have hm' := strictMonoOn_of_deriv_pos (convex_Icc h₀ (h₀ + δ / 2))
      (fun h hh ↦ (hb (mk hh)).1.continuousWithinAt) fun h hh ↦ by
        rw [interior_Icc] at hh; exact (hb (mk ⟨hh.1.le, hh.2.le⟩)).2.1 hh.1
    linarith [hm' ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : h₀ < h₀ + δ / 2),
      (hb (mk ⟨by linarith, le_rfl⟩)).2.2]
  refine ⟨hR hcont, fun hn hm ↦ ?_, fun hn hm ↦ hR (hcont.mono fun _ hc ↦ hc.neg)
    (hn.mono fun h hh hlt ↦ by rw [deriv.neg]; linarith [hh hlt])
    hm.neg⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (hcont.and (hn.and hm))
  have mk : ∀ {h : ℝ}, h ∈ Set.Icc (h₀ - δ / 2) h₀ → h ∈ Metric.ball h₀ δ := fun hh ↦
    Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hh.1, hh.2])
  have ha := strictAntiOn_of_deriv_neg (convex_Icc (h₀ - δ / 2) h₀)
    (fun h hh ↦ (hb (mk hh)).1.continuousWithinAt) fun h hh ↦ by
      rw [interior_Icc] at hh; exact (hb (mk ⟨hh.1.le, hh.2.le⟩)).2.1 hh.2
  linarith [ha ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : h₀ - δ / 2 < h₀),
    (hb (mk ⟨le_rfl, by linarith⟩)).2.2]

private theorem deriv_xMap_neg_near_deg_crit {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hB_nd : ∀ b : ℝ, B ≠ Measure.dirac b)
    {h₀ : ℝ} (hh₀ : h₀ ∈ supportDomainH A B) (hd1 : deriv (xMap γ A B) h₀ = 0)
    (hd2 : iteratedDeriv 2 (xMap γ A B) h₀ = 0) :
    ∀ᶠ h in 𝓝 h₀, h ≠ h₀ → deriv (xMap γ A B) h < 0 := by
  have hd3 := iteratedDeriv_three_xMap_neg_of_deriv_eq_zero hB_nd hh₀ hd1 hd2
  have heq : iteratedDeriv 2 (xMap γ A B) = deriv (deriv (xMap γ A B)) :=
    funext fun _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd2_der : HasDerivAt (iteratedDeriv 2 (xMap γ A B))
      (iteratedDeriv 3 (xMap γ A B) h₀) h₀ := by
    rw [heq, iteratedDeriv_succ, heq]
    exact (analyticOnNhd_xMap γ h₀ hh₀).deriv.deriv.differentiableAt.hasDerivAt
  obtain ⟨δ₁, hδ₁, hsign⟩ := sign_near_root_of_hasDerivAt hd2_der hd2 hd3.ne
  obtain ⟨δ₂, hδ₂, hsub⟩ := Metric.isOpen_iff.mp (isOpen_supportDomainH A B) h₀ hh₀
  set δ : ℝ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  filter_upwards [Metric.ball_mem_nhds h₀ hδ] with h hh hne
  have hcont_d : ContinuousOn (deriv (xMap γ A B)) (Metric.ball h₀ δ) := fun t ht ↦
    (analyticOnNhd_xMap γ t (hsub (Metric.ball_subset_ball (min_le_right _ _)
      ht))).deriv.continuousAt.continuousWithinAt
  have hmem_Icc : ∀ {a b : ℝ}, a ∈ Metric.ball h₀ δ → b ∈ Metric.ball h₀ δ →
      Set.Icc a b ⊆ Metric.ball h₀ δ := fun ha hb t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha hb ⊢
    exact ⟨by linarith [ha.1, ht.1], by linarith [hb.2, ht.2]⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hIcc := hmem_Icc hh (Metric.mem_ball_self hδ)
    exact (strictMonoOn_of_deriv_pos (convex_Icc h h₀) (hcont_d.mono hIcc) (fun t ht ↦ by
      rw [interior_Icc] at ht; rw [← heq]
      nlinarith only [hsign t (Metric.ball_subset_ball (min_le_left _ _)
        (hIcc ⟨ht.1.le, ht.2.le⟩)) ht.2.ne, mul_pos_of_neg_of_neg (sub_neg.mpr ht.2) hd3])
      ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt).trans_eq hd1
  · have hIcc := hmem_Icc (Metric.mem_ball_self hδ) hh
    exact (strictAntiOn_of_deriv_neg (convex_Icc h₀ h) (hcont_d.mono hIcc) (fun t ht ↦ by
      rw [interior_Icc] at ht; rw [← heq]
      nlinarith only [hsign t (Metric.ball_subset_ball (min_le_left _ _)
        (hIcc ⟨ht.1.le, ht.2.le⟩)) ht.1.ne', mul_neg_of_pos_of_neg (sub_pos.mpr ht.1) hd3])
      ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt).trans_eq hd1

private theorem iteratedDeriv_two_xMap_extr_aux {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hB_nd : ∀ b : ℝ, B ≠ Measure.dirac b)
    {h₀ : ℝ} (hh₀ : h₀ ∈ supportDomainH A B) :
    (IsLocalMax (xMap γ A B) h₀ → iteratedDeriv 2 (xMap γ A B) h₀ < 0) ∧
    (IsLocalMin (xMap γ A B) h₀ → 0 < iteratedDeriv 2 (xMap γ A B) h₀) := by
  have hcont : ∀ᶠ h in 𝓝 h₀, ContinuousAt (xMap γ A B) h :=
    ((isOpen_supportDomainH A B).eventually_mem hh₀).mono fun h hh ↦
      (analyticOnNhd_xMap γ h hh).continuousAt
  have hd_der : HasDerivAt (deriv (xMap γ A B)) (iteratedDeriv 2 (xMap γ A B) h₀) h₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (analyticOnNhd_xMap γ h₀ hh₀).deriv.differentiableAt.hasDerivAt
  refine ⟨fun hmax ↦ ?_, fun hmin ↦ ?_⟩
  · have hd1 := hmax.deriv_eq_zero
    refine lt_of_le_of_ne (not_lt.mp fun hgt ↦ ?_) fun hd2 ↦
      (not_isLocalExtr_of_deriv_sign hcont).2.1
        ((deriv_xMap_neg_near_deg_crit hB_nd hh₀ hd1 hd2).mono fun _ hh hlt ↦ hh hlt.ne) hmax
    obtain ⟨δ, hδ, hsign⟩ := sign_near_root_of_hasDerivAt hd_der hd1 hgt.ne'
    exact (not_isLocalExtr_of_deriv_sign hcont).1
      (Filter.eventually_of_mem (Metric.ball_mem_nhds h₀ hδ) fun h hh hlt ↦ by
        nlinarith only [hsign h hh hlt.ne', mul_pos (sub_pos.mpr hlt) hgt]) hmax
  · have hd1 := hmin.deriv_eq_zero
    refine lt_of_le_of_ne (not_lt.mp fun hlt ↦ ?_) fun hd2 ↦
      (not_isLocalExtr_of_deriv_sign hcont).2.2 ((deriv_xMap_neg_near_deg_crit hB_nd hh₀ hd1
        hd2.symm).mono fun _ hh hgt ↦ hh hgt.ne') hmin
    obtain ⟨δ, hδ, hsign⟩ := sign_near_root_of_hasDerivAt hd_der hd1 hlt.ne
    exact (not_isLocalExtr_of_deriv_sign hcont).2.2
      (Filter.eventually_of_mem (Metric.ball_mem_nhds h₀ hδ) fun h hh hgt ↦ by
        nlinarith only [hsign h hh hgt.ne', mul_neg_of_pos_of_neg (sub_pos.mpr hgt) hlt]) hmin

/-! ### Left and right support-endpoint theorems -/

private theorem endpoint_compl_and_mem_support_aux {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) {h₀ s : ℝ}
    (hh₀ : h₀ ∈ supportDomainH A B) (hd1 : deriv (xMap γ A B) h₀ = 0)
    (hs : s = 1 ∨ s = -1) (hs_pos : 0 < s * iteratedDeriv 2 (xMap γ A B) h₀) :
    xMap γ A B h₀ ∈ (limitingMeasure γ A B).support ∧
      ∃ ε > 0, ∀ x : ℝ, 0 < s * (x - xMap γ A B h₀) → s * (x - xMap γ A B h₀) < ε →
        x ∉ (limitingMeasure γ A B).support := by
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_ne : s ≠ 0 := by rintro rfl; norm_num at hs_sq
  have hsm : ∀ a t : ℝ, s * (a + s * t - a) = t := fun a t ↦ by linear_combination t * hs_sq
  have hd2_ne : iteratedDeriv 2 (xMap γ A B) h₀ ≠ 0 := fun h0 ↦ by simp [h0] at hs_pos
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (isOpen_supportDomainH A B) h₀ hh₀
  have hd_der : HasDerivAt (deriv (xMap γ A B)) (iteratedDeriv 2 (xMap γ A B) h₀) h₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (analyticOnNhd_xMap γ h₀ hh₀).deriv.differentiableAt.hasDerivAt
  obtain ⟨δ₀, hδ₀, hsign⟩ := sign_near_root_of_hasDerivAt hd_der hd1 hd2_ne
  set δ : ℝ := min r δ₀; have hδ : 0 < δ := lt_min hr hδ₀
  have hsub_δ : Metric.ball h₀ δ ⊆ supportDomainH A B :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hsub
  have hd_pos_side : ∀ h : ℝ, 0 < s * (h - h₀) → s * (h - h₀) < δ →
      h ∈ supportDomainH A B ∧ 0 < deriv (xMap γ A B) h := fun h hpos hlt ↦ by
    have hball : h ∈ Metric.ball h₀ δ := Metric.mem_ball.mpr (by
      rwa [Real.dist_eq, show |h - h₀| = |s * (h - h₀)| by rw [abs_mul, hs_abs, one_mul],
        abs_of_pos hpos])
    have hsig := hsign h (Metric.ball_subset_ball (min_le_right _ _) hball)
      (by rintro rfl; simp at hpos)
    have hprod : (s * (h - h₀)) * (s * iteratedDeriv 2 (xMap γ A B) h₀) * deriv (xMap γ A B) h =
        s ^ 2 * ((h - h₀) * deriv (xMap γ A B) h * iteratedDeriv 2 (xMap γ A B) h₀) := by ring
    rw [hs_sq, one_mul] at hprod
    exact ⟨hsub_δ hball, by nlinarith only [hprod, hsig, mul_pos hpos hs_pos]⟩
  let g : ℝ → ℝ := fun t ↦ s * (xMap γ A B (h₀ + s * t) - xMap γ A B h₀)
  have hg_mem : ∀ t ∈ Set.Icc (0 : ℝ) (δ / 2), h₀ + s * t ∈ supportDomainH A B := fun t ht ↦
    hsub_δ (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, hs_abs, one_mul, abs_of_nonneg ht.1]
      linarith [ht.2, hδ]))
  have hg_der : ∀ t ∈ Set.Icc (0 : ℝ) (δ / 2),
      HasDerivAt g (deriv (xMap γ A B) (h₀ + s * t)) t := fun t ht ↦
    ((((analyticOnNhd_xMap γ _ (hg_mem t ht)).differentiableAt.hasDerivAt.comp_of_eq t
      (((hasDerivAt_id t).const_mul s).const_add h₀) rfl).sub_const
        (xMap γ A B h₀)).const_mul s).congr_deriv (by
      linear_combination (deriv (xMap γ A B) (h₀ + s * t)) * hs_sq)
  have hg_cont : ContinuousOn g (Set.Icc 0 (δ / 2)) :=
    fun t ht ↦ (hg_der t ht).continuousAt.continuousWithinAt
  have hg_mono : StrictMonoOn g (Set.Icc 0 (δ / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (δ / 2)) hg_cont fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hg_der t ⟨ht.1.le, ht.2.le⟩).deriv]
      exact (hd_pos_side (h₀ + s * t) (by rw [hsm]; exact ht.1) (by rw [hsm]; linarith [ht.2])).2
  have hg0 : g 0 = 0 := by simp [g]
  refine ⟨?_, g (δ / 2), hg0 ▸ hg_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
      (half_pos hδ), fun x hx_pos hx_lt ↦ ?_⟩
  · by_contra hx₀_not
    obtain ⟨ht, ⟨hht, hxt_eq⟩, _⟩ := existsUnique_mem_supportDomainH_of_notMem_support hγ hx₀_not
    have hdt_pos := deriv_xMap_pos_of_notMem_support hγ hx₀_not hht hxt_eq
    have hxt : xMap γ A B ht = xMap γ A B h₀ := (Prod.mk.injEq ..).mp hxt_eq |>.1
    have ht_side : s * (ht - h₀) < 0 := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hpos
      · obtain rfl : ht = h₀ := sub_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_left hs_ne)
        linarith
      · by_cases hle : s * (ht - h₀) ≤ δ / 2
        · linarith [hg_mono ⟨le_rfl, by linarith⟩ ⟨hpos.le, hle⟩ hpos,
            show g (s * (ht - h₀)) = 0 by
              dsimp [g]; rw [show h₀ + s * (s * (ht - h₀)) = ht by
                linear_combination (ht - h₀) * hs_sq, hxt, sub_self, mul_zero]]
        · push Not at hle; set hE : ℝ := h₀ + s * (δ / 2)
          have hhE := hd_pos_side hE (by rw [hsm]; positivity) (by rw [hsm]; linarith)
          linarith [hg0 ▸ hg_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (half_pos hδ),
            side_mono_xMap_of_deriv_pos hγ.le hs hhE.1 hht
              (by rw [show s * (ht - hE) = s * (ht - h₀) - s * (hE - h₀) by ring, hsm]; linarith)
              hhE.2 hdt_pos,
            show g (δ / 2) = -(s * (xMap γ A B ht - xMap γ A B hE)) by
              dsimp [g, hE]; rw [hxt]; ring]
    obtain ⟨r₂, hr₂, hball_r₂⟩ := Metric.isOpen_iff.mp (isOpen_supportDomainH A B) ht hht
    obtain ⟨r', hr', hball_r'⟩ := Metric.tendsto_nhds_nhds.mp
      (analyticOnNhd_xMap γ ht hht).deriv.continuousAt.tendsto (deriv (xMap γ A B) ht / 2)
      (half_pos hdt_pos)
    set η : ℝ := min (min r₂ r') (-(s * (ht - h₀)))
    have hη : 0 < η := lt_min (lt_min hr₂ hr') (neg_pos.mpr ht_side)
    set hstar : ℝ := ht + s * (η / 2)
    have hhstar_ball : hstar ∈ Metric.ball ht (min r₂ r') := Metric.mem_ball.mpr (by
      rw [Real.dist_eq, show hstar - ht = s * (η / 2) by dsimp [hstar]; ring, abs_mul, hs_abs,
        one_mul, abs_of_pos (half_pos hη)]; exact (half_lt_self hη).trans_le (min_le_left _ _))
    have hhstar_mem := hball_r₂ (Metric.ball_subset_ball (min_le_left _ _) hhstar_ball)
    have hhstar_pos : 0 < deriv (xMap γ A B) hstar := by
      have hd := hball_r' (Metric.ball_subset_ball (min_le_right _ _) hhstar_ball)
      rw [Real.dist_eq, abs_lt] at hd; linarith
    have hxstar_pos : 0 < s * (xMap γ A B hstar - xMap γ A B h₀) := hxt ▸
      side_mono_xMap_of_deriv_pos hγ.le hs hht hhstar_mem (by rw [hsm]; positivity)
        hdt_pos hhstar_pos
    obtain ⟨t', ht'_pos, ht'_ball⟩ := Metric.mem_nhds_iff.mp ((hg_der 0 ⟨le_rfl,
      by linarith⟩).continuousAt.tendsto.eventually (Iio_mem_nhds (hg0.symm ▸ hxstar_pos)))
    set u : ℝ := min (t' / 2) (δ / 4)
    have hu_pos : 0 < u := lt_min (half_pos ht'_pos) (by linarith)
    have hgu_lt : g u < s * (xMap γ A B hstar - xMap γ A B h₀) := ht'_ball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self ht'_pos)))
    set hE' : ℝ := h₀ + s * u
    have hhE' := hd_pos_side hE' (by rw [hsm]; exact hu_pos)
      (by rw [hsm]; linarith [min_le_right (t' / 2) (δ / 4)])
    linarith [side_mono_xMap_of_deriv_pos hγ.le hs hhstar_mem hhE'.1
        (by have hle : η ≤ -(s * (ht - h₀)) := min_le_right _ _
            rw [show s * (hE' - hstar) = s * (hE' - h₀) +
              (-(s * (ht - h₀)) - s * (hstar - ht)) by ring, hsm, hsm]; linarith)
        hhstar_pos hhE'.2,
      show g u - s * (xMap γ A B hstar - xMap γ A B h₀) =
        s * (xMap γ A B hE' - xMap γ A B hstar) by dsimp [g, hE']; ring]
  · obtain ⟨t, ht, hgt⟩ := intermediate_value_Ioo (by linarith : (0 : ℝ) ≤ δ / 2) hg_cont
      (show s * (x - xMap γ A B h₀) ∈ Set.Ioo (g 0) (g (δ / 2)) from ⟨by linarith, hx_lt⟩)
    have hx_eq : xMap γ A B (h₀ + s * t) = x := sub_eq_zero.mp (by
      have h0 : s ^ 2 * (xMap γ A B (h₀ + s * t) - x) = 0 := by
        linear_combination s * (hgt : s * (xMap γ A B (h₀ + s * t) - xMap γ A B h₀) = _)
      rwa [hs_sq, one_mul] at h0)
    have ht_mem := hd_pos_side (h₀ + s * t) (by rw [hsm]; exact ht.1) (by rw [hsm]; linarith [ht.2])
    exact hx_eq ▸ (notMem_support_and_underlineM_eq_of_deriv_xMap_pos hγ.le ht_mem.1 ht_mem.2).1

/-! ### Analytic square-root factorization and upper-half-plane branch identification -/

private theorem exists_analytic_sqrt_inverse_xMap {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] {h₀ : ℝ}
    (hh₀ : h₀ ∈ supportDomainH A B) (hd1 : deriv (xMap γ A B) h₀ = 0)
    (hd2_ne : iteratedDeriv 2 (xMap γ A B) h₀ ≠ 0) {c₀ : ℂ}
    (hc₀_sq : c₀ ^ 2 = ((iteratedDeriv 2 (xMap γ A B) h₀ : ℝ) : ℂ) / 2) :
    ∃ Φ : ℂ → ℂ, Φ 0 = (h₀ : ℂ) ∧ AnalyticAt ℂ Φ 0 ∧ HasDerivAt Φ c₀⁻¹ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), zC γ A B (Φ w) = (xMap γ A B h₀ : ℂ) + w ^ 2 := by
  have han_z := analyticAt_zC (γ := γ) hh₀
  set x₀ : ℝ := xMap γ A B h₀; set d2 : ℝ := iteratedDeriv 2 (xMap γ A B) h₀
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hd2_ne (Complex.ofReal_inj.mp (by
    rw [h0, zero_pow two_ne_zero] at hc₀_sq; simpa using (by linear_combination -2 * hc₀_sq :
      (d2 : ℂ) = 0)))
  let f₀ : ℂ → ℂ := fun t ↦ zC γ A B ((h₀ : ℂ) + t) - (x₀ : ℂ)
  have hf₀_an : AnalyticAt ℂ f₀ 0 :=
    (han_z.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)).sub analyticAt_const
  have hf₀_0 : f₀ 0 = 0 := by dsimp [f₀]; rw [add_zero, zC_ofReal, sub_self]
  have hf₀_d1 : deriv f₀ 0 = 0 := by
    rw [(by simpa [f₀] using (han_z.differentiableAt.hasDerivAt.comp_of_eq (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).const_add (h₀ : ℂ)) (by simp)).sub_const (x₀ : ℂ) :
      HasDerivAt f₀ (deriv (zC γ A B) (h₀ : ℂ)) 0).deriv, deriv_zC_eq hh₀, hd1, Complex.ofReal_zero]
  have hf₀_d2 : iteratedDeriv 2 f₀ 0 = (d2 : ℂ) := by
    have hev_d : deriv f₀ =ᶠ[𝓝 0] fun t ↦ deriv (zC γ A B) ((h₀ : ℂ) + t) := by
      filter_upwards [(add_zero (h₀ : ℂ) ▸ ((tendsto_id (x := 𝓝 (0 : ℂ))).const_add
        (h₀ : ℂ))).eventually han_z.eventually_analyticAt] with t ht
      exact (by simpa [f₀] using (ht.differentiableAt.hasDerivAt.comp_of_eq t
        ((hasDerivAt_id t).const_add (h₀ : ℂ)) rfl).sub_const (x₀ : ℂ) :
        HasDerivAt f₀ (deriv (zC γ A B) ((h₀ : ℂ) + t)) t).deriv
    have hd_dz : HasDerivAt (fun t : ℂ ↦ deriv (zC γ A B) ((h₀ : ℂ) + t))
        (iteratedDeriv 2 (zC γ A B) (h₀ : ℂ)) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      simpa [Function.comp_def] using han_z.deriv.differentiableAt.hasDerivAt.comp_of_eq (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).const_add (h₀ : ℂ)) (by simp)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_d.deriv_eq, hd_dz.deriv,
      iteratedDeriv_two_zC_eq hh₀]
  let ψ₁ : ℂ → ℂ := dslope f₀ 0; let g : ℂ → ℂ := dslope ψ₁ 0
  have hg_an : AnalyticAt ℂ g 0 := (hf₀_an.dslope 0).dslope 0
  have hψ₁_0 : ψ₁ 0 = 0 := by dsimp [ψ₁]; rw [dslope_same, hf₀_d1]
  have hf₀_fac2 : ∀ t : ℂ, f₀ t = t ^ 2 * g t := fun t ↦ by
    have h1 : f₀ t = t * ψ₁ t := by simpa [ψ₁] using (sub_smul_dslope_of_zero hf₀_0 t).symm
    have h2 : ψ₁ t = t * g t := by simpa [g] using (sub_smul_dslope_of_zero hψ₁_0 t).symm
    rw [h1, h2]; ring
  have hg₀_eq : g 0 = c₀ ^ 2 := by
    have hev_df : deriv f₀ =ᶠ[𝓝 0] fun t ↦ 2 * t * g t + t ^ 2 * deriv g t :=
      hg_an.eventually_analyticAt.mono fun t ht ↦ by
        have hprod := (hasDerivAt_pow 2 t).fun_mul ht.differentiableAt.hasDerivAt
        rw [show (fun w ↦ w ^ 2 * g w) = f₀ from funext fun w ↦ (hf₀_fac2 w).symm] at hprod
        simpa [mul_assoc] using hprod.deriv
    have hd_rhs : HasDerivAt (fun t : ℂ ↦ 2 * t * g t + t ^ 2 * deriv g t) (2 * g 0) 0 := by
      simpa [mul_assoc] using (((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)).fun_mul
        hg_an.differentiableAt.hasDerivAt).fun_add
        ((hasDerivAt_pow 2 (0 : ℂ)).fun_mul hg_an.deriv.differentiableAt.hasDerivAt)
    have h2g : (d2 : ℂ) = 2 * g 0 := by
      rw [← hf₀_d2, iteratedDeriv_succ, iteratedDeriv_one, hev_df.deriv_eq, hd_rhs.deriv]
    rw [hc₀_sq, h2g]; ring
  have hg₀_ne : g 0 ≠ 0 := by rw [hg₀_eq]; exact pow_ne_zero 2 hc₀_ne
  let s : ℂ → ℂ := fun t ↦ Complex.exp ((1 / 2 : ℂ) * Complex.log (g t / g 0))
  have hs_an : AnalyticAt ℂ s 0 :=
    (analyticAt_const.mul ((hg_an.div analyticAt_const hg₀_ne).clog (by simp [hg₀_ne]))).cexp
  have hs_0 : s 0 = 1 := by simp [s, hg₀_ne]
  have hs_sq : ∀ᶠ t : ℂ in 𝓝 0, s t ^ 2 = g t / g 0 :=
    (hg_an.continuousAt.eventually_ne hg₀_ne).mono fun t ht ↦ by
      dsimp [s]; rw [sq, ← Complex.exp_add, ← two_mul, show (2 : ℂ) * ((1 / 2 : ℂ) *
        Complex.log (g t / g 0)) = Complex.log (g t / g 0) by ring,
        Complex.exp_log (div_ne_zero ht hg₀_ne)]
  let φ : ℂ → ℂ := fun h ↦ (h - (h₀ : ℂ)) * (c₀ * s (h - (h₀ : ℂ)))
  have hsub_an : AnalyticAt ℂ (fun h : ℂ ↦ h - (h₀ : ℂ)) (h₀ : ℂ) :=
    analyticAt_id.sub analyticAt_const
  have hφ_an : AnalyticAt ℂ φ (h₀ : ℂ) :=
    hsub_an.mul (analyticAt_const.mul (hs_an.comp_of_eq hsub_an (sub_self _)))
  have hφ_0 : φ (h₀ : ℂ) = 0 := by simp [φ]
  have hφ_deriv : HasDerivAt φ c₀ (h₀ : ℂ) := by
    have h1 : HasDerivAt (fun h : ℂ ↦ h - (h₀ : ℂ)) 1 (h₀ : ℂ) := by
      simpa using (hasDerivAt_id (h₀ : ℂ)).sub_const (h₀ : ℂ)
    simpa [φ, hs_0, Function.comp_def] using h1.fun_mul
      ((hs_an.differentiableAt.hasDerivAt.comp_of_eq (h₀ : ℂ) h1
        (sub_self _).symm).const_mul c₀)
  have hφ_sq : ∀ᶠ h : ℂ in 𝓝 (h₀ : ℂ), (x₀ : ℂ) + φ h ^ 2 = zC γ A B h := by
    have hsub_t : Tendsto (fun h : ℂ ↦ h - (h₀ : ℂ)) (𝓝 (h₀ : ℂ)) (𝓝 0) :=
      sub_self (h₀ : ℂ) ▸ (tendsto_id.sub tendsto_const_nhds)
    filter_upwards [hsub_t.eventually hs_sq] with h hh
    have h1 : φ h ^ 2 = (h - (h₀ : ℂ)) ^ 2 * c₀ ^ 2 * s (h - (h₀ : ℂ)) ^ 2 := by dsimp [φ]; ring
    rw [h1, hh, ← hg₀_eq, mul_assoc, mul_div_cancel₀ _ hg₀_ne, ← hf₀_fac2 (h - (h₀ : ℂ))]
    dsimp [f₀]; rw [show (h₀ : ℂ) + (h - (h₀ : ℂ)) = h by ring]; ring
  have hφ_strict : HasStrictDerivAt φ c₀ (h₀ : ℂ) := hφ_deriv.deriv ▸ hφ_an.hasStrictDerivAt
  let Φ : ℂ → ℂ := hφ_strict.localInverse φ c₀ (h₀ : ℂ) hc₀_ne
  have hinv := hφ_strict.hasStrictFDerivAt_equiv hc₀_ne
  refine ⟨Φ, by simpa [Φ, hφ_0] using (hφ_strict.eventually_left_inverse hc₀_ne).self_of_nhds,
    by simpa [Φ, hφ_0] using hinv.analyticAt_localInverse hφ_an,
    by simpa [Φ, hφ_0] using (hφ_strict.to_localInverse hc₀_ne).hasDerivAt, ?_⟩
  filter_upwards [show ∀ᶠ w in 𝓝 (0 : ℂ), φ (Φ w) = w by
      simpa [Φ, hφ_0] using hφ_strict.eventually_right_inverse hc₀_ne,
    (show Tendsto Φ (𝓝 (0 : ℂ)) (𝓝 (h₀ : ℂ)) by
      simpa [Φ, hφ_0] using hinv.localInverse_tendsto).eventually hφ_sq] with w hrw hzw
  rw [← hzw, hrw]

private theorem tendsto_stieltjesM_of_branch_sq {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 ≤ γ)
    {x₀ x : ℝ} {Φ w : ℂ → ℂ} (hw_cont : ContinuousAt w (x : ℂ))
    (hΦ_cont : ContinuousAt Φ (w (x : ℂ))) (hΦ_im : 0 < (Φ (w (x : ℂ))).im)
    (hzC_inv : ∀ᶠ ζ in 𝓝 (w (x : ℂ)), zC γ A B (Φ ζ) = (x₀ : ℂ) + ζ ^ 2)
    (hw_sq : ∀ᶠ z in 𝓝 (x : ℂ), w z ^ 2 = z - (x₀ : ℂ)) :
    Tendsto (stieltjesM γ A B) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
      (𝓝 (resolventTransform B (Φ (w (x : ℂ))))) := by
  have hcomp_cont : ContinuousAt (fun z : ℂ ↦ Φ (w z)) (x : ℂ) := hΦ_cont.comp hw_cont
  have hev_eq : (fun z : ℂ ↦ stieltjesM γ A B z) =ᶠ[𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)]
      fun z : ℂ ↦ resolventTransform B (Φ (w z)) := by
    filter_upwards [nhdsWithin_le_nhds ((Complex.continuous_im.continuousAt.comp
      hcomp_cont).eventually (isOpen_Ioi.mem_nhds hΦ_im)),
      nhdsWithin_le_nhds (hw_cont.tendsto.eventually hzC_inv), nhdsWithin_le_nhds hw_sq,
      self_mem_nhdsWithin] with z hz_im hzz hwz hz_pos
    symm; refine eq_stieltjesM_of_fixedPoint hγ hz_pos
      (MeasureTheory.im_resolventTransform_pos (IsProbabilityMeasure.ne_zero B) hz_im) ?_
    have hzC_eq : Φ (w z) + (γ : ℂ) * complexAuxP1 A (resolventTransform B (Φ (w z))) = z := by
      simpa [zC] using hzz.trans (by linear_combination hwz)
    dsimp [complexAuxP1] at hzC_eq; rw [show z - (γ : ℂ) *
      ∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * resolventTransform B (Φ (w z))) ∂A = Φ (w z) by
      linear_combination -hzC_eq]
  have hnotMem : Φ (w (x : ℂ)) ∉ algebraMap ℝ ℂ '' B.support := fun ⟨τ, _, hτ⟩ ↦
    hΦ_im.ne' (by rw [← hτ]; simp [Complex.coe_algebraMap])
  exact (((MeasureTheory.hasDerivAt_resolventTransform (Φ (w (x : ℂ))) hnotMem).continuousAt.comp
    (f := fun z : ℂ ↦ Φ (w z)) hcomp_cont).tendsto.mono_left nhdsWithin_le_nhds).congr'
    hev_eq.symm

private theorem eventually_pos_nhdsGT_of_hasDerivAt {g : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt g d 0) (hg0 : g 0 = 0) (hd_pos : 0 < d) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < g t := by
  have hlim := hd.tendsto_slope_zero_right; simp_rw [smul_eq_mul, hg0, sub_zero, zero_add] at hlim
  filter_upwards [(tendsto_order.mp hlim).1 0 hd_pos, self_mem_nhdsWithin] with t ht ht_pos
  have hpos : 0 < t * (t⁻¹ * g t) := mul_pos ht_pos ht
  rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hpos

private theorem sqrt_density_branch_aux {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ)
    {h₀ : ℝ} (hh₀ : h₀ ∈ supportDomainH A B) (hd1 : deriv (xMap γ A B) h₀ = 0)
    (hd2_ne : iteratedDeriv 2 (xMap γ A B) h₀ ≠ 0)
    {dir c₀ : ℂ} {s_rad sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (hdir_sq : dir ^ 2 = (sgn : ℂ)) (hdir_norm : ‖dir‖ = 1)
    (hs_rad : 0 < s_rad) (hc₀_sq : c₀ ^ 2 = ((iteratedDeriv 2 (xMap γ A B) h₀ : ℝ) : ℂ) / 2)
    (hc₀_inv_dir : c₀⁻¹ * dir = (Real.sqrt s_rad : ℂ) * I) :
    ∃ ε > 0, ∃ Q : ℝ → ℝ, AnalyticAt ℝ Q 0 ∧ Q 0 = 0 ∧
      HasDerivAt Q (Real.pi⁻¹ * Real.sqrt s_rad * ∫ τ : ℝ, ((τ - h₀) ^ 2)⁻¹ ∂B) 0 ∧
      ∀ x : ℝ, 0 < sgn * (x - xMap γ A B h₀) → sgn * (x - xMap γ A B h₀) < ε →
        Tendsto (stieltjesM γ A B) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (underlineM γ A B x)) ∧
        HasDerivAt (cdf (limitingMeasure γ A B)) (limitingDensity γ A B x) x ∧
        limitingDensity γ A B x = Q (Real.sqrt (sgn * (x - xMap γ A B h₀))) ∧
        0 < limitingDensity γ A B x := by
  have := isProbabilityMeasure_limitingMeasure (A := A) (B := B) hγ.le
  set x₀ : ℝ := xMap γ A B h₀
  obtain ⟨Φ, hΦ_0, hΦ_an, hΦ_d, hΦ_zC⟩ := exists_analytic_sqrt_inverse_xMap hh₀ hd1 hd2_ne hc₀_sq
  have hh₀_B : h₀ ∉ B.support := (mem_supportDomainH_iff.mp hh₀).1
  let Q : ℝ → ℝ := fun t ↦ Real.pi⁻¹ * (resolventTransform B (Φ ((t : ℂ) * dir))).im
  have hQ_an : AnalyticAt ℝ Q 0 := analyticAt_const.mul (((analyticAt_resolvent_of_notMem_support
    (μ := B) hh₀_B).comp_of_eq (hΦ_an.comp_of_eq (analyticAt_id.mul analyticAt_const) (by simp))
      (by simp [hΦ_0])).im_ofReal)
  have hQ_0 : Q 0 = 0 := by dsimp [Q]; simp [hΦ_0, ← ofReal_realStieltjesB_eq_resolventTransform]
  have hd_Φdir : HasDerivAt (fun w : ℂ ↦ Φ (w * dir)) ((Real.sqrt s_rad : ℂ) * I) 0 := by
    refine (hΦ_d.comp_of_eq (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).mul_const dir) (zero_mul dir).symm).congr_deriv ?_
    rw [one_mul, hc₀_inv_dir]
  have hd_qC : HasDerivAt (fun w : ℂ ↦ resolventTransform B (Φ (w * dir)))
      (((auxQ B 2 h₀ * Real.sqrt s_rad : ℝ) : ℂ) * I) 0 :=
    ((hasDerivAt_resolvent_of_notMem_support hh₀_B).comp_of_eq (0 : ℂ) hd_Φdir
      (by rw [zero_mul, hΦ_0])).congr_deriv (by push_cast; ring)
  have hQ_d : HasDerivAt Q (Real.pi⁻¹ * Real.sqrt s_rad * ∫ τ : ℝ, ((τ - h₀) ^ 2)⁻¹ ∂B) 0 :=
    ((by simpa using hasDerivAt_im_comp_ofReal hd_qC :
      HasDerivAt (fun t : ℝ ↦ (resolventTransform B (Φ ((t : ℂ) * dir))).im)
        (auxQ B 2 h₀ * Real.sqrt s_rad) 0).const_mul Real.pi⁻¹).congr_deriv
      (by rw [auxQ_apply]; ring)
  have hQ'_pos : 0 < Real.pi⁻¹ * Real.sqrt s_rad * ∫ τ : ℝ, ((τ - h₀) ^ 2)⁻¹ ∂B :=
    mul_pos (mul_pos (inv_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr hs_rad))
      (integral_inv_sq_pos_of_notMem_support_aux hh₀_B)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.mp (eventually_pos_nhdsGT_of_hasDerivAt
    (by simpa [hΦ_0] using hasDerivAt_im_comp_ofReal hd_Φdir :
      HasDerivAt (fun t : ℝ ↦ (Φ ((t : ℂ) * dir)).im) (Real.sqrt s_rad) 0)
    (by simp [hΦ_0]) (Real.sqrt_pos.mpr hs_rad))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.mp
    (eventually_pos_nhdsGT_of_hasDerivAt hQ_d hQ_0 hQ'_pos)
  obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.mem_nhds_iff.mp (hΦ_an.eventually_analyticAt.and hΦ_zC)
  set δ : ℝ := min δ₁ (min δ₂ δ₃); have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  refine ⟨δ ^ 2, sq_pos_of_pos hδ, Q, hQ_an, hQ_0, hQ_d, fun x hx_pos hx_lt ↦ ?_⟩
  set u : ℝ := sgn * (x - x₀); set t : ℝ := Real.sqrt u
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hx_pos
  have ht_lt : t < δ := (Real.sqrt_lt' hδ).mpr hx_lt
  have ht_ball : ∀ {r : ℝ}, δ ≤ r → t ∈ Metric.ball (0 : ℝ) r := fun hr ↦
    Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt.trans_le hr)
  have hΦ_im_pos : 0 < (Φ ((t : ℂ) * dir)).im := hball₁ ⟨ht_ball (min_le_left _ _), ht_pos⟩
  have hQ_t_pos : 0 < Q t := hball₂ ⟨ht_ball ((min_le_right _ _).trans (min_le_left _ _)), ht_pos⟩
  have htd_ball : (t : ℂ) * dir ∈ Metric.ball (0 : ℂ) δ₃ := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht_pos, hdir_norm, mul_one]
    exact ht_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hzC_inv : ∀ᶠ ζ in 𝓝 ((t : ℂ) * dir), zC γ A B (Φ ζ) = (x₀ : ℂ) + ζ ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds ((t : ℂ) * dir) (sub_pos.mpr
      (by simpa [Metric.mem_ball, dist_zero_right] using htd_ball))] with ζ hζ
    refine (hball₃ ?_).2; rw [Metric.mem_ball, dist_zero_right]
    have htri := norm_add_le (ζ - (t : ℂ) * dir) ((t : ℂ) * dir); rw [sub_add_cancel] at htri
    linarith [show ‖ζ - (t : ℂ) * dir‖ < δ₃ - ‖(t : ℂ) * dir‖ by
      simpa [Metric.mem_ball, dist_eq_norm] using hζ]
  let w : ℂ → ℂ := fun z ↦ dir * Complex.exp ((1 / 2 : ℂ) * Complex.log (dir ^ 2 * (z - (x₀ : ℂ))))
  have harg_val : dir ^ 2 * ((x : ℂ) - (x₀ : ℂ)) = (u : ℂ) := by
    rw [hdir_sq]; dsimp [u]; push_cast; ring
  have harg_slit : dir ^ 2 * ((x : ℂ) - (x₀ : ℂ)) ∈ Complex.slitPlane := by
    rw [harg_val]; simp [hx_pos]
  have hw_cont : ContinuousAt w (x : ℂ) :=
    (analyticAt_const.mul (analyticAt_const.mul ((analyticAt_const.mul
      (analyticAt_id.sub analyticAt_const)).clog harg_slit)).cexp).continuousAt
  have hw_val : w (x : ℂ) = (t : ℂ) * dir := by
    dsimp [w]; rw [harg_val, ← Complex.ofReal_log hx_pos.le,
      show (1 / 2 : ℂ) * (Real.log u : ℂ) = ((Real.log u / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, show Real.exp (Real.log u / 2) = t by
        rw [← Real.sqrt_sq (Real.exp_pos _).le, sq, ← Real.exp_add, add_halves,
          Real.exp_log hx_pos], mul_comm]
  have hw_sq : ∀ᶠ z in 𝓝 (x : ℂ), w z ^ 2 = z - (x₀ : ℂ) := by
    have hdir4 : dir ^ 4 = 1 := by
      rw [show dir ^ 4 = (dir ^ 2) ^ 2 by ring, hdir_sq]; rcases hsgn with rfl | rfl <;> norm_num
    filter_upwards [(continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).eventually_ne
      (Complex.slitPlane_ne_zero harg_slit)] with z hz
    dsimp [w]; rw [mul_pow, pow_two (Complex.exp _), ← Complex.exp_add, ← two_mul,
      show (2 : ℂ) * ((1 / 2 : ℂ) * Complex.log (dir ^ 2 * (z - (x₀ : ℂ)))) =
        Complex.log (dir ^ 2 * (z - (x₀ : ℂ))) by ring,
      Complex.exp_log (by simpa using hz)]
    linear_combination (z - (x₀ : ℂ)) * hdir4
  have hlim_st := tendsto_stieltjesM_of_branch_sq hγ.le hw_cont
    (hw_val ▸ (hball₃ htd_ball).1.continuousAt) (hw_val ▸ hΦ_im_pos) (hw_val ▸ hzC_inv) hw_sq
  rw [hw_val] at hlim_st
  have hund : underlineM γ A B x = resolventTransform B (Φ ((t : ℂ) * dir)) :=
    underlineM_eq_of_tendsto hlim_st
  have hdens : limitingDensity γ A B x = Q t := by rw [limitingDensity_apply, hund]
  refine ⟨hund ▸ hlim_st, ?_, hdens, hdens ▸ hQ_t_pos⟩
  have hlim_im : Tendsto (fun z : ℂ ↦ (resolventTransform (limitingMeasure γ A B) z).im)
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (resolventTransform B (Φ ((t : ℂ) * dir))).im) := by
    simpa [Function.comp_def, stieltjesM_def] using
      (Complex.continuous_im.continuousAt.tendsto.comp hlim_st)
  have hderiv := hasDerivAt_cdf_of_tendsto_im_stieltjes hlim_im
  rwa [← hund, ← limitingDensity_apply] at hderiv

/-! ### Public Theorem 5.1 -/

private theorem mem_support_of_limitingDensity_pos {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 ≤ γ) {x : ℝ}
    (hpos : 0 < limitingDensity γ A B x) : x ∈ (limitingMeasure γ A B).support := by
  rw [limitingDensity_apply] at hpos
  exact not_not.mp fun hnot ↦
    (mul_ne_zero_iff.mp hpos.ne').2 (underlineM_of_notMem_support hγ hnot).2

/-- Local-maximum case of Theorem 5.1: if `xMap γ A B`
attains a local maximum at `h₀ ∈ supportDomainH A B` (with `0 < γ` and `B` non-Dirac), then
`iteratedDeriv 2 (xMap γ A B) h₀ < 0`, `x₀ = xMap γ A B h₀` is a left endpoint of
`(limitingMeasure γ A B).support`, and for sufficiently small `ε > 0` the limiting density equals
`Q (Real.sqrt (x - x₀))` on `(x₀, x₀ + ε)` for a real-analytic function `Q` near `0` with
`Q 0 = 0` and `Q'(0) = π⁻¹ √(-2 / x''(h₀)) ∫ ((τ - h₀)²)⁻¹ dB(τ)`. -/
theorem behavior_near_boundary_localMax {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ)
    (hB_nd : ∀ b : ℝ, B ≠ Measure.dirac b) {h₀ : ℝ} (hh₀ : h₀ ∈ supportDomainH A B)
    (hmax : IsLocalMax (xMap γ A B) h₀) :
    iteratedDeriv 2 (xMap γ A B) h₀ < 0 ∧
      xMap γ A B h₀ ∈ (limitingMeasure γ A B).support ∧
      ∃ ε > 0,
        Set.Ioo (xMap γ A B h₀ - ε) (xMap γ A B h₀) ⊆ (limitingMeasure γ A B).supportᶜ ∧
        Set.Ico (xMap γ A B h₀) (xMap γ A B h₀ + ε) ⊆ (limitingMeasure γ A B).support ∧
        ∃ Q : ℝ → ℝ, AnalyticAt ℝ Q 0 ∧ Q 0 = 0 ∧
          HasDerivAt Q (Real.pi⁻¹ * Real.sqrt (-2 / iteratedDeriv 2 (xMap γ A B) h₀) *
            ∫ τ : ℝ, ((τ - h₀) ^ 2)⁻¹ ∂B) 0 ∧
          ∀ x ∈ Set.Ioo (xMap γ A B h₀) (xMap γ A B h₀ + ε),
            Tendsto (stieltjesM γ A B) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
              (𝓝 (underlineM γ A B x)) ∧
            HasDerivAt (cdf (limitingMeasure γ A B)) (limitingDensity γ A B x) x ∧
            limitingDensity γ A B x = Q (Real.sqrt (x - xMap γ A B h₀)) ∧
            0 < limitingDensity γ A B x := by
  have hd1 := hmax.deriv_eq_zero
  have hd2 := (iteratedDeriv_two_xMap_extr_aux hB_nd hh₀).1 hmax
  obtain ⟨hx₀_supp, ε₁, hε₁, hcompl⟩ :=
    endpoint_compl_and_mem_support_aux hγ hh₀ hd1 (Or.inr rfl) (by linarith)
  set d2 : ℝ := iteratedDeriv 2 (xMap γ A B) h₀; set c₀ : ℂ := -I * (Real.sqrt (-d2 / 2) : ℂ)
  have hc₀_sq : c₀ ^ 2 = (d2 : ℂ) / 2 := by
    dsimp [c₀]; rw [mul_pow, neg_sq, I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast; ring
  have hc₀_inv : c₀⁻¹ * 1 = (Real.sqrt (-2 / d2) : ℂ) * I := by
    rw [mul_one, show (-2 / d2 : ℝ) = (-d2 / 2)⁻¹ by ring, Real.sqrt_inv]
    refine inv_eq_of_mul_eq_one_right ?_; dsimp [c₀]
    rw [show -I * (Real.sqrt (-d2 / 2) : ℂ) * ((((Real.sqrt (-d2 / 2))⁻¹ : ℝ) : ℂ) * I) =
      -(I ^ 2) * ((Real.sqrt (-d2 / 2) * (Real.sqrt (-d2 / 2))⁻¹ : ℝ) : ℂ) by push_cast; ring,
      I_sq, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by linarith)).ne']; norm_num
  obtain ⟨ε₂, hε₂, Q, hQ_an, hQ_0, hQ_d, hbranch⟩ := sqrt_density_branch_aux hγ hh₀ hd1 hd2.ne
    (Or.inl rfl) (by norm_num) norm_one (div_pos_of_neg_of_neg (by norm_num) hd2) hc₀_sq hc₀_inv
  refine ⟨hd2, hx₀_supp, min ε₁ ε₂, lt_min hε₁ hε₂,
    fun x hx ↦ hcompl x (by linarith [hx.2]) (by linarith [hx.1, min_le_left ε₁ ε₂]), ?_,
    Q, hQ_an, hQ_0, hQ_d, fun x hx ↦ by
      simpa [one_mul] using hbranch x (by linarith [hx.1]) (by linarith [hx.2, min_le_right ε₁ ε₂])⟩
  rintro x ⟨hx_ge, hx_lt⟩
  exact (eq_or_lt_of_le hx_ge).elim (fun h ↦ h ▸ hx₀_supp) fun _ ↦
    mem_support_of_limitingDensity_pos hγ.le
      (hbranch x (by linarith) (by linarith [min_le_right ε₁ ε₂])).2.2.2

/-- Local-minimum case of Theorem 5.1: if `xMap γ A B`
attains a local minimum at `h₀ ∈ supportDomainH A B` (with `0 < γ` and `B` non-Dirac), then
`0 < iteratedDeriv 2 (xMap γ A B) h₀`, `x₀ = xMap γ A B h₀` is a right endpoint of
`(limitingMeasure γ A B).support`, and for sufficiently small `ε > 0` the limiting density equals
`Q (Real.sqrt (x₀ - x))` on `(x₀ - ε, x₀)` for a real-analytic function `Q` near `0` with
`Q 0 = 0` and `Q'(0) = π⁻¹ √(2 / x''(h₀)) ∫ ((τ - h₀)²)⁻¹ dB(τ)`. -/
theorem behavior_near_boundary_localMin {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ)
    (hB_nd : ∀ b : ℝ, B ≠ Measure.dirac b) {h₀ : ℝ} (hh₀ : h₀ ∈ supportDomainH A B)
    (hmin : IsLocalMin (xMap γ A B) h₀) :
    0 < iteratedDeriv 2 (xMap γ A B) h₀ ∧
      xMap γ A B h₀ ∈ (limitingMeasure γ A B).support ∧
      ∃ ε > 0,
        Set.Ioo (xMap γ A B h₀) (xMap γ A B h₀ + ε) ⊆ (limitingMeasure γ A B).supportᶜ ∧
        Set.Ioc (xMap γ A B h₀ - ε) (xMap γ A B h₀) ⊆ (limitingMeasure γ A B).support ∧
        ∃ Q : ℝ → ℝ, AnalyticAt ℝ Q 0 ∧ Q 0 = 0 ∧
          HasDerivAt Q (Real.pi⁻¹ * Real.sqrt (2 / iteratedDeriv 2 (xMap γ A B) h₀) *
            ∫ τ : ℝ, ((τ - h₀) ^ 2)⁻¹ ∂B) 0 ∧
          ∀ x ∈ Set.Ioo (xMap γ A B h₀ - ε) (xMap γ A B h₀),
            Tendsto (stieltjesM γ A B) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
              (𝓝 (underlineM γ A B x)) ∧
            HasDerivAt (cdf (limitingMeasure γ A B)) (limitingDensity γ A B x) x ∧
            limitingDensity γ A B x = Q (Real.sqrt (xMap γ A B h₀ - x)) ∧
            0 < limitingDensity γ A B x := by
  have hd1 := hmin.deriv_eq_zero
  have hd2 := (iteratedDeriv_two_xMap_extr_aux hB_nd hh₀).2 hmin
  obtain ⟨hx₀_supp, ε₁, hε₁, hcompl⟩ :=
    endpoint_compl_and_mem_support_aux hγ hh₀ hd1 (Or.inl rfl) (by linarith)
  set d2 : ℝ := iteratedDeriv 2 (xMap γ A B) h₀; set c₀ : ℂ := (Real.sqrt (d2 / 2) : ℂ)
  have hc₀_sq : c₀ ^ 2 = (d2 : ℂ) / 2 := by
    dsimp [c₀]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; rfl
  have hc₀_inv : c₀⁻¹ * I = (Real.sqrt (2 / d2) : ℂ) * I := by
    rw [show (2 / d2 : ℝ) = (d2 / 2)⁻¹ by ring, Real.sqrt_inv]; dsimp [c₀]; push_cast; rfl
  obtain ⟨ε₂, hε₂, Q, hQ_an, hQ_0, hQ_d, hbranch⟩ := sqrt_density_branch_aux hγ hh₀ hd1 hd2.ne'
    (Or.inr rfl) (by simp) norm_I (div_pos (by norm_num) hd2) hc₀_sq hc₀_inv
  refine ⟨hd2, hx₀_supp, min ε₁ ε₂, lt_min hε₁ hε₂,
    fun x hx ↦ hcompl x (by linarith [hx.1]) (by linarith [hx.2, min_le_left ε₁ ε₂]), ?_,
    Q, hQ_an, hQ_0, hQ_d, fun x hx ↦ by
      have heq : -1 * (x - xMap γ A B h₀) = xMap γ A B h₀ - x := by ring
      simpa [heq] using hbranch x (by linarith [hx.2]) (by linarith [hx.1, min_le_right ε₁ ε₂])⟩
  rintro x ⟨hx_gt, hx_le⟩
  exact (eq_or_lt_of_le hx_le).elim (fun h ↦ h ▸ hx₀_supp) fun _ ↦
    mem_support_of_limitingDensity_pos hγ.le
      (hbranch x (by linarith) (by linarith [min_le_right ε₁ ε₂])).2.2.2

/-- Combined Theorem 5.1: on an open subset
`I ⊆ supportDomainH A B`, any local maximum or local minimum `h₀ ∈ I` of `xMap γ A B` yields a
non-degenerate second derivative, a corresponding left or right endpoint of
`(limitingMeasure γ A B).support`, and real-analytic square-root density asymptotics for
`limitingDensity γ A B` inside the support near `xMap γ A B h₀`. -/
theorem behavior_near_boundary {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ)
    (hB_nd : ∀ b : ℝ, B ≠ Measure.dirac b) {I : Set ℝ} (hI : IsOpen I)
    (hI_sub : I ⊆ supportDomainH A B) {h₀ : ℝ} (hh₀ : h₀ ∈ I) :
    (IsLocalMaxOn (xMap γ A B) I h₀ →
      iteratedDeriv 2 (xMap γ A B) h₀ < 0 ∧
      xMap γ A B h₀ ∈ (limitingMeasure γ A B).support ∧
      ∃ ε > 0,
        Set.Ioo (xMap γ A B h₀ - ε) (xMap γ A B h₀) ⊆ (limitingMeasure γ A B).supportᶜ ∧
        Set.Ico (xMap γ A B h₀) (xMap γ A B h₀ + ε) ⊆ (limitingMeasure γ A B).support ∧
        ∃ Q : ℝ → ℝ, AnalyticAt ℝ Q 0 ∧ Q 0 = 0 ∧
          HasDerivAt Q (Real.pi⁻¹ * Real.sqrt (-2 / iteratedDeriv 2 (xMap γ A B) h₀) *
            ∫ τ : ℝ, ((τ - h₀) ^ 2)⁻¹ ∂B) 0 ∧
          ∀ x ∈ Set.Ioo (xMap γ A B h₀) (xMap γ A B h₀ + ε),
            Tendsto (stieltjesM γ A B) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
              (𝓝 (underlineM γ A B x)) ∧
            HasDerivAt (cdf (limitingMeasure γ A B)) (limitingDensity γ A B x) x ∧
            limitingDensity γ A B x = Q (Real.sqrt (x - xMap γ A B h₀)) ∧
            0 < limitingDensity γ A B x) ∧
    (IsLocalMinOn (xMap γ A B) I h₀ →
      0 < iteratedDeriv 2 (xMap γ A B) h₀ ∧
      xMap γ A B h₀ ∈ (limitingMeasure γ A B).support ∧
      ∃ ε > 0,
        Set.Ioo (xMap γ A B h₀) (xMap γ A B h₀ + ε) ⊆ (limitingMeasure γ A B).supportᶜ ∧
        Set.Ioc (xMap γ A B h₀ - ε) (xMap γ A B h₀) ⊆ (limitingMeasure γ A B).support ∧
        ∃ Q : ℝ → ℝ, AnalyticAt ℝ Q 0 ∧ Q 0 = 0 ∧
          HasDerivAt Q (Real.pi⁻¹ * Real.sqrt (2 / iteratedDeriv 2 (xMap γ A B) h₀) *
            ∫ τ : ℝ, ((τ - h₀) ^ 2)⁻¹ ∂B) 0 ∧
          ∀ x ∈ Set.Ioo (xMap γ A B h₀ - ε) (xMap γ A B h₀),
            Tendsto (stieltjesM γ A B) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
              (𝓝 (underlineM γ A B x)) ∧
            HasDerivAt (cdf (limitingMeasure γ A B)) (limitingDensity γ A B x) x ∧
            limitingDensity γ A B x = Q (Real.sqrt (xMap γ A B h₀ - x)) ∧
            0 < limitingDensity γ A B x) :=
  ⟨fun hmax ↦ behavior_near_boundary_localMax hγ hB_nd (hI_sub hh₀)
    (hmax.isLocalMax (hI.mem_nhds hh₀)),
   fun hmin ↦ behavior_near_boundary_localMin hγ hB_nd (hI_sub hh₀)
    (hmin.isLocalMin (hI.mem_nhds hh₀))⟩

/-! ### Joint intended-domain non-vacuity witnesses -/

private noncomputable def twoPointProb (a b : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b

private theorem isProbabilityMeasure_twoPointProb (a b : ℝ) :
    IsProbabilityMeasure (twoPointProb a b) := ⟨by
  rw [twoPointProb, add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
  simp [ENNReal.inv_two_add_inv_two]⟩

private theorem twoPointProb_singleton {a b c : ℝ} (hab : a ≠ b) :
    twoPointProb a b {c} = if c = a then 1 / 2 else if c = b then 1 / 2 else 0 := by
  rw [twoPointProb, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' a (measurableSet_singleton c),
    Measure.dirac_apply' b (measurableSet_singleton c)]
  rcases eq_or_ne c a with rfl | hca <;> rcases eq_or_ne c b with rfl | hcb
  · exact absurd rfl hab
  · simp [Ne.symm hcb]
  · simp [hca, Ne.symm hca]
  · simp [hca, hcb, Ne.symm hca, Ne.symm hcb]

private theorem twoPointProb_ne_dirac {a b : ℝ} (hab : a ≠ b) (c : ℝ) :
    twoPointProb a b ≠ Measure.dirac c := fun heq ↦ by
  have h := congrArg (fun μ : Measure ℝ ↦ μ (if c = a then {b} else {a})) heq
  by_cases hca : c = a
  · subst hca; simp [twoPointProb_singleton hab, hab, hab.symm] at h
  · simp [hca, twoPointProb_singleton hab] at h

private theorem integral_twoPointProb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a b : ℝ) (f : ℝ → E) :
    ∫ x : ℝ, f x ∂twoPointProb a b = (1 / 2 : ℝ) • f a + (1 / 2 : ℝ) • f b := by
  rw [twoPointProb, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_smul_measure, integral_dirac, integral_dirac]; simp

private theorem notMem_support_twoPointProb {a b x : ℝ} (hxa : x ≠ a) (hxb : x ≠ b) :
    x ∉ (twoPointProb a b).support := by
  refine Measure.notMem_support_iff_exists.mpr ⟨({a} ∪ {b} : Set ℝ)ᶜ,
    (isClosed_singleton.union isClosed_singleton).isOpen_compl.mem_nhds (by simp [hxa, hxb]), ?_⟩
  have hm : MeasurableSet (({a} ∪ {b} : Set ℝ)ᶜ) :=
    ((measurableSet_singleton a).union (measurableSet_singleton b)).compl
  rw [twoPointProb, add_apply, smul_apply, smul_apply, Measure.dirac_apply' a hm,
    Measure.dirac_apply' b hm]; simp

/-- Joint intended-domain non-vacuity witness for the standing hypotheses of the paper together
with `main_density_theorem` (at `2 ∈ nonsigSet B`), `limitingMeasure_singleton_pos_iff_and_eq`
(at `b = 1` where `0 < B.real {1} - γ * (1 - A.real {0})`), and `support_compl_characterization`
(at `h₀ = 4 ∈ supportDomainH A B` with `0 < deriv (xMap γ A B) 4`). -/
theorem nonvacuity_standing_and_support_witness :
    ∃ (γ : ℝ) (A B : Measure ℝ),
      IsProbabilityMeasure A ∧ IsProbabilityMeasure B ∧
      0 < γ ∧ A ≠ Measure.dirac 0 ∧ (∀ a : ℝ, B ≠ Measure.dirac a) ∧
      Integrable (fun u : ℝ ↦ u ^ 2) A ∧ (2 : ℝ) ∈ nonsigSet B ∧
      HasDerivAt (cdf (limitingMeasure γ A B)) (limitingDensity γ A B 2) 2 ∧
      0 < B.real {1} - γ * (1 - A.real {0}) ∧ 0 < (limitingMeasure γ A B).real {1} ∧
      (limitingMeasure γ A B).real {1} = B.real {1} - γ * (1 - A.real {0}) ∧
      ∃ h₀ ∈ supportDomainH A B,
        0 < deriv (xMap γ A B) h₀ ∧ xMap γ A B h₀ ∉ (limitingMeasure γ A B).support := by
  let A : Measure ℝ := twoPointProb 1 2; let B : Measure ℝ := twoPointProb (-1) 1
  have hA_prob := isProbabilityMeasure_twoPointProb 1 2
  have hB_prob := isProbabilityMeasure_twoPointProb (-1) 1
  have hγ : (0 : ℝ) < 1 / 4 := by norm_num
  have hA0 : A ≠ Measure.dirac 0 := twoPointProb_ne_dirac (by norm_num) 0
  have hB_nd : ∀ a : ℝ, B ≠ Measure.dirac a := twoPointProb_ne_dirac (by norm_num)
  have hA2 : Integrable (fun u : ℝ ↦ u ^ 2) A := integrable_add_measure.mpr
    ⟨(integrable_dirac (by simp)).smul_measure (by simp),
     (integrable_dirac (by simp)).smul_measure (by simp)⟩
  have h2_ns : (2 : ℝ) ∈ nonsigSet B := by
    rw [mem_nonsigSet_iff]; refine ⟨1 / 2, by norm_num, 2, fun z hz ↦ ?_⟩
    rw [mem_upperHalfNhd_iff] at hz; rw [resolventTransform_apply]
    have hres_eq : ∫ τ : ℝ, resolvent (R := ℝ) z τ ∂B =
        (1 / 2 : ℂ) * ((-1 : ℂ) - z)⁻¹ + (1 / 2 : ℂ) * ((1 : ℂ) - z)⁻¹ := by
      simpa [B, resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, real_smul] using
        integral_twoPointProb (-1) 1 (fun τ : ℝ ↦ resolvent (R := ℝ) z τ)
    have hdist : ∀ c : ℝ, 1 ≤ |c - 2| → (1 / 2 : ℝ) ≤ ‖(c : ℂ) - z‖ := fun c hc ↦ by
      have htri := norm_add_le ((c : ℂ) - z) (z - ((2 : ℝ) : ℂ))
      rw [sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htri
      have hnorm_le : ‖z - ((2 : ℝ) : ℂ)‖ ≤ 1 / 2 := by simpa using hz.1
      linarith
    rw [hres_eq]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_inv, norm_inv, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by simpa using hdist (-1) (by norm_num)),
      inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by simpa using hdist 1 (by norm_num))]
  have hmass_pos : 0 < B.real {1} - (1 / 4 : ℝ) * (1 - A.real {0}) := by
    rw [Measure.real_def, Measure.real_def, twoPointProb_singleton (by norm_num),
      twoPointProb_singleton (by norm_num)]; norm_num
  have hmain := main_density_theorem hγ hA0 hB_nd hA2
  have hpm := limitingMeasure_singleton_pos_iff_and_eq hγ 1 (A := A) (B := B)
  have hm4 : realStieltjesB B 4 = -4 / 15 := by
    rw [realStieltjesB_apply, integral_twoPointProb]; norm_num
  have h4_mem : (4 : ℝ) ∈ supportDomainH A B := mem_supportDomainH_iff.mpr
    ⟨notMem_support_twoPointProb (by norm_num) (by norm_num), mem_extDomainA_iff.mpr (Or.inr
      ⟨by rw [hm4]; norm_num,
        by rw [hm4]; norm_num; exact notMem_support_twoPointProb (by norm_num) (by norm_num)⟩)⟩
  have hd_pos : 0 < deriv (xMap (1 / 4) A B) 4 := by
    rw [deriv_xMap h4_mem, xMapDerivExpr_apply, hm4, integral_twoPointProb, integral_twoPointProb]
    norm_num
  exact ⟨1 / 4, A, B, hA_prob, hB_prob, hγ, hA0, hB_nd, hA2, h2_ns, hmain.2.2.1 2 h2_ns,
    hmass_pos, hpm.1.mpr hmass_pos, hpm.2.1 hmass_pos, 4, h4_mem, hd_pos,
    (support_compl_characterization hγ _).mpr ⟨4, h4_mem, rfl, hd_pos⟩⟩

/-- Joint intended-domain non-vacuity witness for Theorem 5.1 (`behavior_near_boundary`): on
`γ = 1`, `A = Measure.dirac 1`, and `B = (1/2) δ_{-1} + (1/2) δ_1`, `xMap γ A B` attains both an
interior local maximum on `Ioo (-2) (-101 / 100) ⊆ supportDomainH A B` and an interior local
minimum on `Ioo 2 10 ⊆ supportDomainH A B`, triggering both branches of Theorem 5.1. -/
theorem nonvacuity_boundary_behavior_witness :
    ∃ (γ : ℝ) (A B : Measure ℝ),
      IsProbabilityMeasure A ∧ IsProbabilityMeasure B ∧
      0 < γ ∧ A ≠ Measure.dirac 0 ∧ (∀ b : ℝ, B ≠ Measure.dirac b) ∧
      Integrable (fun u : ℝ ↦ u ^ 2) A ∧
      (∃ (I_max : Set ℝ) (h_max : ℝ), IsOpen I_max ∧ I_max ⊆ supportDomainH A B ∧
        h_max ∈ I_max ∧ IsLocalMaxOn (xMap γ A B) I_max h_max ∧
        iteratedDeriv 2 (xMap γ A B) h_max < 0 ∧
        xMap γ A B h_max ∈ (limitingMeasure γ A B).support) ∧
      (∃ (I_min : Set ℝ) (h_min : ℝ), IsOpen I_min ∧ I_min ⊆ supportDomainH A B ∧
        h_min ∈ I_min ∧ IsLocalMinOn (xMap γ A B) I_min h_min ∧
        0 < iteratedDeriv 2 (xMap γ A B) h_min ∧
        xMap γ A B h_min ∈ (limitingMeasure γ A B).support) := by
  let A : Measure ℝ := Measure.dirac 1; let B : Measure ℝ := twoPointProb (-1) 1
  have hB_prob := isProbabilityMeasure_twoPointProb (-1) 1
  have hA0 : A ≠ Measure.dirac 0 := fun heq ↦ by
    have h := congrArg (fun μ : Measure ℝ ↦ μ {1}) heq; simp [A] at h
  have hB_nd : ∀ b : ℝ, B ≠ Measure.dirac b := twoPointProb_ne_dirac (by norm_num)
  have hA2 : Integrable (fun u : ℝ ↦ u ^ 2) A := integrable_dirac (by simp)
  have hmem_H : ∀ h : ℝ, h ≠ 0 → h ≠ -1 → h ≠ 1 → h ^ 2 - h - 1 ≠ 0 →
      h ∈ supportDomainH A B ∧ xMap 1 A B h = h + (h ^ 2 - 1) / (h ^ 2 - h - 1) := by
    intro h hne0 hne1 hne2 hpoly
    have hden1 : h ^ 2 - 1 ≠ 0 :=
      fun h0 ↦ (eq_or_eq_neg_of_sq_eq_sq h 1 (by linarith)).elim hne2 hne1
    have hmB : realStieltjesB B h = -h / (h ^ 2 - 1) := by
      rw [realStieltjesB_apply, integral_twoPointProb]; simp only [smul_eq_mul]
      field_simp [sub_ne_zero.mpr hne1.symm, sub_ne_zero.mpr hne2.symm, hden1]; ring
    have hmA : realStieltjesB B h ∈ extDomainA A := by
      refine mem_extDomainA_iff.mpr
        (Or.inr ⟨by rw [hmB]; exact div_ne_zero (neg_ne_zero.mpr hne0) hden1, fun hsupp ↦ ?_⟩)
      have hne_1 : -(realStieltjesB B h)⁻¹ ≠ 1 := fun heq ↦ by
        have h' := congrArg Inv.inv heq; simp only [inv_neg, inv_inv, inv_one] at h'
        rw [hmB] at h'; field_simp [hne0, hden1] at h'; exact hpoly (by linarith)
      exact (Measure.notMem_support_iff_exists.mpr
        ⟨({1} : Set ℝ)ᶜ, isOpen_compl_singleton.mem_nhds hne_1, by simp [A]⟩) hsupp
    exact ⟨mem_supportDomainH_iff.mpr ⟨notMem_support_twoPointProb hne1 hne2, hmA⟩, by
      rw [xMap_apply, one_mul, integral_dirac, hmB]; field_simp [hden1, hpoly]; ring⟩
  have hval : ∀ {h : ℝ}, h ≠ 0 → h ≠ -1 → h ≠ 1 → h ^ 2 - h - 1 ≠ 0 →
      xMap 1 A B h = h + (h ^ 2 - 1) / (h ^ 2 - h - 1) :=
    fun {h} h0 h1 h2 hp ↦ (hmem_H h h0 h1 h2 hp).2
  refine ⟨1, A, B, Measure.dirac.isProbabilityMeasure, hB_prob, one_pos, hA0, hB_nd, hA2, ?_, ?_⟩
  · have hIcc : Set.Icc (-2 : ℝ) (-101 / 100) ⊆ supportDomainH A B := fun h hh ↦ (hmem_H h
      (by linarith [hh.2]) (by linarith [hh.2]) (by linarith [hh.2]) (by nlinarith only [hh.2])).1
    obtain ⟨h_max, hh_mem, hh_isMax⟩ := isCompact_Icc.exists_isMaxOn
      (⟨-6 / 5, by norm_num⟩ : (Set.Icc (-2 : ℝ) (-101 / 100)).Nonempty)
      (fun h hh ↦ (analyticOnNhd_xMap 1 h (hIcc hh)).continuousAt.continuousWithinAt)
    have hpts : xMap 1 A B (-2) < xMap 1 A B (-6 / 5) ∧
        xMap 1 A B (-101 / 100) < xMap 1 A B (-6 / 5) := by
      rw [hval (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hval (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hval (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    have hh_Ioo : h_max ∈ Set.Ioo (-2 : ℝ) (-101 / 100) :=
      ⟨lt_of_le_of_ne hh_mem.1 fun e ↦ by
          linarith [e ▸ isMaxOn_iff.mp hh_isMax (-6 / 5) ⟨by norm_num, by norm_num⟩, hpts.1],
       lt_of_le_of_ne hh_mem.2 fun e ↦ by
          linarith [e ▸ isMaxOn_iff.mp hh_isMax (-6 / 5) ⟨by norm_num, by norm_num⟩, hpts.2]⟩
    have hloc : IsLocalMaxOn (xMap 1 A B) (Set.Ioo (-2) (-101 / 100)) h_max :=
      (hh_isMax.of_subset Set.Ioo_subset_Icc_self).isLocalMaxOn
    have hthm := (behavior_near_boundary one_pos hB_nd isOpen_Ioo
      (Set.Ioo_subset_Icc_self.trans hIcc) hh_Ioo).1 hloc
    exact ⟨_, h_max, isOpen_Ioo, Set.Ioo_subset_Icc_self.trans hIcc, hh_Ioo, hloc, hthm.1, hthm.2.1⟩
  · have hIcc : Set.Icc (2 : ℝ) 10 ⊆ supportDomainH A B := fun h hh ↦ (hmem_H h
      (by linarith [hh.1]) (by linarith [hh.1]) (by linarith [hh.1]) (by nlinarith only [hh.1])).1
    obtain ⟨h_min, hh_mem, hh_isMin⟩ := isCompact_Icc.exists_isMinOn
      (⟨3, by norm_num⟩ : (Set.Icc (2 : ℝ) 10).Nonempty)
      (fun h hh ↦ (analyticOnNhd_xMap 1 h (hIcc hh)).continuousAt.continuousWithinAt)
    have hpts : xMap 1 A B 3 < xMap 1 A B 2 ∧ xMap 1 A B 3 < xMap 1 A B 10 := by
      rw [hval (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hval (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hval (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    have hh_Ioo : h_min ∈ Set.Ioo (2 : ℝ) 10 :=
      ⟨lt_of_le_of_ne hh_mem.1 fun e ↦ by
          linarith [e ▸ isMinOn_iff.mp hh_isMin 3 ⟨by norm_num, by norm_num⟩, hpts.1],
       lt_of_le_of_ne hh_mem.2 fun e ↦ by
          linarith [e ▸ isMinOn_iff.mp hh_isMin 3 ⟨by norm_num, by norm_num⟩, hpts.2]⟩
    have hloc : IsLocalMinOn (xMap 1 A B) (Set.Ioo 2 10) h_min :=
      (hh_isMin.of_subset Set.Ioo_subset_Icc_self).isLocalMinOn
    have hthm := (behavior_near_boundary one_pos hB_nd isOpen_Ioo
      (Set.Ioo_subset_Icc_self.trans hIcc) hh_Ioo).2 hloc
    exact ⟨_, h_min, isOpen_Ioo, Set.Ioo_subset_Icc_self.trans hIcc, hh_Ioo, hloc, hthm.1, hthm.2.1⟩

end Papers.arxiv_2408_10068
