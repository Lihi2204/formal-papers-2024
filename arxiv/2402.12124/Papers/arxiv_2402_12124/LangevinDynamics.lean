module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex V. Plyukhin, "Brownian oscillator with
   time-dependent strength: a delta function protocol", arXiv:2402.12124 (v1),
   https://arxiv.org/abs/2402.12124v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12124.Defs
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Generalized Langevin Dynamics, Laplace Identities, and Initial Slip (`arXiv:2402.12124v1`)

Formalization of Sections 3, 4, and 8 (Eqs. 38–52, 87) of Alex V. Plyukhin,
*Brownian oscillator with time-dependent strength: A delta function protocol*
(`arXiv:2402.12124v1`):

## Main declarations

- `relaxation_integrated_volterra`, `relaxation_memory_conv_G₀`, `relaxation_S₀_volterra`,
  `laplaceTransform_R₀`, `laplaceTransform_S₀_rel`, `laplaceTransform_G₀_mul`,
  `laplaceTransform_S₀`: relaxation system Volterra identities and Laplace-domain algebraic
  formulas in terms of `LaplaceTransform.realLaplaceTransform` (Eqs. 45–46, 49).
- `gleDisplacement_deriv`, `gleDisplacement_solves_gle`, `gleDisplacement_zero`,
  `gleDisplacement_continuous`, `gleVelocity_zero`, `gleVelocity_tendsto_zero_right`,
  `gle_midpoint_microWork`: forced GLE solution $q(t)$, velocity jump $v(0^+) = v(0^-) -
  \frac{a}{m}q(0)$, continuity of $q(t)$ at $t = 0^+$, and midpoint Dirac-delta work evaluation
  (Eqs. 39, 42, 44, 49–52).
- `gleInitialSlipDisplacement_zero`, `gleInitialSlipDisplacement_deriv`,
  `gleInitialSlipDisplacement_solves_gle`, `gleInitialSlipVelocity_zero`,
  `gleInitialSlipVelocity_tendsto_zero_right`, `gleInitialSlip_midpoint_work`: GLE trajectory
  and work invariance under the initial-slip forcing $-m K(t) q(0)$ (Eq. 87).

## Source correspondence

- Section 3 (`main.tex` lines 344–412) & Section 4 (`main.tex` lines 420–535):
  Eqs. (`work_method2`), (`aux2`), (`gle2`), (`sol`), (`GS`), (`R`), (`relaxation_initial`),
  (`derivatives`), (`v`), (`v_discont`), and midpoint work derivation.
- Section 8 (`main.tex` lines 947–957): initial-slip GLE Eq. (`gle4`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2402_12124

open Filter MeasureTheory Set Topology

/-! ### Private Smoothness, Parametric-Integral, and Convolution Helpers -/

private lemma continuous_of_hasDerivAt {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) :
    Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (h x).continuousAt

private lemma relaxation_G₀_hasDerivAt {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) (t : ℝ) : HasDerivAt G₀ (R₀ t) t := by
  have hd := (h.hG₀_smooth.differentiable (by decide) t).hasDerivAt; rwa [h.hG₀_deriv t] at hd

private lemma relaxation_S₀_hasDerivAt {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) (t : ℝ) : HasDerivAt S₀ (-ω₀ ^ 2 * G₀ t) t := by
  have hd := (h.hS₀_smooth.differentiable (by decide) t).hasDerivAt; rwa [h.hS₀_deriv t] at hd

private lemma relaxation_R₀_hasDerivAt {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) (t : ℝ) : HasDerivAt R₀ (deriv R₀ t) t :=
  (h.hR₀_smooth.differentiable one_ne_zero t).hasDerivAt

private lemma relaxation_R₀_deriv_continuous {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) : Continuous (deriv R₀) :=
  (contDiff_one_iff_deriv.mp h.hR₀_smooth).2

private lemma relaxation_G₀_continuous {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) : Continuous G₀ :=
  continuous_of_hasDerivAt (relaxation_G₀_hasDerivAt h)

private lemma relaxation_S₀_continuous {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) : Continuous S₀ :=
  continuous_of_hasDerivAt (relaxation_S₀_hasDerivAt h)

private lemma relaxation_R₀_continuous {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) : Continuous R₀ :=
  continuous_of_hasDerivAt (relaxation_R₀_hasDerivAt h)


private lemma integral_eq_sub_of_hasDerivAt_cont {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') (a b : ℝ) :
    ∫ x in a..b, f' x = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hf x) (hf'.intervalIntegrable a b)

private lemma abs_intervalIntegral_le {f : ℝ → ℝ} {a b C : ℝ} (hf : ∀ x ∈ uIcc a b, |f x| ≤ C) :
    |∫ x in a..b, f x| ≤ C * |b - a| := by
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (f := f)
    (a := a) (b := b) (C := C) fun x hx ↦ by
      simpa [Real.norm_eq_abs] using hf x (uIoc_subset_uIcc hx)


private lemma abs_sub_le_of_mem_uIcc {a b z : ℝ} (hz : z ∈ uIcc a b) : |z - a| ≤ |b - a| := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h] at hz
    rw [abs_of_nonneg (by linarith [hz.1]), abs_of_nonneg (by linarith)]; linarith [hz.2]
  · rw [uIcc_of_ge h] at hz
    rw [abs_of_nonpos (by linarith [hz.2]), abs_of_nonpos (by linarith)]; linarith [hz.1]

private lemma hasDerivAt_integral_param_right {b : ℝ → ℝ} {b' y₀ : ℝ}
    (hb : HasDerivAt b b' y₀) {F F' : ℝ → ℝ → ℝ}
    (hF_cont : Continuous (Function.uncurry F)) (hF'_cont : Continuous (Function.uncurry F'))
    (hF_deriv : ∀ y z, HasDerivAt (fun x ↦ F x z) (F' y z) y) :
    HasDerivAt (fun y ↦ ∫ z in (0 : ℝ)..(b y), F y z)
      (F y₀ (b y₀) * b' + ∫ z in (0 : ℝ)..(b y₀), F' y₀ z) y₀ := by
  have hF_y : ∀ y, Continuous (F y) := fun y ↦ hF_cont.comp (continuous_const.prodMk continuous_id)
  have h_fixed : HasDerivAt (fun y ↦ ∫ z in (0 : ℝ)..(b y₀), F y z)
      (∫ z in (0 : ℝ)..(b y₀), F' y₀ z) y₀ := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
      hF'_cont.continuousOn (s := Icc (y₀ - 1) (y₀ + 1) ×ˢ uIcc 0 (b y₀))
    have hp := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (μ := volume.restrict (uIoc 0 (b y₀))) (x₀ := y₀) (s := Ioo (y₀ - 1) (y₀ + 1))
      (bound := fun _ ↦ max C 0) (Ioo_mem_nhds (by linarith) (by linarith))
      (Filter.Eventually.of_forall fun y ↦ (hF_y y).aestronglyMeasurable)
      ((hF_y y₀).integrableOn_uIoc)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_uIoc).mono fun z hz y hy ↦
        (hC (y, z) ⟨Ioo_subset_Icc_self hy, uIoc_subset_uIcc hz⟩).trans (le_max_left C 0))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (Filter.Eventually.of_forall fun z y _ ↦ hF_deriv y z)
    rcases le_total 0 (b y₀) with hle | hge
    · simpa only [uIoc_of_le hle, intervalIntegral.integral_of_le hle] using hp.2
    · convert hp.2.neg using 1
      · ext y; simp only [Pi.neg_apply, intervalIntegral.integral_of_ge hge, uIoc_of_ge hge]
      · simp only [intervalIntegral.integral_of_ge hge, uIoc_of_ge hge]
  have h_tail : HasDerivAt (fun y ↦ ∫ z in (b y₀)..(b y), F y z) (F y₀ (b y₀) * b') y₀ := by
    rw [hasDerivAt_iff_tendsto]; refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    set L := |b'| + 1; set η := ε / (2 * L)
    have hL_pos : 0 < L := by positivity
    have hη_pos : 0 < η := by positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := (Metric.nhds_basis_ball (x := (y₀, b y₀))).mem_iff.mp
      (Metric.tendsto_nhds.mp hF_cont.continuousAt η hη_pos)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := (Metric.nhds_basis_ball (x := y₀)).mem_iff.mp
      (Metric.tendsto_nhds.mp hb.continuousAt δ₁ hδ₁_pos)
    have hb_slope := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto.mp hb)
      (min 1 (ε / (2 * (|F y₀ (b y₀)| + 1)))) (lt_min zero_lt_one (by positivity))
    filter_upwards [Metric.ball_mem_nhds y₀ (lt_min hδ₁_pos hδ₂_pos), hb_slope] with y hy hslope
    by_cases hy0 : y = y₀
    · subst hy0; simp [hε]
    · simp only [Metric.mem_ball, lt_min_iff, dist_zero_right, norm_mul, norm_inv,
        smul_eq_mul, Real.norm_eq_abs, abs_abs] at hy hslope
      have hy0_ne : y - y₀ ≠ 0 := sub_ne_zero.mpr hy0
      have hb_diff : |b y - b y₀| ≤ L * |y - y₀| := by
        have hlt := hslope.1.le; rw [inv_mul_le_iff₀ (abs_pos.mpr hy0_ne)] at hlt
        have := abs_add_le (b y - b y₀ - (y - y₀) * b') ((y - y₀) * b')
        rw [sub_add_cancel, abs_mul] at this; dsimp [L]; nlinarith [abs_nonneg (y - y₀)]
      have h_eq : (∫ z in (b y₀)..(b y), F y z) - (y - y₀) * (F y₀ (b y₀) * b') =
          (∫ z in (b y₀)..(b y), (F y z - F y₀ (b y₀))) +
            ((b y - b y₀) - (y - y₀) * b') * F y₀ (b y₀) := by
        rw [intervalIntegral.integral_sub ((hF_y y).intervalIntegrable _ _)
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]; ring
      simp only [intervalIntegral.integral_same, sub_zero, dist_zero_right, norm_mul, norm_inv,
        smul_eq_mul, Real.norm_eq_abs, abs_abs]
      rw [h_eq]
      have h_int_b : |∫ z in (b y₀)..(b y), (F y z - F y₀ (b y₀))| ≤ η * |b y - b y₀| := by
        refine abs_intervalIntegral_le fun z hz ↦ ?_
        have hzb : dist z (b y₀) < δ₁ := by
          rw [Real.dist_eq]
          exact (abs_sub_le_of_mem_uIcc hz).trans_lt (hδ₂ (Metric.mem_ball.mpr hy.2))
        have hdist := hδ₁ (show (y, z) ∈ Metric.ball (y₀, b y₀) δ₁ from
          Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt hy.1 hzb))
        simpa [Real.dist_eq] using hdist.le
      have h_rem_b : |((b y - b y₀) - (y - y₀) * b') * F y₀ (b y₀)| < (ε / 2) * |y - y₀| := by
        rw [abs_mul]; have hlt := hslope.2; rw [inv_mul_lt_iff₀ (abs_pos.mpr hy0_ne)] at hlt
        have hne : |F y₀ (b y₀)| + 1 ≠ 0 := by positivity
        have hlt2 : |b y - b y₀ - (y - y₀) * b'| * (|F y₀ (b y₀)| + 1) <
            (ε / 2) * |y - y₀| := by
          calc _ < (|y - y₀| * (ε / (2 * (|F y₀ (b y₀)| + 1)))) * (|F y₀ (b y₀)| + 1) := by gcongr
            _ = (ε / 2) * |y - y₀| := by field_simp
        nlinarith [abs_nonneg (b y - b y₀ - (y - y₀) * b')]
      have hne : |y - y₀| ≠ 0 := abs_ne_zero.mpr hy0_ne; have hLne : L ≠ 0 := hL_pos.ne'
      have hbound : |(∫ z in (b y₀)..(b y), (F y z - F y₀ (b y₀))) +
          ((b y - b y₀) - (y - y₀) * b') * F y₀ (b y₀)| <
          η * (L * |y - y₀|) + (ε / 2) * |y - y₀| := by
        have := abs_add_le (∫ z in (b y₀)..(b y), (F y z - F y₀ (b y₀)))
          (((b y - b y₀) - (y - y₀) * b') * F y₀ (b y₀))
        nlinarith [h_int_b, h_rem_b, hb_diff]
      calc |y - y₀|⁻¹ * _ < |y - y₀|⁻¹ * (η * (L * |y - y₀|) + (ε / 2) * |y - y₀|) := by gcongr
        _ = ε := by dsimp [η]; field_simp; ring
  have hsum := h_fixed.add h_tail
  have heq_int : ((fun y ↦ ∫ z in (0 : ℝ)..(b y₀), F y z) +
      fun y ↦ ∫ z in (b y₀)..(b y), F y z) = fun y ↦ ∫ z in (0 : ℝ)..(b y), F y z := by
    ext y; exact intervalIntegral.integral_add_adjacent_intervals
      ((hF_y y).intervalIntegrable 0 (b y₀)) ((hF_y y).intervalIntegrable (b y₀) (b y))
  rw [heq_int, add_comm] at hsum; exact hsum

private lemma hasDerivAt_convolution {B B' A : ℝ → ℝ}
    (hB : ∀ x, HasDerivAt B (B' x) x) (hB' : Continuous B') (hA : Continuous A) (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ τ in (0 : ℝ)..t, B (t - τ) * A τ)
      (B 0 * A t + ∫ τ in (0 : ℝ)..t, B' (t - τ) * A τ) t := by
  have hB_cont := continuous_of_hasDerivAt hB
  have hd := hasDerivAt_integral_param_right (hasDerivAt_id (x := t))
    (F := fun y τ ↦ B (y - τ) * A τ) (F' := fun y τ ↦ B' (y - τ) * A τ)
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop)
    fun y τ ↦ by
      simpa [Function.comp_def] using
        ((hB (y - τ)).comp y ((hasDerivAt_id (x := y)).sub_const τ)).mul_const (A τ)
  simpa only [id_eq, sub_self, mul_one] using hd

private lemma continuous_convolution {B B' A : ℝ → ℝ}
    (hB : ∀ x, HasDerivAt B (B' x) x) (hB' : Continuous B') (hA : Continuous A) :
    Continuous (fun t ↦ ∫ τ in (0 : ℝ)..t, B (t - τ) * A τ) :=
  continuous_of_hasDerivAt (hasDerivAt_convolution hB hB' hA)

private lemma integrable_uncurry_uIoc_prod {H : ℝ → ℝ → ℝ} (hH : Continuous (Function.uncurry H))
    (s : ℝ) : Integrable (Function.uncurry H)
      ((volume.restrict (uIoc (0 : ℝ) s)).prod (volume.restrict (uIoc (0 : ℝ) s))) := by
  obtain ⟨C, hC⟩ := (isCompact_uIcc.prod isCompact_uIcc).exists_bound_of_continuousOn
    hH.continuousOn (s := uIcc 0 s ×ˢ uIcc 0 s)
  rw [Measure.prod_restrict]
  have : IsFiniteMeasure ((volume.prod volume).restrict (uIoc (0 : ℝ) s ×ˢ uIoc (0 : ℝ) s)) :=
    ⟨by simp [ENNReal.mul_lt_top]⟩
  refine Integrable.of_bound hH.aestronglyMeasurable (max C 0) ?_
  filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod measurableSet_uIoc)] with p hp
  exact (hC p ⟨uIoc_subset_uIcc hp.1, uIoc_subset_uIcc hp.2⟩).trans (le_max_left C 0)

private lemma triangle_indicator_integrable {H : ℝ → ℝ → ℝ}
    (hH : Continuous (Function.uncurry H)) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (Function.uncurry fun τ τ' ↦ if τ' < τ then H τ τ' else 0)
      ((volume.restrict (Ioc (0 : ℝ) s)).prod (volume.restrict (Ioc (0 : ℝ) s))) := by
  rw [show (Function.uncurry fun τ τ' ↦ if τ' < τ then H τ τ' else 0) =
    {p : ℝ × ℝ | p.2 < p.1}.indicator (Function.uncurry H) by ext ⟨τ, τ'⟩; simp [Set.indicator],
    ← uIoc_of_le hs]
  exact (integrable_uncurry_uIoc_prod hH s).indicator
    (measurableSet_lt measurable_snd measurable_fst)

private lemma lower_triangle_inner (H : ℝ → ℝ → ℝ) {s τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) s) :
    (∫ τ', (if τ' < τ then H τ τ' else 0) ∂(volume.restrict (Ioc (0 : ℝ) s))) =
      ∫ τ' in (0 : ℝ)..τ, H τ τ' := by
  rw [show (fun τ' ↦ if τ' < τ then H τ τ' else 0) = (Iio τ).indicator (fun τ' ↦ H τ τ') by
    ext τ'; simp [Set.indicator], integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio,
    show Iio τ ∩ Ioc (0 : ℝ) s = Ioo (0 : ℝ) τ by
      ext τ'; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hτ.2⟩⟩,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.1.le]

private lemma integral_triangle_swap {H : ℝ → ℝ → ℝ} (hH : Continuous (Function.uncurry H))
    {s : ℝ} (hs : 0 ≤ s) :
    (∫ τ in (0 : ℝ)..s, ∫ τ' in (0 : ℝ)..τ, H τ τ') =
      ∫ τ' in (0 : ℝ)..s, ∫ τ in τ'..s, H τ τ' := by
  let μ := volume.restrict (Ioc (0 : ℝ) s)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hlhs : (∫ τ, ∫ τ', (if τ' < τ then H τ τ' else 0) ∂μ ∂μ) =
      ∫ τ in (0 : ℝ)..s, ∫ τ' in (0 : ℝ)..τ, H τ τ' := by
    rw [intervalIntegral.integral_of_le hs]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ lower_triangle_inner H hτ
  have hrhs : (∫ τ', ∫ τ, (if τ' < τ then H τ τ' else 0) ∂μ ∂μ) =
      ∫ τ' in (0 : ℝ)..s, ∫ τ in τ'..s, H τ τ' := by
    rw [intervalIntegral.integral_of_le hs]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ' hτ' ↦ ?_
    dsimp [μ]; rw [show (fun τ ↦ if τ' < τ then H τ τ' else 0) =
        (Ioi τ').indicator (fun τ ↦ H τ τ') by ext τ; simp [Set.indicator],
      integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      show Ioi τ' ∩ Ioc (0 : ℝ) s = Ioc τ' s by
        ext τ; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_trans hτ'.1 h1, h2⟩⟩,
      ← intervalIntegral.integral_of_le hτ'.2]
  rw [← hlhs, ← hrhs, integral_integral_swap (triangle_indicator_integrable hH hs)]


private lemma integral_Ioi_comp_sub_right (g : ℝ → ℝ) (τ : ℝ) :
    (∫ t in Ioi τ, g (t - τ)) = ∫ u in Ioi (0 : ℝ), g u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_sub_right_eq_self (fun t ↦ (Ioi (0 : ℝ)).indicator g t) τ]
  congr 1; ext t; simp only [Set.indicator, mem_Ioi, sub_pos]

private lemma integrableOn_Ioi_comp_sub_right (g : ℝ → ℝ) (τ : ℝ) :
    IntegrableOn (fun t ↦ g (t - τ)) (Ioi τ) ↔ IntegrableOn g (Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Ioi]
  have hmp : MeasurePreserving (fun t : ℝ ↦ t - τ) volume volume :=
    measurePreserving_sub_right volume τ
  have heq : ((Ioi τ).indicator fun t ↦ g (t - τ)) =
      ((Ioi (0 : ℝ)).indicator g) ∘ (fun t : ℝ ↦ t - τ) := by
    ext t; simp [Set.indicator]
  rw [heq]
  exact hmp.integrable_comp_emb (Homeomorph.subRight τ).measurableEmbedding


public section

/-! ### Section 4: Relaxation System Volterra and Laplace-Domain Identities (Eqs. 45–49) -/

/-- Integrated Volterra equation
$R_0(t) + \int_0^t K(t-\tau)G_0(\tau)\,d\tau + \omega_0^2 \int_0^t G_0(\tau)\,d\tau = 1$
for a generalized Langevin relaxation system (Section 4 of `arXiv:2402.12124v1`). -/
theorem relaxation_integrated_volterra {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) (hK : Continuous K) (t : ℝ) :
    R₀ t + (∫ τ in (0 : ℝ)..t, K (t - τ) * G₀ τ) + ω₀ ^ 2 * (∫ τ in (0 : ℝ)..t, G₀ τ) = 1 := by
  let F : ℝ → ℝ := fun s ↦ R₀ s + (∫ τ in (0 : ℝ)..s, G₀ (s - τ) * K τ) +
    ω₀ ^ 2 * (∫ τ in (0 : ℝ)..s, G₀ τ)
  have hGc := relaxation_G₀_continuous h
  have hF_deriv : ∀ s : ℝ, HasDerivAt F 0 s := fun s ↦ by
    have h3 : HasDerivAt (fun u ↦ ∫ τ in (0 : ℝ)..u, G₀ τ) (G₀ s) s :=
      intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable 0 s)
        hGc.aestronglyMeasurable.stronglyMeasurableAtFilter hGc.continuousAt
    convert ((relaxation_R₀_hasDerivAt h s).add
      (hasDerivAt_convolution (relaxation_G₀_hasDerivAt h) (relaxation_R₀_continuous h) hK s)).add
      (h3.const_mul (ω₀ ^ 2)) using 1
    have hswap : (∫ τ in (0 : ℝ)..s, R₀ (s - τ) * K τ) = ∫ τ in (0 : ℝ)..s, K (s - τ) * R₀ τ := by
      simpa [sub_zero, sub_self, mul_comm] using
        intervalIntegral.integral_comp_sub_left (fun u ↦ R₀ u * K (s - u)) s (a := 0) (b := s)
    rw [h.hG₀_zero, zero_mul, zero_add, hswap]; exact (h.hR₀_volterra s).symm
  have hF_const := is_const_of_deriv_eq_zero
    (fun s ↦ (hF_deriv s).differentiableAt) (fun s ↦ (hF_deriv s).deriv) t 0
  have hswap_t : (∫ τ in (0 : ℝ)..t, K (t - τ) * G₀ τ) = ∫ τ in (0 : ℝ)..t, G₀ (t - τ) * K τ := by
    simpa [sub_zero, sub_self, mul_comm] using
      intervalIntegral.integral_comp_sub_left (fun u ↦ K u * G₀ (t - u)) t (a := 0) (b := t)
  have h0 : F 0 = 1 := by simp [F, h.hR₀_zero]
  dsimp [F] at hF_const; rw [hswap_t]; linarith

/-- Memory convolution identity $\int_0^t K(t-\tau)G_0(\tau)\,d\tau = S_0(t) - R_0(t)$ for a
generalized Langevin relaxation system (Section 4 of `arXiv:2402.12124v1`). -/
theorem relaxation_memory_conv_G₀ {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) (hK : Continuous K) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, K (t - τ) * G₀ τ = S₀ t - R₀ t := by
  have hGc := relaxation_G₀_continuous h
  have hftc := integral_eq_sub_of_hasDerivAt_cont (relaxation_S₀_hasDerivAt h) (by fun_prop) 0 t
  rw [intervalIntegral.integral_const_mul, h.hS₀_zero] at hftc
  linarith [relaxation_integrated_volterra h hK t]

/-- Second-order Volterra integro-differential equation
$\ddot S_0(t) + \int_0^t K(t-\tau)\dot S_0(\tau)\,d\tau + \omega_0^2 S_0(t) = 0$
(Section 4 of `arXiv:2402.12124v1`). -/
theorem relaxation_S₀_volterra {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) (hK : Continuous K) (t : ℝ) :
    deriv (deriv S₀) t + (∫ τ in (0 : ℝ)..t, K (t - τ) * deriv S₀ τ) + ω₀ ^ 2 * S₀ t = 0 := by
  have hd2 : HasDerivAt (deriv S₀) (-ω₀ ^ 2 * R₀ t) t := by
    rw [funext h.hS₀_deriv]; exact (relaxation_G₀_hasDerivAt h t).const_mul (-ω₀ ^ 2)
  rw [hd2.deriv, show (fun τ ↦ K (t - τ) * deriv S₀ τ) = fun τ ↦ -ω₀ ^ 2 * (K (t - τ) * G₀ τ) by
    ext τ; rw [h.hS₀_deriv τ]; ring,
    intervalIntegral.integral_const_mul, relaxation_memory_conv_G₀ h hK t]; ring

private lemma realLaplaceTransform_deriv {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') {s : ℝ}
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0))
    (hf'_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * f' t) (Ioi 0))
    (hf_lim : Tendsto (fun t ↦ Real.exp (-s * t) * f t) atTop (nhds 0)) :
    LaplaceTransform.realLaplaceTransform f' s =
      s * LaplaceTransform.realLaplaceTransform f s - f 0 := by
  have hibp : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, Real.exp (-s * t) * f' t =
      Real.exp (-s * T) * f T - f 0 + s * ∫ t in (0 : ℝ)..T, Real.exp (-s * t) * f t := fun T ↦ by
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t ↦ Real.exp (-s * t)) (u' := fun t ↦ -s * Real.exp (-s * t))
      (v := f) (v' := f') (a := 0) (b := T)
      (fun t _ ↦ by simpa [mul_comm] using ((hasDerivAt_id (x := t)).const_mul (-s)).exp)
      (fun t _ ↦ hf t) ((by fun_prop : Continuous _).intervalIntegrable 0 T)
      (hf'.intervalIntegrable 0 T)
    simp only [mul_zero, Real.exp_zero, one_mul] at hparts
    rw [show (fun t ↦ -s * Real.exp (-s * t) * f t) =
      fun t ↦ -s * (Real.exp (-s * t) * f t) by ext t; ring,
      intervalIntegral.integral_const_mul] at hparts; linarith
  have h1 := (hf_lim.sub_const (f 0)).add
    ((intervalIntegral_tendsto_integral_Ioi (a := 0) hf_int tendsto_id).const_mul s)
  rw [show (0 : ℝ) - f 0 + s * ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * f x =
    s * LaplaceTransform.realLaplaceTransform f s - f 0 by
    rw [LaplaceTransform.realLaplaceTransform_def]; ring] at h1
  have h1' : Tendsto (fun T : ℝ ↦ Real.exp (-s * T) * f T - f 0 +
      s * ∫ x in (0 : ℝ)..T, Real.exp (-s * x) * f x) atTop
      (nhds (s * LaplaceTransform.realLaplaceTransform f s - f 0)) := by
    simpa only [id_eq] using h1
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi (a := 0) hf'_int tendsto_id)
    (h1'.congr fun T ↦ (hibp T).symm)

/-- Laplace-domain relation $\tilde R_0(s) = s\,\tilde G_0(s)$ (Eq. 46 of
`arXiv:2402.12124v1`). -/
theorem laplaceTransform_R₀ {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) {s : ℝ}
    (hG₀_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * G₀ t) (Ioi 0))
    (hR₀_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * R₀ t) (Ioi 0))
    (hG₀_lim : Tendsto (fun t ↦ Real.exp (-s * t) * G₀ t) atTop (nhds 0)) :
    LaplaceTransform.realLaplaceTransform R₀ s =
      s * LaplaceTransform.realLaplaceTransform G₀ s := by
  rw [realLaplaceTransform_deriv (relaxation_G₀_hasDerivAt h) (relaxation_R₀_continuous h)
    hG₀_int hR₀_int hG₀_lim, h.hG₀_zero, sub_zero]

private lemma realLaplaceTransform_conv {K G₀ : ℝ → ℝ} (hK : Continuous K) (hG₀ : Continuous G₀)
    {s : ℝ} (hK_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * K t) (Ioi 0))
    (hG₀_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * G₀ t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (fun t ↦ ∫ τ in (0 : ℝ)..t, K (t - τ) * G₀ τ) s =
      LaplaceTransform.realLaplaceTransform K s * LaplaceTransform.realLaplaceTransform G₀ s := by
  let μ₀ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun τ t ↦ (Ioi τ).indicator (fun t ↦ Real.exp (-s * t) * K (t - τ) * G₀ τ) t
  have hexp_split : ∀ τ t : ℝ, Real.exp (-s * t) * K (t - τ) * G₀ τ =
      (Real.exp (-s * τ) * G₀ τ) * (Real.exp (-s * (t - τ)) * K (t - τ)) := fun τ t ↦ by
    rw [show Real.exp (-s * t) = Real.exp (-s * τ) * Real.exp (-s * (t - τ)) by
      rw [← Real.exp_add]; congr 1; ring]; ring
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ₀.prod μ₀) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦
        Real.exp (-s * p.2) * K (p.2 - p.1) * G₀ p.1) := by fun_prop
    rw [show Function.uncurry F = {p : ℝ × ℝ | p.1 < p.2}.indicator
        (fun p : ℝ × ℝ ↦ Real.exp (-s * p.2) * K (p.2 - p.1) * G₀ p.1) by
      ext ⟨τ, t⟩; simp [F, Set.indicator]]
    exact hc.aestronglyMeasurable.indicator (measurableSet_lt measurable_fst measurable_snd)
  have hF_int : Integrable (Function.uncurry F) (μ₀.prod μ₀) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun τ hτ ↦ ?_, ?_⟩
    · dsimp [Function.uncurry, F, μ₀]
      rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hτ.le)]
      simp_rw [hexp_split τ]
      exact ((integrableOn_Ioi_comp_sub_right
        (fun u ↦ Real.exp (-s * u) * K u) τ).mpr hK_int).const_mul _
    · have hnorm_ae : (fun x ↦ ∫ y, ‖Function.uncurry F (x, y)‖ ∂μ₀) =ᵐ[μ₀]
          fun τ ↦ (Real.exp (-s * τ) * ‖G₀ τ‖) *
            ∫ u in Ioi (0 : ℝ), ‖Real.exp (-s * u) * K u‖ := by
        refine (ae_restrict_mem measurableSet_Ioi).mono fun τ hτ ↦ ?_
        dsimp [Function.uncurry, F, μ₀]
        simp_rw [← Real.norm_eq_abs, norm_indicator_eq_indicator_norm]
        rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          inter_eq_left.mpr (Ioi_subset_Ioi hτ.le),
          show (fun t ↦ ‖Real.exp (-s * t) * K (t - τ) * G₀ τ‖) = fun t ↦
            (Real.exp (-s * τ) * ‖G₀ τ‖) * ‖Real.exp (-s * (t - τ)) * K (t - τ)‖ by
            ext t; rw [hexp_split, norm_mul, norm_mul,
              Real.norm_of_nonneg (Real.exp_pos (-s * τ)).le],
          integral_const_mul,
          integral_Ioi_comp_sub_right (fun u ↦ ‖Real.exp (-s * u) * K u‖) τ]
      rw [integrable_congr hnorm_ae]
      exact (hG₀_int.norm.congr ((ae_restrict_mem measurableSet_Ioi).mono fun τ _ ↦ by
        dsimp only; rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le])).mul_const _
  have hlhs : (∫ t, ∫ τ, F τ t ∂μ₀ ∂μ₀) =
      LaplaceTransform.realLaplaceTransform (fun t ↦ ∫ τ in (0 : ℝ)..t, K (t - τ) * G₀ τ) s := by
    rw [LaplaceTransform.realLaplaceTransform_def]
    dsimp [μ₀]; refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hind : ∀ τ ∈ Ioi (0 : ℝ), F τ t = (Ioo (0 : ℝ) t).indicator
        (fun τ ↦ Real.exp (-s * t) * (K (t - τ) * G₀ τ)) τ := fun τ hτ ↦ by
      simp only [F, Set.indicator, mem_Ioi, mem_Ioo]; split_ifs with h1 h2 h3
      · ring
      · exact (h2 ⟨hτ, h1⟩).elim
      · linarith [h3.2]
      · rfl
    rw [setIntegral_congr_fun measurableSet_Ioi hind, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_const_mul]
  have hrhs : (∫ τ, ∫ t, F τ t ∂μ₀ ∂μ₀) =
      LaplaceTransform.realLaplaceTransform K s * LaplaceTransform.realLaplaceTransform G₀ s := by
    rw [LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def]
    dsimp [μ₀]; rw [mul_comm]
    have hinner : ∀ τ ∈ Ioi (0 : ℝ), (∫ t, F τ t ∂(volume.restrict (Ioi (0 : ℝ)))) =
        (Real.exp (-s * τ) * G₀ τ) * ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * K u := fun τ hτ ↦ by
      dsimp [F]; rw [integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hτ.le)]
      simp_rw [hexp_split τ]
      rw [integral_const_mul, integral_Ioi_comp_sub_right (fun u ↦ Real.exp (-s * u) * K u) τ]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const]
  rw [← hlhs, ← hrhs, integral_integral_swap hF_int]

/-- Laplace-domain relation $s\tilde S_0(s) + \omega_0^2\tilde G_0(s) = 1$ (Eq. 45, first form,
of `arXiv:2402.12124v1`). -/
theorem laplaceTransform_S₀_rel {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) {s : ℝ}
    (hG₀_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * G₀ t) (Ioi 0))
    (hS₀_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * S₀ t) (Ioi 0))
    (hS₀_lim : Tendsto (fun t ↦ Real.exp (-s * t) * S₀ t) atTop (nhds 0)) :
    s * LaplaceTransform.realLaplaceTransform S₀ s +
      ω₀ ^ 2 * LaplaceTransform.realLaplaceTransform G₀ s = 1 := by
  have hGc := relaxation_G₀_continuous h
  have heq : (fun t ↦ Real.exp (-s * t) * (-ω₀ ^ 2 * G₀ t)) =
      fun t ↦ -ω₀ ^ 2 * (Real.exp (-s * t) * G₀ t) := by ext t; ring
  have hd := realLaplaceTransform_deriv (relaxation_S₀_hasDerivAt h) (by fun_prop) hS₀_int
    (by rw [heq]; exact hG₀_int.const_mul (-ω₀ ^ 2)) hS₀_lim
  have h1 : LaplaceTransform.realLaplaceTransform (fun t ↦ -ω₀ ^ 2 * G₀ t) s =
      -ω₀ ^ 2 * LaplaceTransform.realLaplaceTransform G₀ s := by
    rw [LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def, heq,
      integral_const_mul]
  rw [h1, h.hS₀_zero] at hd; linarith

private lemma laplaceTransform_SR_rel {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) (hK : Continuous K) {s : ℝ}
    (hK_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * K t) (Ioi 0))
    (hG₀_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * G₀ t) (Ioi 0))
    (hS₀_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * S₀ t) (Ioi 0))
    (hR₀_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * R₀ t) (Ioi 0))
    (hG₀_lim : Tendsto (fun t ↦ Real.exp (-s * t) * G₀ t) atTop (nhds 0)) :
    LaplaceTransform.realLaplaceTransform S₀ s =
      (s + LaplaceTransform.realLaplaceTransform K s) *
        LaplaceTransform.realLaplaceTransform G₀ s := by
  have hR := laplaceTransform_R₀ h hG₀_int hR₀_int hG₀_lim
  have hconv := realLaplaceTransform_conv hK (relaxation_G₀_continuous h) hK_int hG₀_int
  have hmem :
      LaplaceTransform.realLaplaceTransform (fun t ↦ ∫ τ in (0 : ℝ)..t, K (t - τ) * G₀ τ) s =
        LaplaceTransform.realLaplaceTransform S₀ s -
          LaplaceTransform.realLaplaceTransform R₀ s := by
    simp only [LaplaceTransform.realLaplaceTransform_def]
    rw [show (fun t ↦ Real.exp (-s * t) * ∫ τ in (0 : ℝ)..t, K (t - τ) * G₀ τ) =
      fun t ↦ Real.exp (-s * t) * S₀ t - Real.exp (-s * t) * R₀ t by
        ext t; rw [relaxation_memory_conv_G₀ h hK t]; ring, integral_sub hS₀_int hR₀_int]
  linarith

/-- Laplace-domain algebraic relation $(s^2 + s\tilde K(s) + \omega_0^2)\tilde G_0(s) = 1$
(Eq. 45 of `arXiv:2402.12124v1`). -/
theorem laplaceTransform_G₀_mul {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) (hK : Continuous K) {s : ℝ}
    (hK_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * K t) (Ioi 0))
    (hG₀_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * G₀ t) (Ioi 0))
    (hS₀_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * S₀ t) (Ioi 0))
    (hR₀_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * R₀ t) (Ioi 0))
    (hG₀_lim : Tendsto (fun t ↦ Real.exp (-s * t) * G₀ t) atTop (nhds 0))
    (hS₀_lim : Tendsto (fun t ↦ Real.exp (-s * t) * S₀ t) atTop (nhds 0)) :
    (s ^ 2 + s * LaplaceTransform.realLaplaceTransform K s + ω₀ ^ 2) *
        LaplaceTransform.realLaplaceTransform G₀ s = 1 := by
  linear_combination laplaceTransform_S₀_rel h hG₀_int hS₀_int hS₀_lim -
    s * laplaceTransform_SR_rel h hK hK_int hG₀_int hS₀_int hR₀_int hG₀_lim

/-- Laplace-domain algebraic formula $\tilde S_0(s) = (s + \tilde K(s)) /
(s^2 + s\tilde K(s) + \omega_0^2)$ (Eq. 45 of `arXiv:2402.12124v1`). -/
theorem laplaceTransform_S₀ {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) (hK : Continuous K) {s : ℝ}
    (hK_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * K t) (Ioi 0))
    (hG₀_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * G₀ t) (Ioi 0))
    (hS₀_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * S₀ t) (Ioi 0))
    (hR₀_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * R₀ t) (Ioi 0))
    (hG₀_lim : Tendsto (fun t ↦ Real.exp (-s * t) * G₀ t) atTop (nhds 0))
    (hS₀_lim : Tendsto (fun t ↦ Real.exp (-s * t) * S₀ t) atTop (nhds 0)) :
    LaplaceTransform.realLaplaceTransform S₀ s =
      (s + LaplaceTransform.realLaplaceTransform K s) /
        (s ^ 2 + s * LaplaceTransform.realLaplaceTransform K s + ω₀ ^ 2) := by
  rw [laplaceTransform_SR_rel h hK hK_int hG₀_int hS₀_int hR₀_int hG₀_lim,
    eq_one_div_of_mul_eq_one_right
      (laplaceTransform_G₀_mul h hK hK_int hG₀_int hS₀_int hR₀_int hG₀_lim hS₀_lim)]; ring

/-! ### Sections 3 & 4: Forced GLE Solution, Velocity Jump, and Midpoint Work
(Eqs. 38–39, 42, 44, 49–52) -/

private lemma gleDisplacement_hasDerivAt (p : DeltaProtocolParams) {K : ℝ → ℝ}
    {S₀ G₀ R₀ ξ : ℝ → ℝ} (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) (hξ : Continuous ξ)
    (q₀ v₀ t : ℝ) :
    HasDerivAt (gleDisplacement p S₀ G₀ ξ q₀ v₀) (gleVelocity p G₀ R₀ ξ q₀ v₀ t) t := by
  have hd := (((relaxation_S₀_hasDerivAt h t).mul_const q₀).add
    ((relaxation_G₀_hasDerivAt h t).mul_const (v₀ - p.a / p.m * q₀))).add
    ((hasDerivAt_convolution (relaxation_G₀_hasDerivAt h)
      (relaxation_R₀_continuous h) hξ t).const_mul (1 / p.m))
  rw [funext (gleDisplacement_def p S₀ G₀ ξ q₀ v₀)]
  convert hd using 1; rw [gleVelocity_def, h.hG₀_zero]; ring

/-- Time derivative of the forced GLE displacement is the GLE velocity for all $t \in \mathbb{R}$
(Eqs. 44, 49–50 of `arXiv:2402.12124v1`). -/
theorem gleDisplacement_deriv (p : DeltaProtocolParams) {K : ℝ → ℝ} {S₀ G₀ R₀ ξ : ℝ → ℝ}
    (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) (hξ : Continuous ξ) (q₀ v₀ t : ℝ) :
    deriv (gleDisplacement p S₀ G₀ ξ q₀ v₀) t = gleVelocity p G₀ R₀ ξ q₀ v₀ t :=
  (gleDisplacement_hasDerivAt p h hξ q₀ v₀ t).deriv

private lemma gleVelocity_hasDerivAt (p : DeltaProtocolParams) {K : ℝ → ℝ}
    {S₀ G₀ R₀ ξ : ℝ → ℝ} (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) (hξ : Continuous ξ)
    (q₀ v₀ t : ℝ) :
    HasDerivAt (gleVelocity p G₀ R₀ ξ q₀ v₀)
      (-q₀ * (p.ω₀ ^ 2 * R₀ t + p.a / p.m * deriv R₀ t) + v₀ * deriv R₀ t +
        (1 / p.m) * (ξ t + ∫ τ in (0 : ℝ)..t, deriv R₀ (t - τ) * ξ τ)) t := by
  have hd := ((((((relaxation_G₀_hasDerivAt h t).const_mul (p.ω₀ ^ 2)).add
    ((relaxation_R₀_hasDerivAt h t).const_mul (p.a / p.m))).const_mul (-q₀))).add
    ((relaxation_R₀_hasDerivAt h t).const_mul v₀)).add
    ((hasDerivAt_convolution (relaxation_R₀_hasDerivAt h)
      (relaxation_R₀_deriv_continuous h) hξ t).const_mul (1 / p.m))
  rw [funext (gleVelocity_def p G₀ R₀ ξ q₀ v₀)]
  convert hd using 1; rw [h.hR₀_zero, one_mul]

private lemma volterra_conv_assoc {K R₀ A : ℝ → ℝ} (hK : Continuous K) (hR₀ : Continuous R₀)
    (hA : Continuous A) {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ in (0 : ℝ)..t, K (t - τ) * ∫ u in (0 : ℝ)..τ, R₀ (τ - u) * A u) =
      ∫ u in (0 : ℝ)..t, (∫ s in (0 : ℝ)..(t - u), K ((t - u) - s) * R₀ s) * A u := by
  have hpull : (fun τ ↦ K (t - τ) * ∫ u in (0 : ℝ)..τ, R₀ (τ - u) * A u) =
      fun τ ↦ ∫ u in (0 : ℝ)..τ, K (t - τ) * R₀ (τ - u) * A u := by
    ext τ; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [hpull, integral_triangle_swap (H := fun τ u ↦ K (t - τ) * R₀ (τ - u) * A u)
    (by unfold Function.uncurry; fun_prop) ht]
  congr 1; ext u
  have hadd := intervalIntegral.integral_comp_add_right
    (fun τ ↦ K (t - τ) * R₀ (τ - u)) u (a := 0) (b := t - u)
  simp only [zero_add, sub_add_cancel, add_sub_cancel_right] at hadd
  rw [intervalIntegral.integral_mul_const (f := fun τ ↦ K (t - τ) * R₀ (τ - u)), ← hadd]
  congr 1
  exact intervalIntegral.integral_congr fun x _ ↦ by
    congr 2; ring

private lemma volterra_kernel_sum_zero {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ A : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) (hK : Continuous K) (hA : Continuous A) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, deriv R₀ (t - u) * A u) +
      (∫ u in (0 : ℝ)..t, (∫ s in (0 : ℝ)..(t - u), K ((t - u) - s) * R₀ s) * A u) +
      (∫ u in (0 : ℝ)..t, ω₀ ^ 2 * G₀ (t - u) * A u) = 0 := by
  have hGc := relaxation_G₀_continuous h; have hR'c := relaxation_R₀_deriv_continuous h
  have hconv_KR : Continuous (fun r ↦ ∫ s in (0 : ℝ)..r, K (r - s) * R₀ s) := by
    have heq : (fun r ↦ ∫ s in (0 : ℝ)..r, K (r - s) * R₀ s) =
        fun r ↦ ∫ s in (0 : ℝ)..r, R₀ (r - s) * K s := by
      ext r; simpa [sub_zero, sub_self, mul_comm] using
        (intervalIntegral.integral_comp_sub_left
          (fun s ↦ K (r - s) * R₀ s) r (a := 0) (b := r)).symm
    rw [heq]; exact continuous_convolution (relaxation_R₀_hasDerivAt h) hR'c hK
  have hi1 : IntervalIntegrable (fun u ↦ deriv R₀ (t - u) * A u) volume 0 t :=
    (by fun_prop : Continuous _).intervalIntegrable 0 t
  have hi2 : IntervalIntegrable
      (fun u ↦ (∫ s in (0 : ℝ)..(t - u), K ((t - u) - s) * R₀ s) * A u) volume 0 t :=
    ((hconv_KR.comp (continuous_const.sub continuous_id)).mul hA).intervalIntegrable 0 t
  have hi3 : IntervalIntegrable (fun u ↦ ω₀ ^ 2 * G₀ (t - u) * A u) volume 0 t :=
    (by fun_prop : Continuous _).intervalIntegrable 0 t
  rw [← intervalIntegral.integral_add (μ := volume) hi1 hi2,
    ← intervalIntegral.integral_add (μ := volume) (hi1.add hi2) hi3,
    show (fun u ↦ deriv R₀ (t - u) * A u +
      (∫ s in (0 : ℝ)..(t - u), K ((t - u) - s) * R₀ s) * A u +
      ω₀ ^ 2 * G₀ (t - u) * A u) = fun _ ↦ 0 by
      ext u; have hv := h.hR₀_volterra (t - u); linear_combination A u * hv,
    intervalIntegral.integral_zero]

/-- The trajectory $q(t)$ and velocity $v(t) = \dot q(t)$ solve the forced generalized Langevin
equation $\dot v(t) + \int_0^t K(t-\tau)v(\tau)\,d\tau + \omega_0^2 q(t) = \frac{1}{m}\xi(t)$
for all $t \ge 0$ (Eq. 42 of `arXiv:2402.12124v1`). -/
theorem gleDisplacement_solves_gle (p : DeltaProtocolParams) {K : ℝ → ℝ} {S₀ G₀ R₀ ξ : ℝ → ℝ}
    (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) (hK : Continuous K) (hξ : Continuous ξ)
    (q₀ v₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    deriv (gleVelocity p G₀ R₀ ξ q₀ v₀) t +
      (∫ τ in (0 : ℝ)..t, K (t - τ) * gleVelocity p G₀ R₀ ξ q₀ v₀ τ) +
      p.ω₀ ^ 2 * gleDisplacement p S₀ G₀ ξ q₀ v₀ t = (1 / p.m) * ξ t := by
  have hGc := relaxation_G₀_continuous h; have hRc := relaxation_R₀_continuous h
  have hconv_Rc : Continuous (fun τ ↦ ∫ u in (0 : ℝ)..τ, R₀ (τ - u) * ξ u) :=
    continuous_convolution (relaxation_R₀_hasDerivAt h) (relaxation_R₀_deriv_continuous h) hξ
  have hki : ∀ c : ℝ, ∀ f : ℝ → ℝ, Continuous f →
      IntervalIntegrable (fun τ ↦ c * (K (t - τ) * f τ)) volume 0 t := fun c f hf ↦
    (by fun_prop : Continuous _).intervalIntegrable 0 t
  have hmem_int : ∫ τ in (0 : ℝ)..t, K (t - τ) * gleVelocity p G₀ R₀ ξ q₀ v₀ τ =
      -q₀ * p.ω₀ ^ 2 * (∫ τ in (0 : ℝ)..t, K (t - τ) * G₀ τ) +
        (v₀ - p.a / p.m * q₀) * (∫ τ in (0 : ℝ)..t, K (t - τ) * R₀ τ) +
        (1 / p.m) * ∫ τ in (0 : ℝ)..t, K (t - τ) * ∫ u in (0 : ℝ)..τ, R₀ (τ - u) * ξ u := by
    rw [show (fun τ ↦ K (t - τ) * gleVelocity p G₀ R₀ ξ q₀ v₀ τ) = fun τ ↦
        (-q₀ * p.ω₀ ^ 2 * (K (t - τ) * G₀ τ) + (v₀ - p.a / p.m * q₀) * (K (t - τ) * R₀ τ)) +
          (1 / p.m) * (K (t - τ) * ∫ u in (0 : ℝ)..τ, R₀ (τ - u) * ξ u) by
          ext τ; rw [gleVelocity_def]; ring,
      intervalIntegral.integral_add (μ := volume) ((hki _ _ hGc).add (hki _ _ hRc))
        (hki _ _ hconv_Rc),
      intervalIntegral.integral_add (μ := volume) (hki _ _ hGc) (hki _ _ hRc),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hsum_u := volterra_kernel_sum_zero h hK hξ t
  rw [show (∫ u in (0 : ℝ)..t, p.ω₀ ^ 2 * G₀ (t - u) * ξ u) =
      p.ω₀ ^ 2 * ∫ u in (0 : ℝ)..t, G₀ (t - u) * ξ u by
      rw [show (fun u ↦ p.ω₀ ^ 2 * G₀ (t - u) * ξ u) = fun u ↦ p.ω₀ ^ 2 * (G₀ (t - u) * ξ u) by
        ext u; ring, intervalIntegral.integral_const_mul]] at hsum_u
  rw [(gleVelocity_hasDerivAt p h hξ q₀ v₀ t).deriv, hmem_int,
    volterra_conv_assoc hK hRc hξ ht, gleDisplacement_def, relaxation_memory_conv_G₀ h hK t]
  linear_combination (v₀ - p.a / p.m * q₀) * h.hR₀_volterra t + (1 / p.m) * hsum_u

/-- Initial displacement value $q(0) = q_0$. -/
theorem gleDisplacement_zero (p : DeltaProtocolParams) {K : ℝ → ℝ} {S₀ G₀ R₀ ξ : ℝ → ℝ}
    (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) (q₀ v₀ : ℝ) :
    gleDisplacement p S₀ G₀ ξ q₀ v₀ 0 = q₀ := by
  rw [gleDisplacement_def, h.hS₀_zero, h.hG₀_zero, intervalIntegral.integral_same]; ring

/-- Continuity of the forced GLE displacement $q(t)$ on $\mathbb{R}$, hence at $t = 0^+$. -/
theorem gleDisplacement_continuous (p : DeltaProtocolParams) {K : ℝ → ℝ} {S₀ G₀ R₀ ξ : ℝ → ℝ}
    (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) (hξ : Continuous ξ) (q₀ v₀ : ℝ) :
    Continuous (gleDisplacement p S₀ G₀ ξ q₀ v₀) :=
  continuous_of_hasDerivAt (gleDisplacement_hasDerivAt p h hξ q₀ v₀)

/-- Right-hand velocity $v(0^+) = v_0 - \frac{a}{m}q_0$ immediately after the delta impulse
(Eq. 51 of `arXiv:2402.12124v1`). -/
theorem gleVelocity_zero (p : DeltaProtocolParams) {K : ℝ → ℝ} {S₀ G₀ R₀ ξ : ℝ → ℝ}
    (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) (q₀ v₀ : ℝ) :
    gleVelocity p G₀ R₀ ξ q₀ v₀ 0 = v₀ - p.a / p.m * q₀ := by
  rw [gleVelocity_def, h.hG₀_zero, h.hR₀_zero, intervalIntegral.integral_same]; ring

/-- Right-hand limit $\lim_{t \to 0^+} v(t) = v_0 - \frac{a}{m}q_0$ (Eq. 51 of
`arXiv:2402.12124v1`). -/
theorem gleVelocity_tendsto_zero_right (p : DeltaProtocolParams) {K : ℝ → ℝ}
    {S₀ G₀ R₀ ξ : ℝ → ℝ} (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) (hξ : Continuous ξ)
    (q₀ v₀ : ℝ) :
    Tendsto (gleVelocity p G₀ R₀ ξ q₀ v₀) (nhdsWithin 0 (Ioi 0))
      (nhds (v₀ - p.a / p.m * q₀)) := by
  rw [← gleVelocity_zero p h q₀ v₀]
  exact (continuous_of_hasDerivAt (gleVelocity_hasDerivAt p h hξ q₀ v₀)).continuousWithinAt

/-- Midpoint Dirac-delta microscopic work evaluation
$-\frac{a}{2} q_0 [v(0^+) + v(0^-)] = \frac{a^2}{2m} q_0^2 - a q_0 v_0$
(Eqs. 39, 52 of `arXiv:2402.12124v1`). -/
theorem gle_midpoint_microWork (p : DeltaProtocolParams) {K : ℝ → ℝ} {S₀ G₀ R₀ ξ : ℝ → ℝ}
    (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) (q₀ v₀ : ℝ) :
    -(p.a / 2) * q₀ * (gleVelocity p G₀ R₀ ξ q₀ v₀ 0 + v₀) = deltaMicroWork p q₀ v₀ := by
  rw [gleVelocity_zero p h q₀ v₀, deltaMicroWork_def]; ring


/-! ### Section 8: Initial-Slip Generalized Langevin Equation (Eq. 87) -/

/-- Initial displacement $q_{\mathrm{slip}}(0) = q_0$ under the GLE with initial-slip term
$-m K(t) q(0)$ (Section 8, Eq. 87 of `arXiv:2402.12124v1`). -/
theorem gleInitialSlipDisplacement_zero (p : DeltaProtocolParams) {K : ℝ → ℝ}
    {S₀ G₀ R₀ ξ : ℝ → ℝ} (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) (q₀ v₀ : ℝ) :
    gleInitialSlipDisplacement p K S₀ G₀ ξ q₀ v₀ 0 = q₀ := by
  rw [gleInitialSlipDisplacement_def, gleDisplacement_zero p h q₀ v₀,
    intervalIntegral.integral_same]; ring

/-- Time derivative of the initial-slip GLE displacement equals the initial-slip velocity
(Section 8, Eq. 87 of `arXiv:2402.12124v1`). -/
theorem gleInitialSlipDisplacement_deriv (p : DeltaProtocolParams) {K : ℝ → ℝ}
    {S₀ G₀ R₀ ξ : ℝ → ℝ} (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) (hK : Continuous K)
    (hξ : Continuous ξ) (q₀ v₀ t : ℝ) :
    deriv (gleInitialSlipDisplacement p K S₀ G₀ ξ q₀ v₀) t =
      gleInitialSlipVelocity p K G₀ R₀ ξ q₀ v₀ t := by
  have hd := (gleDisplacement_hasDerivAt p h hξ q₀ v₀ t).sub
    ((hasDerivAt_convolution (relaxation_G₀_hasDerivAt h)
      (relaxation_R₀_continuous h) hK t).const_mul q₀)
  rw [funext (gleInitialSlipDisplacement_def p K S₀ G₀ ξ q₀ v₀)]
  convert hd.deriv using 1; rw [gleInitialSlipVelocity_def, h.hG₀_zero]; ring

/-- The trajectory $q_{\mathrm{slip}}(t)$ and velocity $v_{\mathrm{slip}}(t)$ solve the
generalized Langevin equation with initial-slip forcing $-m K(t) q(0)$ for all $t \ge 0$
(Section 8, Eq. 87 of `arXiv:2402.12124v1`). -/
theorem gleInitialSlipDisplacement_solves_gle (p : DeltaProtocolParams) {K : ℝ → ℝ}
    {S₀ G₀ R₀ ξ : ℝ → ℝ} (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) (hK : Continuous K)
    (hξ : Continuous ξ) (q₀ v₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    deriv (gleInitialSlipVelocity p K G₀ R₀ ξ q₀ v₀) t +
      (∫ τ in (0 : ℝ)..t, K (t - τ) * gleInitialSlipVelocity p K G₀ R₀ ξ q₀ v₀ τ) +
      p.ω₀ ^ 2 * gleInitialSlipDisplacement p K S₀ G₀ ξ q₀ v₀ t =
      (1 / p.m) * ξ t - K t * q₀ := by
  have hRc := relaxation_R₀_continuous h; have hR'c := relaxation_R₀_deriv_continuous h
  have hconv_Kc : Continuous (fun τ ↦ ∫ u in (0 : ℝ)..τ, R₀ (τ - u) * K u) :=
    continuous_convolution (relaxation_R₀_hasDerivAt h) hR'c hK
  have hvel_hd : HasDerivAt (gleInitialSlipVelocity p K G₀ R₀ ξ q₀ v₀)
      (deriv (gleVelocity p G₀ R₀ ξ q₀ v₀) t -
        q₀ * (K t + ∫ u in (0 : ℝ)..t, deriv R₀ (t - u) * K u)) t := by
    have hd := (gleVelocity_hasDerivAt p h hξ q₀ v₀ t).sub
      ((hasDerivAt_convolution (relaxation_R₀_hasDerivAt h) hR'c hK t).const_mul q₀)
    rw [funext (gleInitialSlipVelocity_def p K G₀ R₀ ξ q₀ v₀)]
    convert hd using 1; rw [(gleVelocity_hasDerivAt p h hξ q₀ v₀ t).deriv, h.hR₀_zero, one_mul]
  have hmem_split : (∫ τ in (0 : ℝ)..t, K (t - τ) * gleInitialSlipVelocity p K G₀ R₀ ξ q₀ v₀ τ) =
      (∫ τ in (0 : ℝ)..t, K (t - τ) * gleVelocity p G₀ R₀ ξ q₀ v₀ τ) -
        q₀ * ∫ τ in (0 : ℝ)..t, K (t - τ) * ∫ u in (0 : ℝ)..τ, R₀ (τ - u) * K u := by
    have hvc := continuous_of_hasDerivAt (gleVelocity_hasDerivAt p h hξ q₀ v₀)
    have hK_shift : Continuous (fun τ ↦ K (t - τ)) := hK.comp (continuous_const.sub continuous_id)
    rw [show (fun τ ↦ K (t - τ) * gleInitialSlipVelocity p K G₀ R₀ ξ q₀ v₀ τ) =
        fun τ ↦ K (t - τ) * gleVelocity p G₀ R₀ ξ q₀ v₀ τ -
          q₀ * (K (t - τ) * ∫ u in (0 : ℝ)..τ, R₀ (τ - u) * K u) by
        ext τ; rw [gleInitialSlipVelocity_def]; ring,
      intervalIntegral.integral_sub (μ := volume)
        (f := fun τ ↦ K (t - τ) * gleVelocity p G₀ R₀ ξ q₀ v₀ τ)
        (g := fun τ ↦ q₀ * (K (t - τ) * ∫ u in (0 : ℝ)..τ, R₀ (τ - u) * K u))
        ((hK_shift.mul hvc).intervalIntegrable 0 t)
        ((continuous_const.mul (hK_shift.mul hconv_Kc)).intervalIntegrable 0 t),
      intervalIntegral.integral_const_mul]
  have hsum_K := volterra_kernel_sum_zero h hK hK t
  rw [show (∫ u in (0 : ℝ)..t, p.ω₀ ^ 2 * G₀ (t - u) * K u) =
      p.ω₀ ^ 2 * ∫ u in (0 : ℝ)..t, G₀ (t - u) * K u by
      rw [show (fun u ↦ p.ω₀ ^ 2 * G₀ (t - u) * K u) = fun u ↦ p.ω₀ ^ 2 * (G₀ (t - u) * K u) by
        ext u; ring, intervalIntegral.integral_const_mul]] at hsum_K
  rw [hvel_hd.deriv, hmem_split, volterra_conv_assoc hK hRc hK ht,
    gleInitialSlipDisplacement_def]
  linear_combination gleDisplacement_solves_gle p h hK hξ q₀ v₀ ht - q₀ * hsum_K

/-- Right-hand velocity $v_{\mathrm{slip}}(0^+) = v_0 - \frac{a}{m}q_0$ under the GLE with
initial-slip term $-m K(t) q(0)$ (Section 8, Eq. 87 of `arXiv:2402.12124v1`). -/
theorem gleInitialSlipVelocity_zero (p : DeltaProtocolParams) {K : ℝ → ℝ}
    {S₀ G₀ R₀ ξ : ℝ → ℝ} (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) (q₀ v₀ : ℝ) :
    gleInitialSlipVelocity p K G₀ R₀ ξ q₀ v₀ 0 = v₀ - p.a / p.m * q₀ := by
  rw [gleInitialSlipVelocity_def, gleVelocity_zero p h q₀ v₀, intervalIntegral.integral_same]; ring

/-- Right-hand limit $\lim_{t \to 0^+} v_{\mathrm{slip}}(t) = v_0 - \frac{a}{m}q_0$ under the
GLE with initial-slip term (Section 8, Eq. 87 of `arXiv:2402.12124v1`). -/
theorem gleInitialSlipVelocity_tendsto_zero_right (p : DeltaProtocolParams) {K : ℝ → ℝ}
    {S₀ G₀ R₀ ξ : ℝ → ℝ} (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) (hK : Continuous K)
    (hξ : Continuous ξ) (q₀ v₀ : ℝ) :
    Tendsto (gleInitialSlipVelocity p K G₀ R₀ ξ q₀ v₀) (nhdsWithin 0 (Ioi 0))
      (nhds (v₀ - p.a / p.m * q₀)) := by
  have hvc := continuous_of_hasDerivAt (gleVelocity_hasDerivAt p h hξ q₀ v₀)
  have hcc := continuous_convolution (relaxation_R₀_hasDerivAt h)
    (relaxation_R₀_deriv_continuous h) hK
  have hcont : Continuous (gleInitialSlipVelocity p K G₀ R₀ ξ q₀ v₀) := by
    rw [funext (gleInitialSlipVelocity_def p K G₀ R₀ ξ q₀ v₀)]; fun_prop
  rw [← gleInitialSlipVelocity_zero p h q₀ v₀]; exact hcont.continuousWithinAt

/-- Invariance of the microscopic work $W = \frac{a^2}{2m} q_0^2 - a q_0 v_0$ in the presence
of the initial-slip term $-m K(t) q(0)$ (Section 8, Eq. 87 of `arXiv:2402.12124v1`). -/
theorem gleInitialSlip_midpoint_work (p : DeltaProtocolParams) {K : ℝ → ℝ}
    {S₀ G₀ R₀ ξ : ℝ → ℝ} (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) (q₀ v₀ : ℝ) :
    -(p.a / 2) * q₀ * (gleInitialSlipVelocity p K G₀ R₀ ξ q₀ v₀ 0 + v₀) =
      deltaMicroWork p q₀ v₀ := by
  have hv := gleInitialSlipVelocity_zero p h (ξ := ξ) q₀ v₀; rw [hv, deltaMicroWork_def]; ring
end

end Papers.arxiv_2402_12124
