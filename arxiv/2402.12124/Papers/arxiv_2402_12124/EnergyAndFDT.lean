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
public import Papers.arxiv_2402_12124.LangevinDynamics

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fluctuation-Dissipation Convolutions and Energy Jumps (`arXiv:2402.12124v1`)

Formalization of Section 5 (Eqs. 54–65) and Section 7 (Eq. 76) of Alex V. Plyukhin,
*Brownian oscillator with time-dependent strength: A delta function protocol*
(`arXiv:2402.12124v1`):

## Main declarations

- `fdt_conv_G₀_sq`, `fdt_conv_R₀_sq`: fluctuation-dissipation variance identities for the noise
  convolutions $\langle (G_0 * \xi)^2(t)\rangle$ and $\langle (R_0 * \xi)^2(t)\rangle$
  (Eqs. 56, 63).
- `mean_sq_displacement`, `mean_sq_velocity`, `meanSqDisplacement_eq_responseFunction`: exact
  ensemble expectations $\langle q^2(t)\rangle$ and $\langle v^2(t)\rangle$ and equivalence
  $\langle q^2(t)\rangle = \varphi(t)\langle q^2(0^-)\rangle$ (Eqs. 57, 64, 76).
- `meanSqDisplacement_deriv_zero`, `meanSqDisplacement_deriv_tendsto_zero_right`,
  `meanPotentialEnergy_zero`, `meanPotentialEnergy_tendsto_zero_right`,
  `meanKineticEnergy_zero`, `meanKineticEnergy_tendsto_zero_right`: right-hand jump
  $\frac{d}{dt}\langle q^2(t)\rangle\rvert_{t=0^+} = -\frac{2aT}{mk_0}$, potential energy
  continuity $E_p(0^+) = T/2$, and kinetic energy jump $E_k(0^+) = T/2 + \langle W\rangle$
  (Eqs. 54, 58, 60, 65).

## Source correspondence

- Section 5 (`main.tex` lines 549–649): Eqs. (`Epk`), (`aux5`), (`conv`), (`q2`), (`f_right`),
  (`conv2`), (`v2`), and (`v2_drop`).
- Section 7 (`main.tex` lines 763–767): Eq. (`response_def`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2402_12124

open Filter MeasureTheory Set Topology

/-! ### Private Parameter, Calculus, and Fubini Helpers -/

private lemma ω₀_sq (p : OscillatorParams) : p.ω₀ ^ 2 = p.k₀ / p.m := by
  rw [OscillatorParams.ω₀_def, Real.sq_sqrt (div_nonneg p.hk₀.le p.hm.le)]

private lemma ω₀_pos (p : OscillatorParams) : 0 < p.ω₀ := by
  rw [OscillatorParams.ω₀_def]; exact Real.sqrt_pos.mpr (div_pos p.hk₀ p.hm)

private lemma ω₀_ne_zero (p : OscillatorParams) : p.ω₀ ≠ 0 := (ω₀_pos p).ne'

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

private lemma exists_nonneg_bound_Icc {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    ∃ B ≥ 0, ∀ x ∈ Icc a b, |f x| ≤ B := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn (s := Icc a b)
  exact ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM x hx).trans (le_max_left _ _)⟩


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

private lemma integrable_triangle_left {H : ℝ → ℝ → ℝ} (hH : Continuous (Function.uncurry H))
    {s : ℝ} (hs : 0 ≤ s) :
    IntervalIntegrable (fun τ ↦ ∫ τ' in (0 : ℝ)..τ, H τ τ') volume 0 s := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs, IntegrableOn]
  exact (triangle_indicator_integrable hH hs).integral_prod_left.congr
    ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ lower_triangle_inner H hτ)

private lemma integrable_triangle_right {H : ℝ → ℝ → ℝ} (hH : Continuous (Function.uncurry H))
    {s : ℝ} (hs : 0 ≤ s) :
    IntervalIntegrable (fun τ ↦ ∫ τ' in τ..s, H τ τ') volume 0 s := by
  have hall : IntervalIntegrable (fun τ ↦ ∫ τ' in (0 : ℝ)..s, H τ τ') volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs, IntegrableOn, ← uIoc_of_le hs]
    exact (integrable_uncurry_uIoc_prod hH s).integral_prod_left.congr
      (Filter.Eventually.of_forall fun τ ↦ by
        dsimp [Function.uncurry]
        rw [intervalIntegral.integral_of_le hs, uIoc_of_le hs])
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs, IntegrableOn]
  refine (hall.sub (integrable_triangle_left hH hs)).1.congr
    ((ae_restrict_mem measurableSet_Ioc).mono fun τ _ ↦ ?_)
  dsimp only [Pi.sub_apply]
  linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f := fun τ' ↦ H τ τ') (a := 0) (b := τ) (c := s)
    ((hH.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 τ)
    ((hH.comp (continuous_const.prodMk continuous_id)).intervalIntegrable τ s)]


public section

/-! ### Section 5: Energy and Fluctuation-Dissipation Identities (Eqs. 54–65) -/

private lemma fdt_inner_hasDerivAt {Φ Φ' : ℝ → ℝ}
    (hΦ : ∀ x, HasDerivAt Φ (Φ' x) x) (hΦ' : Continuous Φ') (s u : ℝ) :
    HasDerivAt (fun r ↦ ∫ τ' in (0 : ℝ)..(r - u), Φ (r - u - τ') * Φ (r - τ'))
      (Φ s * Φ (s - u)) s := by
  have hΦc := continuous_of_hasDerivAt hΦ
  have hd := hasDerivAt_integral_param_right (b := fun r ↦ r - u) (b' := 1) (y₀ := s)
    ((hasDerivAt_id (x := s)).sub_const u)
    (F := fun r τ' ↦ Φ (r - u - τ') * Φ (r - τ'))
    (F' := fun r τ' ↦ Φ' (r - u - τ') * Φ (r - τ') + Φ (r - u - τ') * Φ' (r - τ'))
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop)
    fun r τ' ↦
      (by simpa [Function.comp_def] using
        (hΦ (r - u - τ')).comp r (((hasDerivAt_id (x := r)).sub_const u).sub_const τ') :
        HasDerivAt (fun x ↦ Φ (x - u - τ')) (Φ' (r - u - τ')) r).mul
      (by simpa [Function.comp_def] using
        (hΦ (r - τ')).comp r ((hasDerivAt_id (x := r)).sub_const τ') :
        HasDerivAt (fun x ↦ Φ (x - τ')) (Φ' (r - τ')) r)
  have hint_c : Continuous (fun τ' ↦
      Φ' (s - u - τ') * Φ (s - τ') + Φ (s - u - τ') * Φ' (s - τ')) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun τ' ↦ -Φ (s - u - τ') * Φ (s - τ')) (a := 0) (b := s - u)
    (fun τ' _ ↦
      ((by simpa only [Function.comp_def, Pi.neg_apply, zero_sub, mul_neg, mul_one, neg_neg] using
          (hΦ (s - u - τ')).neg.comp τ'
            ((hasDerivAt_const τ' (s - u)).sub (hasDerivAt_id (x := τ'))) :
          HasDerivAt (fun τ' ↦ -Φ (s - u - τ')) (Φ' (s - u - τ')) τ').mul
        (by simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using
          (hΦ (s - τ')).comp τ' ((hasDerivAt_const τ' s).sub (hasDerivAt_id (x := τ'))) :
          HasDerivAt (fun τ' ↦ Φ (s - τ')) (-Φ' (s - τ')) τ')).congr_deriv (by ring))
    (hint_c.intervalIntegrable 0 (s - u))
  simp only [sub_self, sub_sub_self, sub_zero, mul_one] at hd hftc
  rw [hftc] at hd; convert hd using 1; ring

private lemma fdt_J_hasDerivAt {K Φ Φ' : ℝ → ℝ} (hK : Continuous K)
    (hΦ : ∀ x, HasDerivAt Φ (Φ' x) x) (hΦ' : Continuous Φ') (s : ℝ) :
    HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..r, K u *
        ∫ τ' in (0 : ℝ)..(r - u), Φ (r - u - τ') * Φ (r - τ'))
      (Φ s * ∫ τ in (0 : ℝ)..s, K (s - τ) * Φ τ) s := by
  have hΦc := continuous_of_hasDerivAt hΦ
  set g : ℝ → ℝ → ℝ := fun r u ↦ ∫ τ' in (0 : ℝ)..(r - u), Φ (r - u - τ') * Φ (r - τ')
  set G : ℝ × ℝ → ℝ := fun q ↦ ∫ z in (0 : ℝ)..q.1, Φ z * Φ (z + q.2)
  have hg_eq : Function.uncurry g = fun p : ℝ × ℝ ↦ G (p.1 - p.2, p.2) := by
    ext ⟨r, u⟩
    have hsub := intervalIntegral.integral_comp_sub_left (fun z ↦ Φ z * Φ (z + u)) (r - u)
      (a := 0) (b := r - u)
    have hcancel : ∀ x : ℝ, r - u - x + u = r - x := fun x ↦ by ring
    simp only [g, G, sub_zero, sub_self, hcancel] at hsub ⊢; exact hsub
  have hG_cont : Continuous G := by
    refine Metric.continuous_iff.mpr fun p ε hε ↦ ?_
    obtain ⟨B₀, hB₀, hM₀⟩ := exists_nonneg_bound_Icc hΦc (-|p.1| - |p.2| - 2) (|p.1| + |p.2| + 2)
    obtain ⟨B₁, hB₁, hM₁⟩ := exists_nonneg_bound_Icc hΦ' (-|p.1| - |p.2| - 2) (|p.1| + |p.2| + 2)
    set L := B₀ ^ 2 + B₀ * B₁ * (|p.1| + 1) + 1
    refine ⟨min (1 / 2) (ε / (2 * L)), lt_min (by norm_num) (by positivity), fun q hq ↦ ?_⟩
    have hq1 : |q.1 - p.1| ≤ dist q p := by
      rw [Prod.dist_eq, Real.dist_eq] at *; exact le_max_left _ _
    have hq2 : |q.2 - p.2| ≤ dist q p := by
      rw [Prod.dist_eq, Real.dist_eq] at *; exact le_max_right _ _
    have hq1_lt : |q.1 - p.1| < 1 / 2 := hq1.trans_lt (hq.trans_le (min_le_left _ _))
    have hq2_lt : |q.2 - p.2| < 1 / 2 := hq2.trans_lt (hq.trans_le (min_le_left _ _))
    have hmemI : ∀ x : ℝ, |x| ≤ |p.1| + |p.2| + 2 →
        x ∈ Icc (-|p.1| - |p.2| - 2) (|p.1| + |p.2| + 2) :=
      fun x hx ↦ ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
    have hq2c : Continuous (fun z ↦ Φ z * Φ (z + q.2)) := by fun_prop
    have hp2c : Continuous (fun z ↦ Φ z * Φ (z + p.2)) := by fun_prop
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hq2c.intervalIntegrable 0 p.1) (hq2c.intervalIntegrable p.1 q.1)
    dsimp [G]; rw [Real.dist_eq, ← hadj, add_sub_right_comm,
      show (∫ z in (0 : ℝ)..p.1, Φ z * Φ (z + q.2)) - (∫ z in (0 : ℝ)..p.1, Φ z * Φ (z + p.2)) =
          ∫ z in (0 : ℝ)..p.1, Φ z * (Φ (z + q.2) - Φ (z + p.2)) by
        rw [← intervalIntegral.integral_sub (μ := volume)
          (hq2c.intervalIntegrable 0 p.1) (hp2c.intervalIntegrable 0 p.1)]
        exact intervalIntegral.integral_congr fun z _ ↦ by ring]
    have h_tail : |∫ z in p.1..q.1, Φ z * Φ (z + q.2)| ≤ B₀ ^ 2 * |q.1 - p.1| := by
      refine abs_intervalIntegral_le (a := p.1) (b := q.1) fun z hz ↦ ?_
      have hz_b : |z| ≤ |p.1| + 1 := by
        have h1 := abs_sub_le z p.1 0
        have h2 := abs_sub_le_of_mem_uIcc hz
        simp only [sub_zero] at h1
        linarith [abs_lt.mp hq1_lt]
      have hzq_b : |z + q.2| ≤ |p.1| + |p.2| + 2 := by
        have h1 := abs_add_le z q.2
        have h2 := abs_sub_le q.2 p.2 0
        simp only [sub_zero] at h2
        linarith [abs_lt.mp hq2_lt]
      rw [abs_mul, sq]
      exact mul_le_mul (hM₀ _ (hmemI z (by linarith [abs_nonneg p.2])))
        (hM₀ _ (hmemI _ hzq_b)) (abs_nonneg _) hB₀
    have h_main : |∫ z in (0 : ℝ)..p.1, Φ z * (Φ (z + q.2) - Φ (z + p.2))| ≤
        B₀ * B₁ * |q.2 - p.2| * |p.1| := by
      simpa [sub_zero] using abs_intervalIntegral_le (a := 0) (b := p.1)
        (C := B₀ * B₁ * |q.2 - p.2|) fun z hz ↦ by
        have hz_b : |z| ≤ |p.1| := by simpa using abs_sub_le_of_mem_uIcc hz
        have hzp_b : |z + p.2| ≤ |p.1| + |p.2| + 2 := by
          have := abs_add_le z p.2; linarith
        have hzq_b : |z + q.2| ≤ |p.1| + |p.2| + 2 := by
          have h1 := abs_add_le z q.2
          have h2 := abs_sub_le q.2 p.2 0
          simp only [sub_zero] at h2
          linarith [abs_lt.mp hq2_lt]
        have hmv := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := Φ) (f' := Φ') (fun x _ ↦ (hΦ x).hasDerivWithinAt) (fun x hx ↦ hM₁ x hx)
          (hmemI (z + p.2) hzp_b) (hmemI (z + q.2) hzq_b)
        simp only [Real.norm_eq_abs, add_sub_add_left_eq_sub] at hmv; rw [abs_mul, mul_assoc]
        exact mul_le_mul (hM₀ _ (hmemI z (by linarith [abs_nonneg p.2]))) hmv (abs_nonneg _) hB₀
    have h1 := (abs_add_le _ _).trans (add_le_add h_main h_tail)
    have h2 : dist q p < ε / (2 * L) := hq.trans_le (min_le_right _ _)
    have hL : 0 < 2 * L := by positivity
    have h3 : B₀ * B₁ * |q.2 - p.2| * |p.1| + B₀ ^ 2 * |q.1 - p.1| ≤ L * dist q p := by
      have hsub1 : B₀ * B₁ * |q.2 - p.2| * |p.1| ≤ B₀ * B₁ * (|p.1| + 1) * dist q p := by
        have hqp1 : |q.2 - p.2| * |p.1| ≤ dist q p * (|p.1| + 1) :=
          mul_le_mul hq2 (by linarith) (abs_nonneg p.1) (dist_nonneg)
        have hbb : 0 ≤ B₀ * B₁ := mul_nonneg hB₀ hB₁
        calc B₀ * B₁ * |q.2 - p.2| * |p.1| = (B₀ * B₁) * (|q.2 - p.2| * |p.1|) := by ring
          _ ≤ (B₀ * B₁) * (dist q p * (|p.1| + 1)) := mul_le_mul_of_nonneg_left hqp1 hbb
          _ = B₀ * B₁ * (|p.1| + 1) * dist q p := by ring
      have hsub2 : B₀ ^ 2 * |q.1 - p.1| ≤ B₀ ^ 2 * dist q p :=
        mul_le_mul_of_nonneg_left hq1 (sq_nonneg B₀)
      dsimp [L]
      nlinarith [dist_nonneg (x := q) (y := p)]
    have hLpos : 0 < L := by positivity
    calc _ ≤ L * dist q p := h1.trans h3
      _ < L * (ε / (2 * L)) := mul_lt_mul_of_pos_left h2 hLpos
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  have hg_cont : Continuous (Function.uncurry g) := by
    rw [hg_eq]; exact hG_cont.comp ((continuous_fst.sub continuous_snd).prodMk continuous_snd)
  have hd := hasDerivAt_integral_param_right (hasDerivAt_id (x := s))
    (F := fun r u ↦ K u * g r u) (F' := fun r u ↦ K u * (Φ r * Φ (r - u)))
    ((hK.comp continuous_snd).mul hg_cont) (by unfold Function.uncurry; fun_prop)
    fun r u ↦ (fdt_inner_hasDerivAt hΦ hΦ' r u).const_mul (K u)
  have hg_ss : g s s = 0 := by simp [g]
  have hswap_s : (∫ u in (0 : ℝ)..s, K u * (Φ s * Φ (s - u))) =
      Φ s * ∫ τ in (0 : ℝ)..s, K (s - τ) * Φ τ := by
    rw [show (fun u ↦ K u * (Φ s * Φ (s - u))) = fun u ↦ Φ s * (K u * Φ (s - u)) by ext u; ring,
      intervalIntegral.integral_const_mul]; congr 1
    simpa [sub_zero, sub_self] using
      (intervalIntegral.integral_comp_sub_left (fun u ↦ K u * Φ (s - u)) s (a := 0) (b := s)).symm
  simp only [id_eq, mul_one, hg_ss, mul_zero, zero_add] at hd; rwa [hswap_s] at hd

private lemma fdt_double_integral_reduce {K Φ Φ' : ℝ → ℝ} (hK : Continuous K)
    (hΦ : ∀ x, HasDerivAt Φ (Φ' x) x) {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..t, Φ (t - τ) * Φ (t - τ') * K |τ - τ'|) =
      2 * ∫ u in (0 : ℝ)..t, K u * ∫ τ' in (0 : ℝ)..(t - u), Φ (t - u - τ') * Φ (t - τ') := by
  have hΦc := continuous_of_hasDerivAt hΦ
  have hH_le : Continuous (Function.uncurry fun τ τ' : ℝ ↦
      Φ (t - τ) * Φ (t - τ') * K (τ - τ')) := by unfold Function.uncurry; fun_prop
  have hH_ge : Continuous (Function.uncurry fun τ τ' : ℝ ↦
      Φ (t - τ) * Φ (t - τ') * K (τ' - τ)) := by unfold Function.uncurry; fun_prop
  have hsplit : (∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..t, Φ (t - τ) * Φ (t - τ') * K |τ - τ'|) =
      (∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ, Φ (t - τ) * Φ (t - τ') * K (τ - τ')) +
        (∫ τ in (0 : ℝ)..t, ∫ τ' in τ..t, Φ (t - τ) * Φ (t - τ') * K (τ' - τ)) := by
    have hinner : ∀ τ ∈ uIcc (0 : ℝ) t,
        (∫ τ' in (0 : ℝ)..t, Φ (t - τ) * Φ (t - τ') * K |τ - τ'|) =
          (∫ τ' in (0 : ℝ)..τ, Φ (t - τ) * Φ (t - τ') * K (τ - τ')) +
            (∫ τ' in τ..t, Φ (t - τ) * Φ (t - τ') * K (τ' - τ)) := by
      intro τ hτ; rw [uIcc_of_le ht] at hτ
      have hci : Continuous (fun τ' ↦ Φ (t - τ) * Φ (t - τ') * K |τ - τ'|) := by fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hci.intervalIntegrable 0 τ) (hci.intervalIntegrable τ t)]
      congr 1
      · refine intervalIntegral.integral_congr fun τ' hτ' ↦ ?_
        rw [uIcc_of_le hτ.1] at hτ'; rw [abs_of_nonneg (by linarith [hτ'.2])]
      · refine intervalIntegral.integral_congr fun τ' hτ' ↦ ?_
        rw [uIcc_of_le hτ.2] at hτ'; rw [abs_of_nonpos (by linarith [hτ'.1]), neg_sub]
    rw [intervalIntegral.integral_congr hinner]
    exact intervalIntegral.integral_add (μ := volume)
      (integrable_triangle_left hH_le ht) (integrable_triangle_right hH_ge ht)
  have htri_eq : (∫ τ in (0 : ℝ)..t, ∫ τ' in τ..t, Φ (t - τ) * Φ (t - τ') * K (τ' - τ)) =
      ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ, Φ (t - τ) * Φ (t - τ') * K (τ - τ') := by
    rw [integral_triangle_swap (H := fun τ' τ ↦ Φ (t - τ') * Φ (t - τ) * K (τ' - τ))
      (by unfold Function.uncurry; fun_prop) ht]
    refine intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ ?_
    ring
  have hshift : (∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ, Φ (t - τ) * Φ (t - τ') * K (τ - τ')) =
      ∫ u in (0 : ℝ)..t, K u * ∫ τ' in (0 : ℝ)..(t - u), Φ (t - u - τ') * Φ (t - τ') := by
    have h1 : (∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ, Φ (t - τ) * Φ (t - τ') * K (τ - τ')) =
        ∫ τ in (0 : ℝ)..t, ∫ u in (0 : ℝ)..τ, Φ (t - τ) * Φ (t - τ + u) * K u := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun τ' ↦ Φ (t - τ) * Φ (t - τ') * K (τ - τ')) τ (a := 0) (b := τ)
      simp only [sub_zero, sub_self, sub_sub_self] at hsub; rw [← hsub]
      exact intervalIntegral.integral_congr fun u _ ↦ by rw [show t - (τ - u) = t - τ + u by ring]
    rw [h1, integral_triangle_swap (H := fun τ u ↦ Φ (t - τ) * Φ (t - τ + u) * K u)
      (by unfold Function.uncurry; fun_prop) ht]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hsub1 := intervalIntegral.integral_comp_sub_left
      (fun z ↦ Φ z * Φ (z + u)) t (a := u) (b := t)
    have hsub2 := intervalIntegral.integral_comp_sub_left
      (fun z ↦ Φ z * Φ (z + u)) (t - u) (a := 0) (b := t - u)
    have hcancel : ∀ x : ℝ, t - u - x + u = t - x := fun x ↦ by ring
    simp only [sub_self, sub_zero, hcancel] at hsub1 hsub2
    rw [intervalIntegral.integral_mul_const (f := fun τ ↦ Φ (t - τ) * Φ (t - τ + u)),
      mul_comm _ (K u), hsub1, ← hsub2]
  rw [hsplit, htri_eq, ← two_mul, hshift]

private lemma fdt_double_integral_of_ode {K Φ Φ' R R' : ℝ → ℝ} (hK : Continuous K)
    (hΦ : ∀ x, HasDerivAt Φ (Φ' x) x) (hΦ' : Continuous Φ')
    (hR : ∀ x, HasDerivAt R (R' x) x) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) (h0 : R 0 = 1)
    (hode : ∀ r, c * (2 * (Φ r * ∫ τ in (0 : ℝ)..r, K (r - τ) * Φ τ)) = -R' r) :
    c * (∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..t, Φ (t - τ) * Φ (t - τ') * K |τ - τ'|) =
      1 - R t := by
  let J : ℝ → ℝ := fun r ↦
    ∫ u in (0 : ℝ)..r, K u * ∫ τ' in (0 : ℝ)..(r - u), Φ (r - u - τ') * Φ (r - τ')
  have hderiv : ∀ r : ℝ, HasDerivAt (fun s ↦ c * (2 * J s) + R s) 0 r := fun r ↦ by
    have hLHS := ((fdt_J_hasDerivAt hK hΦ hΦ' r).const_mul 2).const_mul c
    rw [hode r] at hLHS; convert hLHS.add (hR r) using 1; ring
  have hconst := is_const_of_deriv_eq_zero
    (fun r ↦ (hderiv r).differentiableAt) (fun r ↦ (hderiv r).deriv) t 0
  have hzero : c * (2 * J 0) + R 0 = 1 := by simp [J, h0]
  rw [hzero] at hconst; rw [fdt_double_integral_reduce hK hΦ ht]; dsimp [J] at hconst; linarith

private lemma fdt_double_integral_G₀ {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) (hK : Continuous K) {t : ℝ} (ht : 0 ≤ t) :
    ω₀ ^ 2 * (∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..t, G₀ (t - τ) * G₀ (t - τ') * K |τ - τ'|) =
      1 - S₀ t ^ 2 - ω₀ ^ 2 * G₀ t ^ 2 := by
  have h1 := fdt_double_integral_of_ode hK (relaxation_G₀_hasDerivAt h)
    (relaxation_R₀_continuous h)
    (fun r ↦ ((relaxation_S₀_hasDerivAt h r).mul (relaxation_S₀_hasDerivAt h r)).add
      (((relaxation_G₀_hasDerivAt h r).mul (relaxation_G₀_hasDerivAt h r)).const_mul (ω₀ ^ 2)))
    (ω₀ ^ 2) ht (by simp [h.hS₀_zero, h.hG₀_zero]) fun r ↦ by
      rw [relaxation_memory_conv_G₀ h hK r]; ring
  dsimp only [Pi.add_apply, Pi.mul_apply] at h1
  linarith [show S₀ t * S₀ t + ω₀ ^ 2 * (G₀ t * G₀ t) = S₀ t ^ 2 + ω₀ ^ 2 * G₀ t ^ 2 by ring]

private lemma fdt_double_integral_R₀ {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) (hK : Continuous K) {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..t, R₀ (t - τ) * R₀ (t - τ') * K |τ - τ'|) =
      1 - R₀ t ^ 2 - ω₀ ^ 2 * G₀ t ^ 2 := by
  have h1 := fdt_double_integral_of_ode hK (relaxation_R₀_hasDerivAt h)
    (relaxation_R₀_deriv_continuous h)
    (fun r ↦ ((relaxation_R₀_hasDerivAt h r).mul (relaxation_R₀_hasDerivAt h r)).add
      (((relaxation_G₀_hasDerivAt h r).mul (relaxation_G₀_hasDerivAt h r)).const_mul (ω₀ ^ 2)))
    1 ht (by simp [h.hR₀_zero, h.hG₀_zero]) fun r ↦ by
      have hv := h.hR₀_volterra r
      rw [show (∫ τ in (0 : ℝ)..r, K (r - τ) * R₀ τ) = -deriv R₀ r - ω₀ ^ 2 * G₀ r by linarith]
      ring
  dsimp only [Pi.add_apply, Pi.mul_apply] at h1
  linarith [show R₀ t * R₀ t + ω₀ ^ 2 * (G₀ t * G₀ t) = R₀ t ^ 2 + ω₀ ^ 2 * G₀ t ^ 2 by ring]

private lemma fdt_noise_conv_sq_eq (p : DeltaProtocolParams) {K Φ : ℝ → ℝ}
    (hK : Continuous K) (hΦ : Continuous Φ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ : ℝ → Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hξ_path : ∀ ω, IntervalIntegrable (fun τ ↦ ξ τ ω) volume 0 t)
    (hξ_int : Integrable (fun q : (ℝ × ℝ) × Ω ↦ ξ q.1.1 q.2 * ξ q.1.2 q.2)
      (((volume.restrict (uIoc 0 t)).prod (volume.restrict (uIoc 0 t))).prod P))
    (hFDT : ∀ τ τ' : ℝ, ∫ ω, ξ τ ω * ξ τ' ω ∂P = p.m * p.T * K |τ - τ'|) :
    (∫ ω, (∫ τ in (0 : ℝ)..t, Φ (t - τ) * ξ τ ω) ^ 2 ∂P) =
      p.m * p.T * ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..t, Φ (t - τ) * Φ (t - τ') * K |τ - τ'| := by
  let μ₀ := volume.restrict (uIoc (0 : ℝ) t)
  have hΦ2c : Continuous (fun q : ℝ × ℝ ↦ Φ (t - q.1) * Φ (t - q.2)) := by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_uIcc.prod isCompact_uIcc).exists_bound_of_continuousOn
    hΦ2c.continuousOn (s := uIcc 0 t ×ˢ uIcc 0 t)
  have hjoint : Integrable (fun z : (ℝ × ℝ) × Ω ↦
      (Φ (t - z.1.1) * Φ (t - z.1.2)) * (ξ z.1.1 z.2 * ξ z.1.2 z.2)) ((μ₀.prod μ₀).prod P) := by
    refine (hξ_int.norm.const_mul (max C 0)).mono'
      (((hΦ2c.measurable.comp measurable_fst).aestronglyMeasurable).mul
        hξ_int.aestronglyMeasurable) ?_
    dsimp [μ₀]; rw [← Measure.restrict_univ (μ := P), Measure.prod_restrict, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem
      ((measurableSet_uIoc.prod measurableSet_uIoc).prod MeasurableSet.univ)] with z hz
    rw [abs_mul]
    have hC1 : |Φ (t - z.1.1) * Φ (t - z.1.2)| ≤ max C 0 := by
      have h1 := (hC z.1 ⟨uIoc_subset_uIcc hz.1.1, uIoc_subset_uIcc hz.1.2⟩).trans (le_max_left C 0)
      simpa only [Real.norm_eq_abs] using h1
    exact mul_le_mul_of_nonneg_right hC1 (abs_nonneg _)
  have hsq : ∀ ω : Ω, (∫ τ in (0 : ℝ)..t, Φ (t - τ) * ξ τ ω) ^ 2 =
      ∫ q : ℝ × ℝ, (Φ (t - q.1) * Φ (t - q.2)) * (ξ q.1 ω * ξ q.2 ω) ∂(μ₀.prod μ₀) := fun ω ↦ by
    have hi : IntervalIntegrable (fun τ ↦ Φ (t - τ) * ξ τ ω) volume 0 t :=
      (hξ_path ω).continuousOn_mul (by fun_prop : Continuous _).continuousOn
    rw [sq, ← intervalIntegral.integral_mul_const (r := ∫ τ' in (0 : ℝ)..t, Φ (t - τ') * ξ τ' ω),
      intervalIntegral.integral_of_le ht,
      show (fun τ ↦ (Φ (t - τ) * ξ τ ω) * ∫ τ' in (0 : ℝ)..t, Φ (t - τ') * ξ τ' ω) =
        fun τ ↦ ∫ τ' in Ioc (0 : ℝ) t, (Φ (t - τ) * Φ (t - τ')) * (ξ τ ω * ξ τ' ω) by
        ext τ; rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht]
        exact setIntegral_congr_fun measurableSet_Ioc fun τ' _ ↦ by ring]
    have hprod_ω : Integrable (fun q : ℝ × ℝ ↦
        (Φ (t - q.1) * Φ (t - q.2)) * (ξ q.1 ω * ξ q.2 ω)) (μ₀.prod μ₀) := by
      rw [show (fun q : ℝ × ℝ ↦ (Φ (t - q.1) * Φ (t - q.2)) * (ξ q.1 ω * ξ q.2 ω)) =
        fun q ↦ (Φ (t - q.1) * ξ q.1 ω) * (Φ (t - q.2) * ξ q.2 ω) by ext q; ring]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht, IntegrableOn] at hi
      dsimp [μ₀]; rw [uIoc_of_le ht]; exact hi.mul_prod hi
    simpa [μ₀, uIoc_of_le ht] using (integral_prod _ hprod_ω).symm
  simp_rw [hsq]; rw [← integral_integral_swap hjoint]
  have hK_prod_int : Integrable (Function.uncurry fun τ τ' : ℝ ↦
      Φ (t - τ) * Φ (t - τ') * K |τ - τ'|) (μ₀.prod μ₀) :=
    integrable_uncurry_uIoc_prod (by unfold Function.uncurry; fun_prop) t
  rw [show (fun q : ℝ × ℝ ↦ ∫ ω, (Φ (t - q.1) * Φ (t - q.2)) * (ξ q.1 ω * ξ q.2 ω) ∂P) =
      fun q ↦ (p.m * p.T) * (Φ (t - q.1) * Φ (t - q.2) * K |q.1 - q.2|) by
      ext q; rw [integral_const_mul, hFDT q.1 q.2]; ring,
    integral_const_mul,
    integral_prod (fun q : ℝ × ℝ ↦ Φ (t - q.1) * Φ (t - q.2) * K |q.1 - q.2|) hK_prod_int]
  simp [μ₀, uIoc_of_le ht, intervalIntegral.integral_of_le ht]

/-- Fluctuation-dissipation variance identity for the displacement noise convolution
$\langle (G_0 * \xi)^2(t)\rangle = \frac{mT}{\omega_0^2}(1 - S_0(t)^2) - mT\,G_0(t)^2$
(Eq. 56 of `arXiv:2402.12124v1`). -/
theorem fdt_conv_G₀_sq (p : DeltaProtocolParams) {K : ℝ → ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) (hK : Continuous K)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ : ℝ → Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hξ_path : ∀ ω, IntervalIntegrable (fun τ ↦ ξ τ ω) volume 0 t)
    (hξ_int : Integrable (fun q : (ℝ × ℝ) × Ω ↦ ξ q.1.1 q.2 * ξ q.1.2 q.2)
      (((volume.restrict (uIoc 0 t)).prod (volume.restrict (uIoc 0 t))).prod P))
    (hFDT : ∀ τ τ' : ℝ, ∫ ω, ξ τ ω * ξ τ' ω ∂P = p.m * p.T * K |τ - τ'|) :
    ∫ ω, (∫ τ in (0 : ℝ)..t, G₀ (t - τ) * ξ τ ω) ^ 2 ∂P =
      (p.m * p.T / p.ω₀ ^ 2) * (1 - S₀ t ^ 2) - p.m * p.T * G₀ t ^ 2 := by
  rw [fdt_noise_conv_sq_eq p hK (relaxation_G₀_continuous h) P ht hξ_path hξ_int hFDT]
  have hdbl := fdt_double_integral_G₀ h hK ht; have hω0 := ω₀_ne_zero p.toOscillatorParams
  have hω : p.ω₀ ^ 2 ≠ 0 := pow_ne_zero 2 hω0
  rw [eq_div_of_mul_eq hω (by linarith :
    (∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..t, G₀ (t - τ) * G₀ (t - τ') * K |τ - τ'|) *
      p.ω₀ ^ 2 = 1 - S₀ t ^ 2 - p.ω₀ ^ 2 * G₀ t ^ 2)]; field_simp

/-- Fluctuation-dissipation variance identity for the velocity noise convolution
$\langle (R_0 * \xi)^2(t)\rangle = mT[1 - R_0(t)^2 - \omega_0^2 G_0(t)^2]$
(Eq. 63 of `arXiv:2402.12124v1`). -/
theorem fdt_conv_R₀_sq (p : DeltaProtocolParams) {K : ℝ → ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) (hK : Continuous K)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ : ℝ → Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hξ_path : ∀ ω, IntervalIntegrable (fun τ ↦ ξ τ ω) volume 0 t)
    (hξ_int : Integrable (fun q : (ℝ × ℝ) × Ω ↦ ξ q.1.1 q.2 * ξ q.1.2 q.2)
      (((volume.restrict (uIoc 0 t)).prod (volume.restrict (uIoc 0 t))).prod P))
    (hFDT : ∀ τ τ' : ℝ, ∫ ω, ξ τ ω * ξ τ' ω ∂P = p.m * p.T * K |τ - τ'|) :
    ∫ ω, (∫ τ in (0 : ℝ)..t, R₀ (t - τ) * ξ τ ω) ^ 2 ∂P =
      p.m * p.T * (1 - R₀ t ^ 2 - p.ω₀ ^ 2 * G₀ t ^ 2) := by
  rw [fdt_noise_conv_sq_eq p hK (relaxation_R₀_continuous h) P ht hξ_path hξ_int hFDT,
    fdt_double_integral_R₀ h hK ht]


private lemma mean_sq_three_term (p : DeltaProtocolParams)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {q₀ v₀ N : Ω → ℝ} (c₁ c₂ c₃ V : ℝ)
    (hq₀_int : Integrable (fun ω ↦ q₀ ω ^ 2) P) (hv₀_int : Integrable (fun ω ↦ v₀ ω ^ 2) P)
    (hN_int : Integrable (fun ω ↦ N ω ^ 2) P) (hqv_int : Integrable (fun ω ↦ q₀ ω * v₀ ω) P)
    (hqN_int : Integrable (fun ω ↦ q₀ ω * N ω) P) (hvN_int : Integrable (fun ω ↦ v₀ ω * N ω) P)
    (hq₀ : ∫ ω, q₀ ω ^ 2 ∂P = p.T / p.k₀) (hv₀ : ∫ ω, v₀ ω ^ 2 ∂P = p.T / p.m)
    (hqv : ∫ ω, q₀ ω * v₀ ω ∂P = 0) (hqN : ∫ ω, q₀ ω * N ω ∂P = 0)
    (hvN : ∫ ω, v₀ ω * N ω ∂P = 0) (hN : ∫ ω, N ω ^ 2 ∂P = V) :
    (∫ ω, (c₁ * q₀ ω + c₂ * v₀ ω + c₃ * N ω) ^ 2 ∂P) =
      c₁ ^ 2 * (p.T / p.k₀) + c₂ ^ 2 * (p.T / p.m) + c₃ ^ 2 * V := by
  have hi1 := (hq₀_int.const_mul (c₁ ^ 2)).add (hv₀_int.const_mul (c₂ ^ 2))
  have hi2 := hi1.add (hN_int.const_mul (c₃ ^ 2))
  have hi3 := hi2.add (hqv_int.const_mul (2 * c₁ * c₂))
  have hi4 := hi3.add (hqN_int.const_mul (2 * c₁ * c₃))
  have h12 : (∫ ω, (c₁ ^ 2 * q₀ ω ^ 2 + c₂ ^ 2 * v₀ ω ^ 2) ∂P) =
      c₁ ^ 2 * (p.T / p.k₀) + c₂ ^ 2 * (p.T / p.m) := by
    rw [integral_add (hq₀_int.const_mul (c₁ ^ 2)) (hv₀_int.const_mul (c₂ ^ 2)),
      integral_const_mul, integral_const_mul, hq₀, hv₀]
  have h123 : (∫ ω, ((c₁ ^ 2 * q₀ ω ^ 2 + c₂ ^ 2 * v₀ ω ^ 2) + c₃ ^ 2 * N ω ^ 2) ∂P) =
      c₁ ^ 2 * (p.T / p.k₀) + c₂ ^ 2 * (p.T / p.m) + c₃ ^ 2 * V := by
    rw [integral_add (f := fun ω ↦ c₁ ^ 2 * q₀ ω ^ 2 + c₂ ^ 2 * v₀ ω ^ 2)
      (g := fun ω ↦ c₃ ^ 2 * N ω ^ 2) hi1 (hN_int.const_mul (c₃ ^ 2)),
      h12, integral_const_mul, hN]
  have h1234 : (∫ ω, (((c₁ ^ 2 * q₀ ω ^ 2 + c₂ ^ 2 * v₀ ω ^ 2) + c₃ ^ 2 * N ω ^ 2) +
      2 * c₁ * c₂ * (q₀ ω * v₀ ω)) ∂P) =
      c₁ ^ 2 * (p.T / p.k₀) + c₂ ^ 2 * (p.T / p.m) + c₃ ^ 2 * V := by
    rw [integral_add
      (f := fun ω ↦ (c₁ ^ 2 * q₀ ω ^ 2 + c₂ ^ 2 * v₀ ω ^ 2) + c₃ ^ 2 * N ω ^ 2)
      (g := fun ω ↦ 2 * c₁ * c₂ * (q₀ ω * v₀ ω)) hi2 (hqv_int.const_mul (2 * c₁ * c₂)),
      h123, integral_const_mul, hqv]
    ring
  have h12345 : (∫ ω, ((((c₁ ^ 2 * q₀ ω ^ 2 + c₂ ^ 2 * v₀ ω ^ 2) + c₃ ^ 2 * N ω ^ 2) +
      2 * c₁ * c₂ * (q₀ ω * v₀ ω)) + 2 * c₁ * c₃ * (q₀ ω * N ω)) ∂P) =
      c₁ ^ 2 * (p.T / p.k₀) + c₂ ^ 2 * (p.T / p.m) + c₃ ^ 2 * V := by
    rw [integral_add
      (f := fun ω ↦ ((c₁ ^ 2 * q₀ ω ^ 2 + c₂ ^ 2 * v₀ ω ^ 2) + c₃ ^ 2 * N ω ^ 2) +
        2 * c₁ * c₂ * (q₀ ω * v₀ ω))
      (g := fun ω ↦ 2 * c₁ * c₃ * (q₀ ω * N ω)) hi3 (hqN_int.const_mul (2 * c₁ * c₃)),
      h1234, integral_const_mul, hqN]
    ring
  have hL1 : (∫ ω, (c₁ * q₀ ω + c₂ * v₀ ω + c₃ * N ω) ^ 2 ∂P) =
      (∫ ω, (((((c₁ ^ 2 * q₀ ω ^ 2 + c₂ ^ 2 * v₀ ω ^ 2) + c₃ ^ 2 * N ω ^ 2) +
        2 * c₁ * c₂ * (q₀ ω * v₀ ω)) + 2 * c₁ * c₃ * (q₀ ω * N ω)) +
        2 * c₂ * c₃ * (v₀ ω * N ω)) ∂P) := by
    congr 1; ext ω; ring
  rw [hL1, integral_add
    (f := fun ω ↦ (((c₁ ^ 2 * q₀ ω ^ 2 + c₂ ^ 2 * v₀ ω ^ 2) + c₃ ^ 2 * N ω ^ 2) +
      2 * c₁ * c₂ * (q₀ ω * v₀ ω)) + 2 * c₁ * c₃ * (q₀ ω * N ω))
    (g := fun ω ↦ 2 * c₂ * c₃ * (v₀ ω * N ω)) hi4 (hvN_int.const_mul (2 * c₂ * c₃)),
    h12345, integral_const_mul, hvN]
  ring

/-- Ensemble mean-square displacement identity $\langle q^2(t)\rangle = \frac{T}{k_0}[1 -
\frac{2a}{m}S_0(t)G_0(t) + (\frac{a}{m})^2 G_0(t)^2]$ (Eq. 57 of `arXiv:2402.12124v1`). -/
theorem mean_sq_displacement (p : DeltaProtocolParams) {K : ℝ → ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) (hK : Continuous K)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ : ℝ → Ω → ℝ} {q₀ v₀ : Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hξ_path : ∀ ω, IntervalIntegrable (fun τ ↦ ξ τ ω) volume 0 t)
    (hξ_int : Integrable (fun q : (ℝ × ℝ) × Ω ↦ ξ q.1.1 q.2 * ξ q.1.2 q.2)
      (((volume.restrict (uIoc 0 t)).prod (volume.restrict (uIoc 0 t))).prod P))
    (hFDT : ∀ τ τ' : ℝ, ∫ ω, ξ τ ω * ξ τ' ω ∂P = p.m * p.T * K |τ - τ'|)
    (hq₀_int : Integrable (fun ω ↦ q₀ ω ^ 2) P) (hv₀_int : Integrable (fun ω ↦ v₀ ω ^ 2) P)
    (hN_int : Integrable (fun ω ↦ (∫ τ in (0 : ℝ)..t, G₀ (t - τ) * ξ τ ω) ^ 2) P)
    (hqv_int : Integrable (fun ω ↦ q₀ ω * v₀ ω) P)
    (hqN_int : Integrable (fun ω ↦ q₀ ω * ∫ τ in (0 : ℝ)..t, G₀ (t - τ) * ξ τ ω) P)
    (hvN_int : Integrable (fun ω ↦ v₀ ω * ∫ τ in (0 : ℝ)..t, G₀ (t - τ) * ξ τ ω) P)
    (hq₀ : ∫ ω, q₀ ω ^ 2 ∂P = p.T / p.k₀) (hv₀ : ∫ ω, v₀ ω ^ 2 ∂P = p.T / p.m)
    (hqv : ∫ ω, q₀ ω * v₀ ω ∂P = 0)
    (hqN : ∫ ω, q₀ ω * (∫ τ in (0 : ℝ)..t, G₀ (t - τ) * ξ τ ω) ∂P = 0)
    (hvN : ∫ ω, v₀ ω * (∫ τ in (0 : ℝ)..t, G₀ (t - τ) * ξ τ ω) ∂P = 0) :
    ∫ ω, gleDisplacement p S₀ G₀ (fun τ ↦ ξ τ ω) (q₀ ω) (v₀ ω) t ^ 2 ∂P =
      meanSqDisplacement p S₀ G₀ t := by
  let c₁ := S₀ t - p.a / p.m * G₀ t; let c₂ := G₀ t; let c₃ := 1 / p.m
  rw [show (fun ω ↦ gleDisplacement p S₀ G₀ (fun τ ↦ ξ τ ω) (q₀ ω) (v₀ ω) t ^ 2) =
      fun ω ↦ (c₁ * q₀ ω + c₂ * v₀ ω + c₃ * ∫ τ in (0 : ℝ)..t, G₀ (t - τ) * ξ τ ω) ^ 2 from
      funext fun ω ↦ by rw [gleDisplacement_def]; dsimp [c₁, c₂, c₃]; ring,
    mean_sq_three_term p P c₁ c₂ c₃ _ hq₀_int hv₀_int hN_int hqv_int hqN_int hvN_int
      hq₀ hv₀ hqv hqN hvN (fdt_conv_G₀_sq p h hK P ht hξ_path hξ_int hFDT)]
  rw [meanSqDisplacement_def]; dsimp [c₁, c₂, c₃]
  have hω := ω₀_sq p.toOscillatorParams; have hm := p.hm.ne'; have hk := p.hk₀.ne'
  rw [hω]; field_simp; ring

/-- Ensemble mean-square velocity identity $\langle v^2(t)\rangle = \frac{T}{m}[1 +
\frac{2a}{m}G_0(t)R_0(t) + (\frac{a}{m\omega_0})^2 R_0(t)^2]$ (Eq. 64 of `arXiv:2402.12124v1`). -/
theorem mean_sq_velocity (p : DeltaProtocolParams) {K : ℝ → ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) (hK : Continuous K)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ : ℝ → Ω → ℝ} {q₀ v₀ : Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hξ_path : ∀ ω, IntervalIntegrable (fun τ ↦ ξ τ ω) volume 0 t)
    (hξ_int : Integrable (fun q : (ℝ × ℝ) × Ω ↦ ξ q.1.1 q.2 * ξ q.1.2 q.2)
      (((volume.restrict (uIoc 0 t)).prod (volume.restrict (uIoc 0 t))).prod P))
    (hFDT : ∀ τ τ' : ℝ, ∫ ω, ξ τ ω * ξ τ' ω ∂P = p.m * p.T * K |τ - τ'|)
    (hq₀_int : Integrable (fun ω ↦ q₀ ω ^ 2) P) (hv₀_int : Integrable (fun ω ↦ v₀ ω ^ 2) P)
    (hN_int : Integrable (fun ω ↦ (∫ τ in (0 : ℝ)..t, R₀ (t - τ) * ξ τ ω) ^ 2) P)
    (hqv_int : Integrable (fun ω ↦ q₀ ω * v₀ ω) P)
    (hqN_int : Integrable (fun ω ↦ q₀ ω * ∫ τ in (0 : ℝ)..t, R₀ (t - τ) * ξ τ ω) P)
    (hvN_int : Integrable (fun ω ↦ v₀ ω * ∫ τ in (0 : ℝ)..t, R₀ (t - τ) * ξ τ ω) P)
    (hq₀ : ∫ ω, q₀ ω ^ 2 ∂P = p.T / p.k₀) (hv₀ : ∫ ω, v₀ ω ^ 2 ∂P = p.T / p.m)
    (hqv : ∫ ω, q₀ ω * v₀ ω ∂P = 0)
    (hqN : ∫ ω, q₀ ω * (∫ τ in (0 : ℝ)..t, R₀ (t - τ) * ξ τ ω) ∂P = 0)
    (hvN : ∫ ω, v₀ ω * (∫ τ in (0 : ℝ)..t, R₀ (t - τ) * ξ τ ω) ∂P = 0) :
    ∫ ω, gleVelocity p G₀ R₀ (fun τ ↦ ξ τ ω) (q₀ ω) (v₀ ω) t ^ 2 ∂P =
      meanSqVelocity p G₀ R₀ t := by
  let c₁ := -(p.ω₀ ^ 2 * G₀ t + p.a / p.m * R₀ t); let c₂ := R₀ t; let c₃ := 1 / p.m
  rw [show (fun ω ↦ gleVelocity p G₀ R₀ (fun τ ↦ ξ τ ω) (q₀ ω) (v₀ ω) t ^ 2) =
      fun ω ↦ (c₁ * q₀ ω + c₂ * v₀ ω + c₃ * ∫ τ in (0 : ℝ)..t, R₀ (t - τ) * ξ τ ω) ^ 2 from
      funext fun ω ↦ by rw [gleVelocity_def]; dsimp [c₁, c₂, c₃]; ring,
    mean_sq_three_term p P c₁ c₂ c₃ _ hq₀_int hv₀_int hN_int hqv_int hqN_int hvN_int
      hq₀ hv₀ hqv hqN hvN (fdt_conv_R₀_sq p h hK P ht hξ_path hξ_int hFDT)]
  rw [meanSqVelocity_def]; dsimp [c₁, c₂, c₃]
  have hω := ω₀_sq p.toOscillatorParams; have hm := p.hm.ne'; have hk := p.hk₀.ne'
  have hω0 := ω₀_ne_zero p.toOscillatorParams
  rw [div_pow p.a (p.m * p.ω₀), show (p.m * p.ω₀) ^ 2 = p.m * p.k₀ by
    rw [mul_pow, hω]; field_simp, hω]; field_simp; ring

private lemma meanSqDisplacement_hasDerivAt (p : DeltaProtocolParams) {K : ℝ → ℝ}
    {S₀ G₀ R₀ : ℝ → ℝ} (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) (t : ℝ) :
    HasDerivAt (meanSqDisplacement p S₀ G₀)
      ((p.T / p.k₀) * (-2 * (p.a / p.m) * ((-p.ω₀ ^ 2 * G₀ t) * G₀ t + S₀ t * R₀ t) +
        (p.a / p.m) ^ 2 * (2 * G₀ t * R₀ t))) t := by
  have hd := (((hasDerivAt_const t (1 : ℝ)).sub
    (((relaxation_S₀_hasDerivAt h t).mul (relaxation_G₀_hasDerivAt h t)).const_mul
      (2 * (p.a / p.m)))).add
    (((relaxation_G₀_hasDerivAt h t).mul (relaxation_G₀_hasDerivAt h t)).const_mul
      ((p.a / p.m) ^ 2))).const_mul (p.T / p.k₀)
  rw [show meanSqDisplacement p S₀ G₀ = fun y ↦ p.T / p.k₀ *
    (1 - 2 * (p.a / p.m) * (S₀ y * G₀ y) + (p.a / p.m) ^ 2 * (G₀ y * G₀ y)) from
    funext fun y ↦ by rw [meanSqDisplacement_def]; ring]
  convert hd using 1; ring

/-- Right-hand jump value $f(0^+) = \lim_{t \to 0^+} \frac{d}{dt}\langle q^2(t)\rangle =
-\frac{2 a T}{m k_0}$ (Eq. 60 of `arXiv:2402.12124v1`). -/
theorem meanSqDisplacement_deriv_zero (p : DeltaProtocolParams) {K : ℝ → ℝ}
    {S₀ G₀ R₀ : ℝ → ℝ} (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) :
    deriv (meanSqDisplacement p S₀ G₀) 0 = -2 * p.a * p.T / (p.m * p.k₀) := by
  rw [(meanSqDisplacement_hasDerivAt p h 0).deriv, h.hG₀_zero, h.hS₀_zero, h.hR₀_zero]; ring

/-- Right-hand limit $\lim_{t \to 0^+} \frac{d}{dt}\langle q^2(t)\rangle = -\frac{2 a T}{m k_0}$
(Eq. 60 of `arXiv:2402.12124v1`). -/
theorem meanSqDisplacement_deriv_tendsto_zero_right (p : DeltaProtocolParams) {K : ℝ → ℝ}
    {S₀ G₀ R₀ : ℝ → ℝ} (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) :
    Tendsto (deriv (meanSqDisplacement p S₀ G₀)) (nhdsWithin 0 (Ioi 0))
      (nhds (-2 * p.a * p.T / (p.m * p.k₀))) := by
  have hcont : Continuous (deriv (meanSqDisplacement p S₀ G₀)) := by
    rw [funext fun t ↦ (meanSqDisplacement_hasDerivAt p h t).deriv]
    have hG := relaxation_G₀_continuous h; have hS := relaxation_S₀_continuous h
    have hR := relaxation_R₀_continuous h; fun_prop
  rw [← meanSqDisplacement_deriv_zero p h]; exact hcont.continuousWithinAt

/-- Mean work from the right-hand slope jump of $\langle q^2(t)\rangle$:
$\langle W\rangle = -\frac{a}{4}\frac{d}{dt}\langle q^2(0^+)\rangle$
(Section 3, Eq. 37 of `arXiv:2402.12124v1`). -/
theorem deltaMeanWork_eq_neg_mul_deriv_meanSqDisplacement_zero (p : DeltaProtocolParams)
    {K : ℝ → ℝ} {S₀ G₀ R₀ : ℝ → ℝ} (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) :
    -(p.a / 4) * deriv (meanSqDisplacement p S₀ G₀) 0 = deltaMeanWork p := by
  rw [meanSqDisplacement_deriv_zero p h, deltaMeanWork_def]
  have hm := p.hm.ne'; have hk := p.hk₀.ne'; field_simp; ring

/-- Potential energy value $E_p(0^+) = T / 2$ immediately after the delta impulse
(Eq. 54 of `arXiv:2402.12124v1`). -/
theorem meanPotentialEnergy_zero (p : DeltaProtocolParams) {K : ℝ → ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) :
    meanPotentialEnergy p S₀ G₀ 0 = p.T / 2 := by
  rw [meanPotentialEnergy_def, meanSqDisplacement_def, h.hG₀_zero]
  simp only [mul_zero, zero_pow two_ne_zero, sub_zero, add_zero, mul_one]
  have hk := p.hk₀.ne'; field_simp

/-- Continuity of the average potential energy across $t = 0$: $\lim_{t \to 0^+} E_p(t) = T/2$
(Eq. 54 of `arXiv:2402.12124v1`). -/
theorem meanPotentialEnergy_tendsto_zero_right (p : DeltaProtocolParams) {K : ℝ → ℝ}
    {S₀ G₀ R₀ : ℝ → ℝ} (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) :
    Tendsto (meanPotentialEnergy p S₀ G₀) (nhdsWithin 0 (Ioi 0)) (nhds (p.T / 2)) := by
  have hG := relaxation_G₀_continuous h; have hS := relaxation_S₀_continuous h
  have hcont : Continuous (meanPotentialEnergy p S₀ G₀) := by
    rw [funext (meanPotentialEnergy_def p S₀ G₀), funext (meanSqDisplacement_def p S₀ G₀)]
    fun_prop
  rw [← meanPotentialEnergy_zero p h]; exact hcont.continuousWithinAt

/-- Kinetic energy value $E_k(0^+) = T/2 + \langle W\rangle$ immediately after the delta impulse
(Eqs. 54, 65 of `arXiv:2402.12124v1`). -/
theorem meanKineticEnergy_zero (p : DeltaProtocolParams) {K : ℝ → ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) :
    meanKineticEnergy p G₀ R₀ 0 = p.T / 2 + deltaMeanWork p := by
  rw [meanKineticEnergy_def, meanSqVelocity_def, h.hG₀_zero, h.hR₀_zero, deltaMeanWork_def]
  have hm := p.hm.ne'; have hk := p.hk₀.ne'; have hω := ω₀_sq p.toOscillatorParams
  have hω0 := ω₀_ne_zero p.toOscillatorParams
  rw [div_pow p.a (p.m * p.ω₀), show (p.m * p.ω₀) ^ 2 = p.m * p.k₀ by
    rw [mul_pow, hω]; field_simp]; field_simp; ring

/-- Instantaneous kinetic energy jump $\lim_{t \to 0^+} E_k(t) = T/2 + \langle W\rangle$
(Eqs. 54, 65 of `arXiv:2402.12124v1`). -/
theorem meanKineticEnergy_tendsto_zero_right (p : DeltaProtocolParams) {K : ℝ → ℝ}
    {S₀ G₀ R₀ : ℝ → ℝ} (h : RelaxationSystem K p.ω₀ S₀ G₀ R₀) :
    Tendsto (meanKineticEnergy p G₀ R₀) (nhdsWithin 0 (Ioi 0))
      (nhds (p.T / 2 + deltaMeanWork p)) := by
  have hG := relaxation_G₀_continuous h; have hR := relaxation_R₀_continuous h
  have hcont : Continuous (meanKineticEnergy p G₀ R₀) := by
    rw [funext (meanKineticEnergy_def p G₀ R₀), funext (meanSqVelocity_def p G₀ R₀)]
    fun_prop
  rw [← meanKineticEnergy_zero p h]; exact hcont.continuousWithinAt

/-- Equivalence $\langle q^2(t)\rangle = \varphi(t)\langle q^2(0^-)\rangle$ between the
mean-square displacement (Eq. 57) and the dimensionless response function (Eqs. 76–77 of
`arXiv:2402.12124v1`). -/
theorem meanSqDisplacement_eq_responseFunction (p : DeltaProtocolParams) (S₀ G₀ : ℝ → ℝ)
    (t : ℝ) :
    meanSqDisplacement p S₀ G₀ t = responseFunction p.α p.ω₀ S₀ G₀ t * (p.T / p.k₀) := by
  rw [meanSqDisplacement_def, responseFunction_def, DeltaProtocolParams.α_def]
  have hm := p.hm.ne'; have hω := ω₀_ne_zero p.toOscillatorParams
  field_simp

end

end Papers.arxiv_2402_12124
