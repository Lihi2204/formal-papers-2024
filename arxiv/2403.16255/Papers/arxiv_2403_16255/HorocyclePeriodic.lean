module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, J. R. Partington, "Phase
   retrieval on circles and lines", arXiv:2403.16255, https://arxiv.org/abs/2403.16255, DOI:
   https://doi.org/10.4153/s0008439524000304. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HalfPlaneHardy.Basic
public import PaperLib.Analysis.Complex.InnerFunction.Radial
public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2403_16255.MobiusAutomorphisms

import PaperLib.Analysis.Complex.DiskSpace.Basic
import PaperLib.Dynamics.Complex.BlaschkeProduct
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Schwarz Reflection Across Vertical Lines and Horocycle Order Equality

Schwarz reflection across vertical lines $\mathrm{Re}\,\zeta = a$, the shift-by-$2$ cross-product
identity for inner functions pulled back to the right half-plane, Blaschke non-summability along
horizontal arithmetic progressions, and equality of zero multiplicities for inner functions with
equal modulus on the horocycle $\partial D(-1/2, 1/2) \setminus \{-1\}$, supporting Subsection 2.3
of Isabelle Chalendar and Jonathan R. Partington, *Phase retrieval on circles and lines*
(`arXiv:2403.16255`, `phase_mar27.tex`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.16255».schwarzVertReflect`,
  `Papers.«arxiv-2403.16255».analyticOnNhd_schwarzVertReflect`: holomorphic reflection
  $\zeta \mapsto \overline{f(2a - \bar{\zeta})}$ across $\mathrm{Re}\,\zeta = a$.
- `Papers.«arxiv-2403.16255».shift_two_cross_mul`: cross-product periodicity identity
  $I_1(\Phi(\zeta + 2)) I_2(\Phi(\zeta)) = I_2(\Phi(\zeta + 2)) I_1(\Phi(\zeta))$ on
  $\mathbb{C}_+$ from modulus equality on $\partial D(-1/2, 1/2) \setminus \{-1\}$.
- `Papers.«arxiv-2403.16255».analyticOrderAt_eq_of_eqOn_sphere_neg_half`: inner functions with equal
  modulus on $\partial D(-1/2, 1/2) \setminus \{-1\}$ have identical analytic order at every point
  of `Metric.ball (0 : ℂ) 1`.

## Source correspondence

- Proof of Theorem 2.13 (`\label{thm:halfp}`, `phase_mar27.tex`, lines 530–565): Schwarz reflection
  across $i\mathbb{R}$ and $1 + i\mathbb{R}$, $2$-periodicity of the meromorphic quotient on
  $\mathbb{C}_+$, and elimination of poles/zeros via Blaschke non-summability.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_16255

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

section HorocyclePeriodic

private lemma integral_addCircle_eq_Ioo_neg_pi_pi (φ : AddCircle (1 : ℝ) → ℝ) :
    ∫ θ : AddCircle (1 : ℝ), φ θ ∂PolydiscHardyCore.unitCircleMeasure =
      (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        φ (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) := by
  rw [PolydiscHardyCore.unitCircleMeasure_def, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) (-1 / 2 : ℝ), inv_one, one_smul]
  have hchg := intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ φ (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))))
    (c := 2 * Real.pi) Real.two_pi_pos.ne' (a := -1 / 2) (b := -1 / 2 + 1)
  rw [show 2 * Real.pi * (-1 / 2 : ℝ) = -Real.pi by ring,
    show 2 * Real.pi * (-1 / 2 + 1 : ℝ) = Real.pi by ring] at hchg
  have h1 : (∫ a in (-1 / 2 : ℝ)..(-1 / 2 + 1), φ (a : AddCircle (1 : ℝ))) =
      ∫ a in (-1 / 2 : ℝ)..(-1 / 2 + 1),
        φ (((2 * Real.pi * a / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) :=
    intervalIntegral.integral_congr fun a _ ↦ by congr 2; field_simp [Real.two_pi_pos.ne']
  rw [h1, hchg, smul_eq_mul, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]


private lemma measure_preimage_div_two_pi_eq_zero {S : Set (AddCircle (1 : ℝ))}
    (hS0 : PolydiscHardyCore.unitCircleMeasure S = 0) :
    volume ({θ : ℝ | θ ∈ Set.Ioo (-Real.pi) Real.pi ∧
      ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) ∈ S}) = 0 := by
  obtain ⟨T, hST, hTm, hT0⟩ := exists_measurable_superset_of_null hS0
  have hmeas_map : Measurable (fun θ : ℝ ↦ ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) :=
    (QuotientAddGroup.continuous_mk.comp (continuous_id.div_const _)).measurable
  have h0 : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      T.indicator (fun _ ↦ (1 : ℝ)) (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) = 0 := by
    have heq := integral_addCircle_eq_Ioo_neg_pi_pi (T.indicator (fun _ ↦ (1 : ℝ)))
    rw [integral_indicator hTm, setIntegral_const, Measure.real, hT0] at heq
    simp only [ENNReal.toReal_zero, zero_smul] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
  have hint_ind : IntegrableOn
      (fun θ : ℝ ↦
        T.indicator (fun _ ↦ (1 : ℝ)) (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))))
      (Set.Ioo (-Real.pi) Real.pi) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono'
      ((measurable_const.indicator hTm).comp hmeas_map).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun (θ : ℝ) _ ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
        by_cases h : ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) ∈ T <;> simp [h])
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun (_ : ℝ) _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hint_ind).mp h0
  rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hae0
  refine measure_mono_null (fun (θ : ℝ) hθ ↦ ?_) hae0
  change _ ∧ _ at hθ
  exact ⟨fun h0 ↦ one_ne_zero (by rwa [Set.indicator_of_mem (hST hθ.2)] at h0), hθ.1⟩


private lemma convex_halfSpace_re_gt (a : ℝ) : Convex ℝ {ζ : ℂ | a < ζ.re} := by
  intro x hx y hy u v hu hv huv
  change a < x.re at hx; change a < y.re at hy; change a < (u • x + v • y).re
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
  by_cases hu0 : u = 0
  · subst hu0; simp only [zero_add] at huv; subst huv; linarith
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have h1 : a * (u + v) < u * x.re + v * y.re := by
      nlinarith [mul_pos hu_pos (sub_pos.mpr hx), mul_nonneg hv (sub_pos.mpr hy).le]
    rwa [huv, mul_one] at h1

private lemma convex_halfSpace_re_lt (b : ℝ) : Convex ℝ {ζ : ℂ | ζ.re < b} := by
  intro x hx y hy u v hu hv huv
  change x.re < b at hx; change y.re < b at hy; change (u • x + v • y).re < b
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
  by_cases hu0 : u = 0
  · subst hu0; simp only [zero_add] at huv; subst huv; linarith
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have h1 : u * x.re + v * y.re < b * (u + v) := by
      nlinarith [mul_pos hu_pos (sub_pos.mpr hx), mul_nonneg hv (sub_pos.mpr hy).le]
    rwa [huv, mul_one] at h1

private lemma one_sub_conj_mul_ne_zero {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : 1 - starRingEnd ℂ a * z ≠ 0 := by
  intro h0
  have h1 : ‖starRingEnd ℂ a * z‖ = 1 := by
    have : starRingEnd ℂ a * z = 1 := by linear_combination -h0
    rw [this, norm_one]
  rw [norm_mul, Complex.norm_conj] at h1
  nlinarith [mem_ball_zero_iff.mp ha, mem_closedBall_zero_iff.mp hz, norm_nonneg a, norm_nonneg z]

private lemma norm_eq_of_normSq_eq {z w : ℂ} (h : z.re ^ 2 + z.im ^ 2 = w.re ^ 2 + w.im ^ 2) :
    ‖z‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg z) (norm_nonneg w), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  linarith

private lemma cayley_cayleyInv_of_re_pos {ζ : ℂ} (hζ : 0 < ζ.re) :
    Complex.rightHalfPlaneCayley 0 1 (Complex.rightHalfPlaneCayleyInv 0 1 ζ) = ζ :=
  Complex.rightHalfPlaneCayley_rightHalfPlaneCayleyInv one_ne_zero fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith

private lemma cayleyInv_cayley_of_mem_ball {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Complex.rightHalfPlaneCayleyInv 0 1 (Complex.rightHalfPlaneCayley 0 1 w) = w :=
  Complex.rightHalfPlaneCayleyInv_rightHalfPlaneCayley one_ne_zero
    (Complex.one_add_ne_zero_of_mem_ball hw)

private lemma cayleyInv_mem_ball {ζ : ℂ} (hζ : 0 < ζ.re) :
    Complex.rightHalfPlaneCayleyInv 0 1 ζ ∈ Metric.ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.mpr (Complex.norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one hζ)

private lemma one_sub_normSq_cayleyInv {ζ : ℂ} (hζ : 0 < ζ.re) :
    1 - ‖Complex.rightHalfPlaneCayleyInv 0 1 ζ‖ ^ 2 = 4 * ζ.re / ‖1 + ζ‖ ^ 2 := by
  have h1ζ : 1 + ζ ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  have h1 : Complex.rightHalfPlaneCayleyInv 0 1 ζ = (1 - ζ) / (1 + ζ) := by
    simp [Complex.rightHalfPlaneCayleyInv_apply]
  rw [h1, norm_div, div_pow, one_sub_div (sq_pos_of_pos (norm_pos_iff.mpr h1ζ)).ne',
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im,
    Complex.one_im, Complex.sub_im]
  congr 1; ring

/-- Lower bound comparing `1 - ‖w‖ ^ 2` with `2 * (1 - ‖psiOmegaAlpha 1 α w‖)` on the open unit
disc. -/
theorem one_sub_norm_psiOmegaAlpha_ge {α w : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ((1 - ‖α‖) / (4 * (1 + ‖α‖))) * (1 - ‖w‖ ^ 2) ≤
      2 * (1 - ‖psiOmegaAlpha 1 α w‖) := by
  let u := psiOmegaAlpha 1 α w
  have hu : u ∈ Metric.ball (0 : ℂ) 1 := mapsTo_psiOmegaAlpha_ball (by simp) hα hw
  have hden0 : ‖1 - starRingEnd ℂ α * w‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (one_sub_conj_mul_ne_zero hα (ball_subset_closedBall hw))
  have hpoly : ‖1 - starRingEnd ℂ α * w‖ ^ 2 - ‖α - w‖ ^ 2 =
      (1 - ‖α‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    have hαsq : α.re ^ 2 + α.im ^ 2 = ‖α‖ ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    have hwsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
    linear_combination (‖w‖ ^ 2 - 1) * hαsq + (α.re ^ 2 + α.im ^ 2 - 1) * hwsq
  have hu_sq : 1 - ‖u‖ ^ 2 =
      (1 - ‖α‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - starRingEnd ℂ α * w‖ ^ 2 := by
    have h1 : ‖u‖ = ‖α - w‖ / ‖1 - starRingEnd ℂ α * w‖ := by
      dsimp only [u]; rw [psiOmegaAlpha_apply, one_mul, norm_div]
    rw [h1, div_pow, one_sub_div (pow_ne_zero 2 hden0), hpoly]
  have hden4 : ‖1 - starRingEnd ℂ α * w‖ ^ 2 ≤ 4 := by
    have h2 : ‖1 - starRingEnd ℂ α * w‖ ≤ 2 := by
      calc ‖1 - starRingEnd ℂ α * w‖ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ α * w‖ := norm_sub_le _ _
        _ ≤ 1 + 1 * 1 := by
            rw [norm_one, norm_mul, Complex.norm_conj]
            exact add_le_add_right (mul_le_mul (mem_ball_zero_iff.mp hα).le
              (mem_ball_zero_iff.mp hw).le (norm_nonneg w) zero_le_one) 1
        _ = 2 := by norm_num
    nlinarith [norm_nonneg (1 - starRingEnd ℂ α * w)]
  have hcα4 : ((1 - ‖α‖) / (4 * (1 + ‖α‖))) * 4 ≤ 1 - ‖α‖ ^ 2 := by
    have hpos1 : 0 < 1 + ‖α‖ := by positivity
    have h4 : (1 - ‖α‖) / (4 * (1 + ‖α‖)) * 4 = (1 - ‖α‖) / (1 + ‖α‖) := by
      field_simp [hpos1.ne']
    rw [h4, div_le_iff₀ hpos1]
    nlinarith [norm_nonneg α, mem_ball_zero_iff.mp hα]
  have hw_nn : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
  have h3 : ((1 - ‖α‖) / (4 * (1 + ‖α‖))) * (1 - ‖w‖ ^ 2) ≤ 1 - ‖u‖ ^ 2 := by
    have hden_pos : 0 < ‖1 - starRingEnd ℂ α * w‖ :=
      norm_pos_iff.mpr (one_sub_conj_mul_ne_zero hα (ball_subset_closedBall hw))
    have hcα_nn : 0 ≤ (1 - ‖α‖) / (4 * (1 + ‖α‖)) :=
      div_nonneg (by linarith [mem_ball_zero_iff.mp hα]) (by positivity)
    rw [hu_sq, le_div_iff₀ (sq_pos_of_pos hden_pos)]
    calc ((1 - ‖α‖) / (4 * (1 + ‖α‖))) * (1 - ‖w‖ ^ 2) * ‖1 - starRingEnd ℂ α * w‖ ^ 2
        ≤ ((1 - ‖α‖) / (4 * (1 + ‖α‖))) * (1 - ‖w‖ ^ 2) * 4 :=
          mul_le_mul_of_nonneg_left hden4 (mul_nonneg hcα_nn hw_nn)
      _ = (((1 - ‖α‖) / (4 * (1 + ‖α‖))) * 4) * (1 - ‖w‖ ^ 2) := by ring
      _ ≤ (1 - ‖α‖ ^ 2) * (1 - ‖w‖ ^ 2) := mul_le_mul_of_nonneg_right hcα4 hw_nn
  exact h3.trans (by nlinarith [mem_ball_zero_iff.mp hu, norm_nonneg u])

/-- Precomposing an inner function on `𝔻` with `Complex.rightHalfPlaneCayleyInv 0 1` yields a
function analytic on `{ζ : ℂ | 0 < ζ.re}`. -/
theorem analyticOnNhd_comp_cayleyInv {I : ℂ → ℂ} (hI : Complex.IsInnerFunction I) :
    AnalyticOnNhd ℂ (fun ζ ↦ I (Complex.rightHalfPlaneCayleyInv 0 1 ζ)) {ζ : ℂ | 0 < ζ.re} :=
  fun ζ hζ ↦ (hI.differentiableOn.analyticOnNhd isOpen_ball _ (cayleyInv_mem_ball hζ)).comp
    (Complex.analyticOnNhd_rightHalfPlaneCayleyInv zero_lt_one ζ hζ)

private lemma exists_good_unitCircle_point {I : ℂ → ℂ} (hI : Complex.IsInnerFunction I) :
    ∃ ξ ∈ Complex.unitCircleSet,
      Tendsto (fun r : ℝ ↦ I ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 (Complex.innerRadialMap I ξ)) ∧
      ‖Complex.innerRadialMap I ξ‖ = 1 := by
  have h1 := Complex.ae_unitCircleMeasure_iff_ae_unitAddCircle.mp
    (Complex.ae_mem_unitCircleSet.and
      (hI.ae_tendsto_innerRadialMap.and hI.ae_norm_innerRadialMap_eq_one))
  have : (ae (volume : Measure UnitAddCircle)).NeBot :=
    ae_neBot.mpr (IsProbabilityMeasure.ne_zero (μ := volume))
  obtain ⟨ψ, hψ⟩ := h1.exists
  exact ⟨(AddCircle.toCircle ψ : ℂ), hψ⟩

/-- An inner function on `Metric.ball (0 : ℂ) 1` has finite analytic order at every interior
point. -/
theorem inner_analyticOrderAt_ne_top {I : ℂ → ℂ} (hI : Complex.IsInnerFunction I)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.ball (0 : ℂ) 1) :
    analyticOrderAt I w₀ ≠ ⊤ := by
  intro htop
  have h0 := (hI.differentiableOn.analyticOnNhd isOpen_ball
    ).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected hw₀
    ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently
  obtain ⟨ξ, hξ, hφ1, hφ2⟩ := exists_good_unitCircle_point hI
  have hlim0 : Tendsto (fun r : ℝ ↦ I ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hmem : (r : ℂ) * ξ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
        Complex.mem_unitCircleSet_iff.mp hξ, mul_one]; exact hr.2
    exact (h0 hmem).symm
  rw [tendsto_nhds_unique hφ1 hlim0, norm_zero] at hφ2
  exact zero_ne_one hφ2

/-- An inner function on `Metric.ball (0 : ℂ) 1` is eventually nonzero on every punctured
interior neighborhood. -/
theorem inner_not_eventually_eq_zero {I : ℂ → ℂ} (hI : Complex.IsInnerFunction I)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.ball (0 : ℂ) 1) : ∀ᶠ w in 𝓝[≠] w₀, I w ≠ 0 :=
  ((hI.differentiableOn.analyticAt
    (isOpen_ball.mem_nhds hw₀)).eventually_eq_zero_or_eventually_ne_zero).resolve_left
    fun h ↦ inner_analyticOrderAt_ne_top hI hw₀ (analyticOrderAt_eq_top.mpr h)

private lemma analyticOrderAt_add_two {h : ℂ → ℂ} {ζ : ℂ}
    (hh : AnalyticAt ℂ h (ζ + 2)) (htop : analyticOrderAt h (ζ + 2) ≠ ⊤) :
    analyticOrderAt (fun z ↦ h (z + 2)) ζ = analyticOrderAt h (ζ + 2) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ := hh.analyticOrderAt_eq_natCast.mp hn.symm
  refine ((hh.comp_of_eq (analyticAt_id.add analyticAt_const) rfl).analyticOrderAt_eq_natCast.mpr
    ⟨fun z ↦ g (z + 2), hg_an.comp_of_eq (analyticAt_id.add analyticAt_const) rfl,
      hg_ne, ?_⟩).trans hn
  filter_upwards [(continuousAt_id.add continuousAt_const).preimage_mem_nhds
    (hg_eq.filter_mono le_rfl)] with z hz
  simpa [add_sub_add_right_eq_sub] using hz

private lemma blaschkeFactor_ne_zero_of_ne {w₀ z : ℂ}
    (hw₀ : w₀ ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) (hne : z ≠ w₀) :
    Complex.blaschkeFactor w₀ z ≠ 0 := by
  rw [Complex.blaschkeFactor_def, div_ne_zero_iff]
  exact ⟨sub_ne_zero.mpr hne, one_sub_conj_mul_ne_zero hw₀ (ball_subset_closedBall hz)⟩

/-- Schwarz reflection `ζ ↦ conj (f (2a - conj ζ))` across the vertical line `Re ζ = a`. -/
def schwarzVertReflect (a : ℝ) (f : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  starRingEnd ℂ (f (((2 * a : ℝ) : ℂ) - starRingEnd ℂ ζ))

/-- Definitional equation for `schwarzVertReflect`. -/
theorem schwarzVertReflect_def (a : ℝ) (f : ℂ → ℂ) :
    schwarzVertReflect a f = fun ζ ↦ starRingEnd ℂ (f (((2 * a : ℝ) : ℂ) - starRingEnd ℂ ζ)) := by
  unfold schwarzVertReflect; rfl

/-- Pointwise evaluation formula for `schwarzVertReflect`. -/
@[simp, grind =]
theorem schwarzVertReflect_apply (a : ℝ) (f : ℂ → ℂ) (ζ : ℂ) :
    schwarzVertReflect a f ζ = starRingEnd ℂ (f (((2 * a : ℝ) : ℂ) - starRingEnd ℂ ζ)) := by
  unfold schwarzVertReflect; rfl

/-- If `f` is analytic on `{ζ : ℂ | 0 < ζ.re}`, then `schwarzVertReflect a f` is analytic on
`{ζ : ℂ | ζ.re < 2 * a}`. -/
theorem analyticOnNhd_schwarzVertReflect {a : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {ζ : ℂ | 0 < ζ.re}) :
    AnalyticOnNhd ℂ (schwarzVertReflect a f) {ζ : ℂ | ζ.re < 2 * a} := by
  refine DifferentiableOn.analyticOnNhd (fun ζ hζ ↦ ?_)
    (isOpen_lt Complex.continuous_re continuous_const)
  let ref (w : ℂ) : ℂ := ((2 * a : ℝ) : ℂ) - starRingEnd ℂ w
  have hw₀ : 0 < (ref ζ).re := by simp [ref]; linarith [show ζ.re < 2 * a from hζ]
  have hlim : Tendsto (slope f (ref ζ)) (𝓝[≠] (ref ζ)) (𝓝 (deriv f (ref ζ))) :=
    hasDerivAt_iff_tendsto_slope.mp (hf (ref ζ) hw₀).differentiableAt.hasDerivAt
  have href : Tendsto ref (𝓝[≠] ζ) (𝓝[≠] (ref ζ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.sub
      Complex.continuous_conj).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun w hw h0 ↦ hw ((starRingEnd ℂ).injective
        (sub_right_inj.mp h0))⟩
  refine (hasDerivAt_iff_tendsto_slope.mpr
    (((Complex.continuous_conj.tendsto _).comp (hlim.comp href)).neg.congr'
      (eventually_nhdsWithin_of_forall fun w _ ↦ ?_))).differentiableAt.differentiableWithinAt
  simp only [Function.comp_apply, slope_def_field, schwarzVertReflect, map_div₀, map_sub]
  have hd : starRingEnd ℂ (ref w) - starRingEnd ℂ (ref ζ) = -(w - ζ) := by
    dsimp only [ref]; simp only [map_sub, starRingEnd_self_apply]; ring
  rw [hd, div_neg, neg_neg]

private lemma eqOn_schwarzProd {a : ℝ} (ha : 0 < a) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {ζ : ℂ | 0 < ζ.re}) (hg : AnalyticOnNhd ℂ g {ζ : ℂ | 0 < ζ.re})
    (heq : ∀ y : ℝ, ‖f ((a : ℂ) + (y : ℂ) * Complex.I)‖ = ‖g ((a : ℂ) + (y : ℂ) * Complex.I)‖) :
    EqOn (fun ζ ↦ f ζ * schwarzVertReflect a f ζ) (fun ζ ↦ g ζ * schwarzVertReflect a g ζ)
      {ζ : ℂ | 0 < ζ.re ∧ ζ.re < 2 * a} := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (fun ζ hζ ↦ (hf ζ hζ.1).mul (analyticOnNhd_schwarzVertReflect hf ζ hζ.2))
    (fun ζ hζ ↦ (hg ζ hζ.1).mul (analyticOnNhd_schwarzVertReflect hg ζ hζ.2))
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt (2 * a))).isPreconnected
    (⟨by simp [ha], by simp; linarith⟩ : (a : ℂ) ∈ {ζ : ℂ | 0 < ζ.re ∧ ζ.re < 2 * a}) ?_
  have htend : Tendsto (fun n : ℕ ↦ (a : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
      atTop (𝓝[≠] (a : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (tendsto_const_nhds.add
        (((Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const Complex.I)),
      Eventually.of_forall fun n h0 ↦ by
        rw [Set.mem_singleton_iff] at h0
        have him := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at him
        exact (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).ne' him⟩
  refine htend.frequently (Eventually.of_forall fun n ↦ ?_).frequently
  have href : ∀ y : ℝ, ((2 * a : ℝ) : ℂ) - starRingEnd ℂ ((a : ℂ) + (y : ℂ) * Complex.I) =
      (a : ℂ) + (y : ℂ) * Complex.I := fun y ↦ by apply Complex.ext <;> simp; ring
  dsimp only [schwarzVertReflect]
  rw [href, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, heq]

private lemma norm_eqOn_two_add_imag {I₁ I₂ : ℂ → ℂ}
    (hI₁ : Complex.IsInnerFunction I₁) (hI₂ : Complex.IsInnerFunction I₂)
    (heq1 : ∀ y : ℝ, ‖I₁ (Complex.rightHalfPlaneCayleyInv 0 1 (1 + (y : ℂ) * Complex.I))‖ =
      ‖I₂ (Complex.rightHalfPlaneCayleyInv 0 1 (1 + (y : ℂ) * Complex.I))‖) :
    ∀ y : ℝ, ‖I₁ (Complex.rightHalfPlaneCayleyInv 0 1 (2 + (y : ℂ) * Complex.I))‖ =
      ‖I₂ (Complex.rightHalfPlaneCayleyInv 0 1 (2 + (y : ℂ) * Complex.I))‖ := by
  let f : ℂ → ℂ := fun ζ ↦ I₁ (Complex.rightHalfPlaneCayleyInv 0 1 ζ)
  let g : ℂ → ℂ := fun ζ ↦ I₂ (Complex.rightHalfPlaneCayleyInv 0 1 ζ)
  have hf_an : AnalyticOnNhd ℂ f {ζ : ℂ | 0 < ζ.re} := analyticOnNhd_comp_cayleyInv hI₁
  have hg_an : AnalyticOnNhd ℂ g {ζ : ℂ | 0 < ζ.re} := analyticOnNhd_comp_cayleyInv hI₂
  have hP1 := eqOn_schwarzProd zero_lt_one hf_an hg_an heq1
  have hdense : Dense {y : ℝ | ‖f (2 + (y : ℂ) * Complex.I)‖ = ‖g (2 + (y : ℂ) * Complex.I)‖} := by
    rw [Metric.dense_iff]; intro y₀ δ hδ
    let θ₁ : ℝ := -2 * Real.arctan (y₀ + δ); let θ₂ : ℝ := -2 * Real.arctan (y₀ - δ)
    have hθ₁_gt : -Real.pi < θ₁ := by dsimp [θ₁]; linarith [Real.arctan_lt_pi_div_two (y₀ + δ)]
    have hθ₂_lt : θ₂ < Real.pi := by dsimp [θ₂]; linarith [Real.neg_pi_div_two_lt_arctan (y₀ - δ)]
    have hθ₁₂ : θ₁ < θ₂ := by
      dsimp [θ₁, θ₂]; linarith [Real.arctan_strictMono (by linarith : y₀ - δ < y₀ + δ)]
    let B : Set ℂ := {ξ |
      ¬ (Tendsto (fun r : ℝ ↦ I₁ ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 (Complex.innerRadialMap I₁ ξ)) ∧
        ‖Complex.innerRadialMap I₁ ξ‖ = 1 ∧
        Tendsto (fun r : ℝ ↦ I₂ ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 (Complex.innerRadialMap I₂ ξ)) ∧
        ‖Complex.innerRadialMap I₂ ξ‖ = 1)}
    have hae_B : ∀ᵐ ξ ∂Complex.unitCircleMeasure, ξ ∉ B := by
      filter_upwards [hI₁.ae_tendsto_innerRadialMap, hI₁.ae_norm_innerRadialMap_eq_one,
        hI₂.ae_tendsto_innerRadialMap, hI₂.ae_norm_innerRadialMap_eq_one] with ξ h1 h2 h3 h4
      exact not_not.mpr ⟨h1, h2, h3, h4⟩
    have hae_add : ∀ᵐ ψ : AddCircle (1 : ℝ) ∂PolydiscHardyCore.unitCircleMeasure,
        (AddCircle.toCircle ψ : ℂ) ∉ B := by
      have h1 := Complex.ae_unitCircleMeasure_iff_ae_unitAddCircle.mp hae_B
      rw [PolydiscHardyCore.unitCircleMeasure_def]
      have hvol : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
        simp [AddCircle.volume_eq_smul_haarAddCircle]
      rwa [← hvol]
    let B_add : Set (AddCircle (1 : ℝ)) := {ψ | (AddCircle.toCircle ψ : ℂ) ∈ B}
    have hB_add0 : PolydiscHardyCore.unitCircleMeasure B_add = 0 := by
      rw [ae_iff] at hae_add; simpa [B_add] using hae_add
    let E : Set ℝ := {θ : ℝ | θ ∈ Set.Ioo (-Real.pi) Real.pi ∧
      ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) ∈ B_add}
    have hE0 : volume E = 0 := measure_preimage_div_two_pi_eq_zero hB_add0
    have hnonempty : (Set.Ioo θ₁ θ₂ \ E).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hpos : volume (Set.Ioo θ₁ θ₂) ≠ 0 := by
        rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]; linarith
      exact hpos (measure_mono_null hempty hE0)
    obtain ⟨θ, hθ_Ioo, hθ_notE⟩ := hnonempty
    have hθ_pi : θ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [hθ_Ioo.1], by linarith [hθ_Ioo.2]⟩
    have hgood : ¬ (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) ∈ B_add) := fun hBmem ↦
      hθ_notE ⟨hθ_pi, hBmem⟩
    dsimp only [B_add, B, mem_ofPred_eq] at hgood
    push Not at hgood
    have htoCircle : (AddCircle.toCircle (((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) : ℂ) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
      congr 1; push_cast; field_simp [Real.pi_ne_zero]
    simp only [htoCircle] at hgood
    obtain ⟨hlim1, hn1, hlim2, hn2⟩ := hgood
    let ξ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let y : ℝ := -Real.tan (θ / 2)
    refine ⟨y, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      have htan1 : y₀ - δ < y := by
        have hlt : Real.arctan (y₀ - δ) < -(θ / 2) := by dsimp [θ₂] at hθ_Ioo; linarith [hθ_Ioo.2]
        have hm := Real.strictMonoOn_tan
          ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
          ⟨by linarith [hθ_pi.2], by linarith [hθ_pi.1]⟩ hlt
        rwa [Real.tan_arctan, Real.tan_neg] at hm
      have htan2 : y < y₀ + δ := by
        have hlt : -(θ / 2) < Real.arctan (y₀ + δ) := by dsimp [θ₁] at hθ_Ioo; linarith [hθ_Ioo.1]
        have hm := Real.strictMonoOn_tan
          ⟨by linarith [hθ_pi.2], by linarith [hθ_pi.1]⟩
          ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩ hlt
        rwa [Real.tan_neg, Real.tan_arctan] at hm
      constructor <;> linarith
    · let ζ (r : ℝ) : ℂ := Complex.rightHalfPlaneCayley 0 1 ((r : ℂ) * ξ)
      have hζ_lim : Tendsto ζ (𝓝[<] (1 : ℝ)) (𝓝 ((y : ℂ) * Complex.I)) := by
        have hbd := Complex.rightHalfPlaneCayley_exp_mul_I 0 1 hθ_pi.1 hθ_pi.2
        simp only [Complex.ofReal_zero, zero_add] at hbd
        have hcont : ContinuousAt (Complex.rightHalfPlaneCayley 0 1) ξ := by
          rw [funext (Complex.rightHalfPlaneCayley_apply 0 1)]
          exact continuousAt_const.add ((continuousAt_const.mul (continuousAt_const.sub
            continuousAt_id)).div (continuousAt_const.add continuousAt_id) hbd.1)
        have hprod : Tendsto (fun r : ℝ ↦ (r : ℂ) * ξ) (𝓝[<] (1 : ℝ)) (𝓝 ξ) := by
          simpa using
            ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const ξ
        exact (hcont.tendsto.comp hprod).trans_eq (by rw [hbd.2]; simp [y])
      have hζ_mem : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 0 < (ζ r).re ∧ (ζ r).re < 2 := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
          (tendsto_order.mp (Complex.continuous_re.continuousAt.tendsto.comp hζ_lim)).2 2
            (by simp)] with r hr01 hr2
        refine ⟨?_, hr2⟩
        have hb : (r : ℂ) * ξ ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr01.1.le]; dsimp [ξ]
          rw [Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr01.2
        simpa [ζ] using Complex.re_rightHalfPlaneCayley_gt (σ₀ := 0) zero_lt_one hb
      have heq_r : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
          I₁ ((r : ℂ) * ξ) * schwarzVertReflect 1 f (ζ r) =
            I₂ ((r : ℂ) * ξ) * schwarzVertReflect 1 g (ζ r) := by
        filter_upwards [hζ_mem, Ioo_mem_nhdsLT zero_lt_one] with r hzr hr01
        have hinv : Complex.rightHalfPlaneCayleyInv 0 1 (ζ r) = (r : ℂ) * ξ :=
          cayleyInv_cayley_of_mem_ball (by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr01.1.le]; dsimp [ξ]
            rw [Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr01.2)
        have hP : I₁ (Complex.rightHalfPlaneCayleyInv 0 1 (ζ r)) * schwarzVertReflect 1 f (ζ r) =
            I₂ (Complex.rightHalfPlaneCayleyInv 0 1 (ζ r)) * schwarzVertReflect 1 g (ζ r) :=
          hP1 ⟨hzr.1, by linarith [hzr.2]⟩
        rwa [hinv] at hP
      have href_lim : Tendsto (fun r : ℝ ↦ ((2 * (1 : ℝ) : ℝ) : ℂ) - starRingEnd ℂ (ζ r))
          (𝓝[<] (1 : ℝ)) (𝓝 (((2 * (1 : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) :=
        ((tendsto_const_nhds (x := ((2 * (1 : ℝ) : ℝ) : ℂ))).sub
          ((Complex.continuous_conj.tendsto _).comp hζ_lim)).trans_eq (by
            congr 1; apply Complex.ext <;> simp)
      have hrefl1 : Tendsto (fun r : ℝ ↦ schwarzVertReflect 1 f (ζ r)) (𝓝[<] (1 : ℝ))
          (𝓝 (starRingEnd ℂ (f (((2 * (1 : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)))) :=
        (Complex.continuous_conj.tendsto _).comp
          ((hf_an.continuousOn.continuousAt ((isOpen_lt continuous_const
            Complex.continuous_re).mem_nhds
              (by change 0 < (((2 * (1 : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I).re; simp))
            ).tendsto.comp href_lim)
      have hrefl2 : Tendsto (fun r : ℝ ↦ schwarzVertReflect 1 g (ζ r)) (𝓝[<] (1 : ℝ))
          (𝓝 (starRingEnd ℂ (g (((2 * (1 : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)))) :=
        (Complex.continuous_conj.tendsto _).comp
          ((hg_an.continuousOn.continuousAt ((isOpen_lt continuous_const
            Complex.continuous_re).mem_nhds
              (by change 0 < (((2 * (1 : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I).re; simp))
            ).tendsto.comp href_lim)
      have hlim_eq := tendsto_nhds_unique ((hlim1.mul hrefl1).congr' heq_r) (hlim2.mul hrefl2)
      have hnorm_eq := congrArg norm hlim_eq
      rw [norm_mul, norm_mul, hn1, hn2, one_mul, one_mul, Complex.norm_conj,
        Complex.norm_conj] at hnorm_eq
      simpa using hnorm_eq
  have hcl : IsClosed {y : ℝ | ‖f (2 + (y : ℂ) * Complex.I)‖ = ‖g (2 + (y : ℂ) * Complex.I)‖} :=
    isClosed_eq ((hf_an.continuousOn.comp_continuous (by fun_prop) fun y ↦ by
      change 0 < (2 + (y : ℂ) * Complex.I).re; simp).norm)
      ((hg_an.continuousOn.comp_continuous (by fun_prop) fun y ↦ by
        change 0 < (2 + (y : ℂ) * Complex.I).re; simp).norm)
  have huniv := hcl.closure_eq ▸ hdense.closure_eq
  intro y
  exact (huniv ▸ trivial :
    y ∈ {y : ℝ | ‖f (2 + (y : ℂ) * Complex.I)‖ = ‖g (2 + (y : ℂ) * Complex.I)‖})

private lemma isInnerFunction_divBlaschke {I : ℂ → ℂ} (hI : Complex.IsInnerFunction I)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.ball (0 : ℂ) 1) (hIw₀ : I w₀ = 0) :
    (∃ c : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, I z = (c : ℂ) * Complex.blaschkeFactor w₀ z) ∨
      ∃ I' : ℂ → ℂ, Complex.IsInnerFunction I' ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, I' z * Complex.blaschkeFactor w₀ z = I z) ∧
        analyticOrderAt I' w₀ + 1 = analyticOrderAt I w₀ := by
  let g (z : ℂ) : ℂ := dslope I w₀ z * (1 - starRingEnd ℂ w₀ * z)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    ((hI.differentiableOn.analyticOnNhd isOpen_ball).dslope w₀).differentiableOn.mul (by fun_prop)
  have hg_fac : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z * Complex.blaschkeFactor w₀ z = I z := by
    intro z hz
    by_cases hzw : z = w₀
    · subst hzw; simp [hIw₀]
    · have hden := one_sub_conj_mul_ne_zero hw₀ (ball_subset_closedBall hz)
      have hden' : 1 - z * starRingEnd ℂ w₀ ≠ 0 := by rwa [mul_comm]
      dsimp only [g]; rw [dslope_of_ne I hzw, slope_def_field, hIw₀, sub_zero,
        Complex.blaschkeFactor_def]
      field_simp [sub_ne_zero.mpr hzw, hden, hden']
  have hg_le_one : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := by
    intro z hz
    have hlim_inv : Tendsto
        (fun r : ℝ ↦ (1 - ((1 - ‖w₀‖ ^ 2) * (1 - r ^ 2)) / (1 - ‖w₀‖) ^ 2)⁻¹)
        (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have h0 : Tendsto (fun r : ℝ ↦ 1 - r ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (((continuous_id.pow 2).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds)
      have hlim : Tendsto (fun r : ℝ ↦ 1 - ((1 - ‖w₀‖ ^ 2) * (1 - r ^ 2)) / (1 - ‖w₀‖) ^ 2)
          (𝓝[<] (1 : ℝ)) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds.mul h0).div_const ((1 - ‖w₀‖) ^ 2))
      simpa using hlim.inv₀ one_ne_zero
    refine ge_of_tendsto hlim_inv ?_
    have hw1 : ‖w₀‖ < 1 := mem_ball_zero_iff.mp hw₀
    have hw1' : 0 < 1 - ‖w₀‖ := by linarith
    let r₀ : ℝ := max (max ‖w₀‖ ‖z‖) (1 - (1 - ‖w₀‖) ^ 2 / 4)
    have hr₀_lt : r₀ < 1 := by
      dsimp [r₀]; simp only [max_lt_iff]
      exact ⟨⟨hw1, mem_ball_zero_iff.mp hz⟩, by linarith [sq_pos_of_pos hw1']⟩
    filter_upwards [Ioo_mem_nhdsLT hr₀_lt] with r hr
    have hr_ge_34 : 3 / 4 ≤ r := by
      have hle1 : (1 - ‖w₀‖) ^ 2 ≤ 1 := by nlinarith [norm_nonneg w₀]
      have hle2 : 1 - (1 - ‖w₀‖) ^ 2 / 4 ≤ r := (le_max_right _ _).trans hr.1.le
      linarith
    have hr_pos : 0 < r := by linarith
    have hsub_ball : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 := fun ζ hζ ↦
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hζ).trans_lt hr.2)
    have hden_pos : 0 < 1 - ((1 - ‖w₀‖ ^ 2) * (1 - r ^ 2)) / (1 - ‖w₀‖) ^ 2 := by
      have hr_close : 1 - (1 - ‖w₀‖) ^ 2 / 4 < r := lt_of_le_of_lt (le_max_right _ _) hr.1
      have h1r2 : 1 - r ^ 2 < (1 - ‖w₀‖) ^ 2 / 2 := by nlinarith [hr.2]
      have h1w2 : 1 - ‖w₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w₀]
      have hnum_lt : (1 - ‖w₀‖ ^ 2) * (1 - r ^ 2) < (1 - ‖w₀‖) ^ 2 := by
        have h1w2_eq : 1 - ‖w₀‖ ^ 2 = (1 - ‖w₀‖) * (1 + ‖w₀‖) := by ring
        have h1r2_lt : 1 - r ^ 2 < (1 - ‖w₀‖) / 2 := by
          have hsub : 1 - r < (1 - ‖w₀‖) ^ 2 / 4 := by linarith
          have hsq_le : (1 - ‖w₀‖) ^ 2 ≤ 1 - ‖w₀‖ := by nlinarith [norm_nonneg w₀]
          have hle_sum : 1 + r ≤ 2 := by linarith [hr.2]
          nlinarith [show 0 ≤ 1 - r by linarith [hr.2], show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
        have hprod1 : (1 - ‖w₀‖ ^ 2) * (1 - r ^ 2) ≤ 2 * (1 - ‖w₀‖) * (1 - r ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by nlinarith [hr.2])
          rw [h1w2_eq]; nlinarith [norm_nonneg w₀]
        nlinarith [sq_pos_of_pos hw1']
      rw [sub_pos, div_lt_one (sq_pos_of_pos hw1')]; exact hnum_lt
    have hdiff_cl : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) r) :=
      (hg_diff.mono hsub_ball).diffContOnCl_ball subset_rfl
    refine (Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := Metric.ball (0 : ℂ) r) Metric.isBounded_ball hdiff_cl (fun ζ hζ ↦ ?_)
      (subset_closure (mem_ball_zero_iff.mpr
        (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hr.1))))
    · rw [frontier_ball (0 : ℂ) hr_pos.ne'] at hζ
      have hζr : ‖ζ‖ = r := mem_sphere_zero_iff_norm.mp hζ
      have hζb : ζ ∈ Metric.ball (0 : ℂ) 1 := hsub_ball (sphere_subset_closedBall hζ)
      have hw1 : 0 < 1 - ‖w₀‖ := by linarith [mem_ball_zero_iff.mp hw₀]
      have hden_ge : 1 - ‖w₀‖ ≤ ‖1 - starRingEnd ℂ w₀ * ζ‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ w₀ * ζ)
        rw [norm_one, norm_mul, Complex.norm_conj, hζr] at h1
        nlinarith [norm_nonneg w₀, hr.2]
      have hpoly : ‖1 - starRingEnd ℂ w₀ * ζ‖ ^ 2 - ‖ζ - w₀‖ ^ 2 =
          (1 - ‖w₀‖ ^ 2) * (1 - r ^ 2) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        have hζsq : ζ.re ^ 2 + ζ.im ^ 2 = r ^ 2 := by
          rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hζr]
        have hwsq : w₀.re ^ 2 + w₀.im ^ 2 = ‖w₀‖ ^ 2 := by
          rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.conj_re,
          Complex.conj_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
        nlinarith [hwsq, hζsq]
      have hden_ne : ‖1 - starRingEnd ℂ w₀ * ζ‖ ≠ 0 := by linarith
      have hb_sq : 1 - ((1 - ‖w₀‖ ^ 2) * (1 - r ^ 2)) / (1 - ‖w₀‖) ^ 2 ≤
          ‖Complex.blaschkeFactor w₀ ζ‖ ^ 2 := by
        have hb_eq : ‖Complex.blaschkeFactor w₀ ζ‖ ^ 2 =
            1 - (1 - ‖w₀‖ ^ 2) * (1 - r ^ 2) / ‖1 - starRingEnd ℂ w₀ * ζ‖ ^ 2 := by
          rw [Complex.blaschkeFactor_def, norm_div, div_pow,
            one_sub_div (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) hden_ne.symm)).ne']
          congr 1; linarith [hpoly]
        rw [hb_eq]
        exact sub_le_sub_left (div_le_div_of_nonneg_left
          (mul_nonneg (by nlinarith [mem_ball_zero_iff.mp hw₀, norm_nonneg w₀])
            (by nlinarith [hr.2]))
          (sq_pos_of_pos hw1) (pow_le_pow_left₀ hw1.le hden_ge 2)) 1
      have hb_pos : 0 < ‖Complex.blaschkeFactor w₀ ζ‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp (lt_of_lt_of_le hden_pos hb_sq)))
      have hfac := congrArg norm (hg_fac ζ hζb)
      rw [norm_mul] at hfac
      have hle_b : ‖g ζ‖ * ‖Complex.blaschkeFactor w₀ ζ‖ ≤ 1 :=
        hfac.le.trans (hI.norm_lt_one hζb).le
      have hb_le_one : ‖Complex.blaschkeFactor w₀ ζ‖ ≤ 1 := by
        have hden_pos' : 0 < ‖1 - starRingEnd ℂ w₀ * ζ‖ := by linarith
        rw [Complex.blaschkeFactor_def, norm_div, div_le_one hden_pos']
        rw [← sq_le_sq₀ (norm_nonneg _) hden_pos'.le]
        have hnum : 0 ≤ (1 - ‖w₀‖ ^ 2) * (1 - r ^ 2) :=
          mul_nonneg (by nlinarith [mem_ball_zero_iff.mp hw₀, norm_nonneg w₀]) (by nlinarith [hr.2])
        linarith [hpoly]
      calc ‖g ζ‖ ≤ ‖Complex.blaschkeFactor w₀ ζ‖⁻¹ := by
            rw [inv_eq_one_div, le_div_iff₀ hb_pos]
            exact hle_b
        _ ≤ (1 - ((1 - ‖w₀‖ ^ 2) * (1 - r ^ 2)) / (1 - ‖w₀‖) ^ 2)⁻¹ := by
            refine inv_anti₀ hden_pos ?_
            nlinarith [hb_sq, hb_le_one, norm_nonneg (Complex.blaschkeFactor w₀ ζ)]
  by_cases hmax : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, ‖g z₀‖ = 1
  · obtain ⟨z₀, hz₀, hgz₀⟩ := hmax
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg_diff hz₀
      (fun z hz ↦ (hg_le_one z hz).trans_eq hgz₀.symm)
    refine Or.inl ⟨⟨g z₀, mem_sphere_zero_iff_norm.mpr hgz₀⟩, fun z hz ↦ ?_⟩
    rw [← hg_fac z hz, hconst hz]; rfl
  · push Not at hmax
    have hg_maps : MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun z hz ↦
      mem_ball_zero_iff.mpr (lt_of_le_of_ne (hg_le_one z hz) (hmax z hz))
    refine Or.inr ⟨g, ⟨hg_diff, hg_maps, ?_⟩, hg_fac, ?_⟩
    · filter_upwards [Complex.ae_mem_unitCircleSet, hI.ae_tendsto_innerRadialMap,
        hI.ae_norm_innerRadialMap_eq_one] with ξ hξ hI_lim hI_n
      have hξ_sp : ξ ∈ Metric.sphere (0 : ℂ) 1 :=
        mem_sphere_zero_iff_norm.mpr (Complex.mem_unitCircleSet_iff.mp hξ)
      have hb_n : ‖Complex.blaschkeFactor w₀ ξ‖ = 1 :=
        Complex.norm_blaschkeFactor_eq_one (mem_ball_zero_iff.mp hw₀) hξ_sp
      have hb_ne : Complex.blaschkeFactor w₀ ξ ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [hb_n]; exact one_ne_zero)
      have hb_cont : ContinuousAt (Complex.blaschkeFactor w₀) ξ := by
        rw [funext (Complex.blaschkeFactor_def w₀)]
        refine (continuousAt_id.sub continuousAt_const).div
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
          (one_sub_conj_mul_ne_zero hw₀ (sphere_subset_closedBall hξ_sp))
      have hb_lim : Tendsto (fun r : ℝ ↦ Complex.blaschkeFactor w₀ ((r : ℂ) * ξ))
          (𝓝[<] (1 : ℝ)) (𝓝 (Complex.blaschkeFactor w₀ ξ)) :=
        hb_cont.tendsto.comp (by
          simpa using
            ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const ξ)
      refine ⟨Complex.innerRadialMap I ξ / Complex.blaschkeFactor w₀ ξ,
        by rw [Complex.mem_unitCircleSet_iff, norm_div, hI_n, hb_n, div_one],
        (hI_lim.div hb_lim hb_ne).congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (max_lt (mem_ball_zero_iff.mp hw₀) zero_lt_one)] with r hr
      have hrb : (r : ℂ) * ξ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul,
          Complex.norm_of_nonneg (lt_of_le_of_lt (le_max_right _ _) hr.1).le,
          Complex.mem_unitCircleSet_iff.mp hξ, mul_one]; exact hr.2
      have hb_r_ne : Complex.blaschkeFactor w₀ ((r : ℂ) * ξ) ≠ 0 :=
        blaschkeFactor_ne_zero_of_ne hw₀ hrb fun h0 ↦ by
          have : ‖(r : ℂ) * ξ‖ = ‖w₀‖ := congrArg norm h0
          rw [norm_mul, Complex.norm_of_nonneg (lt_of_le_of_lt (le_max_right _ _) hr.1).le,
            Complex.mem_unitCircleSet_iff.mp hξ, mul_one] at this
          linarith [lt_of_le_of_lt (le_max_left _ _) hr.1]
      simp only [Pi.div_apply]
      rw [← hg_fac _ hrb, mul_div_cancel_right₀ _ hb_r_ne]
    · have hI_an : AnalyticAt ℂ I w₀ := hI.differentiableOn.analyticOnNhd isOpen_ball w₀ hw₀
      have hsub_ord : analyticOrderAt (fun z ↦ z - w₀) w₀ = 1 := by
        have h1 :=
          (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ z - w₀) w₀).analyticOrderAt_deriv_add_one
        have hder : deriv (fun z : ℂ ↦ z - w₀) = fun _ ↦ (1 : ℂ) := by ext z; simp
        rw [hder, (AnalyticAt.analyticOrderAt_eq_zero analyticAt_const).mpr one_ne_zero,
          zero_add] at h1
        simpa only [sub_self, sub_zero] using h1.symm
      have hden_ord : analyticOrderAt (fun z ↦ 1 - starRingEnd ℂ w₀ * z) w₀ = 0 :=
        (AnalyticAt.analyticOrderAt_eq_zero (by fun_prop)).mpr
          (one_sub_conj_mul_ne_zero hw₀ (ball_subset_closedBall hw₀))
      have hdslope_an : AnalyticAt ℂ (dslope I w₀) w₀ := hI_an.dslope w₀
      have hord_I : analyticOrderAt (fun z ↦ (z - w₀) * dslope I w₀ z) w₀ = analyticOrderAt I w₀ :=
        analyticOrderAt_congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw₀) fun z _ ↦ by
          simpa [smul_eq_mul, hIw₀] using sub_smul_dslope I w₀ z)
      have hord_g : analyticOrderAt g w₀ =
          analyticOrderAt (dslope I w₀) w₀ +
            analyticOrderAt (fun z ↦ 1 - starRingEnd ℂ w₀ * z) w₀ :=
        analyticOrderAt_mul hdslope_an (by fun_prop)
      have hmul_eq : ((fun z ↦ z - w₀) * dslope I w₀) = fun z ↦ (z - w₀) * dslope I w₀ z := rfl
      rw [hord_g, hden_ord, add_zero, add_comm, ← hsub_ord,
        ← analyticOrderAt_mul (by fun_prop) hdslope_an, hmul_eq, hord_I]

/-- Cross-product `2`-periodicity on `{ζ : ℂ | 0 < ζ.re}` for inner functions agreeing in modulus
on the horocycle `Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}`. -/
theorem shift_two_cross_mul {I₁ I₂ : ℂ → ℂ}
    (hI₁ : Complex.IsInnerFunction I₁) (hI₂ : Complex.IsInnerFunction I₂)
    (heq : ∀ z ∈ Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}, ‖I₁ z‖ = ‖I₂ z‖) :
    ∀ ζ : ℂ, 0 < ζ.re →
      I₁ (Complex.rightHalfPlaneCayleyInv 0 1 (ζ + 2)) *
          I₂ (Complex.rightHalfPlaneCayleyInv 0 1 ζ) =
        I₂ (Complex.rightHalfPlaneCayleyInv 0 1 (ζ + 2)) *
          I₁ (Complex.rightHalfPlaneCayleyInv 0 1 ζ) := by
  let f : ℂ → ℂ := fun ζ ↦ I₁ (Complex.rightHalfPlaneCayleyInv 0 1 ζ)
  let g : ℂ → ℂ := fun ζ ↦ I₂ (Complex.rightHalfPlaneCayleyInv 0 1 ζ)
  have hf_an : AnalyticOnNhd ℂ f {ζ : ℂ | 0 < ζ.re} := analyticOnNhd_comp_cayleyInv hI₁
  have hg_an : AnalyticOnNhd ℂ g {ζ : ℂ | 0 < ζ.re} := analyticOnNhd_comp_cayleyInv hI₂
  have heq1 : ∀ y : ℝ, ‖f (1 + (y : ℂ) * Complex.I)‖ = ‖g (1 + (y : ℂ) * Complex.I)‖ := by
    intro y; refine heq _ ⟨?_, ?_⟩
    · rw [mem_sphere_iff_norm]
      simp only [Complex.rightHalfPlaneCayleyInv_apply, Complex.ofReal_one, Complex.ofReal_zero,
        sub_zero]
      have hden : (1 : ℂ) + (1 + (y : ℂ) * Complex.I) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this
      have hden2 : (2 : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this
      have hdiff : ((1 : ℂ) - (1 + (y : ℂ) * Complex.I)) /
          ((1 : ℂ) + (1 + (y : ℂ) * Complex.I)) - (-1 / 2 : ℂ) =
          ((2 : ℂ) - (y : ℂ) * Complex.I) / (2 * ((2 : ℂ) + (y : ℂ) * Complex.I)) := by
        rw [div_sub' hden, div_eq_div_iff hden (mul_ne_zero two_ne_zero hden2)]; ring
      rw [hdiff, norm_div, norm_mul, Complex.norm_ofNat,
        norm_eq_of_normSq_eq (by simp :
          (2 - (y : ℂ) * Complex.I).re ^ 2 + (2 - (y : ℂ) * Complex.I).im ^ 2 =
          (2 + (y : ℂ) * Complex.I).re ^ 2 + (2 + (y : ℂ) * Complex.I).im ^ 2),
        div_mul_cancel_right₀ (norm_ne_zero_iff.mpr hden2)]; norm_num
    · simp only [Complex.rightHalfPlaneCayleyInv_apply, Complex.ofReal_one, Complex.ofReal_zero,
        sub_zero, Set.mem_singleton_iff]
      have hden : (1 : ℂ) + (1 + (y : ℂ) * Complex.I) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this
      intro h0; rw [div_eq_iff hden] at h0
      have := congrArg Complex.re h0; simp at this; norm_num at this
  have hP1 := eqOn_schwarzProd zero_lt_one hf_an hg_an heq1
  have hP2 := eqOn_schwarzProd two_pos hf_an hg_an (norm_eqOn_two_add_imag hI₁ hI₂ heq1)
  let U₁ : Set ℂ := {ζ : ℂ | 0 < ζ.re ∧ ζ.re < 2}
  have hprod0 : ∀ ζ ∈ U₁, (f (ζ + 2) * g ζ - g (ζ + 2) * f ζ) * schwarzVertReflect 1 f ζ = 0 := by
    intro ζ hζ
    change 0 < ζ.re ∧ ζ.re < 2 at hζ
    have h1 := hP1 (show ζ ∈ {w : ℂ | 0 < w.re ∧ w.re < 2 * 1} from ⟨hζ.1, by linarith [hζ.2]⟩)
    have h2 := hP2 (⟨by simp; linarith [hζ.1], by simp; linarith [hζ.2]⟩ :
      ζ + 2 ∈ {w : ℂ | 0 < w.re ∧ w.re < 2 * 2})
    have href_eq : ∀ h : ℂ → ℂ, schwarzVertReflect 2 h (ζ + 2) = schwarzVertReflect 1 h ζ :=
      fun h ↦ by dsimp only [schwarzVertReflect]; congr 2; apply Complex.ext <;> simp; ring
    dsimp only at h1 h2
    rw [href_eq f, href_eq g] at h2
    linear_combination g ζ * h2 - g (ζ + 2) * h1
  have hor := AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero
    (fun ζ hζ ↦ by
      change 0 < ζ.re ∧ ζ.re < 2 at hζ
      exact (((hf_an (ζ + 2) (by simp; linarith [hζ.1])).comp_of_eq
        (analyticAt_id.add analyticAt_const) rfl).mul (hg_an ζ hζ.1)).sub
        (((hg_an (ζ + 2) (by simp; linarith [hζ.1])).comp_of_eq
          (analyticAt_id.add analyticAt_const) rfl).mul (hf_an ζ hζ.1)))
    (fun ζ hζ ↦ by
      change 0 < ζ.re ∧ ζ.re < 2 at hζ
      have hζ2 : ζ.re < 2 * (1 : ℝ) := by linarith [hζ.2]
      exact analyticOnNhd_schwarzVertReflect hf_an ζ hζ2)
    hprod0 ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 2)).isPreconnected
  have hU₁_eq : EqOn (fun ζ ↦ f (ζ + 2) * g ζ) (fun ζ ↦ g (ζ + 2) * f ζ) U₁ := by
    rcases hor with hL | hR
    · intro ζ hζ; exact sub_eq_zero.mp (@hL ζ hζ)
    · exfalso
      have hf_zero_U₁ : ∀ ζ ∈ U₁, f ζ = 0 := fun ζ hζ ↦ by
        change 0 < ζ.re ∧ ζ.re < 2 at hζ
        have hmem_ref : ((2 * (1 : ℝ) : ℝ) : ℂ) - starRingEnd ℂ ζ ∈ U₁ := by
          refine ⟨?_, ?_⟩
          · simp only [Complex.sub_re, Complex.ofReal_re, Complex.conj_re]; linarith [hζ.2]
          · simp only [Complex.sub_re, Complex.ofReal_re, Complex.conj_re]; linarith [hζ.1]
        have h0 := @hR _ hmem_ref
        dsimp only [schwarzVertReflect, Pi.zero_apply] at h0
        have heq_ζ : ((2 * (1 : ℝ) : ℝ) : ℂ) - starRingEnd ℂ (((2 * (1 : ℝ) : ℝ) : ℂ) -
            starRingEnd ℂ ζ) = ζ := by apply Complex.ext <;> simp
        rw [heq_ζ] at h0; exact (map_eq_zero (starRingEnd ℂ)).mp h0
      have hf_zero_RHP : EqOn f 0 {ζ : ℂ | 0 < ζ.re} :=
        hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
          (convex_halfSpace_re_gt 0).isPreconnected (show (1 : ℂ) ∈ {ζ : ℂ | 0 < ζ.re} by simp)
          ((Filter.eventually_of_mem
            (((isOpen_lt continuous_const Complex.continuous_re).inter
              (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
              (⟨zero_lt_one, one_lt_two⟩ : (1 : ℂ) ∈ U₁)) hf_zero_U₁).filter_mono
            nhdsWithin_le_nhds).frequently
      obtain ⟨ξ, hξ, hlim1, hn1⟩ := exists_good_unitCircle_point hI₁
      have h0_lim : Tendsto (fun r : ℝ ↦ I₁ ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
          have hrb : (r : ℂ) * ξ ∈ Metric.ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
              Complex.mem_unitCircleSet_iff.mp hξ, mul_one]; exact hr.2
          have h0 := hf_zero_RHP (Complex.re_rightHalfPlaneCayley_gt (σ₀ := 0) zero_lt_one hrb)
          dsimp only [f, Pi.zero_apply] at h0
          rw [cayleyInv_cayley_of_mem_ball hrb] at h0; exact h0.symm)
      rw [tendsto_nhds_unique hlim1 h0_lim, norm_zero] at hn1
      exact zero_ne_one hn1
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (fun ζ hζ ↦ ((hf_an (ζ + 2) (by simp; linarith [show 0 < ζ.re from hζ])).comp_of_eq
      (analyticAt_id.add analyticAt_const) rfl).mul (hg_an ζ hζ))
    (fun ζ hζ ↦ ((hg_an (ζ + 2) (by simp; linarith [show 0 < ζ.re from hζ])).comp_of_eq
      (analyticAt_id.add analyticAt_const) rfl).mul (hf_an ζ hζ))
    (convex_halfSpace_re_gt 0).isPreconnected (show (1 : ℂ) ∈ {ζ : ℂ | 0 < ζ.re} by simp)
    ((Filter.eventually_of_mem
      (((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
        (⟨zero_lt_one, one_lt_two⟩ : (1 : ℂ) ∈ U₁)) hU₁_eq).filter_mono
      nhdsWithin_le_nhds).frequently

private lemma zero_free_of_shift_two_cross_mul {I₁ I₂ : ℂ → ℂ}
    (hI₁ : Complex.IsInnerFunction I₁) (hI₂ : Complex.IsInnerFunction I₂)
    (hcross : ∀ ζ : ℂ, 0 < ζ.re →
      I₁ (Complex.rightHalfPlaneCayleyInv 0 1 (ζ + 2)) *
          I₂ (Complex.rightHalfPlaneCayleyInv 0 1 ζ) =
        I₂ (Complex.rightHalfPlaneCayleyInv 0 1 (ζ + 2)) *
          I₁ (Complex.rightHalfPlaneCayleyInv 0 1 ζ))
    {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.ball (0 : ℂ) 1) (hI₂_ne : I₂ w₀ ≠ 0) :
    I₁ w₀ ≠ 0 := by
  intro hI₁_zero
  let f : ℂ → ℂ := fun ζ ↦ I₁ (Complex.rightHalfPlaneCayleyInv 0 1 ζ)
  let g : ℂ → ℂ := fun ζ ↦ I₂ (Complex.rightHalfPlaneCayleyInv 0 1 ζ)
  have hf_an : AnalyticOnNhd ℂ f {ζ : ℂ | 0 < ζ.re} := analyticOnNhd_comp_cayleyInv hI₁
  have hg_an : AnalyticOnNhd ℂ g {ζ : ℂ | 0 < ζ.re} := analyticOnNhd_comp_cayleyInv hI₂
  have hf_ne_top : ∀ ζ : ℂ, 0 < ζ.re → analyticOrderAt f ζ ≠ ⊤ := fun ζ hζ htop ↦ by
    have hf0 := hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_re_gt 0).isPreconnected hζ
      ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently
    refine inner_analyticOrderAt_ne_top hI₁ (mem_ball_self zero_lt_one)
      (analyticOrderAt_eq_top.mpr (Filter.eventually_of_mem
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun w hw ↦ ?_))
    have h0 := hf0 (Complex.re_rightHalfPlaneCayley_gt (σ₀ := 0) zero_lt_one hw)
    dsimp only [f, Pi.zero_apply] at h0; rwa [cayleyInv_cayley_of_mem_ball hw] at h0
  have hg_ne_top : ∀ ζ : ℂ, 0 < ζ.re → analyticOrderAt g ζ ≠ ⊤ := fun ζ hζ htop ↦ by
    have hg0 := hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_re_gt 0).isPreconnected hζ
      ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently
    have h0 := hg0 (Complex.re_rightHalfPlaneCayley_gt (σ₀ := 0) zero_lt_one hw₀)
    dsimp only [g, Pi.zero_apply] at h0; rw [cayleyInv_cayley_of_mem_ball hw₀] at h0
    exact hI₂_ne h0
  let ζ₀ : ℂ := Complex.rightHalfPlaneCayley 0 1 w₀
  have hζ₀_re : 0 < ζ₀.re := Complex.re_rightHalfPlaneCayley_gt (σ₀ := 0) zero_lt_one hw₀
  have hfζ₀ : f ζ₀ = 0 := by dsimp only [f, ζ₀]; rwa [cayleyInv_cayley_of_mem_ball hw₀]
  have hgζ₀ : g ζ₀ ≠ 0 := by dsimp only [g, ζ₀]; rwa [cayleyInv_cayley_of_mem_ball hw₀]
  have hord_seq : ∀ n : ℕ,
      analyticOrderAt g (ζ₀ + 2 * (n : ℂ)) + 1 ≤ analyticOrderAt f (ζ₀ + 2 * (n : ℂ)) := by
    intro n; induction n with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero]
      rw [(hg_an ζ₀ hζ₀_re).analyticOrderAt_eq_zero.mpr hgζ₀, zero_add]
      exact Order.one_le_iff_ne_zero.mpr ((hf_an ζ₀ hζ₀_re).analyticOrderAt_ne_zero.mpr hfζ₀)
    | succ n ih =>
      set ζ_n : ℂ := ζ₀ + 2 * (n : ℂ)
      have hζn_re : 0 < ζ_n.re := by dsimp [ζ_n]; simp; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hζn2_re : 0 < (ζ_n + 2).re := by simp; linarith
      rw [show ζ₀ + 2 * ((n + 1 : ℕ) : ℂ) = ζ_n + 2 by dsimp [ζ_n]; push_cast; ring]
      have hf2 := hf_an (ζ_n + 2) hζn2_re
      have hg2 := hg_an (ζ_n + 2) hζn2_re
      have hmul_eq : analyticOrderAt ((fun ζ ↦ f (ζ + 2)) * g) ζ_n =
          analyticOrderAt ((fun ζ ↦ g (ζ + 2)) * f) ζ_n :=
        analyticOrderAt_congr (Filter.eventually_of_mem
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hζn_re)
          fun ζ hζ ↦ hcross ζ hζ)
      have hmul1 : analyticOrderAt ((fun ζ ↦ f (ζ + 2)) * g) ζ_n =
          analyticOrderAt (fun ζ ↦ f (ζ + 2)) ζ_n + analyticOrderAt g ζ_n :=
        analyticOrderAt_mul (f := fun ζ ↦ f (ζ + 2)) (g := g)
          (hf2.comp_of_eq (analyticAt_id.add analyticAt_const) rfl) (hg_an ζ_n hζn_re)
      have hmul2 : analyticOrderAt ((fun ζ ↦ g (ζ + 2)) * f) ζ_n =
          analyticOrderAt (fun ζ ↦ g (ζ + 2)) ζ_n + analyticOrderAt f ζ_n :=
        analyticOrderAt_mul (f := fun ζ ↦ g (ζ + 2)) (g := f)
          (hg2.comp_of_eq (analyticAt_id.add analyticAt_const) rfl) (hf_an ζ_n hζn_re)
      rw [hmul1, hmul2, analyticOrderAt_add_two hf2 (hf_ne_top _ hζn2_re),
        analyticOrderAt_add_two hg2 (hg_ne_top _ hζn2_re)] at hmul_eq
      obtain ⟨ag, hag⟩ := ENat.ne_top_iff_exists.mp (hg_ne_top ζ_n hζn_re)
      obtain ⟨af, haf⟩ := ENat.ne_top_iff_exists.mp (hf_ne_top ζ_n hζn_re)
      obtain ⟨ag2, hag2⟩ := ENat.ne_top_iff_exists.mp (hg_ne_top (ζ_n + 2) hζn2_re)
      obtain ⟨af2, haf2⟩ := ENat.ne_top_iff_exists.mp (hf_ne_top (ζ_n + 2) hζn2_re)
      simp only [← hag, ← haf, ← hag2, ← haf2] at ih hmul_eq ⊢
      norm_cast at ih hmul_eq ⊢; omega
  have hI₁_zeros : ∀ n : ℕ, I₁ (Complex.rightHalfPlaneCayleyInv 0 1 (ζ₀ + 2 * (n : ℂ))) = 0 := by
    intro n
    have hre : 0 < (ζ₀ + 2 * (n : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : analyticOrderAt f (ζ₀ + 2 * (n : ℂ)) ≠ 0 := by
      intro h0; have hle := hord_seq n; rw [h0] at hle; exact not_lt_of_ge hle (by simp)
    exact (hf_an _ hre).analyticOrderAt_ne_zero.mp hpos
  obtain ⟨α, hα_ball, hI₁_α⟩ : ∃ α ∈ Metric.ball (0 : ℂ) 1, I₁ α ≠ 0 := by
    by_contra hall; push Not at hall
    exact inner_analyticOrderAt_ne_top hI₁ (mem_ball_self zero_lt_one)
      (analyticOrderAt_eq_top.mpr (Filter.eventually_of_mem
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hall))
  let I' : ℂ → ℂ := I₁ ∘ psiOmegaAlpha 1 α
  have hI'_in : Complex.IsInnerFunction I' :=
    hI₁.comp (isInnerFunction_psiOmegaAlpha (by simp) hα_ball)
  have hI'_0 : I' 0 ≠ 0 := by
    dsimp only [I', Function.comp_apply]; rw [psiOmegaAlpha_apply]; simpa using hI₁_α
  have hre_n : ∀ n : ℕ, 0 < (ζ₀ + 2 * (n : ℂ)).re := fun n ↦ by
    simp; linarith [Nat.cast_nonneg (α := ℝ) n]
  let z' (n : ℕ) : ℂ :=
    psiOmegaAlpha 1 α (Complex.rightHalfPlaneCayleyInv 0 1 (ζ₀ + 2 * (n : ℂ)))
  have hz'_ball : ∀ n : ℕ, z' n ∈ Metric.ball (0 : ℂ) 1 := fun n ↦
    mapsTo_psiOmegaAlpha_ball (by simp) hα_ball (cayleyInv_mem_ball (hre_n n))
  have hz'_zero : ∀ n : ℕ, I' (z' n) = 0 := fun n ↦ by
    dsimp only [I', Function.comp_apply, z']
    rw [psiOmegaAlpha_one_involutive hα_ball
        (ball_subset_closedBall (cayleyInv_mem_ball (hre_n n))),
      hI₁_zeros n]
  have hz'_ne0 : ∀ n : ℕ, z' n ≠ 0 := fun n h0 ↦ hI'_0 (h0 ▸ hz'_zero n)
  have hz'_inj : Function.Injective z' := fun n m hnm ↦ by
    have h1 := congrArg (psiOmegaAlpha 1 α) hnm
    rw [psiOmegaAlpha_one_involutive hα_ball
        (ball_subset_closedBall (cayleyInv_mem_ball (hre_n n))),
      psiOmegaAlpha_one_involutive hα_ball (ball_subset_closedBall (cayleyInv_mem_ball (hre_n m)))]
      at h1
    have h2 := congrArg (Complex.rightHalfPlaneCayley 0 1) h1
    rw [cayley_cayleyInv_of_re_pos (hre_n n), cayley_cayleyInv_of_re_pos (hre_n m)] at h2
    have hre : ζ₀.re + 2 * (n : ℝ) = ζ₀.re + 2 * (m : ℝ) := by
      simpa using congrArg Complex.re h2
    exact Nat.cast_injective (R := ℝ) (by linarith)
  have hprod_ge : ∀ N : ℕ, ‖I' 0‖ ≤ ∏ j ∈ Finset.range N, ‖z' j‖ := by
    intro N
    have hex : ∀ M : ℕ, ∃ H : ℂ → ℂ,
        (Complex.IsInnerFunction H ∨ ∃ c : Circle, ∀ w ∈ Metric.ball (0 : ℂ) 1, H w = (c : ℂ)) ∧
        ∀ w ∈ Metric.ball (0 : ℂ) 1,
          H w * ∏ j ∈ Finset.range M, Complex.blaschkeFactor (z' j) w = I' w := by
      intro M; induction M with
      | zero => exact ⟨I', Or.inl hI'_in, fun w _ ↦ by simp⟩
      | succ M ih =>
        obtain ⟨H, hH_or, hH_fac⟩ := ih
        have hHzM : H (z' M) = 0 := by
          have h0 := hH_fac (z' M) (hz'_ball M); rw [hz'_zero M] at h0
          refine (mul_eq_zero.mp h0).resolve_right (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
          exact blaschkeFactor_ne_zero_of_ne (hz'_ball j) (hz'_ball M)
            fun heq ↦ (Finset.mem_range.mp hj).ne (hz'_inj heq.symm)
        rcases hH_or with hH_in | ⟨c, hc_const⟩
        · rcases isInnerFunction_divBlaschke hH_in (hz'_ball M) hHzM with
              ⟨c, hc⟩ | ⟨H', hH'_in, hH'_fac, _⟩
          · refine ⟨fun _ ↦ (c : ℂ), Or.inr ⟨c, fun _ _ ↦ rfl⟩, fun w hw ↦ ?_⟩
            rw [Finset.prod_range_succ, ← mul_assoc,
              mul_right_comm _ _ (Complex.blaschkeFactor (z' M) w), ← hc w hw, hH_fac w hw]
          · refine ⟨H', Or.inl hH'_in, fun w hw ↦ ?_⟩
            rw [Finset.prod_range_succ, ← mul_assoc,
              mul_right_comm _ _ (Complex.blaschkeFactor (z' M) w), hH'_fac w hw, hH_fac w hw]
        · exfalso
          rw [hc_const (z' M) (hz'_ball M)] at hHzM
          exact Circle.coe_ne_zero c hHzM
    obtain ⟨H, hH_or, hH_fac⟩ := hex N
    have hH0_le : ‖H 0‖ ≤ 1 := by
      rcases hH_or with hH_in | ⟨c, hc⟩
      · exact (hH_in.norm_lt_one (mem_ball_self zero_lt_one)).le
      · rw [hc 0 (mem_ball_self zero_lt_one), Circle.norm_coe]
    have h0 := congrArg norm (hH_fac 0 (mem_ball_self zero_lt_one))
    rw [norm_mul, norm_prod] at h0
    simp only [Complex.blaschkeFactor_apply_zero, norm_neg] at h0
    rw [← h0]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hH0_le
  have hsum_z' : Summable (fun j : ℕ ↦ 1 - ‖z' j‖) := by
    refine summable_of_sum_range_le (c := -Real.log ‖I' 0‖)
      (fun j ↦ by linarith [mem_ball_zero_iff.mp (hz'_ball j)])
      fun N ↦ ?_
    have hlog_le : Real.log ‖I' 0‖ ≤ ∑ j ∈ Finset.range N, Real.log ‖z' j‖ := by
      rw [← Real.log_prod fun j _ ↦ norm_ne_zero_iff.mpr (hz'_ne0 j)]
      exact Real.log_le_log (norm_pos_iff.mpr hI'_0) (hprod_ge N)
    calc ∑ j ∈ Finset.range N, (1 - ‖z' j‖)
        ≤ ∑ j ∈ Finset.range N, (-Real.log ‖z' j‖) :=
          Finset.sum_le_sum fun j _ ↦ by
            linarith [Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (hz'_ne0 j))]
      _ = -(∑ j ∈ Finset.range N, Real.log ‖z' j‖) := Finset.sum_neg_distrib _
      _ ≤ -Real.log ‖I' 0‖ := neg_le_neg hlog_le
  let cα : ℝ := (1 - ‖α‖) / (4 * (1 + ‖α‖))
  have hcα_pos : 0 < cα := by
    dsimp [cα]; have := mem_ball_zero_iff.mp hα_ball; exact div_pos (by linarith) (by positivity)
  have hsum_z : Summable (fun j : ℕ ↦
      1 - ‖Complex.rightHalfPlaneCayleyInv 0 1 (ζ₀ + 2 * (j : ℂ))‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) (hsum_z'.mul_left (2 / cα))
    · have hlt := Complex.norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one (hre_n j)
      nlinarith [norm_nonneg (Complex.rightHalfPlaneCayleyInv 0 1 (ζ₀ + 2 * (j : ℂ)))]
    · have hlow := one_sub_norm_psiOmegaAlpha_ge hα_ball (cayleyInv_mem_ball (hre_n j))
      change cα * _ ≤ 2 * (1 - ‖z' j‖) at hlow
      rw [div_mul_eq_mul_div, le_div_iff₀ hcα_pos]; linarith
  let M : ℝ := ζ₀.re + |ζ₀.im| + 3
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hinv_sum : Summable (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      (((summable_nat_add_iff 1).mpr hsum_z).mul_left (M ^ 2 / 8))
    let u : ℂ := ζ₀ + 2 * ((j + 1 : ℕ) : ℂ)
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hden_le : ‖1 + u‖ ≤ M * ((j : ℝ) + 1) := by
      have hu_re : (1 + u).re = 1 + ζ₀.re + 2 * ((j : ℝ) + 1) := by
        dsimp [u]
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
          Complex.im_ofNat, Complex.natCast_re, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one]
        ring
      have hu_im : (1 + u).im = ζ₀.im := by simp [u]
      calc ‖1 + u‖ ≤ |(1 + u).re| + |(1 + u).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = (1 + ζ₀.re + 2 * ((j : ℝ) + 1)) + |ζ₀.im| := by
            rw [hu_re, hu_im, abs_of_pos (by positivity)]
        _ ≤ M * ((j : ℝ) + 1) := by dsimp [M]; nlinarith [hj1, abs_nonneg ζ₀.im, hζ₀_re]
    have hnum_ge : 8 * ((j : ℝ) + 1) ≤ 4 * u.re := by
      dsimp [u]
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.natCast_re, Complex.one_re, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one]
      linarith
    have h1u_pos : 0 < ‖1 + u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ by
      have := congrArg Complex.re h0
      simp only [u, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.natCast_re, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one,
        Complex.zero_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) j])
    have hfrac : 8 / (M ^ 2 * ((j : ℝ) + 1)) ≤ 4 * u.re / ‖1 + u‖ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) h1u_pos]
      have hsq : ‖1 + u‖ ^ 2 ≤ (M * ((j : ℝ) + 1)) ^ 2 := by gcongr
      nlinarith [sq_nonneg M, Nat.cast_nonneg (α := ℝ) j]
    have hre_u : 0 < u.re := by
      dsimp [u]
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.natCast_re, Complex.one_re, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one]
      positivity
    have hcancel : M ^ 2 / 8 * (8 / (M ^ 2 * ((j : ℝ) + 1))) = 1 / ((j : ℝ) + 1) := by
      field_simp [hM_pos.ne', (by positivity : (j : ℝ) + 1 ≠ 0)]
    change 1 / ((j : ℝ) + 1) ≤ M ^ 2 / 8 * (1 - ‖Complex.rightHalfPlaneCayleyInv 0 1 u‖ ^ 2)
    rw [one_sub_normSq_cayleyInv hre_u, ← hcancel]
    exact mul_le_mul_of_nonneg_left hfrac (by positivity)
  have hnot := Real.not_summable_natCast_inv
  rw [← summable_nat_add_iff 1] at hnot
  exact hnot (by simpa only [one_div, Nat.cast_add, Nat.cast_one] using hinv_sum)

/-- Algebraic characterization of `Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}`. -/
theorem mem_sphere_neg_half_iff {w : ℂ} :
    w ∈ Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)} ↔
      w.re + (w.re ^ 2 + w.im ^ 2) = 0 ∧ w ≠ -1 := by
  rw [Set.mem_sdiff, Set.mem_singleton_iff, mem_sphere_iff_norm, and_congr_left_iff]
  intro _
  constructor
  · intro h
    have hsq : ‖2 * w + 1‖ ^ 2 = 1 := by
      have : 2 * w + 1 = 2 * (w - (-1 / 2 : ℂ)) := by ring
      rw [this, norm_mul, Complex.norm_ofNat, h]; norm_num
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.add_im, Complex.mul_im, Complex.one_im] at hsq
    linarith
  · intro h
    have hsq : ‖2 * w + 1‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.one_re, Complex.add_im, Complex.mul_im, Complex.one_im]
      linarith
    have h1 : ‖2 * w + 1‖ = 1 := by nlinarith [norm_nonneg (2 * w + 1)]
    have : 2 * w + 1 = 2 * (w - (-1 / 2 : ℂ)) := by ring
    rw [this, norm_mul, Complex.norm_ofNat] at h1
    linarith

/-- Every point of the punctured horocycle `Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}` lies
in `Metric.ball (0 : ℂ) 1`. -/
theorem mem_ball_of_mem_sphere_neg_half {w : ℂ}
    (hw : w ∈ Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}) :
    w ∈ Metric.ball (0 : ℂ) 1 := by
  obtain ⟨hre, hw1⟩ := mem_sphere_neg_half_iff.mp hw
  have hw1_ne : w + 1 ≠ 0 := fun h0 ↦ hw1 (eq_neg_of_add_eq_zero_left h0)
  have hsq2 : ‖w + 1‖ ^ 2 = 1 - ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linarith
  rw [mem_ball_zero_iff]
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by
    rw [← hsq2]; exact sq_pos_of_pos (norm_pos_iff.mpr hw1_ne)
  nlinarith [norm_nonneg w]

private lemma cayleyInv_one_add_im (y : ℝ) :
    Complex.rightHalfPlaneCayleyInv 0 1 (1 + (y : ℂ) * Complex.I) =
      (-(y : ℂ) * Complex.I) / (2 + (y : ℂ) * Complex.I) := by
  simp only [Complex.rightHalfPlaneCayleyInv_apply, Complex.ofReal_one, Complex.ofReal_zero,
    sub_zero]
  have hne : (1 : ℂ) + (1 + (y : ℂ) * Complex.I) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  rw [div_eq_div_iff hne (by intro h0; have := congrArg Complex.re h0; simp at this)]
  ring

/-- `Complex.rightHalfPlaneCayleyInv 0 1` maps `1 + y * I` into the punctured horocycle
`Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}`. -/
theorem mem_sphere_neg_half_of_cayleyInv {y : ℝ} :
    Complex.rightHalfPlaneCayleyInv 0 1 (1 + (y : ℂ) * Complex.I) ∈
      Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)} := by
  rw [cayleyInv_one_add_im]
  have hden : (2 : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  refine ⟨?_, fun h0 ↦ ?_⟩
  · rw [mem_sphere_iff_norm]
    have h1 : (-(y : ℂ) * Complex.I) / (2 + (y : ℂ) * Complex.I) - (-1 / 2 : ℂ) =
        (2 - (y : ℂ) * Complex.I) / (2 * (2 + (y : ℂ) * Complex.I)) := by
      rw [div_sub' hden, div_eq_div_iff hden (mul_ne_zero two_ne_zero hden)]; ring
    rw [h1, norm_div, norm_mul, Complex.norm_ofNat,
      norm_eq_of_normSq_eq (by simp :
        (2 - (y : ℂ) * Complex.I).re ^ 2 + (2 - (y : ℂ) * Complex.I).im ^ 2 =
        (2 + (y : ℂ) * Complex.I).re ^ 2 + (2 + (y : ℂ) * Complex.I).im ^ 2),
      div_mul_cancel_right₀ (norm_ne_zero_iff.mpr hden)]; norm_num
  · rw [Set.mem_singleton_iff, div_eq_iff hden] at h0
    have := congrArg Complex.re h0; simp at this

/-- On the punctured horocycle `Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}`, the Cayley map
has real part `1`. -/
theorem cayley_eq_one_add_im_of_mem_sphere_neg_half {w : ℂ}
    (hw : w ∈ Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}) :
    Complex.rightHalfPlaneCayley 0 1 w =
      1 + ((Complex.rightHalfPlaneCayley 0 1 w).im : ℂ) * Complex.I := by
  obtain ⟨hre, hw1⟩ := mem_sphere_neg_half_iff.mp hw
  have hw1_ne : 1 + w ≠ 0 := fun h0 ↦ hw1 (by linear_combination h0)
  have hsq2 : ‖1 + w‖ ^ 2 = 1 - ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linarith
  have hs_re : (Complex.rightHalfPlaneCayley 0 1 w).re = 1 := by
    rw [Complex.rightHalfPlaneCayley_re hw1_ne, zero_add, one_mul, hsq2,
      div_self (by rw [← hsq2]; exact (sq_pos_of_pos (norm_pos_iff.mpr hw1_ne)).ne')]
  apply Complex.ext <;> simp [hs_re]

private lemma eq_circle_const_of_norm_eq_one_on_sphere_neg_half {H : ℂ → ℂ}
    (hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1))
    (hH_le : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖H w‖ ≤ 1)
    (hH_sph : ∀ w ∈ Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}, ‖H w‖ = 1) :
    ∃ c : Circle, ∀ w ∈ Metric.ball (0 : ℂ) 1, H w = (c : ℂ) := by
  have h0_sph : (0 : ℂ) ∈ Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)} := by
    rw [mem_sphere_neg_half_iff]; norm_num
  have hH0 : ‖H 0‖ = 1 := hH_sph 0 h0_sph
  have hmax : IsMaxOn (norm ∘ H) (Metric.ball (0 : ℂ) 1) 0 := fun w hw ↦ by
    simp only [Function.comp_apply, hH0]; exact hH_le w hw
  have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hH_diff (mem_ball_self zero_lt_one) hmax
  refine ⟨⟨H 0, mem_sphere_zero_iff_norm.mpr hH0⟩, fun w hw ↦ heq hw⟩

/-- Every point `w` of `Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}` is the limit of a
sequence in `(Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}) \ {w}`. -/
theorem tendsto_sphere_neg_half_punctured {w : ℂ}
    (hw : w ∈ Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}) :
    ∃ u_seq : ℕ → ℂ, (∀ n : ℕ, u_seq n ∈ (Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}) \ {w}) ∧
      Tendsto u_seq atTop (𝓝 w) := by
  let y₀ : ℝ := (Complex.rightHalfPlaneCayley 0 1 w).im
  have hs_eq := cayley_eq_one_add_im_of_mem_sphere_neg_half hw
  have hw_eq : w = Complex.rightHalfPlaneCayleyInv 0 1 (1 + (y₀ : ℂ) * Complex.I) := by
    dsimp [y₀]; rw [← hs_eq, cayleyInv_cayley_of_mem_ball (mem_ball_of_mem_sphere_neg_half hw)]
  let y_n (n : ℕ) : ℝ := y₀ + 1 / ((n : ℝ) + 1)
  let u_seq (n : ℕ) : ℂ := Complex.rightHalfPlaneCayleyInv 0 1 (1 + (y_n n : ℂ) * Complex.I)
  refine ⟨u_seq, fun n ↦ ⟨mem_sphere_neg_half_of_cayleyInv, fun huw ↦ ?_⟩, ?_⟩
  · rw [Set.mem_singleton_iff] at huw
    have h1 := congrArg (Complex.rightHalfPlaneCayley 0 1) huw
    dsimp [u_seq] at h1
    rw [cayley_cayleyInv_of_re_pos (by simp)] at h1
    have him := congrArg Complex.im h1
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
      zero_add] at him
    dsimp [y_n, y₀] at him
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_eq_norm, hw_eq]; dsimp [u_seq]
    rw [cayleyInv_one_add_im, cayleyInv_one_add_im]
    have hne1 : (2 : ℂ) + (y_n n : ℂ) * Complex.I ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this
    have hne0 : (2 : ℂ) + (y₀ : ℂ) * Complex.I ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this
    have hyn_sub : (y_n n : ℂ) - (y₀ : ℂ) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
      dsimp [y_n]; push_cast; ring
    have hdiff : (-(y_n n : ℂ) * Complex.I) / (2 + (y_n n : ℂ) * Complex.I) -
        (-(y₀ : ℂ) * Complex.I) / (2 + (y₀ : ℂ) * Complex.I) =
        (-(2 : ℂ) * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) /
        ((2 + (y_n n : ℂ) * Complex.I) * (2 + (y₀ : ℂ) * Complex.I)) := by
      rw [div_sub_div _ _ hne1 hne0]; congr 1
      linear_combination -(2 : ℂ) * Complex.I * hyn_sub
    rw [hdiff, norm_div, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_I, mul_one]
    have hd1 : 2 ≤ ‖2 + (y_n n : ℂ) * Complex.I‖ := by
      calc (2 : ℝ) = |(2 + (y_n n : ℂ) * Complex.I).re| := by simp
        _ ≤ ‖2 + (y_n n : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
    have hd0 : 2 ≤ ‖2 + (y₀ : ℂ) * Complex.I‖ := by
      calc (2 : ℝ) = |(2 + (y₀ : ℂ) * Complex.I).re| := by simp
        _ ≤ ‖2 + (y₀ : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
    rw [div_le_iff₀ (by positivity)]
    have hd4 : 4 ≤ ‖2 + (y_n n : ℂ) * Complex.I‖ * ‖2 + (y₀ : ℂ) * Complex.I‖ := by nlinarith
    nlinarith [hd4, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

/-- Inner functions agreeing in modulus on `Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}` have
equal analytic order at every point of `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOrderAt_eq_of_eqOn_sphere_neg_half
    {I₁ I₂ : ℂ → ℂ} (hI₁ : Complex.IsInnerFunction I₁) (hI₂ : Complex.IsInnerFunction I₂)
    (heq : ∀ w ∈ Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}, ‖I₁ w‖ = ‖I₂ w‖)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.ball (0 : ℂ) 1) :
    (analyticOrderAt I₁ w₀).toNat = (analyticOrderAt I₂ w₀).toNat := by
  let S : Set ℂ := Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}
  have hS_ball : S ⊆ Metric.ball (0 : ℂ) 1 := fun _ hw ↦ mem_ball_of_mem_sphere_neg_half hw
  have hnorm_on_S : ∀ (F G : ℂ → ℂ), ContinuousOn F (Metric.ball (0 : ℂ) 1) →
      ContinuousOn G (Metric.ball (0 : ℂ) 1) →
      (∀ u ∈ S \ {w₀}, ‖F u‖ = ‖G u‖) → ∀ w ∈ S, ‖F w‖ = ‖G w‖ := by
    intro F G hFc hGc heq_u w hwS
    obtain ⟨u_seq, hu_mem, hu_lim⟩ := tendsto_sphere_neg_half_punctured hwS
    have hev_ne : ∀ᶠ n in atTop, u_seq n ≠ w₀ := by
      by_cases hww₀ : w = w₀
      · subst hww₀; exact Eventually.of_forall fun n ↦ (hu_mem n).2
      · exact hu_lim.eventually_ne hww₀
    have hev_eq : ∀ᶠ n in atTop, ‖F (u_seq n)‖ = ‖G (u_seq n)‖ := by
      filter_upwards [hev_ne] with n hnw; exact heq_u _ ⟨(hu_mem n).1, hnw⟩
    exact tendsto_nhds_unique
      ((continuous_norm.continuousAt.tendsto.comp ((hFc w (hS_ball hwS)).continuousAt
        (isOpen_ball.mem_nhds (hS_ball hwS))).tendsto).comp hu_lim)
      (((continuous_norm.continuousAt.tendsto.comp ((hGc w (hS_ball hwS)).continuousAt
        (isOpen_ball.mem_nhds (hS_ball hwS))).tendsto).comp hu_lim).congr'
        (hev_eq.mono fun _ h ↦ h.symm))
  have horder_const_mul : ∀ {a : ℂ} (_ : a ≠ 0) {J : ℂ → ℂ} (_ : AnalyticAt ℂ J w₀),
      analyticOrderAt (fun w ↦ a * J w) w₀ = analyticOrderAt J w₀ := fun {a} ha {J} hJ_an ↦ by
    have hmul : (fun w ↦ a * J w) = (fun _ ↦ a) * J := rfl
    rw [hmul, analyticOrderAt_mul analyticAt_const hJ_an,
      analyticAt_const.analyticOrderAt_eq_zero.mpr ha, zero_add]
  have hind : ∀ k : ℕ, ∀ J₁ J₂ : ℂ → ℂ,
      Complex.IsInnerFunction J₁ → Complex.IsInnerFunction J₂ →
      (∀ w ∈ S, ‖J₁ w‖ = ‖J₂ w‖) →
      min (analyticOrderAt J₁ w₀).toNat (analyticOrderAt J₂ w₀).toNat ≤ k →
      (analyticOrderAt J₁ w₀).toNat = (analyticOrderAt J₂ w₀).toNat := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro J₁ J₂ hJ₁ hJ₂ hJ_eq hk
      by_cases hboth : J₁ w₀ = 0 ∧ J₂ w₀ = 0
      · obtain ⟨hJ₁0, hJ₂0⟩ := hboth
        have hJ₁_an : AnalyticAt ℂ J₁ w₀ :=
          hJ₁.differentiableOn.analyticAt (isOpen_ball.mem_nhds hw₀)
        have hJ₂_an : AnalyticAt ℂ J₂ w₀ :=
          hJ₂.differentiableOn.analyticAt (isOpen_ball.mem_nhds hw₀)
        have hpos1 : 1 ≤ (analyticOrderAt J₁ w₀).toNat := by
          obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (inner_analyticOrderAt_ne_top hJ₁ hw₀)
          have hne0 : n ≠ 0 := fun h0 ↦
            (hJ₁_an.analyticOrderAt_ne_zero.mpr hJ₁0) (hn.symm.trans (by simp [h0]))
          rw [← hn, ENat.toNat_natCast]; omega
        have hpos2 : 1 ≤ (analyticOrderAt J₂ w₀).toNat := by
          obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (inner_analyticOrderAt_ne_top hJ₂ hw₀)
          have hne0 : n ≠ 0 := fun h0 ↦
            (hJ₂_an.analyticOrderAt_ne_zero.mpr hJ₂0) (hn.symm.trans (by simp [h0]))
          rw [← hn, ENat.toNat_natCast]; omega
        have hk_pos : 1 ≤ k := le_trans (le_min hpos1 hpos2) hk
        rcases isInnerFunction_divBlaschke hJ₁ hw₀ hJ₁0 with ⟨c₁, hc₁⟩ | ⟨J₁', hJ₁'_in, hc₁, ho₁⟩
        · rcases isInnerFunction_divBlaschke hJ₂ hw₀ hJ₂0 with
            ⟨c₂, hc₂⟩ | ⟨J₂', hJ₂'_in, hc₂, _⟩
          · have hev : J₁ =ᶠ[𝓝 w₀] fun w ↦ ((c₁ : ℂ) * (c₂ : ℂ)⁻¹) * J₂ w := by
              filter_upwards [isOpen_ball.mem_nhds hw₀] with w hw
              rw [hc₁ w hw, hc₂ w hw]; field_simp [Circle.coe_ne_zero c₂]
            rw [analyticOrderAt_congr hev,
              horder_const_mul (mul_ne_zero (Circle.coe_ne_zero c₁)
                (inv_ne_zero (Circle.coe_ne_zero c₂))) hJ₂_an]
          · have hJ₂'_ne : ∀ u ∈ S \ {w₀}, ‖J₂' u‖ = 1 := fun u hu ↦ by
              have hbw := hJ_eq u hu.1
              rw [hc₁ u (hS_ball hu.1), ← hc₂ u (hS_ball hu.1), norm_mul, norm_mul,
                mem_sphere_zero_iff_norm.mp c₁.2, one_mul] at hbw
              have hb_ne := norm_ne_zero_iff.mpr
                (blaschkeFactor_ne_zero_of_ne hw₀ (hS_ball hu.1)
                      (Set.mem_singleton_iff.not.mp hu.2))
              exact mul_right_cancel₀ hb_ne (by linarith)
            have hJ₂'_sph : ∀ w ∈ S, ‖J₂' w‖ = 1 := fun w hw ↦ by
              simpa using hnorm_on_S J₂' (fun _ ↦ (1 : ℂ))
                hJ₂'_in.differentiableOn.continuousOn continuousOn_const
                (fun u hu ↦ by simpa using hJ₂'_ne u hu) w hw
            obtain ⟨c₂, hc₂'⟩ := eq_circle_const_of_norm_eq_one_on_sphere_neg_half
              hJ₂'_in.differentiableOn (fun w hw ↦ (hJ₂'_in.norm_lt_one hw).le) hJ₂'_sph
            have hev : J₁ =ᶠ[𝓝 w₀] fun w ↦ ((c₁ : ℂ) * (c₂ : ℂ)⁻¹) * J₂ w := by
              filter_upwards [isOpen_ball.mem_nhds hw₀] with w hw
              rw [hc₁ w hw, ← hc₂ w hw, hc₂' w hw]; field_simp [Circle.coe_ne_zero c₂]
            rw [analyticOrderAt_congr hev,
              horder_const_mul (mul_ne_zero (Circle.coe_ne_zero c₁)
                (inv_ne_zero (Circle.coe_ne_zero c₂))) hJ₂_an]
        · rcases isInnerFunction_divBlaschke hJ₂ hw₀ hJ₂0 with
            ⟨c₂, hc₂⟩ | ⟨J₂', hJ₂'_in, hc₂, ho₂⟩
          · have hJ₁'_ne : ∀ u ∈ S \ {w₀}, ‖J₁' u‖ = 1 := fun u hu ↦ by
              have hbw := hJ_eq u hu.1
              rw [← hc₁ u (hS_ball hu.1), hc₂ u (hS_ball hu.1), norm_mul, norm_mul,
                mem_sphere_zero_iff_norm.mp c₂.2, one_mul] at hbw
              have hb_ne := norm_ne_zero_iff.mpr
                (blaschkeFactor_ne_zero_of_ne hw₀ (hS_ball hu.1)
                      (Set.mem_singleton_iff.not.mp hu.2))
              exact mul_right_cancel₀ hb_ne (by linarith)
            have hJ₁'_sph : ∀ w ∈ S, ‖J₁' w‖ = 1 := fun w hw ↦ by
              simpa using hnorm_on_S J₁' (fun _ ↦ (1 : ℂ))
                hJ₁'_in.differentiableOn.continuousOn continuousOn_const
                (fun u hu ↦ by simpa using hJ₁'_ne u hu) w hw
            obtain ⟨c₁, hc₁'⟩ := eq_circle_const_of_norm_eq_one_on_sphere_neg_half
              hJ₁'_in.differentiableOn (fun w hw ↦ (hJ₁'_in.norm_lt_one hw).le) hJ₁'_sph
            have hev : J₁ =ᶠ[𝓝 w₀] fun w ↦ ((c₁ : ℂ) * (c₂ : ℂ)⁻¹) * J₂ w := by
              filter_upwards [isOpen_ball.mem_nhds hw₀] with w hw
              rw [← hc₁ w hw, hc₁' w hw, hc₂ w hw]; field_simp [Circle.coe_ne_zero c₂]
            rw [analyticOrderAt_congr hev,
              horder_const_mul (mul_ne_zero (Circle.coe_ne_zero c₁)
                (inv_ne_zero (Circle.coe_ne_zero c₂))) hJ₂_an]
          · have hJ'_sph : ∀ w ∈ S, ‖J₁' w‖ = ‖J₂' w‖ :=
              hnorm_on_S J₁' J₂'
                hJ₁'_in.differentiableOn.continuousOn hJ₂'_in.differentiableOn.continuousOn
                fun u hu ↦ by
                  have hbw := hJ_eq u hu.1
                  rw [← hc₁ u (hS_ball hu.1), ← hc₂ u (hS_ball hu.1), norm_mul, norm_mul] at hbw
                  have hb_ne := norm_ne_zero_iff.mpr
                    (blaschkeFactor_ne_zero_of_ne hw₀ (hS_ball hu.1)
                      (Set.mem_singleton_iff.not.mp hu.2))
                  exact mul_right_cancel₀ hb_ne hbw
            have ho₁' : (analyticOrderAt J₁' w₀).toNat + 1 = (analyticOrderAt J₁ w₀).toNat := by
              have h := congrArg ENat.toNat ho₁
              rwa [ENat.toNat_add (inner_analyticOrderAt_ne_top hJ₁'_in hw₀) (by simp),
                ENat.toNat_one] at h
            have ho₂' : (analyticOrderAt J₂' w₀).toNat + 1 = (analyticOrderAt J₂ w₀).toNat := by
              have h := congrArg ENat.toNat ho₂
              rwa [ENat.toNat_add (inner_analyticOrderAt_ne_top hJ₂'_in hw₀) (by simp),
                ENat.toNat_one] at h
            have heq' := ih (min (analyticOrderAt J₁' w₀).toNat (analyticOrderAt J₂' w₀).toNat)
              (by omega) J₁' J₂' hJ₁'_in hJ₂'_in hJ'_sph le_rfl
            omega
      · by_cases h1 : J₁ w₀ = 0
        · have h2 : J₂ w₀ ≠ 0 := fun h2 ↦ hboth ⟨h1, h2⟩
          exfalso
          exact zero_free_of_shift_two_cross_mul hJ₁ hJ₂
            (shift_two_cross_mul hJ₁ hJ₂ hJ_eq) hw₀ h2 h1
        · by_cases h2 : J₂ w₀ = 0
          · exfalso
            exact zero_free_of_shift_two_cross_mul hJ₂ hJ₁
              (fun ζ hζ ↦ (shift_two_cross_mul hJ₁ hJ₂ hJ_eq ζ hζ).symm) hw₀ h1 h2
          · have hJ₁_an : AnalyticAt ℂ J₁ w₀ :=
              hJ₁.differentiableOn.analyticAt (isOpen_ball.mem_nhds hw₀)
            have hJ₂_an : AnalyticAt ℂ J₂ w₀ :=
              hJ₂.differentiableOn.analyticAt (isOpen_ball.mem_nhds hw₀)
            rw [hJ₁_an.analyticOrderAt_eq_zero.mpr h1, hJ₂_an.analyticOrderAt_eq_zero.mpr h2]
  exact hind (min (analyticOrderAt I₁ w₀).toNat (analyticOrderAt I₂ w₀).toNat)
    I₁ I₂ hI₁ hI₂ heq le_rfl


end HorocyclePeriodic

end Papers.arxiv_2403_16255
