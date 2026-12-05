module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Akiko Takeda,
   "Theoretical Smoothing Frameworks for Nonsmooth Simple Bilevel Problems", arXiv:2401.17852,
   https://arxiv.org/abs/2401.17852, DOI: https://doi.org/10.1287/moor.2024.0405. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17852.PartialClarke
public import Papers.arxiv_2401_17852.SmoothingFamilies
public import TauCeti.Probability.Distributions.Laplace.Basic

import PaperLib.Optimization.BoxProjection.MaxSmoothing
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Chen–Mangasarian and Moreau Envelope Smoothing Kernels

Canonical smooth approximations of the plus function (`chenMangasarianSmooth`,
`TauCeti.Probability.laplacePDFReal 0 1`) and Moreau envelope smoothing (`TauCeti.moreauEnvelope`,
`realMoreauSmooth`, `concaveMoreauSmooth`) for extended-real closed proper convex functions, real
convex functions, and convex/concave parametric value functions (Section 2.2 of
`smoothing_bilevel.tex`, `arXiv:2401.17852`,
and lines 707–724).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace Papers.arxiv_2401_17852

/-! ### 5. Chen–Mangasarian Plus-Function Smoothing -/

section ChenMangasarian

/-- Chen–Mangasarian convolution smoothing of the plus function `z ↦ max z 0` against a scalar
density kernel `ρ : ℝ → ℝ`: `φ_μ(z) = ∫ s : ℝ, max (z - μ * s) 0 * ρ s`. -/
@[expose] noncomputable def chenMangasarianSmooth (ρ : ℝ → ℝ) (μ z : ℝ) : ℝ :=
  ∫ s : ℝ, max (z - μ * s) 0 * ρ s

private lemma integrable_max_sub_mul_density {ρ : ℝ → ℝ} (hρ_nonneg : ∀ s, 0 ≤ ρ s)
    (hρ_int : Integrable ρ) (hρ_mom : Integrable (fun s ↦ |s| * ρ s)) (μ z : ℝ) :
    Integrable (fun s : ℝ ↦ max (z - μ * s) 0 * ρ s) := by
  refine ((hρ_int.const_mul |z|).add (hρ_mom.const_mul |μ|)).mono'
    ((((continuous_const.sub (continuous_const.mul continuous_id)).max
      continuous_const).aestronglyMeasurable).mul hρ_int.aestronglyMeasurable)
    (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (hρ_nonneg s))]
  have hmax : max (z - μ * s) 0 ≤ |z| + |μ| * |s| :=
    max_le ((le_abs_self _).trans ((abs_sub _ _).trans_eq (by rw [abs_mul]))) (by positivity)
  exact (mul_le_mul_of_nonneg_right hmax (hρ_nonneg s)).trans
    (by simp only [Pi.add_apply]; linarith)

/-- Lower error bound: `0 ≤ chenMangasarianSmooth ρ μ z - max z 0`. -/
theorem sub_max_nonneg_chenMangasarianSmooth {ρ : ℝ → ℝ} (hρ_nonneg : ∀ s, 0 ≤ ρ s)
    (hρ_symm : ∀ s, ρ (-s) = ρ s) (hρ_int : Integrable ρ) (hρ_one : ∫ s, ρ s = 1)
    (hρ_mom : Integrable (fun s ↦ |s| * ρ s)) (μ z : ℝ) :
    0 ≤ chenMangasarianSmooth ρ μ z - max z 0 := by
  rw [sub_nonneg]
  change max z 0 ≤ ∫ s : ℝ, max (z - μ * s) 0 * ρ s
  have hint := integrable_max_sub_mul_density hρ_nonneg hρ_int hρ_mom μ z
  refine max_le ?_ (integral_nonneg fun s ↦ mul_nonneg (le_max_right _ _) (hρ_nonneg s))
  have hs_int : Integrable (fun s : ℝ ↦ s * ρ s) :=
    hρ_mom.mono' (aestronglyMeasurable_id.mul hρ_int.aestronglyMeasurable) (ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg s)])
  have hs_zero : ∫ s : ℝ, s * ρ s = 0 := by
    have hmap := (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding.integral_map
      (μ := volume) (fun s : ℝ ↦ s * ρ s)
    rw [show (⇑(Homeomorph.neg ℝ) : ℝ → ℝ) = Neg.neg from rfl,
      Measure.map_neg_eq_self (volume : Measure ℝ)] at hmap
    simp only [neg_mul, hρ_symm, integral_neg] at hmap; linarith
  have hlin_int : Integrable (fun s : ℝ ↦ (z - μ * s) * ρ s) :=
    ((hρ_int.const_mul z).sub (hs_int.const_mul μ)).congr (ae_of_all _ fun s ↦ by simp; ring)
  have hlin_eq : ∫ s : ℝ, (z - μ * s) * ρ s = z := by
    rw [show (fun s : ℝ ↦ (z - μ * s) * ρ s) = fun s ↦ z * ρ s - μ * (s * ρ s) by ext s; ring,
      integral_sub (hρ_int.const_mul z) (hs_int.const_mul μ), integral_const_mul,
      integral_const_mul, hρ_one, hs_zero]; ring
  conv_lhs => rw [← hlin_eq]
  exact integral_mono hlin_int hint fun s ↦
    mul_le_mul_of_nonneg_right (le_max_left _ _) (hρ_nonneg s)

/-- Upper `κ * μ` error bound: `chenMangasarianSmooth ρ μ z - max z 0 ≤ (∫ s, |s| * ρ s) * μ`. -/
theorem chenMangasarianSmooth_sub_max_le {ρ : ℝ → ℝ} (hρ_nonneg : ∀ s, 0 ≤ ρ s)
    (hρ_int : Integrable ρ) (hρ_one : ∫ s, ρ s = 1) (hρ_mom : Integrable (fun s ↦ |s| * ρ s))
    (z : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    chenMangasarianSmooth ρ μ z - max z 0 ≤ (∫ s, |s| * ρ s) * μ := by
  change (∫ s : ℝ, max (z - μ * s) 0 * ρ s) - max z 0 ≤ (∫ s, |s| * ρ s) * μ
  have hle : ∫ s : ℝ, max (z - μ * s) 0 * ρ s ≤ ∫ s : ℝ, (max z 0 * ρ s + μ * (|s| * ρ s)) := by
    refine integral_mono (integrable_max_sub_mul_density hρ_nonneg hρ_int hρ_mom μ z)
      ((hρ_int.const_mul (max z 0)).add (hρ_mom.const_mul μ)) fun s ↦ ?_
    have hpt : max (z - μ * s) 0 ≤ max z 0 + μ * |s| :=
      max_le (by linarith [le_max_left z 0, mul_le_mul_of_nonneg_left (neg_le_abs s) hμ.le])
        (add_nonneg (le_max_right _ _) (by positivity))
    exact (mul_le_mul_of_nonneg_right hpt (hρ_nonneg s)).trans_eq (by ring)
  rw [integral_add (hρ_int.const_mul (max z 0)) (hρ_mom.const_mul μ),
    integral_const_mul, integral_const_mul, hρ_one, mul_one] at hle; linarith

private lemma abs_max_diff_sub_indicator_le {μ : ℝ} (hμ : 0 < μ) (z h s : ℝ) :
    |(max (z + h - μ * s) 0 - max (z - μ * s) 0) -
        h * (Iic (z / μ)).indicator (fun _ ↦ (1 : ℝ)) s| ≤
      |h| * (Icc (min (z / μ) ((z + h) / μ)) (max (z / μ) ((z + h) / μ))).indicator
        (fun _ ↦ (1 : ℝ)) s := by
  set a := z / μ; set b := (z + h) / μ
  have hsa : s ≤ a ↔ 0 ≤ z - μ * s := by
    simp only [a, le_div_iff₀ hμ]; exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩
  have hsb : s ≤ b ↔ 0 ≤ z + h - μ * s := by
    simp only [b, le_div_iff₀ hμ]; exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩
  by_cases hmem : s ∈ Icc (min a b) (max a b)
  · rw [indicator_of_mem hmem, mul_one]
    have hbd : min 0 h ≤ max (z + h - μ * s) 0 - max (z - μ * s) 0 ∧
        max (z + h - μ * s) 0 - max (z - μ * s) 0 ≤ max 0 h := by
      refine ⟨?_, ?_⟩
      · rcases max_choice (z + h - μ * s) 0 with hp | hp <;>
          rcases max_choice (z - μ * s) 0 with hq | hq <;> rcases min_choice 0 h with hm | hm <;>
          linarith [le_max_left (z + h - μ * s) 0, le_max_right (z + h - μ * s) 0,
            le_max_left (z - μ * s) 0, le_max_right (z - μ * s) 0,
            min_le_left 0 h, min_le_right 0 h]
      · rcases max_choice (z + h - μ * s) 0 with hp | hp <;>
          rcases max_choice (z - μ * s) 0 with hq | hq <;> rcases max_choice 0 h with hm | hm <;>
          linarith [le_max_left (z + h - μ * s) 0, le_max_right (z + h - μ * s) 0,
            le_max_left (z - μ * s) 0, le_max_right (z - μ * s) 0,
            le_max_left 0 h, le_max_right 0 h]
    by_cases hs : s ∈ Iic a
    · rw [indicator_of_mem hs, mul_one]
      rcases le_or_gt 0 h with hh | hh
      · rw [min_eq_left hh, max_eq_right hh] at hbd
        rw [abs_of_nonneg hh, abs_le]; exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right hh.le, max_eq_left hh.le] at hbd
        rw [abs_of_neg hh, abs_le]; exact ⟨by linarith, by linarith⟩
    · rw [indicator_of_notMem hs, mul_zero, sub_zero]
      rcases le_or_gt 0 h with hh | hh
      · rw [min_eq_left hh, max_eq_right hh] at hbd
        rw [abs_of_nonneg hh, abs_le]; exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right hh.le, max_eq_left hh.le] at hbd
        rw [abs_of_neg hh, abs_le]; exact ⟨by linarith, by linarith⟩
  · rw [indicator_of_notMem hmem, mul_zero]
    rw [mem_Icc, not_and_or, not_le, not_le] at hmem
    rcases hmem with hlt | hgt
    · have ha : s ≤ a := (hlt.trans_le (min_le_left a b)).le
      have hb : s ≤ b := (hlt.trans_le (min_le_right a b)).le
      rw [indicator_of_mem ha, max_eq_left (hsb.1 hb), max_eq_left (hsa.1 ha)]; ring_nf; simp
    · have ha : ¬ s ≤ a := not_le.2 ((le_max_left a b).trans_lt hgt)
      have hb : ¬ s ≤ b := not_le.2 ((le_max_right a b).trans_lt hgt)
      rw [indicator_of_notMem (show s ∉ Iic a from ha),
        max_eq_right (not_le.1 (mt hsb.2 hb)).le, max_eq_right (not_le.1 (mt hsa.2 ha)).le]; simp

/-- Exact derivative of Chen–Mangasarian smoothing for `μ > 0`:
`HasDerivAt (chenMangasarianSmooth ρ μ) (∫ s in Set.Iic (z / μ), ρ s) z`. -/
theorem hasDerivAt_chenMangasarianSmooth {ρ : ℝ → ℝ} (hρ_nonneg : ∀ s, 0 ≤ ρ s)
    (hρ_int : Integrable ρ) (hρ_mom : Integrable (fun s ↦ |s| * ρ s))
    {μ : ℝ} (hμ : 0 < μ) (z : ℝ) :
    HasDerivAt (chenMangasarianSmooth ρ μ) (∫ s in Set.Iic (z / μ), ρ s) z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  set a := z / μ
  have hrem_tendsto :
      Tendsto (fun h : ℝ ↦ ∫ s : ℝ, (Icc (min a ((z + h) / μ)) (max a ((z + h) / μ))).indicator
        ρ s) (𝓝 0) (𝓝 0) := by
    rw [tendsto_iff_seq_tendsto]
    intro u hu
    rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖ρ s‖)
      (fun n ↦ (hρ_int.indicator measurableSet_Icc).aestronglyMeasurable) hρ_int.norm
      (fun n ↦ ae_of_all _ fun s ↦ norm_indicator_le_norm_self ρ s) ?_
    have hne_ae : ∀ᵐ s : ℝ, s ≠ a := by rw [ae_iff]; simp
    refine hne_ae.mono fun s hs ↦ ?_
    have hbu : Tendsto (fun n ↦ (z + u n) / μ) atTop (𝓝 a) := by
      simpa [a] using (tendsto_const_nhds.add hu).div_const μ
    have hdist_pos : 0 < |s - a| := abs_pos.2 (sub_ne_zero.2 hs)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hbu.eventually (Metric.ball_mem_nhds a hdist_pos)] with n hn
    change dist ((z + u n) / μ) a < |s - a| at hn
    rw [Real.dist_eq] at hn
    have hnot : s ∉ Icc (min a ((z + u n) / μ)) (max a ((z + u n) / μ)) := by
      rintro ⟨h1, h2⟩
      obtain ⟨hn1, hn2⟩ := abs_lt.1 hn
      rcases lt_or_gt_of_ne hs with hsa | hsa
      · rw [abs_of_neg (sub_neg.2 hsa)] at hn1 hn2
        rcases min_choice a ((z + u n) / μ) with hm | hm <;> linarith
      · rw [abs_of_pos (sub_pos.2 hsa)] at hn1 hn2
        rcases max_choice a ((z + u n) / μ) with hm | hm <;> linarith
    rw [indicator_of_notMem hnot]
  filter_upwards [hrem_tendsto.eventually (Iio_mem_nhds hc)] with h hh_c
  set b := (z + h) / μ
  have hint1 := integrable_max_sub_mul_density hρ_nonneg hρ_int hρ_mom μ (z + h)
  have hint2 := integrable_max_sub_mul_density hρ_nonneg hρ_int hρ_mom μ z
  have hint_ind : Integrable ((Iic a).indicator ρ) := hρ_int.indicator measurableSet_Iic
  let δf : ℝ → ℝ := fun s ↦
    (max (z + h - μ * s) 0 - max (z - μ * s) 0 - h * (Iic a).indicator (fun _ ↦ (1 : ℝ)) s) * ρ s
  have hδf_eq : ∀ s, δf s = max (z + h - μ * s) 0 * ρ s - max (z - μ * s) 0 * ρ s -
      h * (Iic a).indicator ρ s := fun s ↦ by
    simp only [δf]; by_cases hs : s ∈ Iic a <;> simp [hs] <;> ring
  have hint_δ : Integrable δf :=
    ((hint1.sub hint2).sub (hint_ind.const_mul h)).congr (ae_of_all _ fun s ↦ (hδf_eq s).symm)
  have hdiff_eq : chenMangasarianSmooth ρ μ (z + h) - chenMangasarianSmooth ρ μ z -
      h * ∫ s in Iic a, ρ s = ∫ s : ℝ, δf s := by
    have h1 : ∫ s : ℝ, δf s =
        ∫ s : ℝ, ((max (z + h - μ * s) 0 * ρ s - max (z - μ * s) 0 * ρ s) -
          h * (Iic a).indicator ρ s) := integral_congr_ae (ae_of_all _ hδf_eq)
    have hsub1 := integral_sub hint1 hint2
    have hsub2 := integral_sub (hint1.sub hint2) (hint_ind.const_mul h)
    simp only [Pi.sub_apply] at hsub1 hsub2
    rw [h1, hsub2, hsub1, integral_const_mul, integral_indicator measurableSet_Iic]; rfl
  rw [smul_eq_mul, hdiff_eq, Real.norm_eq_abs, Real.norm_eq_abs]
  set J := Icc (min a b) (max a b)
  have hint_dom : Integrable (fun s : ℝ ↦ |h| * J.indicator ρ s) :=
    (hρ_int.indicator measurableSet_Icc).const_mul |h|
  have hnorm_le : |∫ s : ℝ, δf s| ≤ ∫ s : ℝ, |h| * J.indicator ρ s := by
    refine abs_integral_le_integral_abs.trans (integral_mono hint_δ.norm hint_dom fun s ↦ ?_)
    have hpt := mul_le_mul_of_nonneg_right (abs_max_diff_sub_indicator_le hμ z h s) (hρ_nonneg s)
    simp only [δf, abs_mul, abs_of_nonneg (hρ_nonneg s)]
    refine hpt.trans_eq ?_
    change |h| * J.indicator (fun _ ↦ (1 : ℝ)) s * ρ s = |h| * J.indicator ρ s
    by_cases hs : s ∈ J <;> simp [hs]
  rw [integral_const_mul] at hnorm_le
  exact hnorm_le.trans ((mul_comm |h| _).trans_le
    (mul_le_mul_of_nonneg_right (le_of_lt hh_c) (abs_nonneg h)))

/-- For every `μ > 0`, `chenMangasarianSmooth ρ μ` is continuously differentiable (`ContDiff ℝ 1`).
-/
theorem contDiff_one_chenMangasarianSmooth {ρ : ℝ → ℝ}
    (hρ_nonneg : ∀ s, 0 ≤ ρ s) (hρ_int : Integrable ρ) (hρ_mom : Integrable (fun s ↦ |s| * ρ s))
    {μ : ℝ} (hμ : 0 < μ) : ContDiff ℝ 1 (chenMangasarianSmooth ρ μ) := by
  have hd := hasDerivAt_chenMangasarianSmooth hρ_nonneg hρ_int hρ_mom hμ
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z ↦ (hd z).differentiableAt, ?_⟩
  rw [show deriv (chenMangasarianSmooth ρ μ) = fun z ↦ ∫ s in Iic (z / μ), ρ s from
    funext fun z ↦ (hd z).deriv, continuous_iff_seqContinuous]
  intro u z₀ hu; simp_rw [← integral_indicator measurableSet_Iic]
  refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖ρ s‖)
    (fun _ ↦ (hρ_int.indicator measurableSet_Iic).aestronglyMeasurable) hρ_int.norm
    (fun _ ↦ ae_of_all _ fun s ↦ norm_indicator_le_norm_self ρ s) ?_
  have hne_ae : ∀ᵐ s : ℝ, s ≠ z₀ / μ := by rw [ae_iff]; simp
  refine hne_ae.mono fun s hs ↦ ?_
  have hlim : Tendsto (fun n ↦ u n / μ) atTop (𝓝 (z₀ / μ)) := hu.div_const μ
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · rw [indicator_of_mem hlt.le]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim.eventually (Ioi_mem_nhds hlt)] with n hn; rw [indicator_of_mem hn.le]
  · rw [indicator_of_notMem (not_le.2 hgt)]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim.eventually (Iio_mem_nhds hgt)] with n hn
    rw [indicator_of_notMem (not_le.2 hn)]

private lemma gradient_real_eq_deriv (f : ℝ → ℝ) (z : ℝ) : gradient f z = deriv f z := by
  have h := DFunLike.congr_fun (toDual_gradient (𝕜 := ℝ) (F := ℝ) (f := f) (x := z)) 1
  rw [InnerProductSpace.toDual_apply_apply, fderiv_apply_one_eq_deriv] at h; simpa using h

private lemma tendsto_div_atTop_of_pos {z μ : ℕ → ℝ} {z₀ : ℝ} (hz₀ : 0 < z₀)
    (hz : Tendsto z atTop (𝓝 z₀)) (hp : ∀ k, 0 < μ k) (hm : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun k ↦ z k / μ k) atTop atTop := by
  rw [Filter.tendsto_atTop]; intro B
  have hB1 : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  filter_upwards [hz.eventually (Ici_mem_nhds (half_lt_self hz₀)),
    hm.eventually (Iic_mem_nhds (div_pos (half_pos hz₀) hB1))] with k hzk hμk
  rw [le_div_iff₀ (hp k)]
  have hprod : max B 1 * μ k ≤ z₀ / 2 :=
    (mul_le_mul_of_nonneg_left hμk hB1.le).trans_eq (mul_div_cancel₀ (z₀ / 2) hB1.ne')
  exact (mul_le_mul_of_nonneg_right (le_max_left B 1) (hp k).le).trans (hprod.trans hzk)

/-- At any `z₀ > 0`, the gradient outer limit of `chenMangasarianSmooth ρ` equals `{1}`. -/
theorem gradOuterLimit_chenMangasarianSmooth_of_pos {ρ : ℝ → ℝ}
    (hρ_nonneg : ∀ s, 0 ≤ ρ s) (hρ_int : Integrable ρ) (hρ_one : ∫ s, ρ s = 1)
    (hρ_mom : Integrable (fun s ↦ |s| * ρ s)) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    gradOuterLimit (chenMangasarianSmooth ρ) z₀ = {1} := by
  have hlim_all : ∀ {z μ : ℕ → ℝ}, Tendsto z atTop (𝓝 z₀) → (∀ k, 0 < μ k) →
      Tendsto μ atTop (𝓝 0) →
      Tendsto (fun k ↦ gradient (chenMangasarianSmooth ρ (μ k)) (z k)) atTop (𝓝 1) := by
    intro z μ hz hp hm
    have hdiv := tendsto_div_atTop_of_pos hz₀ hz hp hm
    have hform : (fun k ↦ gradient (chenMangasarianSmooth ρ (μ k)) (z k)) =
        fun k ↦ ∫ s, (Iic (z k / μ k)).indicator ρ s := funext fun k ↦ by
      rw [gradient_real_eq_deriv,
        (hasDerivAt_chenMangasarianSmooth hρ_nonneg hρ_int hρ_mom (hp k) (z k)).deriv,
        integral_indicator measurableSet_Iic]
    rw [hform, ← hρ_one]
    refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖ρ s‖)
      (fun _ ↦ (hρ_int.indicator measurableSet_Iic).aestronglyMeasurable) hρ_int.norm
      (fun _ ↦ ae_of_all _ fun s ↦ norm_indicator_le_norm_self ρ s) (ae_of_all _ fun s ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hdiv.eventually (Filter.mem_atTop s)] with k hk; rw [indicator_of_mem hk]
  ext ξ; rw [mem_gradOuterLimit_iff, mem_singleton_iff]
  refine ⟨fun ⟨z, μ, hz, hp, hm, hg⟩ ↦ tendsto_nhds_unique hg (hlim_all hz hp hm), ?_⟩
  rintro rfl
  exact ⟨fun _ ↦ z₀, fun k : ℕ ↦ 1 / ((k : ℝ) + 1), tendsto_const_nhds, fun k ↦ by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat,
    hlim_all tendsto_const_nhds (fun k ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- At any `z₀ < 0`, the gradient outer limit of `chenMangasarianSmooth ρ` equals `{0}`. -/
theorem gradOuterLimit_chenMangasarianSmooth_of_neg {ρ : ℝ → ℝ}
    (hρ_nonneg : ∀ s, 0 ≤ ρ s) (hρ_int : Integrable ρ) (hρ_mom : Integrable (fun s ↦ |s| * ρ s))
    {z₀ : ℝ} (hz₀ : z₀ < 0) : gradOuterLimit (chenMangasarianSmooth ρ) z₀ = {0} := by
  have hlim_all : ∀ {z μ : ℕ → ℝ}, Tendsto z atTop (𝓝 z₀) → (∀ k, 0 < μ k) →
      Tendsto μ atTop (𝓝 0) →
      Tendsto (fun k ↦ gradient (chenMangasarianSmooth ρ (μ k)) (z k)) atTop (𝓝 0) := by
    intro z μ hz hp hm
    have hdiv := tendsto_div_atTop_of_pos (neg_pos.2 hz₀) hz.neg hp hm
    have hform : (fun k ↦ gradient (chenMangasarianSmooth ρ (μ k)) (z k)) =
        fun k ↦ ∫ s, (Iic (z k / μ k)).indicator ρ s := funext fun k ↦ by
      rw [gradient_real_eq_deriv,
        (hasDerivAt_chenMangasarianSmooth hρ_nonneg hρ_int hρ_mom (hp k) (z k)).deriv,
        integral_indicator measurableSet_Iic]
    rw [hform, show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖ρ s‖)
      (fun _ ↦ (hρ_int.indicator measurableSet_Iic).aestronglyMeasurable) hρ_int.norm
      (fun _ ↦ ae_of_all _ fun s ↦ norm_indicator_le_norm_self ρ s) (ae_of_all _ fun s ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hdiv.eventually (Filter.mem_atTop (-s + 1))] with k hk
    have hnot : s ∉ Iic (z k / μ k) := by rw [mem_Iic, not_le]; rw [neg_div] at hk; linarith
    rw [indicator_of_notMem hnot]
  ext ξ; rw [mem_gradOuterLimit_iff, mem_singleton_iff]
  refine ⟨fun ⟨z, μ, hz, hp, hm, hg⟩ ↦ tendsto_nhds_unique hg (hlim_all hz hp hm), ?_⟩
  rintro rfl
  exact ⟨fun _ ↦ z₀, fun k : ℕ ↦ 1 / ((k : ℝ) + 1), tendsto_const_nhds, fun k ↦ by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat,
    hlim_all tendsto_const_nhds (fun k ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- At `0`, the gradient outer limit of `chenMangasarianSmooth ρ` is contained in `[0, 1]`. -/
theorem gradOuterLimit_chenMangasarianSmooth_zero_subset {ρ : ℝ → ℝ}
    (hρ_nonneg : ∀ s, 0 ≤ ρ s) (hρ_int : Integrable ρ) (hρ_one : ∫ s, ρ s = 1)
    (hρ_mom : Integrable (fun s ↦ |s| * ρ s)) :
    gradOuterLimit (chenMangasarianSmooth ρ) 0 ⊆ Icc (0 : ℝ) 1 := by
  rintro ξ ⟨z, μ, _, hp, _, hg⟩
  refine isClosed_Icc.mem_of_tendsto hg (Eventually.of_forall fun k ↦ ?_)
  rw [gradient_real_eq_deriv,
    (hasDerivAt_chenMangasarianSmooth hρ_nonneg hρ_int hρ_mom (hp k) (z k)).deriv,
    ← integral_indicator measurableSet_Iic]
  refine ⟨integral_nonneg fun s ↦ indicator_nonneg (fun _ _ ↦ hρ_nonneg _) s, ?_⟩
  rw [← hρ_one]
  exact integral_mono (hρ_int.indicator measurableSet_Iic) hρ_int fun s ↦
    indicator_le_self' (fun _ _ ↦ hρ_nonneg _) s

/-- Global gradient consistency of Chen–Mangasarian smoothing of `z ↦ max z 0` on `ℝ`. -/
theorem isGradientConsistentOn_chenMangasarianSmooth {ρ : ℝ → ℝ}
    (hρ_nonneg : ∀ s, 0 ≤ ρ s) (hρ_symm : ∀ s, ρ (-s) = ρ s)
    (hρ_int : Integrable ρ) (hρ_one : ∫ s, ρ s = 1) (hρ_mom : Integrable (fun s ↦ |s| * ρ s)) :
    IsGradientConsistentOn Set.univ (fun z : ℝ ↦ max z 0) (chenMangasarianSmooth ρ) := by
  have hc1 := fun {μ : ℝ} (hμ : 0 < μ) ↦
    (contDiff_one_chenMangasarianSmooth hρ_nonneg hρ_int hρ_mom hμ).contDiffOn
      (s := Set.univ)
  refine ⟨isOpen_univ, (continuous_id.max continuous_const).continuousOn, ?_, fun z₀ _ ↦ ?_⟩
  · refine isSmoothApproxFamilyOn_of_seq (fun _ hμ ↦ hc1 hμ) fun z₀ _ z μ hz hp hm ↦ ?_
    have hdiff : Tendsto (fun k ↦ chenMangasarianSmooth ρ (μ k) (z k) - max (z k) 0) atTop (𝓝 0) :=
      squeeze_zero
        (fun k ↦ sub_max_nonneg_chenMangasarianSmooth hρ_nonneg hρ_symm hρ_int hρ_one hρ_mom
          (μ k) (z k))
        (fun k ↦ chenMangasarianSmooth_sub_max_le hρ_nonneg hρ_int hρ_one hρ_mom (z k) (hp k))
        (by simpa using hm.const_mul (∫ s, |s| * ρ s))
    have hmax : Tendsto (fun k ↦ max (z k) 0) atTop (𝓝 (max z₀ 0)) :=
      ((continuous_id.max (continuous_const (y := (0 : ℝ)))).tendsto z₀).comp hz
    simpa [sub_add_cancel] using hdiff.add hmax
  · rcases lt_trichotomy z₀ 0 with hneg | rfl | hpos
    · rw [isGradientConsistentAt_iff,
        gradOuterLimit_chenMangasarianSmooth_of_neg hρ_nonneg hρ_int hρ_mom hneg]
      refine ⟨singleton_nonempty 0, singleton_subset_iff.2 ?_⟩
      rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff,
        BoxProjection.clarkeSubdiff_max_zero_of_neg hneg]; simp
    · rw [isGradientConsistentAt_iff]
      refine ⟨⟨∫ s in Iic 0, ρ s, fun _ ↦ 0, fun k : ℕ ↦ 1 / ((k : ℝ) + 1),
        tendsto_const_nhds, fun k ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩,
        (gradOuterLimit_chenMangasarianSmooth_zero_subset
          hρ_nonneg hρ_int hρ_one hρ_mom).trans fun ξ hξ ↦ ?_⟩
      · have hconst : (fun k : ℕ ↦ gradient (chenMangasarianSmooth ρ (1 / ((k : ℝ) + 1))) 0) =
            fun _ ↦ ∫ s in Iic 0, ρ s := funext fun k ↦ by
          rw [gradient_real_eq_deriv, (hasDerivAt_chenMangasarianSmooth hρ_nonneg
            hρ_int hρ_mom (by positivity : 0 < 1 / ((k : ℝ) + 1)) 0).deriv, zero_div]
        rw [hconst]; exact tendsto_const_nhds
      · rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff,
          BoxProjection.clarkeSubdiff_max_zero_zero]; simpa using hξ
    · rw [isGradientConsistentAt_iff,
        gradOuterLimit_chenMangasarianSmooth_of_pos hρ_nonneg hρ_int hρ_one hρ_mom hpos]
      refine ⟨singleton_nonempty 1, singleton_subset_iff.2 ?_⟩
      rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff,
        BoxProjection.clarkeSubdiff_max_zero_of_pos hpos]; simp

/-- Concrete instance of global gradient consistency for
`chenMangasarianSmooth (TauCeti.Probability.laplacePDFReal 0 1)`. -/
theorem isGradientConsistentOn_chenMangasarianSmooth_laplaceDensity :
    IsGradientConsistentOn Set.univ (fun z : ℝ ↦ max z 0)
      (chenMangasarianSmooth (TauCeti.Probability.laplacePDFReal 0 1)) := by
  have hmom : Integrable (fun s : ℝ ↦ |s| * TauCeti.Probability.laplacePDFReal 0 1 s) := by
    have h1 := (TauCeti.Probability.integrable_laplaceMeasure_iff 0 1).1
      (TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := 1) 0 1)
    exact h1.congr (ae_of_all _ fun s ↦ by simp [mul_comm])
  exact isGradientConsistentOn_chenMangasarianSmooth
    (TauCeti.Probability.laplacePDFReal_nonneg 0 1)
    (fun s ↦ by simp)
    (TauCeti.Probability.integrable_laplacePDFReal 0)
    (TauCeti.Probability.integral_laplacePDFReal zero_lt_one 0) hmom

end ChenMangasarian

/-! ### 6. Moreau Envelope and Value-Function Smoothing -/

section MoreauSmoothing

/-- Real Moreau envelope smoothing family of `φ : E → ℝ`. -/
@[expose] noncomputable def realMoreauSmooth {E : Type*} [NormedAddCommGroup E]
    (φ : E → ℝ) (μ : ℝ) (z : E) : ℝ :=
  TauCeti.moreauEnvelope (fun u ↦ (φ u : EReal)) (Real.toNNReal μ) z

/-- Pointwise evaluation of `realMoreauSmooth φ μ z`. -/
theorem realMoreauSmooth_apply {E : Type*} [NormedAddCommGroup E] (φ : E → ℝ) (μ : ℝ) (z : E) :
    realMoreauSmooth φ μ z = TauCeti.moreauEnvelope (fun u ↦ (φ u : EReal)) (Real.toNNReal μ) z :=
  rfl

/-- Upper Moreau-type smoothing family `-e_μ(-v)` for a concave function `v : E → ℝ`. -/
@[expose] noncomputable def concaveMoreauSmooth {E : Type*} [NormedAddCommGroup E]
    (v : E → ℝ) (μ : ℝ) (x : E) : ℝ := -realMoreauSmooth (-v) μ x

section ExtendedRealMoreau

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fréchet gradient of `TauCeti.moreauEnvelope φ (Real.toNNReal μ)` for a proper, lower
semicontinuous, convex functional `φ : E → EReal` and `μ > 0`. -/
theorem hasGradientAt_moreauEnvelope_ereal [CompleteSpace E] {φ : E → EReal}
    (hprop : TauCeti.IsProper φ) (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {μ : ℝ} (hμ : 0 < μ) (z : E) :
    HasGradientAt (TauCeti.moreauEnvelope φ (Real.toNNReal μ))
      (μ⁻¹ • (z - TauCeti.proximalMap φ (Real.toNNReal μ) z)) z := by
  have h := TauCeti.hasGradientAt_moreauEnvelope hprop hconv hlsc (Real.toNNReal_pos.2 hμ) z
  rwa [Real.coe_toNNReal μ hμ.le] at h

/-- Explicit gradient formula for `TauCeti.moreauEnvelope φ (Real.toNNReal μ)` when `φ : E → EReal`
is proper, lower semicontinuous, and convex with `μ > 0`. -/
theorem gradient_moreauEnvelope_ereal [CompleteSpace E] {φ : E → EReal}
    (hprop : TauCeti.IsProper φ) (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {μ : ℝ} (hμ : 0 < μ) (z : E) :
    gradient (TauCeti.moreauEnvelope φ (Real.toNNReal μ)) z =
      μ⁻¹ • (z - TauCeti.proximalMap φ (Real.toNNReal μ) z) :=
  (hasGradientAt_moreauEnvelope_ereal hprop hconv hlsc hμ z).gradient

/-- `(Real.toNNReal μ⁻¹)`-Lipschitz continuity of the gradient of
`TauCeti.moreauEnvelope φ (Real.toNNReal μ)` for proper lsc convex `φ : E → EReal` and `μ > 0`. -/
theorem lipschitzWith_gradient_moreauEnvelope_ereal [CompleteSpace E] {φ : E → EReal}
    (hprop : TauCeti.IsProper φ) (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {μ : ℝ} (hμ : 0 < μ) :
    LipschitzWith (Real.toNNReal μ⁻¹)
      (gradient (TauCeti.moreauEnvelope φ (Real.toNNReal μ))) := by
  have hlip :=
    TauCeti.lipschitzWith_gradient_moreauEnvelope hprop hconv hlsc (Real.toNNReal_pos.2 hμ)
  rwa [← Real.toNNReal_inv] at hlip

/-- For every proper, lower semicontinuous, convex `φ : E → EReal` and `μ > 0`,
`TauCeti.moreauEnvelope φ (Real.toNNReal μ)` is `C¹` (`ContDiff ℝ 1`). -/
theorem contDiff_one_moreauEnvelope_ereal [CompleteSpace E] {φ : E → EReal}
    (hprop : TauCeti.IsProper φ) (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ 1 (TauCeti.moreauEnvelope φ (Real.toNNReal μ)) := by
  rw [← contDiffOn_univ]
  exact (contDiffOn_one_of_hasGradientAt isOpen_univ
    (fun z _ ↦ hasGradientAt_moreauEnvelope_ereal hprop hconv hlsc hμ z) <|
    ((lipschitzWith_gradient_moreauEnvelope_ereal hprop hconv hlsc hμ).continuous.congr fun z ↦
      gradient_moreauEnvelope_ereal hprop hconv hlsc hμ z).continuousOn).1

/-- For proper lsc convex `φ : E → EReal`, `μ > 0`, and `φ z ≠ ⊤`,
`0 ≤ (φ z).toReal - TauCeti.moreauEnvelope φ (Real.toNNReal μ) z`. -/
theorem sub_moreauEnvelope_ereal_nonneg [CompleteSpace E] {φ : E → EReal}
    (hprop : TauCeti.IsProper φ) (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {z : E} (hz : φ z ≠ ⊤) {μ : ℝ} (hμ : 0 < μ) :
    0 ≤ (φ z).toReal - TauCeti.moreauEnvelope φ (Real.toNNReal μ) z := by
  have hle :=
    TauCeti.moreauEnvelope_le_toReal_add_div hprop hconv hlsc (Real.toNNReal_pos.2 hμ) z hz
  rw [sub_self, norm_zero, sq, zero_mul, zero_div, add_zero] at hle
  linarith

private lemma mem_subdifferential_of_mem_clarkeGradSubdiff {φ : E → EReal}
    (hprop : TauCeti.IsProper φ) (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2})
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩ_dom : Ω ⊆ interior {z | φ z ≠ ⊤})
    (hcont_Ω : ContinuousOn (fun z ↦ (φ z).toReal) Ω) {z₀ : E} (hz₀ : z₀ ∈ Ω)
    {L : ℝ} (hlip : VariationalAnalysis.IsLocallyLipschitzWithAt L (fun z ↦ (φ z).toReal) z₀)
    {v : E} (hv : v ∈ VariationalAnalysis.clarkeGradSubdiff (fun z ↦ (φ z).toReal) z₀) :
    v ∈ TauCeti.subdifferential (innerₗ E) φ z₀ := by
  have hconv_dom : ConvexOn ℝ {z | φ z ≠ ⊤} (fun z ↦ (φ z).toReal) :=
    TauCeti.convexOn_toReal hconv hprop.ne_bot
  have hz₀_top : φ z₀ ≠ ⊤ := interior_subset (hΩ_dom hz₀)
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hprop.ne_bot
    hz₀_top).2 fun u hu_top ↦ ?_
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hΩ z₀ hz₀
  let t₀ : ℝ := min 1 (r / (2 * (‖u - z₀‖ + 1)))
  have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (div_pos hr_pos (by positivity))
  have ht₀_le_one : t₀ ≤ 1 := min_le_left _ _
  have ht₀_ball : z₀ + t₀ • (u - z₀) ∈ Metric.ball z₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht₀_pos.le]
    have ht₀_le : t₀ ≤ r / (2 * (‖u - z₀‖ + 1)) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right ht₀_le (norm_nonneg (u - z₀))
    have hlt : r / (2 * (‖u - z₀‖ + 1)) * ‖u - z₀‖ < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (u - z₀)]
    exact hmul.trans_lt hlt
  have hconv_ball : ConvexOn ℝ (Metric.ball z₀ r) (fun z ↦ (φ z).toReal) :=
    hconv_dom.subset (hr_sub.trans (hΩ_dom.trans interior_subset)) (convex_ball z₀ r)
  have hsec := toReal_clarkeDirDeriv_le_secant_of_convexOn_open isOpen_ball (mem_ball_self hr_pos)
    hlip hconv_ball (hcont_Ω.mono hr_sub) ht₀_pos ht₀_ball
  have hcl_le : ⟪v, u - z₀⟫_ℝ ≤
      (VariationalAnalysis.clarkeDirDeriv (fun z ↦ (φ z).toReal) z₀ (u - z₀)).toReal := by
    rw [← EReal.coe_le_coe_iff, hlip.coe_toReal_clarkeDirDeriv]
    exact hv (u - z₀)
  have hcomb : z₀ + t₀ • (u - z₀) = (1 - t₀) • z₀ + t₀ • u := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hcvx := hconv_dom.2 hz₀_top hu_top (sub_nonneg.2 ht₀_le_one) ht₀_pos.le
    (sub_add_cancel 1 t₀)
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcvx
  have hsec_le : ((φ (z₀ + t₀ • (u - z₀))).toReal - (φ z₀).toReal) / t₀ ≤
      (φ u).toReal - (φ z₀).toReal := by
    rw [div_le_iff₀ ht₀_pos]; linarith
  rw [innerₗ_apply_apply, real_inner_comm]; linarith

/-- Local Lipschitz Moreau approximation bound on an open subset `Ω ⊆ interior {z | φ z ≠ ⊤}`:
`(φ z).toReal - TauCeti.moreauEnvelope φ (Real.toNNReal μ) z ≤ (L ^ 2 / 2) * μ` for all `z ∈ Ω`
and `μ > 0`. -/
theorem sub_moreauEnvelope_ereal_le [CompleteSpace E] {φ : E → EReal}
    (hprop : TauCeti.IsProper φ) (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩ_dom : Ω ⊆ interior {z | φ z ≠ ⊤}) {L : ℝ} (hL_nn : 0 ≤ L)
    (hL : ∀ x ∈ Ω, ∀ y ∈ Ω, |(φ x).toReal - (φ y).toReal| ≤ L * ‖x - y‖)
    {z : E} (hz : z ∈ Ω) {μ : ℝ} (hμ : 0 < μ) :
    (φ z).toReal - TauCeti.moreauEnvelope φ (Real.toNNReal μ) z ≤ (L ^ 2 / 2) * μ := by
  have hlip_at : VariationalAnalysis.IsLocallyLipschitzWithAt L (fun w ↦ (φ w).toReal) z :=
    ⟨hL_nn, Ω, hΩ.mem_nhds hz, hL⟩
  obtain ⟨g, hg⟩ := hlip_at.nonempty_clarkeGradSubdiff
  have hg_norm : ‖g‖ ≤ L := hlip_at.norm_le_of_mem_clarkeGradSubdiff hg
  have hcont_Ω : ContinuousOn (fun w ↦ (φ w).toReal) Ω := by
    rw [Metric.continuousOn_iff]
    intro w hw ε hε
    refine ⟨ε / (L + 1), by positivity, fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hdist
    have h1 : L * ‖y - w‖ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hdist.le hL_nn
    have h2 : L * (ε / (L + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [hL_nn]
    exact (hL y hy w hw).trans_lt (h1.trans_lt h2)
  have hg_sub := mem_subdifferential_of_mem_clarkeGradSubdiff hprop hconv hΩ hΩ_dom hcont_Ω hz
    hlip_at hg
  set τ : ℝ≥0 := Real.toNNReal μ
  have hτ : 0 < τ := Real.toNNReal_pos.2 hμ
  set p := TauCeti.proximalMap φ τ z
  have hp_top : φ p ≠ ⊤ := TauCeti.apply_proximalMap_ne_top hprop hconv hlsc hτ z
  have hsub_p := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hg_sub hp_top
  rw [innerₗ_apply_apply, real_inner_comm] at hsub_p
  have heq := TauCeti.moreauEnvelope_eq_toReal_add_div hprop hconv hlsc hτ z
  rw [Real.coe_toNNReal μ hμ.le] at heq
  have hcs : -L * ‖z - p‖ ≤ ⟪g, p - z⟫_ℝ := by
    have h1 : -⟪g, p - z⟫_ℝ ≤ ‖g‖ * ‖z - p‖ := by
      rw [show p - z = -(z - p) by abel, inner_neg_right, neg_neg]
      exact real_inner_le_norm g (z - p)
    linarith [mul_le_mul_of_nonneg_right hg_norm (norm_nonneg (z - p))]
  have hsq : 0 ≤ (‖z - p‖ - L * μ) ^ 2 / (2 * μ) := by positivity
  have hid : (‖z - p‖ - L * μ) ^ 2 / (2 * μ) =
      ‖z - p‖ ^ 2 / (2 * μ) - L * ‖z - p‖ + (L ^ 2 / 2) * μ := by field_simp [hμ.ne']; ring
  linarith

/-- Uniform convergence of `TauCeti.moreauEnvelope φ (Real.toNNReal μ)` to `(φ ·).toReal` on an
open subset `Ω ⊆ interior {z | φ z ≠ ⊤}` on which `(φ ·).toReal` is `L`-Lipschitz. -/
theorem tendstoUniformlyOn_moreauEnvelope_ereal [CompleteSpace E] {φ : E → EReal}
    (hprop : TauCeti.IsProper φ) (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩ_dom : Ω ⊆ interior {z | φ z ≠ ⊤}) {L : ℝ} (hL_nn : 0 ≤ L)
    (hL : ∀ x ∈ Ω, ∀ y ∈ Ω, |(φ x).toReal - (φ y).toReal| ≤ L * ‖x - y‖) :
    ∀ ε > 0, ∃ δ > 0, ∀ μ ∈ Ioo 0 δ, ∀ z ∈ Ω,
      |TauCeti.moreauEnvelope φ (Real.toNNReal μ) z - (φ z).toReal| < ε := by
  intro ε hε
  refine ⟨ε / (L ^ 2 / 2 + 1), by positivity, fun μ hμ z hz ↦ ?_⟩
  have hlow := sub_moreauEnvelope_ereal_nonneg hprop hconv hlsc (interior_subset (hΩ_dom hz)) hμ.1
  have hupp := sub_moreauEnvelope_ereal_le hprop hconv hlsc hΩ hΩ_dom hL_nn hL hz hμ.1
  rw [abs_sub_comm, abs_of_nonneg hlow]
  by_cases hL0 : L ^ 2 / 2 = 0
  · rw [hL0, zero_mul] at hupp
    exact hupp.trans_lt hε
  · have h1 : (L ^ 2 / 2) * μ < (L ^ 2 / 2) * (ε / (L ^ 2 / 2 + 1)) :=
      mul_lt_mul_of_pos_left hμ.2 (lt_of_le_of_ne (by positivity) (Ne.symm hL0))
    have h2 : (L ^ 2 / 2) * (ε / (L ^ 2 / 2 + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg L]
    exact hupp.trans_lt (h1.trans_le h2)

/-- Domain-level gradient consistency of `TauCeti.moreauEnvelope φ (Real.toNNReal μ)` on any open
subset `Ω ⊆ interior {z | φ z ≠ ⊤}` for a proper, lower semicontinuous, convex functional
`φ : E → EReal`. -/
theorem isGradientConsistentOn_moreauEnvelope_ereal [FiniteDimensional ℝ E] {φ : E → EReal}
    (hprop : TauCeti.IsProper φ) (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩ_dom : Ω ⊆ interior {z | φ z ≠ ⊤}) :
    IsGradientConsistentOn Ω (fun z ↦ (φ z).toReal)
      (fun μ z ↦ TauCeti.moreauEnvelope φ (Real.toNNReal μ) z) := by
  let φ₀ : E → ℝ := fun z ↦ (φ z).toReal
  have hdom_conv : Convex ℝ {z | φ z ≠ ⊤} := TauCeti.convex_setOf_ne_top hconv
  have hint_conv : Convex ℝ (interior {z | φ z ≠ ⊤}) := hdom_conv.interior
  have hconv_dom : ConvexOn ℝ {z | φ z ≠ ⊤} φ₀ := TauCeti.convexOn_toReal hconv hprop.ne_bot
  have hconv_int : ConvexOn ℝ (interior {z | φ z ≠ ⊤}) φ₀ :=
    hconv_dom.subset interior_subset hint_conv
  have hcont_int : ContinuousOn φ₀ (interior {z | φ z ≠ ⊤}) := by
    simpa [isOpen_interior.interior_eq] using hconv_int.continuousOn_interior
  have hcont_Ω : ContinuousOn φ₀ Ω := hcont_int.mono hΩ_dom
  have hloc_lip : ∀ z₀ ∈ Ω, ∃ L ≥ 0, ∃ r > 0, Metric.ball z₀ r ⊆ Ω ∧
      ∀ x ∈ Metric.ball z₀ r, ∀ y ∈ Metric.ball z₀ r, |φ₀ x - φ₀ y| ≤ L * ‖x - y‖ := by
    intro z₀ hz₀
    have hz₀_int : z₀ ∈ interior {z | φ z ≠ ⊤} := hΩ_dom hz₀
    have hex_cont : ∃ x ∈ interior {z | φ z ≠ ⊤}, ContinuousAt φ₀ x :=
      ⟨z₀, hz₀_int, (hcont_int z₀ hz₀_int).continuousAt (isOpen_interior.mem_nhds hz₀_int)⟩
    have hlipOn : LocallyLipschitzOn (interior {z | φ z ≠ ⊤}) φ₀ :=
      ((hconv_int.continuousOn_tfae isOpen_interior ⟨z₀, hz₀_int⟩).out 3 1).mp hex_cont
    obtain ⟨K₀, U₀, hU₀_nhds, hK₀⟩ := hlipOn hz₀_int
    rw [nhdsWithin_eq_nhds.2 (isOpen_interior.mem_nhds hz₀_int)] at hU₀_nhds
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.mem_nhds_iff.1 (Filter.inter_mem (hΩ.mem_nhds hz₀) hU₀_nhds)
    exact ⟨(K₀ : ℝ), K₀.coe_nonneg, r, hr_pos, fun x hx ↦ (hr_sub hx).1, fun x hx y hy ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using hK₀.dist_le_mul x (hr_sub hx).2 y (hr_sub hy).2⟩
  refine ⟨hΩ, hcont_Ω, ?_, fun z₀ hz₀ ↦ ?_⟩
  · refine isSmoothApproxFamilyOn_of_seq
      (fun μ hμ ↦ (contDiff_one_moreauEnvelope_ereal hprop hconv hlsc hμ).contDiffOn)
      fun z₀ hz₀ z μ hz hp hm ↦ ?_
    obtain ⟨L, hL_nn, r, hr_pos, hr_Ω, hL⟩ := hloc_lip z₀ hz₀
    have hdiff : Tendsto (fun k ↦ φ₀ (z k) - TauCeti.moreauEnvelope φ (Real.toNNReal (μ k)) (z k))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hm.const_mul (L ^ 2 / 2)) ?_ ?_
      · filter_upwards [hz.eventually (ball_mem_nhds z₀ hr_pos)] with k hzk
        exact sub_moreauEnvelope_ereal_nonneg hprop hconv hlsc
          (interior_subset (hΩ_dom (hr_Ω hzk))) (hp k)
      · filter_upwards [hz.eventually (ball_mem_nhds z₀ hr_pos)] with k hzk
        exact sub_moreauEnvelope_ereal_le hprop hconv hlsc isOpen_ball
          (hr_Ω.trans hΩ_dom) hL_nn hL hzk (hp k)
    have hcont_z₀ : ContinuousAt φ₀ z₀ := (hcont_Ω z₀ hz₀).continuousAt (hΩ.mem_nhds hz₀)
    simpa using (hcont_z₀.tendsto.comp hz).sub hdiff
  · rw [isGradientConsistentAt_iff]
    refine ⟨?_, fun ξ ⟨z, μ, hz, hp, hm, hg⟩ ↦ ?_⟩
    · obtain ⟨L, hL_nn, r, hr_pos, _hr_Ω, hL⟩ := hloc_lip z₀ hz₀
      have hlip_at : VariationalAnalysis.IsLocallyLipschitzWithAt L φ₀ z₀ :=
        ⟨hL_nn, Metric.ball z₀ r, ball_mem_nhds z₀ hr_pos, hL⟩
      obtain ⟨v, hv⟩ := hlip_at.nonempty_clarkeGradSubdiff
      have hv_sub := mem_subdifferential_of_mem_clarkeGradSubdiff hprop hconv hΩ hΩ_dom hcont_Ω hz₀
        hlip_at hv
      let μ₀ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
      have hμ₀_pos : ∀ k, 0 < μ₀ k := fun k ↦ by positivity
      have hgk_bd : ∀ k, gradient (TauCeti.moreauEnvelope φ (Real.toNNReal (μ₀ k))) z₀ ∈
          closedBall (0 : E) ‖v‖ := fun k ↦ by
        rw [mem_closedBall, dist_zero_right]
        set τ : ℝ≥0 := Real.toNNReal (μ₀ k)
        have hτ : 0 < τ := Real.toNNReal_pos.2 (hμ₀_pos k)
        set p := TauCeti.proximalMap φ τ z₀
        have hg_eq : gradient (TauCeti.moreauEnvelope φ τ) z₀ = (μ₀ k)⁻¹ • (z₀ - p) :=
          gradient_moreauEnvelope_ereal hprop hconv hlsc (hμ₀_pos k) z₀
        have hg_sub : (μ₀ k)⁻¹ • (z₀ - p) ∈ TauCeti.subdifferential (innerₗ E) φ p := by
          have h := TauCeti.smul_sub_proximalMap_mem_subdifferential hprop hconv hlsc hτ z₀
          rwa [Real.coe_toNNReal (μ₀ k) (hμ₀_pos k).le] at h
        have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ E) hv_sub hg_sub
        simp only [innerₗ_apply_apply] at hmono
        set g := gradient (TauCeti.moreauEnvelope φ τ) z₀
        have hpz : p - z₀ = -(μ₀ k • g) := by
          rw [hg_eq, smul_smul, mul_inv_cancel₀ (hμ₀_pos k).ne', one_smul, neg_sub]
        rw [hpz, inner_neg_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left,
          ← hg_eq, real_inner_self_eq_norm_sq] at hmono
        have hsq_le : ‖g‖ ^ 2 ≤ ⟪g, v⟫_ℝ := by
          nlinarith [hμ₀_pos k]
        by_cases hg0 : ‖g‖ = 0
        · rw [hg0]; exact norm_nonneg v
        · exact le_of_mul_le_mul_left (by
            have h1 := hsq_le.trans (real_inner_le_norm g v)
            simpa [sq] using h1) (lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0))
      obtain ⟨ξ₀, _, ns, hns, hlim⟩ := (isCompact_closedBall (0 : E) ‖v‖).tendsto_subseq hgk_bd
      exact ⟨ξ₀, fun _ ↦ z₀, μ₀ ∘ ns, tendsto_const_nhds, fun j ↦ hμ₀_pos (ns j),
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hns.tendsto_atTop, hlim⟩
    · let pk : ℕ → E := fun k ↦ TauCeti.proximalMap φ (Real.toNNReal (μ k)) (z k)
      have hgk_eq : ∀ k, gradient (TauCeti.moreauEnvelope φ (Real.toNNReal (μ k))) (z k) =
          (μ k)⁻¹ • (z k - pk k) := fun k ↦
        gradient_moreauEnvelope_ereal hprop hconv hlsc (hp k) (z k)
      have hsub_eq : ∀ k, z k - pk k =
          μ k • gradient (TauCeti.moreauEnvelope φ (Real.toNNReal (μ k))) (z k) := fun k ↦ by
        rw [hgk_eq k, smul_smul, mul_inv_cancel₀ (hp k).ne', one_smul]
      have hsub_lim : Tendsto (fun k ↦ z k - pk k) atTop (𝓝 0) := by
        simpa [← hsub_eq] using hm.smul hg
      have hpk_lim : Tendsto pk atTop (𝓝 z₀) := by simpa using hz.sub hsub_lim
      refine mem_clarkeGradSubdiff_of_local_subgradient (hΩ.mem_nhds hz₀) fun u hu ↦ ?_
      have hcont_z₀ : ContinuousAt φ₀ z₀ := (hcont_Ω z₀ hz₀).continuousAt (hΩ.mem_nhds hz₀)
      have hφ_lim : Tendsto (fun k ↦ φ₀ (pk k) +
          ⟪gradient (TauCeti.moreauEnvelope φ (Real.toNNReal (μ k))) (z k), u - pk k⟫_ℝ)
          atTop (𝓝 (φ₀ z₀ + ⟪ξ, u - z₀⟫_ℝ)) :=
        (hcont_z₀.tendsto.comp hpk_lim).add (hg.inner (tendsto_const_nhds.sub hpk_lim))
      refine le_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ ?_)
      have hgk_sub : gradient (TauCeti.moreauEnvelope φ (Real.toNNReal (μ k))) (z k) ∈
          TauCeti.subdifferential (innerₗ E) φ (pk k) := by
        rw [hgk_eq k]
        have h := TauCeti.smul_sub_proximalMap_mem_subdifferential hprop hconv hlsc
          (Real.toNNReal_pos.2 (hp k)) (z k)
        rwa [Real.coe_toNNReal (μ k) (hp k).le] at h
      have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hgk_sub
        (interior_subset (hΩ_dom hu))
      rwa [innerₗ_apply_apply, real_inner_comm] at hle

end ExtendedRealMoreau

section RealMoreau

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma isProper_coe_real (φ : E → ℝ) : TauCeti.IsProper (fun u ↦ (φ u : EReal)) :=
  TauCeti.isProper_coe φ

omit [FiniteDimensional ℝ E] in
private lemma convex_epigraph_coe_of_convexOn {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    Convex ℝ {p : E × ℝ | ((φ p.1 : ℝ) : EReal) ≤ p.2} := by
  have h := convexOn_iff_convex_epigraph.1 hφ
  convert h using 2 with p
  simp [EReal.coe_le_coe_iff]

private lemma lowerSemicontinuous_coe_of_convexOn {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    LowerSemicontinuous (fun u ↦ (φ u : EReal)) :=
  (continuous_coe_real_ereal.comp hφ.locallyLipschitz.continuous).lowerSemicontinuous

/-- Fréchet gradient of `realMoreauSmooth φ μ` for convex `φ : E → ℝ` and `μ > 0`. -/
theorem hasGradientAt_realMoreauSmooth {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {μ : ℝ} (hμ : 0 < μ) (z : E) :
    HasGradientAt (realMoreauSmooth φ μ)
      (μ⁻¹ • (z - TauCeti.proximalMap (fun u ↦ (φ u : EReal)) (Real.toNNReal μ) z)) z :=
  hasGradientAt_moreauEnvelope_ereal (isProper_coe_real φ) (convex_epigraph_coe_of_convexOn hφ)
    (lowerSemicontinuous_coe_of_convexOn hφ) hμ z

/-- Explicit gradient formula for `realMoreauSmooth φ μ` when `φ` is convex and `μ > 0`. -/
theorem gradient_realMoreauSmooth {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {μ : ℝ} (hμ : 0 < μ) (z : E) : gradient (realMoreauSmooth φ μ) z =
      μ⁻¹ • (z - TauCeti.proximalMap (fun u ↦ (φ u : EReal)) (Real.toNNReal μ) z) :=
  (hasGradientAt_realMoreauSmooth hφ hμ z).gradient

/-- `(Real.toNNReal μ⁻¹)`-Lipschitz continuity of `gradient (realMoreauSmooth φ μ)` for `μ > 0`. -/
theorem lipschitzWith_gradient_realMoreauSmooth {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {μ : ℝ} (hμ : 0 < μ) : LipschitzWith (Real.toNNReal μ⁻¹) (gradient (realMoreauSmooth φ μ)) :=
  lipschitzWith_gradient_moreauEnvelope_ereal (isProper_coe_real φ)
    (convex_epigraph_coe_of_convexOn hφ) (lowerSemicontinuous_coe_of_convexOn hφ) hμ

/-- For every convex `φ : E → ℝ` and `μ > 0`, `realMoreauSmooth φ μ` is `C¹` (`ContDiff ℝ 1`). -/
theorem contDiff_one_realMoreauSmooth {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {μ : ℝ} (hμ : 0 < μ) : ContDiff ℝ 1 (realMoreauSmooth φ μ) :=
  contDiff_one_moreauEnvelope_ereal (isProper_coe_real φ) (convex_epigraph_coe_of_convexOn hφ)
    (lowerSemicontinuous_coe_of_convexOn hφ) hμ

/-- For convex `φ : E → ℝ` and `μ > 0`, `0 ≤ φ z - realMoreauSmooth φ μ z` at every `z : E`. -/
theorem sub_realMoreauSmooth_nonneg {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (z : E) {μ : ℝ} (hμ : 0 < μ) : 0 ≤ φ z - realMoreauSmooth φ μ z :=
  sub_moreauEnvelope_ereal_nonneg (isProper_coe_real φ) (convex_epigraph_coe_of_convexOn hφ)
    (lowerSemicontinuous_coe_of_convexOn hφ) (EReal.coe_ne_top (φ z)) hμ

/-- Local Lipschitz Moreau approximation bound on an open subset `Ω ⊆ E`:
`φ z - realMoreauSmooth φ μ z ≤ (L ^ 2 / 2) * μ` for all `z ∈ Ω` and `μ > 0`. -/
theorem sub_realMoreauSmooth_le {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {Ω : Set E} (hΩ : IsOpen Ω) {L : ℝ} (hL_nn : 0 ≤ L)
    (hL : ∀ x ∈ Ω, ∀ y ∈ Ω, |φ x - φ y| ≤ L * ‖x - y‖)
    {z : E} (hz : z ∈ Ω) {μ : ℝ} (hμ : 0 < μ) :
    φ z - realMoreauSmooth φ μ z ≤ (L ^ 2 / 2) * μ :=
  sub_moreauEnvelope_ereal_le (isProper_coe_real φ) (convex_epigraph_coe_of_convexOn hφ)
    (lowerSemicontinuous_coe_of_convexOn hφ) hΩ
    (fun x _ ↦ by simp [EReal.coe_ne_top]) hL_nn
    (fun x hx y hy ↦ by simpa using hL x hx y hy) hz hμ

/-- Global gradient consistency of `realMoreauSmooth φ` for convex `φ : E → ℝ`. -/
theorem isGradientConsistentOn_realMoreauSmooth {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    IsGradientConsistentOn Set.univ φ (realMoreauSmooth φ) :=
  isGradientConsistentOn_moreauEnvelope_ereal (isProper_coe_real φ)
    (convex_epigraph_coe_of_convexOn hφ) (lowerSemicontinuous_coe_of_convexOn hφ)
    isOpen_univ (fun x _ ↦ by simp [EReal.coe_ne_top])

/-- Convex value-function Moreau smoothing for `bilevelValueFun Y g` (`smoothing_bilevel.tex`,
lines 713–717). -/
theorem convexOn_and_isGradientConsistentOn_valueFun_realMoreauSmooth
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : Set F} (hY : Convex ℝ Y) {g : WithLp 2 (E × F) → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (hatt : ∀ x : E, (bilevelArgminSet Y g x).Nonempty) :
    ConvexOn ℝ Set.univ (bilevelValueFun Y g) ∧
      IsGradientConsistentOn Set.univ (bilevelValueFun Y g)
        (realMoreauSmooth (bilevelValueFun Y g)) := by
  have hv_eq : ∀ x : E, ∃ y ∈ Y, bilevelValueFun Y g x = g (WithLp.toLp 2 (x, y)) ∧
      BddBelow ((fun y' ↦ g (WithLp.toLp 2 (x, y'))) '' Y) := fun x ↦ by
    obtain ⟨y, hy⟩ := hatt x
    exact ⟨y, bilevelArgminSet_subset Y g x hy, bilevelValueFun_eq_of_mem_bilevelArgminSet hy,
      bddBelow_image_of_nonempty_bilevelArgminSet ⟨y, hy⟩⟩
  have hconv : ConvexOn ℝ Set.univ (bilevelValueFun Y g) := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
    obtain ⟨y₁, hy₁, hv₁, _⟩ := hv_eq x₁; obtain ⟨y₂, hy₂, hv₂, _⟩ := hv_eq x₂
    obtain ⟨_, _, _, hbdd⟩ := hv_eq (a • x₁ + b • x₂)
    have hle_inf : bilevelValueFun Y g (a • x₁ + b • x₂) ≤
        g (WithLp.toLp 2 (a • x₁ + b • x₂, a • y₁ + b • y₂)) :=
      bilevelValueFun_le_of_mem hbdd (hY hy₁ hy₂ ha hb hab)
    have hg_le := hg.2 (mem_univ (WithLp.toLp 2 (x₁, y₁)))
      (mem_univ (WithLp.toLp 2 (x₂, y₂))) ha hb hab
    simp only [smul_eq_mul] at hg_le
    have htoLp : WithLp.toLp 2 (a • x₁ + b • x₂, a • y₁ + b • y₂) =
        a • WithLp.toLp 2 (x₁, y₁) + b • WithLp.toLp 2 (x₂, y₂) := rfl
    rw [htoLp] at hle_inf; rw [← hv₁, ← hv₂] at hg_le; exact hle_inf.trans hg_le
  exact ⟨hconv, isGradientConsistentOn_realMoreauSmooth hconv⟩

/-- Global gradient consistency of `concaveMoreauSmooth v` (`-e_μ(-v)`) for concave `v : E → ℝ`. -/
theorem isGradientConsistentOn_concaveMoreauSmooth {v : E → ℝ} (hv : ConcaveOn ℝ Set.univ v) :
    IsGradientConsistentOn Set.univ v (concaveMoreauSmooth v) := by
  have hneg := (isGradientConsistentOn_realMoreauSmooth hv.neg).neg
  rw [neg_neg] at hneg
  exact hneg

/-- Concave-in-`x` value-function Moreau smoothing for `bilevelValueFun Y g`
(`smoothing_bilevel.tex`, lines 719–723). -/
theorem convexOn_neg_and_isGradientConsistentOn_valueFun_concaveMoreauSmooth
    {F : Type*} {Y : Set F} (hY : Y.Nonempty) {g : WithLp 2 (E × F) → ℝ}
    (hconc : ∀ y ∈ Y, ConcaveOn ℝ Set.univ (fun x ↦ g (WithLp.toLp 2 (x, y))))
    (hbdd : ∀ x : E, BddBelow ((fun y ↦ g (WithLp.toLp 2 (x, y))) '' Y)) :
    ConvexOn ℝ Set.univ (-bilevelValueFun Y g) ∧
      IsGradientConsistentOn Set.univ (bilevelValueFun Y g)
        (concaveMoreauSmooth (bilevelValueFun Y g)) := by
  have hv_conc : ConcaveOn ℝ Set.univ (bilevelValueFun Y g) := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
    refine le_bilevelValueFun_of_forall hY fun y hy ↦ ?_
    have hc := (hconc y hy).2 (mem_univ x₁) (mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at hc
    exact (add_le_add (mul_le_mul_of_nonneg_left (bilevelValueFun_le_of_mem (hbdd x₁) hy) ha)
      (mul_le_mul_of_nonneg_left (bilevelValueFun_le_of_mem (hbdd x₂) hy) hb)).trans hc
  exact ⟨hv_conc.neg, isGradientConsistentOn_concaveMoreauSmooth hv_conc⟩

end RealMoreau

end MoreauSmoothing

end Papers.arxiv_2401_17852
