module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Malaguti, Elisa Sovrano, "Wavefronts
   for a degenerate reaction-diffusion system with application to bacterial growth models",
   arXiv:2407.10218 (v1), https://arxiv.org/abs/2407.10218, DOI:
   https://doi.org/10.1016/j.jde.2025.113593. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10218.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Preliminary Properties of Bacterial-Growth Wavefronts and Semi-Wavefronts

Qualitative properties, first integral `D η β β' + c (β - 1) + η' + c η = 0`, converse
characterization on `(-∞, 0]`, and `C²` regularity of `β` on the positivity region under standard
Lean axioms for wavefronts and negative-half-line semi-wavefronts of the degenerate
bacterial-growth system (`arXiv:2407.10218v1`).

## Main declarations

* `Papers.«arxiv-2407.10218».thresholdLeftFilter`: left-approach filter to the positivity
  threshold `τ ∈ ℝ≥0∞` (`atTop` when `τ = ⊤`, `𝓝[<] t` when `τ = t`).
* `Papers.«arxiv-2407.10218».semiWavefront_Iio_props` and `semiWavefront_Iic_props`: qualitative
  bounds, strict monotonicity, and left asymptotic derivative limits for negative-half-line
  semi-wavefronts.
* `Papers.«arxiv-2407.10218».semiWavefront_first_integral_Iio`,
  `semiWavefront_first_integral_Iic`, `wavefront_first_integral`,
  `semiWavefront_of_first_integral_Iic`: first integral `D η β β' + c (β - 1) + η' + c η = 0`
  and its converse characterization on `(-∞, 0]`.
* `Papers.«arxiv-2407.10218».semiWavefront_contDiffOn_two`,
  `semiWavefront_contDiffOn_two_Iic`, `wavefront_contDiffOn_two`: `C²` regularity of `β` on the
  positivity region.
* `Papers.«arxiv-2407.10218».lemma1_wavefront`: global wavefront qualitative properties, integral
  speed identity `c = ∫_{-∞}^τ η β > 0`, and boundary flux limits.
* `Papers.«arxiv-2407.10218».wavefront_speed_pos`: strict positivity `0 < c` for every global
  wavefront.

## Source correspondence

* `MS_2024_final.tex` (`arXiv:2407.10218v1`, Section 2):
  `lem-1`, `r:semi-w`, `lemma-2` (`eq-bis`), and `r:betaC2`.
-/

public section

namespace Papers.arxiv_2407_10218

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

section ThresholdFilter

/-- Left-approach filter to the positivity threshold `τ : ℝ≥0∞`: `atTop` when `τ = ⊤` and
`𝓝[<] (t : ℝ)` when `τ = (t : ℝ≥0)`. -/
def thresholdLeftFilter (τ : ℝ≥0∞) : Filter ℝ :=
  match τ with
  | ⊤ => atTop
  | (t : ℝ≥0) => 𝓝[<] (t : ℝ)

theorem thresholdLeftFilter_def (τ : ℝ≥0∞) :
    thresholdLeftFilter τ =
      match τ with
      | ⊤ => atTop
      | (t : ℝ≥0) => 𝓝[<] (t : ℝ) := by
  rfl

@[simp]
theorem thresholdLeftFilter_top : thresholdLeftFilter (⊤ : ℝ≥0∞) = atTop := by
  rfl

@[simp]
theorem thresholdLeftFilter_coe (t : ℝ≥0) :
    thresholdLeftFilter (t : ℝ≥0∞) = 𝓝[<] (t : ℝ) := by
  rfl

/-- The left-approach filter `thresholdLeftFilter τ` is nontrivial for every `τ : ℝ≥0∞`. -/
theorem thresholdLeftFilter_neBot (τ : ℝ≥0∞) : (thresholdLeftFilter τ).NeBot := by
  rcases eq_or_ne τ ⊤ with rfl | hne
  · simp only [thresholdLeftFilter_top]; infer_instance
  · lift τ to ℝ≥0 using hne; simp only [thresholdLeftFilter_coe]; infer_instance

end ThresholdFilter

section PrivateEngines

private theorem nutrientODE_Iio_deriv {c a : ℝ} {η β : ℝ → ℝ}
    (hode : IsNutrientODE c (Iio a) η β) :
    ContDiffOn ℝ 2 η (Iio a) ∧
      ∀ ξ < a, deriv (deriv η) ξ + c * deriv η ξ = η ξ * β ξ := by
  rw [isNutrientODE_iff] at hode
  refine ⟨hode.1, fun ξ hξ ↦ ?_⟩
  have h1 := hode.2 ξ hξ
  have heq : derivWithin η (Iio a) =ᶠ[𝓝 ξ] deriv η := by
    filter_upwards [isOpen_Iio.mem_nhds hξ] with s hs
    exact derivWithin_of_isOpen isOpen_Iio hs
  rw [derivWithin_of_isOpen isOpen_Iio hξ, derivWithin_of_isOpen isOpen_Iio hξ, heq.deriv_eq] at h1
  linarith

private theorem contDiffOn_one_deriv_Iio {a : ℝ} {η : ℝ → ℝ}
    (hC2 : ContDiffOn ℝ 2 η (Iio a)) : ContDiffOn ℝ 1 (deriv η) (Iio a) :=
  (hC2.derivWithin (uniqueDiffOn_Iio a) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).congr
    fun s hs ↦ (derivWithin_of_isOpen isOpen_Iio hs).symm

private theorem bounds_of_leftBC_Iio {a : ℝ} {η β : ℝ → ℝ}
    (hη_mono : MonotoneOn η (Iio a)) (hβ_anti : AntitoneOn β (Iio a))
    (hbc : HasLeftBC η β) :
    (∀ ξ < a, 0 ≤ η ξ) ∧ (∀ ξ < a, β ξ ≤ 1) := by
  rw [hasLeftBC_iff] at hbc
  refine ⟨fun ξ hξ ↦ le_of_tendsto hbc.1 ?_, fun ξ hξ ↦ ge_of_tendsto hbc.2 ?_⟩
  · filter_upwards [Iic_mem_atBot ξ] with s hs; exact hη_mono (lt_of_le_of_lt hs hξ) hξ hs
  · filter_upwards [Iic_mem_atBot ξ] with s hs; exact hβ_anti (lt_of_le_of_lt hs hξ) hξ hs

private theorem deriv_nonneg_of_monotoneOn_Iio {a : ℝ} {η : ℝ → ℝ}
    (hη_mono : MonotoneOn η (Iio a)) (hη_C2 : ContDiffOn ℝ 2 η (Iio a))
    {ξ : ℝ} (hξ : ξ < a) : 0 ≤ deriv η ξ := by
  have hd := (hη_C2.differentiableOn (by norm_num)).differentiableAt (isOpen_Iio.mem_nhds hξ)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
    (nhdsWithin_mono _ fun _ h ↦ ne_of_lt (mem_Iio.mp h))
  refine ge_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_lt : s < ξ := mem_Iio.mp hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hη_mono (hs_lt.trans hξ) hξ hs_lt.le))
    (sub_nonpos.mpr hs_lt.le)

private theorem deriv_nonpos_of_antitoneOn_Iio {a : ℝ} {β : ℝ → ℝ}
    (hβ_anti : AntitoneOn β (Iio a)) {ξ : ℝ} (hξ : ξ < a)
    (hd : DifferentiableAt ℝ β ξ) : deriv β ξ ≤ 0 := by
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
    (nhdsWithin_mono _ fun _ h ↦ ne_of_lt (mem_Iio.mp h))
  refine le_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_lt : s < ξ := mem_Iio.mp hs
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hβ_anti (hs_lt.trans hξ) hξ hs_lt.le))
    (sub_nonpos.mpr hs_lt.le)

/-- Enclosing a non-zero compactly supported smooth function inside `Ioo A B ⊆ Iio a`. -/
private theorem exists_Ioo_tsupport_subset_Iio {a : ℝ} {ψ : ℝ → ℝ}
    (hsupp : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Iio a) (hne : ∃ ξ, ψ ξ ≠ 0) :
    ∃ A B : ℝ, A < B ∧ B < a ∧ tsupport ψ ⊆ Ioo A B ∧
      ∀ s ∉ Ioo A B, ψ s = 0 ∧ deriv ψ s = 0 := by
  have hsupp_ne : (tsupport ψ).Nonempty := by
    obtain ⟨ξ, hξ⟩ := hne; exact ⟨ξ, subset_tsupport ψ hξ⟩
  obtain ⟨xmin, _, hxmin_le⟩ := hsupp.exists_isMinOn hsupp_ne continuousOn_id
  obtain ⟨xmax, hxmax_mem, hxmax_ge⟩ := hsupp.exists_isMaxOn hsupp_ne continuousOn_id
  have hmin : ∀ s ∈ tsupport ψ, xmin ≤ s := fun s hs ↦ hxmin_le hs
  have hmax : ∀ s ∈ tsupport ψ, s ≤ xmax := fun s hs ↦ hxmax_ge hs
  have hxmax_lt : xmax < a := hsub hxmax_mem
  have hle : xmin ≤ xmax := hmin xmax hxmax_mem
  have hinc : tsupport ψ ⊆ Ioo (xmin - 1) ((xmax + a) / 2) := fun s hs ↦
    ⟨by linarith [hmin s hs], by linarith [hmax s hs]⟩
  refine ⟨xmin - 1, (xmax + a) / 2, by linarith, by linarith, hinc, fun s hs ↦ ?_⟩
  have hs1 : s ∉ tsupport ψ := fun hmem ↦ hs (hinc hmem)
  exact ⟨image_eq_zero_of_notMem_tsupport hs1,
    image_eq_zero_of_notMem_tsupport (fun hmem ↦ hs1 (tsupport_deriv_subset hmem))⟩

/-- Boundary left derivative from continuous extension of the interior derivative on `Iio a`. -/
private theorem hasDerivWithinAt_Iic_of_tendsto_deriv {a L : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Iic a)) (hf_diff : ∀ s < a, DifferentiableAt ℝ f s)
    (hlim : Tendsto (deriv f) (𝓝[<] a) (𝓝 L)) :
    HasDerivWithinAt f L (Iic a) a := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hlim (Metric.ball_mem_nhds L hε))
  have hmem : Ioo (a - δ) a ∈ 𝓝[Iic a \ {a}] a := by
    rw [show Iic a \ {a} = Iio a by ext s; simp [lt_iff_le_and_ne]]
    exact Ioo_mem_nhdsLT (by linarith)
  filter_upwards [hmem] with x hx
  obtain ⟨s, hs, hMVT⟩ := exists_deriv_eq_slope f hx.2 (hf_cont.mono fun t ht ↦ ht.2)
    (fun t ht ↦ (hf_diff t ht.2).differentiableWithinAt)
  have hslope_eq : slope f a x = deriv f s := by
    rw [slope_def_field, hMVT]
    field_simp [sub_ne_zero.mpr hx.2.ne', sub_ne_zero.mpr hx.2.ne]; ring
  rw [hslope_eq]
  exact hball ⟨Metric.mem_ball.mpr (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]; linarith [hx.1, hs.1]), hs.2⟩

private theorem intervalIntegral_eta_mul_beta {c a : ℝ} {η β : ℝ → ℝ}
    (hode : IsNutrientODE c (Iio a) η β) (hβ_cont : ContinuousOn β (Iio a))
    {x y : ℝ} (hx : x < a) (hy : y < a) :
    ∫ s in x..y, η s * β s = (deriv η y + c * η y) - (deriv η x + c * η x) := by
  obtain ⟨hC2, heq⟩ := nutrientODE_Iio_deriv hode
  have hsub : uIcc x y ⊆ Iio a := fun s hs ↦ lt_of_le_of_lt hs.2 (max_lt hx hy)
  have hC1 := contDiffOn_one_deriv_Iio hC2
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ deriv η t + c * η t)
    (fun s hs ↦ ?_) ((hC2.continuousOn.mono hsub).mul (hβ_cont.mono hsub)).intervalIntegrable
  have hs' : s < a := hsub hs
  have hd1 := (hC1.differentiableOn one_ne_zero).differentiableAt (isOpen_Iio.mem_nhds hs')
  have hd0 := (hC2.differentiableOn (by norm_num)).differentiableAt (isOpen_Iio.mem_nhds hs')
  exact (hd1.hasDerivAt.add (hd0.hasDerivAt.const_mul c)).congr_deriv (heq s hs')

private theorem tendsto_deriv_eta_atBot_and_Iic_integral {c a : ℝ} {η β : ℝ → ℝ}
    (hη_mono : MonotoneOn η (Iio a)) (hode : IsNutrientODE c (Iio a) η β)
    (hβ_cont : ContinuousOn β (Iio a)) (hbc : HasLeftBC η β)
    (hβ_nn : ∀ ξ < a, 0 ≤ β ξ) :
    Tendsto (deriv η) atBot (𝓝 0) ∧
      ∀ y < a, IntegrableOn (fun s ↦ η s * β s) (Iic y) ∧
        (∫ s in Iic y, η s * β s) = deriv η y + c * η y := by
  obtain ⟨hC2, _⟩ := nutrientODE_Iio_deriv hode
  have hη_nn : ∀ ξ < a, 0 ≤ η ξ := fun ξ hξ ↦ le_of_tendsto (hasLeftBC_iff.mp hbc).1 (by
    filter_upwards [Iic_mem_atBot ξ] with s hs; exact hη_mono (lt_of_le_of_lt hs hξ) hξ hs)
  let g : ℝ → ℝ := fun ξ ↦ deriv η ξ + c * η ξ
  have hg_mono : MonotoneOn g (Iio a) := fun x hx y hy hxy ↦ by
    have hint := intervalIntegral_eta_mul_beta hode hβ_cont hx hy
    have hnn : 0 ≤ ∫ s in x..y, η s * β s := intervalIntegral.integral_nonneg hxy fun s hs ↦
      mul_nonneg (hη_nn s (lt_of_le_of_lt hs.2 hy)) (hβ_nn s (lt_of_le_of_lt hs.2 hy))
    dsimp [g]; linarith
  have hcη : Tendsto (fun ξ ↦ c * η ξ) atBot (𝓝 0) := by
    simpa [mul_zero] using (hasLeftBC_iff.mp hbc).1.const_mul c
  obtain ⟨ξ₀, hξ₀⟩ := eventually_atBot.mp (hcη (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
  set c₀ : ℝ := min ξ₀ (a - 1)
  let S : Set ℝ := g '' Iic c₀
  have hS_ne : S.Nonempty := ⟨g c₀, c₀, le_rfl, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have h1 : -1 < c * η s := hξ₀ s (hs.trans (min_le_left _ _))
    have h2 : 0 ≤ deriv η s := deriv_nonneg_of_monotoneOn_Iio hη_mono hC2
      (lt_of_le_of_lt (hs.trans (min_le_right _ _)) (by linarith))
    dsimp [g]; linarith
  set L : ℝ := sInf S
  have hg_lim : Tendsto g atBot (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right L hε)
    filter_upwards [Iic_mem_atBot x₀] with x hx
    have hx_mem : x ∈ Iic c₀ := hx.trans hx₀
    have hle1 : L ≤ g x := csInf_le hS_bdd ⟨x, hx_mem, rfl⟩
    have hle2 : g x ≤ g x₀ := hg_mono
      (lt_of_le_of_lt (hx_mem.trans (min_le_right _ _)) (by linarith))
      (lt_of_le_of_lt (hx₀.trans (min_le_right _ _)) (by linarith)) hx
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith
  have hd_lim : Tendsto (deriv η) atBot (𝓝 L) := by
    have hsub : Tendsto (fun ξ ↦ g ξ - c * η ξ) atBot (𝓝 L) := by
      simpa [sub_zero] using hg_lim.sub hcη
    exact hsub.congr fun ξ ↦ by dsimp [g]; ring
  have hL_zero : L = 0 := by
    have hL_nn : 0 ≤ L := ge_of_tendsto hd_lim (by
      filter_upwards [Iio_mem_atBot a] with ξ hξ
      exact deriv_nonneg_of_monotoneOn_Iio hη_mono hC2 hξ)
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne)
    obtain ⟨ξ₂, hξ₂⟩ := eventually_atBot.mp (hd_lim (Ioi_mem_nhds (half_lt_self hL_pos)))
    set b₀ : ℝ := min ξ₂ (a - 1)
    have hb₀_lt : b₀ < a := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    set T : ℝ := 2 * (η b₀ + 1) / L
    have hT_pos : 0 < T := by have := hη_nn b₀ hb₀_lt; positivity
    obtain ⟨ξ₃, hξ₃, hMVT⟩ := exists_deriv_eq_slope η (show b₀ - T < b₀ by linarith)
      (hC2.continuousOn.mono fun s hs ↦ lt_of_le_of_lt hs.2 hb₀_lt)
      (fun s hs ↦ ((hC2.differentiableOn (by norm_num)).differentiableAt
        (isOpen_Iio.mem_nhds (hs.2.trans hb₀_lt))).differentiableWithinAt)
    have hslope : L / 2 < (η b₀ - η (b₀ - T)) / (b₀ - (b₀ - T)) :=
      hMVT ▸ hξ₂ ξ₃ (hξ₃.2.le.trans (min_le_left _ _))
    rw [show b₀ - (b₀ - T) = T by ring, lt_div_iff₀ hT_pos] at hslope
    have hprod : L / 2 * T = η b₀ + 1 := by dsimp [T]; field_simp [hL_pos.ne']
    linarith [hη_nn (b₀ - T) (by linarith)]
  rw [hL_zero] at hd_lim hg_lim
  refine ⟨hd_lim, fun y hy ↦ ?_⟩
  have h_eq : ∀ x ≤ y, ∫ s in x..y, η s * β s = g y - g x := fun x hx ↦
    intervalIntegral_eta_mul_beta hode hβ_cont (lt_of_le_of_lt hx hy) hy
  have hint_lim : Tendsto (fun x ↦ ∫ s in x..y, η s * β s) atBot (𝓝 (g y)) := by
    have hsub : Tendsto (fun x ↦ g y - g x) atBot (𝓝 (g y)) := by
      simpa [sub_zero] using tendsto_const_nhds.sub hg_lim
    refine hsub.congr' ?_
    filter_upwards [Iic_mem_atBot y] with x hx; exact (h_eq x hx).symm
  have hint_on : IntegrableOn (fun s ↦ η s * β s) (Iic y) := by
    refine integrableOn_Iic_of_intervalIntegral_norm_bounded (g y + 1) y (fun x ↦ ?_) tendsto_id ?_
    · have hsub' : Icc x y ⊆ Iio a := fun s hs ↦ hs.2.trans_lt hy
      exact ((hC2.continuousOn.mono hsub').mul
        (hβ_cont.mono hsub')).integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
    · filter_upwards [Iic_mem_atBot y,
        hg_lim (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with x hx hgx
      change (∫ s in x..y, ‖η s * β s‖) ≤ g y + 1
      have hnorm : ∫ s in x..y, ‖η s * β s‖ = ∫ s in x..y, η s * β s :=
        intervalIntegral.integral_congr fun s hs ↦ Real.norm_of_nonneg (mul_nonneg
          (hη_nn s (lt_of_le_of_lt (uIcc_of_le hx ▸ hs).2 hy))
          (hβ_nn s (lt_of_le_of_lt (uIcc_of_le hx ▸ hs).2 hy)))
      rw [hnorm, h_eq x hx]; linarith [mem_Ioi.mp hgx]
  exact ⟨hint_on, tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Iic y hint_on tendsto_id) hint_lim⟩

private theorem eta_pos_and_deriv_pos_Iio {c a : ℝ} (hc : 0 < c) {η β : ℝ → ℝ}
    (hη_nc : NonConstantOn η (Iio a)) (hη_mono : MonotoneOn η (Iio a))
    (hβ_anti : AntitoneOn β (Iio a)) (hode : IsNutrientODE c (Iio a) η β)
    (hβ_cont : ContinuousOn β (Iio a)) (hbc : HasLeftBC η β)
    (hβ_nn : ∀ ξ < a, 0 ≤ β ξ) :
    ∀ ξ < a, 0 < η ξ ∧ 0 < deriv η ξ := by
  obtain ⟨hC2, heq⟩ := nutrientODE_Iio_deriv hode
  obtain ⟨hη_nn, hβ_le⟩ := bounds_of_leftBC_Iio hη_mono hβ_anti hbc
  have hC1 := contDiffOn_one_deriv_Iio hC2
  have hη_pos : ∀ ξ < a, 0 < η ξ := fun ξ hξ ↦ by
    by_contra! hle
    have hη0 : η ξ = 0 := le_antisymm hle (hη_nn ξ hξ)
    have hleft : ∀ s ≤ ξ, η s = 0 := fun s hs ↦
      le_antisymm ((hη_mono (lt_of_le_of_lt hs hξ) hξ hs).trans hη0.le)
        (hη_nn s (lt_of_le_of_lt hs hξ))
    have hdξ : deriv η ξ = 0 := by
      have hd := (hC2.differentiableOn (by norm_num)).differentiableAt (isOpen_Iio.mem_nhds hξ)
      refine tendsto_nhds_unique ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
        (nhdsWithin_mono _ fun _ h ↦ ne_of_lt (mem_Iio.mp h))) (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [slope_def_field, hleft s (mem_Iio.mp hs).le, hη0]
    let E : ℝ → ℝ := fun s ↦ (η s + deriv η s) * Real.exp (-s)
    have hE_deriv : ∀ s < a,
        HasDerivAt E ((η s * (β s - 1) - c * deriv η s) * Real.exp (-s)) s := fun s hs ↦ by
      have hd0 := (hC2.differentiableOn (by norm_num)).differentiableAt (isOpen_Iio.mem_nhds hs)
      have hd1 := (hC1.differentiableOn one_ne_zero).differentiableAt (isOpen_Iio.mem_nhds hs)
      have hde : HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
      refine ((hd0.hasDerivAt.add hd1.hasDerivAt).mul hde).congr_deriv ?_
      have hlin : deriv η s + deriv (deriv η) s - (η s + deriv η s) =
          η s * (β s - 1) - c * deriv η s := by linarith [heq s hs]
      simp only [Pi.add_apply]
      linear_combination Real.exp (-s) * hlin
    have hE_anti : AntitoneOn E (Iio a) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iio a)
        (fun s hs ↦ (hE_deriv s hs).continuousAt.continuousWithinAt) ?_ ?_
      · rw [interior_Iio]
        exact fun s hs ↦ (hE_deriv s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Iio]
        intro s hs
        rw [(hE_deriv s hs).deriv]
        have h2 : η s * (β s - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hη_nn s hs) (sub_nonpos.mpr (hβ_le s hs))
        have h3 : 0 ≤ c * deriv η s :=
          mul_nonneg hc.le (deriv_nonneg_of_monotoneOn_Iio hη_mono hC2 hs)
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos (-s)).le
    have hzero : ∀ s < a, η s = 0 := fun s hs ↦ by
      rcases le_or_gt s ξ with hle' | hgt'
      · exact hleft s hle'
      · have hE_le : E s ≤ E ξ := hE_anti hξ hs hgt'.le
        have hEξ : E ξ = 0 := by simp [E, hη0, hdξ]
        have hsum_nn : 0 ≤ η s + deriv η s :=
          add_nonneg (hη_nn s hs) (deriv_nonneg_of_monotoneOn_Iio hη_mono hC2 hs)
        have hEs0 : E s = 0 :=
          le_antisymm (hEξ ▸ hE_le) (mul_nonneg hsum_nn (Real.exp_pos (-s)).le)
        have hsum0 : η s + deriv η s = 0 :=
          (mul_eq_zero.mp hEs0).resolve_right (Real.exp_pos (-s)).ne'
        linarith [hη_nn s hs, deriv_nonneg_of_monotoneOn_Iio hη_mono hC2 hs]
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := nonConstantOn_iff.mp hη_nc
    exact hne (by rw [hzero x₁ hx₁, hzero x₂ hx₂])
  refine fun ξ hξ ↦ ⟨hη_pos ξ hξ, ?_⟩
  obtain ⟨M, hM⟩ := eventually_atBot.mp ((hasLeftBC_iff.mp hbc).2
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  set m : ℝ := min M (ξ - 1)
  have hm_lt : m < ξ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hm1_le : m - 1 ≤ ξ := by linarith
  have hsub_mξ : uIcc (m - 1) ξ ⊆ Iio a := fun s hs ↦ by
    rw [uIcc_of_le hm1_le] at hs; exact hs.2.trans_lt hξ
  have hcont_exp : ContinuousOn (fun s ↦ η s * β s * Real.exp (c * s)) (uIcc (m - 1) ξ) :=
    ((hC2.continuousOn.mono hsub_mξ).mul (hβ_cont.mono hsub_mξ)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hftc : ∫ s in (m - 1)..ξ, η s * β s * Real.exp (c * s) =
      deriv η ξ * Real.exp (c * ξ) - deriv η (m - 1) * Real.exp (c * (m - 1)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ deriv η t * Real.exp (c * t)) (fun s hs ↦ ?_) hcont_exp.intervalIntegrable
    have hs_lt : s < a := hsub_mξ hs
    have hd1 := (hC1.differentiableOn one_ne_zero).differentiableAt (isOpen_Iio.mem_nhds hs_lt)
    have hde : HasDerivAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * s)) s := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (c * s)).comp s ((hasDerivAt_id s).const_mul c)
    refine (hd1.hasDerivAt.mul hde).congr_deriv ?_
    have hode_s := heq s hs_lt
    linear_combination Real.exp (c * s) * hode_s
  have hsub1 : Icc (m - 1) m ⊆ uIcc (m - 1) ξ := by
    rw [uIcc_of_le hm1_le]; exact fun s hs ↦ ⟨hs.1, hs.2.trans hm_lt.le⟩
  have hsub2 : uIcc m ξ ⊆ uIcc (m - 1) ξ := by
    rw [uIcc_of_le hm_lt.le, uIcc_of_le hm1_le]; exact fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := m - 1) (b := m) (c := ξ)
    (hcont_exp.mono (by rw [uIcc_of_le (by linarith : m - 1 ≤ m)]; exact hsub1)).intervalIntegrable
    (hcont_exp.mono hsub2).intervalIntegrable
  have hint1_pos : 0 < ∫ s in (m - 1)..m, η s * β s * Real.exp (c * s) :=
    intervalIntegral.integral_pos (by linarith) (hcont_exp.mono hsub1)
      (fun s hs ↦ mul_nonneg (mul_nonneg (hη_pos s ((hs.2.trans_lt hm_lt).trans hξ)).le
        (hβ_nn s ((hs.2.trans_lt hm_lt).trans hξ))) (Real.exp_pos _).le)
      ⟨m, ⟨by linarith, le_rfl⟩, mul_pos (mul_pos (hη_pos m (hm_lt.trans hξ))
        (by linarith [mem_Ioi.mp (hM m (min_le_left _ _))])) (Real.exp_pos _)⟩
  have hint2_nn : 0 ≤ ∫ s in m..ξ, η s * β s * Real.exp (c * s) :=
    intervalIntegral.integral_nonneg hm_lt.le fun s hs ↦
      mul_nonneg (mul_nonneg (hη_pos s (lt_of_le_of_lt hs.2 hξ)).le
        (hβ_nn s (lt_of_le_of_lt hs.2 hξ))) (Real.exp_pos _).le
  have hleft_nn : 0 ≤ deriv η (m - 1) * Real.exp (c * (m - 1)) :=
    mul_nonneg (deriv_nonneg_of_monotoneOn_Iio hη_mono hC2 (by linarith)) (Real.exp_pos _).le
  exact (mul_pos_iff_of_pos_right (Real.exp_pos (c * ξ))).mp (by linarith)

/-- Core weak-to-classical engine on `Iio a`: derives the first integral `eq-bis`, `β ∈ C²(Iio a)`,
`η β' → 0` at `-∞`, `β < 1`, and `deriv β < 0` on `Iio a`. -/
private theorem weak_to_first_integral_Iio {D c a : ℝ} (hD : 0 < D) (hc : 0 < c) {η β : ℝ → ℝ}
    (hη_nc : NonConstantOn η (Iio a)) (hη_mono : MonotoneOn η (Iio a))
    (hβ_anti : AntitoneOn β (Iio a)) (hode : IsNutrientODE c (Iio a) η β)
    (hweak : IsBacteriaWeak D c (Iio a) η β) (hbc : HasLeftBC η β)
    (hβ_pos : ∀ ξ < a, 0 < β ξ) :
    Tendsto (deriv η) atBot (𝓝 0) ∧
      Tendsto (fun ξ ↦ η ξ * deriv β ξ) atBot (𝓝 0) ∧
      ContDiffOn ℝ 2 β (Iio a) ∧
      (∀ ξ < a, D * η ξ * β ξ * deriv β ξ + c * (β ξ - 1) + deriv η ξ + c * η ξ = 0) ∧
      (∀ ξ < a, 0 < η ξ ∧ 0 < deriv η ξ ∧ 0 < β ξ ∧ β ξ < 1 ∧
        DifferentiableAt ℝ β ξ ∧ deriv β ξ < 0) := by
  obtain ⟨hC2, hode_eq⟩ := nutrientODE_Iio_deriv hode
  obtain ⟨hβ_cont, hβ2_ac, hβ_aediff, hββ'_loc, hweak_int⟩ := isBacteriaWeak_iff.mp hweak
  obtain ⟨_, hβ_le⟩ := bounds_of_leftBC_Iio hη_mono hβ_anti hbc
  have hβ_nn : ∀ ξ < a, 0 ≤ β ξ := fun ξ hξ ↦ (hβ_pos ξ hξ).le
  obtain ⟨hdη_bot, _⟩ := tendsto_deriv_eta_atBot_and_Iic_integral hη_mono hode hβ_cont hbc hβ_nn
  have hη_pos_deriv := eta_pos_and_deriv_pos_Iio hc hη_nc hη_mono hβ_anti hode hβ_cont hbc hβ_nn
  have hC1η := contDiffOn_one_deriv_Iio hC2
  let F : ℝ → ℝ := fun ξ ↦ D * η ξ * β ξ * deriv β ξ + c * β ξ + deriv η ξ + c * η ξ
  have hconst_Ioo : ∀ x < a, ∃ C : ℝ, F =ᵐ[volume.restrict (Ioo x a)] fun _ ↦ C := fun x _ ↦ by
    have hlocF : LocallyIntegrableOn F (Ioo x a) := by
      have hsub : Ioo x a ⊆ Iio a := fun _ h ↦ h.2
      rw [locallyIntegrableOn_iff isOpen_Ioo.isLocallyClosed]
      intro K hK hK_comp
      have hK_Iio : K ⊆ Iio a := hK.trans hsub
      have hcont_Dη : ContinuousOn (fun ξ ↦ D * η ξ) K :=
        (continuousOn_const.mul hC2.continuousOn).mono hK_Iio
      obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont_Dη
      have h1 : IntegrableOn (fun ξ ↦ (D * η ξ) * (β ξ * deriv β ξ)) K :=
        (hββ'_loc.integrableOn_compact_subset hK_Iio hK_comp).bdd_mul
          (hcont_Dη.aestronglyMeasurable hK_comp.measurableSet)
          (by filter_upwards [ae_restrict_mem hK_comp.measurableSet] with s hs; exact hM s hs)
      have h2 : IntegrableOn (fun ξ ↦ c * β ξ + deriv η ξ + c * η ξ) K :=
        ((((continuousOn_const.mul hβ_cont).add hC1η.continuousOn).add
          (continuousOn_const.mul hC2.continuousOn)).mono hK_Iio).integrableOn_compact hK_comp
      exact (h1.add h2).congr_fun (fun ξ _ ↦ by
        change (D * η ξ) * (β ξ * deriv β ξ) + (c * β ξ + deriv η ξ + c * η ξ) = F ξ
        dsimp [F]; ring) hK_comp.measurableSet
    refine hlocF.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero ?_
    intro ψ hψ hsupp_sub
    have hψ_comp : HasCompactSupport ψ :=
      IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport ψ)
        (hsupp_sub.trans Ioo_subset_Icc_self)
    have hw0 := hweak_int ψ hψ hψ_comp
      (by rw [interior_Iio]; exact hsupp_sub.trans fun _ h ↦ h.2)
    by_cases hψ0 : ∀ ξ, ψ ξ = 0
    · have hd0 : ∀ ξ, deriv ψ ξ = 0 := fun ξ ↦ by
        rw [show ψ = fun _ ↦ 0 from funext hψ0]; simp
      simp [hd0]
    · push Not at hψ0
      obtain ⟨A, B, hAB, hB_lt, _, hψ_out⟩ :=
        exists_Ioo_tsupport_subset_Iio hψ_comp (hsupp_sub.trans fun _ h ↦ h.2) hψ0
      have hsub_Iio : uIcc A B ⊆ Iio a := fun s hs ↦ by
        rw [uIcc_of_le hAB.le] at hs; exact hs.2.trans_lt hB_lt
      have hIBP : ∫ s in A..B, (η s * β s) * ψ s =
          -(∫ s in A..B, (deriv η s + c * η s) * deriv ψ s) := by
        have hu : ∀ s ∈ uIcc A B,
            HasDerivAt (fun t ↦ deriv η t + c * η t) (η s * β s) s := fun s hs ↦ by
          have hs' := hsub_Iio hs
          have hd1 := (hC1η.differentiableOn one_ne_zero).differentiableAt
            (isOpen_Iio.mem_nhds hs')
          have hd0 := (hC2.differentiableOn (by norm_num)).differentiableAt
            (isOpen_Iio.mem_nhds hs')
          exact (hd1.hasDerivAt.add (hd0.hasDerivAt.const_mul c)).congr_deriv (hode_eq s hs')
        have hpart := intervalIntegral.integral_deriv_mul_eq_sub hu
          (fun s _ ↦ ((hψ.differentiable (by simp)).differentiableAt).hasDerivAt)
          ((hC2.continuousOn.mono hsub_Iio).mul (hβ_cont.mono hsub_Iio)).intervalIntegrable
          (hψ.continuous_deriv (by simp)).continuousOn.intervalIntegrable
        have hψA : ψ A = 0 := (hψ_out A (fun h ↦ lt_irrefl A h.1)).1
        have hψB : ψ B = 0 := (hψ_out B (fun h ↦ lt_irrefl B h.2)).1
        have hzero : (deriv η B + c * η B) * ψ B - (deriv η A + c * η A) * ψ A = 0 := by
          simp [hψA, hψB]
        have hi1 : IntervalIntegrable (fun s ↦ η s * β s * ψ s) volume A B :=
          (((hC2.continuousOn.mono hsub_Iio).mul (hβ_cont.mono hsub_Iio)).mul
            hψ.continuous.continuousOn).intervalIntegrable
        have hi2 : IntervalIntegrable (fun s ↦ (deriv η s + c * η s) * deriv ψ s) volume A B :=
          (((hC1η.continuousOn.mono hsub_Iio).add
            (continuousOn_const.mul (hC2.continuousOn.mono hsub_Iio))).mul
            (hψ.continuous_deriv (by simp)).continuousOn).intervalIntegrable
        rw [hzero, intervalIntegral.integral_add hi1 hi2] at hpart
        linarith
      have h_int_eq_Iio : ∀ g : ℝ → ℝ, (∀ s ∉ Ioo A B, g s = 0) →
          (∫ s in Iio a, g s) = ∫ s in A..B, g s := fun g hg ↦ by
        rw [intervalIntegral.integral_of_le hAB.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Iio.nullMeasurableSet
          (fun s hs ↦ hs.2.trans hB_lt) (ae_of_all _ fun s hs ↦ hg s hs.2)
      have h_int_eq_univ : ∀ g : ℝ → ℝ, (∀ s ∉ Ioo A B, g s = 0) →
          (∫ s : ℝ, g s) = ∫ s in A..B, g s := fun g hg ↦ by
        rw [intervalIntegral.integral_of_le hAB.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ hg s hs).symm
      have hw_AB : ∫ s in A..B,
          ((D * η s * β s * deriv β s + c * β s) * deriv ψ s - η s * β s * ψ s) = 0 := by
        rw [← h_int_eq_Iio _ (fun s hs ↦ by simp [(hψ_out s hs).1, (hψ_out s hs).2])]; exact hw0
      have hint_term1 : IntervalIntegrable
          (fun s ↦ (D * η s * β s * deriv β s + c * β s) * deriv ψ s) volume A B := by
        have hsub : Icc A B ⊆ Iio a := fun s hs ↦ hs.2.trans_lt hB_lt
        have hcont1 : ContinuousOn (fun s ↦ D * η s * deriv ψ s) (Icc A B) :=
          (continuousOn_const.mul (hC2.continuousOn.mono hsub)).mul
            (hψ.continuous_deriv (by simp)).continuousOn
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont1
        have h1 : IntegrableOn (fun s ↦ (D * η s * deriv ψ s) * (β s * deriv β s)) (Icc A B) :=
          (hββ'_loc.integrableOn_compact_subset hsub isCompact_Icc).bdd_mul
            (hcont1.aestronglyMeasurable measurableSet_Icc)
            (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact hM s hs)
        have h2 : IntegrableOn (fun s ↦ c * β s * deriv ψ s) (Icc A B) :=
          ((continuousOn_const.mul (hβ_cont.mono hsub)).mul
            (hψ.continuous_deriv (by simp)).continuousOn).integrableOn_compact isCompact_Icc
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hAB.le]
        refine (h1.add h2).congr_fun (fun s _ ↦ ?_) measurableSet_Icc
        change (D * η s * deriv ψ s) * (β s * deriv β s) + c * β s * deriv ψ s =
          (D * η s * β s * deriv β s + c * β s) * deriv ψ s
        ring
      have hint_term2 : IntervalIntegrable (fun s ↦ η s * β s * ψ s) volume A B :=
        (((hC2.continuousOn.mono hsub_Iio).mul (hβ_cont.mono hsub_Iio)).mul
          hψ.continuous.continuousOn).intervalIntegrable
      have hint_term3 : IntervalIntegrable
          (fun s ↦ (deriv η s + c * η s) * deriv ψ s) volume A B :=
        (((hC1η.continuousOn.mono hsub_Iio).add
          (continuousOn_const.mul (hC2.continuousOn.mono hsub_Iio))).mul
          (hψ.continuous_deriv (by simp)).continuousOn).intervalIntegrable
      rw [intervalIntegral.integral_sub hint_term1 hint_term2, hIBP] at hw_AB
      rw [h_int_eq_univ _ (fun s hs ↦ by simp [(hψ_out s hs).2])]
      have heq_fn : (fun s ↦ deriv ψ s • F s) =
          fun s ↦ (D * η s * β s * deriv β s + c * β s) * deriv ψ s +
            (deriv η s + c * η s) * deriv ψ s := by
        ext s; simp only [smul_eq_mul, F]; ring
      rw [heq_fn, intervalIntegral.integral_add hint_term1 hint_term3]; linarith
  obtain ⟨C, hC0⟩ := hconst_Ioo (a - 1) (by linarith)
  have hF_ae : F =ᵐ[volume.restrict (Iio a)] fun _ ↦ C := by
    have hcov : Iio a = ⋃ n : ℕ, Ioo (a - (n + 1 : ℝ)) a := by
      ext s; simp only [mem_Iio, mem_iUnion, mem_Ioo]
      exact ⟨fun hs ↦ let ⟨n, hn⟩ := exists_nat_gt (a - s); ⟨n, by linarith, hs⟩,
        fun ⟨_, _, hs⟩ ↦ hs⟩
    change ∀ᵐ s ∂(volume.restrict (Iio a)), F s = C
    rw [hcov, ae_restrict_iUnion_iff]
    intro n
    obtain ⟨Cn, hCn⟩ := hconst_Ioo (a - (n + 1 : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hCn_eq : Cn = C := by
      have hsub : Ioo (a - 1) a ⊆ Ioo (a - (n + 1 : ℝ)) a := fun s hs ↦
        ⟨by linarith [hs.1, Nat.cast_nonneg (α := ℝ) n], hs.2⟩
      have hCn' : F =ᵐ[volume.restrict (Ioo (a - 1) a)] fun _ ↦ Cn :=
        ae_restrict_of_ae_restrict_of_subset hsub hCn
      have hboth : (fun _ : ℝ ↦ Cn) =ᵐ[volume.restrict (Ioo (a - 1) a)] fun _ ↦ C :=
        Filter.EventuallyEq.trans (Filter.EventuallyEq.symm hCn') hC0
      have hne : volume (Ioo (a - 1) a) ≠ 0 := by rw [Real.volume_Ioo]; simp
      have : (ae (volume.restrict (Ioo (a - 1) a))).NeBot :=
        ae_neBot.mpr (by rwa [Ne, Measure.restrict_eq_zero])
      exact hboth.exists.choose_spec
    exact hCn_eq ▸ hCn
  let H : ℝ → ℝ := fun ξ ↦ 2 * (C - c * β ξ - deriv η ξ - c * η ξ) / (D * η ξ)
  have hH_cont : ContinuousOn H (Iio a) := ContinuousOn.div
    (continuousOn_const.mul
      (((continuousOn_const.sub (continuousOn_const.mul hβ_cont)).sub hC1η.continuousOn).sub
        (continuousOn_const.mul hC2.continuousOn)))
    (continuousOn_const.mul hC2.continuousOn)
    (fun s hs ↦ (mul_pos hD (hη_pos_deriv s hs).1).ne')
  have hβ2_ftc : ∀ x < a, ∀ y < a, β y ^ 2 - β x ^ 2 = ∫ s in x..y, H s := fun x hx y hy ↦ by
    have hmax_lt : max x y < a := max_lt hx hy
    have hac : AbsolutelyContinuousOnInterval (fun ξ ↦ β ξ ^ 2) x y :=
      ((locallyACOn_iff.mp hβ2_ac) (min x y) (max x y) min_le_max
        (fun s hs ↦ hs.2.trans_lt hmax_lt)).mono (by rw [uIcc_of_le min_le_max]; rfl)
    have hsub_uIoc : uIoc x y ⊆ Iio a := fun s hs ↦ hs.2.trans_lt hmax_lt
    have hae_diff : ∀ᵐ s, s ∈ uIoc x y → DifferentiableAt ℝ β s := by
      rw [← ae_restrict_iff' measurableSet_uIoc]
      exact ae_restrict_of_ae_restrict_of_subset hsub_uIoc hβ_aediff
    have hae_F : ∀ᵐ s, s ∈ uIoc x y → F s = C := by
      rw [← ae_restrict_iff' measurableSet_uIoc]
      exact ae_restrict_of_ae_restrict_of_subset hsub_uIoc hF_ae
    refine (hac.integral_eq_sub_of_ae_hasDerivAt ?_).symm
    filter_upwards [hae_diff, hae_F] with s hdiff hFs hs
    have hsq : HasDerivAt (fun t ↦ β t ^ 2) (2 * β s * deriv β s) s := by
      convert (hdiff hs).hasDerivAt.pow 2 using 1; ring
    refine hsq.congr_deriv ?_
    have hF_eq : D * η s * β s * deriv β s + c * β s + deriv η s + c * η s = C := hFs hs
    dsimp [H]; rw [eq_div_iff (mul_pos hD (hη_pos_deriv s (hsub_uIoc hs)).1).ne']; linarith
  have hβ_deriv_eq : ∀ ξ < a, HasDerivAt β
      ((C - c * β ξ - deriv η ξ - c * η ξ) / (D * η ξ * β ξ)) ξ := fun ξ hξ ↦ by
    have hβ2_at : HasDerivAt (fun y ↦ β y ^ 2) (H ξ) ξ := by
      have hsub : uIcc (a - 1) ξ ⊆ Iio a := fun s hs ↦ lt_of_le_of_lt hs.2 (max_lt (by linarith) hξ)
      have hint_d : HasDerivAt (fun y ↦ ∫ s in (a - 1)..y, H s) (H ξ) ξ :=
        intervalIntegral.integral_hasDerivAt_right (hH_cont.mono hsub).intervalIntegrable
          (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
            (hH_cont.aestronglyMeasurable measurableSet_Iio) (isOpen_Iio.mem_nhds hξ))
          (hH_cont.continuousAt (isOpen_Iio.mem_nhds hξ))
      have hcongr : (fun y ↦ β y ^ 2) =ᶠ[𝓝 ξ] fun y ↦ β (a - 1) ^ 2 + ∫ s in (a - 1)..y, H s := by
        filter_upwards [isOpen_Iio.mem_nhds hξ] with y hy
        linarith [hβ2_ftc (a - 1) (by linarith) y hy]
      exact (hint_d.const_add (β (a - 1) ^ 2)).congr_of_eventuallyEq hcongr
    have hsqrt := (Real.hasDerivAt_sqrt (sq_pos_of_pos (hβ_pos ξ hξ)).ne').comp ξ hβ2_at
    have hcongr_β : β =ᶠ[𝓝 ξ] fun y ↦ √(β y ^ 2) := by
      filter_upwards [isOpen_Iio.mem_nhds hξ] with y hy
      exact (Real.sqrt_sq (hβ_pos y hy).le).symm
    refine (hsqrt.congr_of_eventuallyEq hcongr_β).congr_deriv ?_
    rw [Real.sqrt_sq (hβ_pos ξ hξ).le]; dsimp [H]
    field_simp [(mul_pos hD (hη_pos_deriv ξ hξ).1).ne', (hβ_pos ξ hξ).ne']
  have hF_all : ∀ ξ < a, F ξ = C := fun ξ hξ ↦ by
    dsimp [F]
    rw [(hβ_deriv_eq ξ hξ).deriv,
      mul_div_cancel₀ _ (mul_pos (mul_pos hD (hη_pos_deriv ξ hξ).1) (hβ_pos ξ hξ)).ne']
    ring
  have hηβ'_lim : Tendsto (fun ξ ↦ η ξ * deriv β ξ) atBot (𝓝 ((C - c) / D)) := by
    have hnum : Tendsto (fun ξ ↦ C - c * β ξ - deriv η ξ - c * η ξ) atBot (𝓝 (C - c)) := by
      have h1 : Tendsto (fun ξ ↦ c * β ξ) atBot (𝓝 c) := by
        simpa [mul_one] using (hasLeftBC_iff.mp hbc).2.const_mul c
      have h2 : Tendsto (fun ξ ↦ c * η ξ) atBot (𝓝 0) := by
        simpa [mul_zero] using (hasLeftBC_iff.mp hbc).1.const_mul c
      simpa using ((tendsto_const_nhds.sub h1).sub hdη_bot).sub h2
    have hden : Tendsto (fun ξ ↦ D * β ξ) atBot (𝓝 D) := by
      simpa [mul_one] using (hasLeftBC_iff.mp hbc).2.const_mul D
    refine (hnum.div hden hD.ne').congr' ?_
    filter_upwards [Iio_mem_atBot a] with ξ hξ
    change (C - c * β ξ - deriv η ξ - c * η ξ) / (D * β ξ) = η ξ * deriv β ξ
    have hFξ := hF_all ξ hξ; dsimp [F] at hFξ
    rw [div_eq_iff (mul_pos hD (hβ_pos ξ hξ)).ne']; linarith
  have hC_eq_c : C = c := by
    have hle_zero : (C - c) / D ≤ 0 := le_of_tendsto hηβ'_lim (by
      filter_upwards [Iio_mem_atBot a] with ξ hξ
      exact mul_nonpos_of_nonneg_of_nonpos (hη_pos_deriv ξ hξ).1.le
        (deriv_nonpos_of_antitoneOn_Iio hβ_anti hξ (hβ_deriv_eq ξ hξ).differentiableAt))
    have hC_le : C ≤ c := by nlinarith [div_mul_cancel₀ (C - c) hD.ne']
    by_contra hne
    set L : ℝ := (c - C) / D
    have hL_pos : 0 < L := div_pos (by linarith [lt_of_le_of_ne hC_le hne]) hD
    have hlim_neg : Tendsto (fun ξ ↦ η ξ * deriv β ξ) atBot (𝓝 (-L)) := by
      rwa [show -L = (C - c) / D by dsimp [L]; ring]
    obtain ⟨ξ₁, hξ₁⟩ := eventually_atBot.mp (hlim_neg (Iio_mem_nhds (show -L < -L / 2 by linarith)))
    obtain ⟨ξ₂, hξ₂⟩ := eventually_atBot.mp
      ((hasLeftBC_iff.mp hbc).1 (Iio_mem_nhds (half_pos hL_pos)))
    set b₀ : ℝ := min (min ξ₁ ξ₂) (a - 1)
    have hb₀_lt : b₀ < a := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    obtain ⟨ξ₃, hξ₃, hMVT⟩ := exists_deriv_eq_slope β (show b₀ - 2 < b₀ by linarith)
      (hβ_cont.mono fun s hs ↦ lt_of_le_of_lt hs.2 hb₀_lt)
      (fun s hs ↦ (hβ_deriv_eq s (hs.2.trans hb₀_lt)).differentiableAt.differentiableWithinAt)
    have h1 : η ξ₃ * deriv β ξ₃ < -L / 2 :=
      mem_Iio.mp (hξ₁ ξ₃ (hξ₃.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))))
    have h2 : η ξ₃ < L / 2 :=
      mem_Iio.mp (hξ₂ ξ₃ (hξ₃.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))))
    have hη3_pos := (hη_pos_deriv ξ₃ (hξ₃.2.trans hb₀_lt)).1
    have hdβ3_lt : deriv β ξ₃ < -1 := by nlinarith
    have hslope : (β b₀ - β (b₀ - 2)) / (b₀ - (b₀ - 2)) < -1 := hMVT ▸ hdβ3_lt
    rw [show b₀ - (b₀ - 2) = (2 : ℝ) by ring, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)] at hslope
    linarith [hβ_pos b₀ hb₀_lt, hβ_le (b₀ - 2) (by linarith)]
  have heq_bis : ∀ ξ < a,
      D * η ξ * β ξ * deriv β ξ + c * (β ξ - 1) + deriv η ξ + c * η ξ = 0 := fun ξ hξ ↦ by
    have h := hF_all ξ hξ; dsimp [F] at h; linarith [hC_eq_c]
  have hdβ_formula : EqOn (derivWithin β (Iio a))
      (fun ξ ↦ (c - c * β ξ - deriv η ξ - c * η ξ) / (D * η ξ * β ξ)) (Iio a) := fun ξ hξ ↦ by
    rw [derivWithin_of_isOpen isOpen_Iio hξ, (hβ_deriv_eq ξ hξ).deriv, hC_eq_c]
  have hβ_C1 : ContDiffOn ℝ 1 β (Iio a) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Iio a)]
    refine ⟨fun ξ hξ ↦ (hβ_deriv_eq ξ hξ).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), contDiffOn_zero.mpr ?_⟩
    exact (ContinuousOn.div
      (((continuousOn_const.sub (continuousOn_const.mul hβ_cont)).sub hC1η.continuousOn).sub
        (continuousOn_const.mul hC2.continuousOn))
      ((continuousOn_const.mul hC2.continuousOn).mul hβ_cont)
      (fun s hs ↦ (mul_pos (mul_pos hD (hη_pos_deriv s hs).1) (hβ_pos s hs)).ne')).congr hdβ_formula
  have hβ_C2 : ContDiffOn ℝ 2 β (Iio a) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Iio a)]
    refine ⟨fun ξ hξ ↦ (hβ_deriv_eq ξ hξ).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), ?_⟩
    have hη_C1 : ContDiffOn ℝ 1 η (Iio a) := hC2.of_le (by norm_num)
    exact (ContDiffOn.div
      (((contDiffOn_const.sub (contDiffOn_const.mul hβ_C1)).sub hC1η).sub
        (contDiffOn_const.mul hη_C1))
      ((contDiffOn_const.mul hη_C1).mul hβ_C1)
      (fun s hs ↦ (mul_pos (mul_pos hD (hη_pos_deriv s hs).1) (hβ_pos s hs)).ne')).congr hdβ_formula
  have hβ_lt_one : ∀ ξ < a, β ξ < 1 := fun ξ hξ ↦
    lt_of_le_of_ne (hβ_le ξ hξ) fun h1 ↦ by
      have hmax : IsLocalMax β ξ := by
        filter_upwards [isOpen_Iio.mem_nhds hξ] with s hs; rw [h1]; exact hβ_le s hs
      have hbis := heq_bis ξ hξ; rw [h1, hmax.deriv_eq_zero] at hbis
      have := hη_pos_deriv ξ hξ; nlinarith
  have hdβ_neg : ∀ ξ < a, deriv β ξ < 0 := fun ξ hξ ↦
    lt_of_le_of_ne (deriv_nonpos_of_antitoneOn_Iio hβ_anti hξ (hβ_deriv_eq ξ hξ).differentiableAt)
      fun hd0 ↦ by
        let Λ : ℝ → ℝ := fun s ↦ D * η s * β s * deriv β s
        have hΛ_max : IsLocalMax Λ ξ := by
          filter_upwards [isOpen_Iio.mem_nhds hξ] with s hs
          rw [show Λ ξ = 0 by simp [Λ, hd0]]
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (mul_nonneg hD.le (hη_pos_deriv s hs).1.le) (hβ_pos s hs).le)
            (deriv_nonpos_of_antitoneOn_Iio hβ_anti hs (hβ_deriv_eq s hs).differentiableAt)
        have hΛ_deriv : HasDerivAt Λ (-η ξ * β ξ) ξ := by
          have hdβ := hβ_deriv_eq ξ hξ
          have hdη1 := (hC1η.differentiableOn one_ne_zero).differentiableAt
            (isOpen_Iio.mem_nhds hξ)
          have hdη0 := (hC2.differentiableOn (by norm_num)).differentiableAt
            (isOpen_Iio.mem_nhds hξ)
          have hrhs := (((hasDerivAt_const ξ (1 : ℝ)).sub hdβ.differentiableAt.hasDerivAt).const_mul
            c |>.sub hdη1.hasDerivAt).sub (hdη0.hasDerivAt.const_mul c)
          have hcongr : Λ =ᶠ[𝓝 ξ] fun s ↦ c * (1 - β s) - deriv η s - c * η s := by
            filter_upwards [isOpen_Iio.mem_nhds hξ] with s hs; dsimp [Λ]; linarith [heq_bis s hs]
          refine (hrhs.congr_of_eventuallyEq hcongr).congr_deriv ?_
          rw [hd0]; linarith [hode_eq ξ hξ]
        have h0 : -η ξ * β ξ = 0 := by rw [← hΛ_deriv.deriv]; exact hΛ_max.deriv_eq_zero
        linarith [mul_pos (hη_pos_deriv ξ hξ).1 (hβ_pos ξ hξ)]
  exact ⟨hdη_bot, by simpa [hC_eq_c] using hηβ'_lim, hβ_C2, heq_bis, fun ξ hξ ↦
    ⟨(hη_pos_deriv ξ hξ).1, (hη_pos_deriv ξ hξ).2, hβ_pos ξ hξ, hβ_lt_one ξ hξ,
      (hβ_deriv_eq ξ hξ).differentiableAt, hdβ_neg ξ hξ⟩⟩

private theorem isNutrientODE_Iio_of_Iic {c a : ℝ} {η β : ℝ → ℝ}
    (hode : IsNutrientODE c (Iic a) η β) : IsNutrientODE c (Iio a) η β := by
  obtain ⟨hη_C2, hode_eq⟩ := isNutrientODE_iff.mp hode
  rw [isNutrientODE_iff]
  refine ⟨hη_C2.mono Iio_subset_Iic_self, fun ξ hξ ↦ ?_⟩
  have hnhds : Iic a ∈ 𝓝 ξ := Filter.mem_of_superset (isOpen_Iio.mem_nhds hξ) Iio_subset_Iic_self
  have heq1 : derivWithin η (Iio a) =ᶠ[𝓝 ξ] derivWithin η (Iic a) := by
    filter_upwards [isOpen_Iio.mem_nhds hξ] with s hs
    rw [derivWithin_of_isOpen isOpen_Iio hs, derivWithin_of_mem_nhds
      (Filter.mem_of_superset (isOpen_Iio.mem_nhds hs) Iio_subset_Iic_self)]
  rw [derivWithin_of_isOpen isOpen_Iio hξ, derivWithin_of_isOpen isOpen_Iio hξ, heq1.deriv_eq]
  have h0 := hode_eq ξ hξ.le
  rwa [derivWithin_of_mem_nhds hnhds, derivWithin_of_mem_nhds hnhds] at h0

private theorem isSemiWavefrontNeg_Iio_of_Iic {D c a : ℝ} {η β : ℝ → ℝ}
    (hsw : IsSemiWavefrontNeg D c (Iic a) η β) :
    IsSemiWavefrontNeg D c (Iio a) η β := by
  obtain ⟨hη_nc, hβ_nc, hη_mono, hβ_anti, hode, hweak, hbc⟩ := isSemiWavefrontNeg_iff.mp hsw
  obtain ⟨hη_C2, _⟩ := isNutrientODE_iff.mp hode
  obtain ⟨hβ_cont, hβ2_ac, hβ_aediff, hββ'_loc, hweak_int⟩ := isBacteriaWeak_iff.mp hweak
  have hnc_restrict : ∀ f : ℝ → ℝ, ContinuousOn f (Iic a) → NonConstantOn f (Iic a) →
      NonConstantOn f (Iio a) := fun f hf hnc ↦ by
    by_contra hconst
    simp only [nonConstantOn_iff, not_exists, not_and, not_not] at hconst
    have hval : ∀ x ∈ Iio a, f x = f (a - 1) := fun x hx ↦
      hconst x hx (a - 1) (mem_Iio.mpr (by linarith))
    have hfa : f a = f (a - 1) := tendsto_nhds_unique
      ((hf a (mem_Iic.mpr le_rfl)).mono_left (nhdsWithin_mono a Iio_subset_Iic_self))
      (tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with x hx; exact (hval x hx).symm))
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := nonConstantOn_iff.mp hnc
    have heq : ∀ x ∈ Iic a, f x = f (a - 1) := fun x hx ↦
      (lt_or_eq_of_le hx).elim (hval x) (fun h ↦ h ▸ hfa)
    exact hne ((heq x₁ hx₁).trans (heq x₂ hx₂).symm)
  have hvol_eq : volume.restrict (Iio a) = volume.restrict (Iic a) :=
    Measure.restrict_congr_set Iio_ae_eq_Iic
  rw [isSemiWavefrontNeg_iff]
  refine ⟨hnc_restrict η hη_C2.continuousOn hη_nc, hnc_restrict β hβ_cont hβ_nc,
    hη_mono.mono Iio_subset_Iic_self, hβ_anti.mono Iio_subset_Iic_self,
    isNutrientODE_Iio_of_Iic hode, ?_, hbc⟩
  rw [isBacteriaWeak_iff]
  refine ⟨hβ_cont.mono Iio_subset_Iic_self, hβ2_ac.mono Iio_subset_Iic_self,
    by rwa [hvol_eq], hββ'_loc.mono_set Iio_subset_Iic_self, fun ψ hψ hsupp hsub ↦ ?_⟩
  rw [hvol_eq]; rw [interior_Iio] at hsub
  exact hweak_int ψ hψ hsupp (by rwa [interior_Iic])

private theorem wavefront_nutrient_core {D c : ℝ} {η β : ℝ → ℝ} (hw : IsWavefront D c η β) :
    (∀ ξ : ℝ, 0 ≤ η ξ ∧ η ξ ≤ 1 ∧ 0 ≤ β ξ ∧ β ξ ≤ 1) ∧
      Tendsto (deriv η) atBot (𝓝 0) ∧
      Tendsto (deriv η) atTop (𝓝 0) ∧
      (∀ y : ℝ, IntegrableOn (fun s ↦ η s * β s) (Iic y) ∧
        (∫ s in Iic y, η s * β s) = deriv η y + c * η y) ∧
      Integrable (fun s ↦ η s * β s) ∧
      (∫ s : ℝ, η s * β s) = c ∧
      0 < c ∧
      (∀ ξ : ℝ, 0 < deriv η ξ ∧ deriv η ξ < c ∧ 0 < η ξ ∧ η ξ < 1) := by
  obtain ⟨hη_nc, _, hη_mono, hβ_anti, hode, hweak, hlbc, hrbc⟩ := isWavefront_iff.mp hw
  obtain ⟨hC2_univ, hode_eq_univ⟩ := isNutrientODE_iff.mp hode
  have hC2 : ContDiff ℝ 2 η := contDiffOn_univ.mp hC2_univ
  have hβ_cont : Continuous β := continuousOn_univ.mp (isBacteriaWeak_iff.mp hweak).1
  have hbounds : ∀ ξ : ℝ, 0 ≤ η ξ ∧ η ξ ≤ 1 ∧ 0 ≤ β ξ ∧ β ξ ≤ 1 := fun ξ ↦
    ⟨le_of_tendsto (hasLeftBC_iff.mp hlbc).1 (by
      filter_upwards [Iic_mem_atBot ξ] with s hs; exact hη_mono hs),
     ge_of_tendsto (hasRightBC_iff.mp hrbc).1 (by
      filter_upwards [Ici_mem_atTop ξ] with s hs; exact hη_mono hs),
     le_of_tendsto (hasRightBC_iff.mp hrbc).2 (by
      filter_upwards [Ici_mem_atTop ξ] with s hs; exact hβ_anti hs),
     ge_of_tendsto (hasLeftBC_iff.mp hlbc).2 (by
      filter_upwards [Iic_mem_atBot ξ] with s hs; exact hβ_anti hs)⟩
  have hode_Iio : ∀ a : ℝ, IsNutrientODE c (Iio a) η β := fun a ↦ by
    rw [isNutrientODE_iff]
    refine ⟨hC2_univ.mono (subset_univ _), fun ξ hξ ↦ ?_⟩
    have h0 := hode_eq_univ ξ (mem_univ ξ); simp only [derivWithin_univ] at h0
    have heq : derivWithin η (Iio a) =ᶠ[𝓝 ξ] deriv η := by
      filter_upwards [isOpen_Iio.mem_nhds hξ] with s hs; exact derivWithin_of_isOpen isOpen_Iio hs
    rw [derivWithin_of_isOpen isOpen_Iio hξ, derivWithin_of_isOpen isOpen_Iio hξ, heq.deriv_eq]
    exact h0
  obtain ⟨hdη_bot, _⟩ := tendsto_deriv_eta_atBot_and_Iic_integral
    (hη_mono.monotoneOn (Iio 0)) (hode_Iio 0) hβ_cont.continuousOn hlbc
    (fun ξ _ ↦ (hbounds ξ).2.2.1)
  have hIic : ∀ y : ℝ, IntegrableOn (fun s ↦ η s * β s) (Iic y) ∧
      (∫ s in Iic y, η s * β s) = deriv η y + c * η y := fun y ↦
    (tendsto_deriv_eta_atBot_and_Iic_integral (hη_mono.monotoneOn (Iio (y + 1))) (hode_Iio (y + 1))
      hβ_cont.continuousOn hlbc (fun ξ _ ↦ (hbounds ξ).2.2.1)).2 y (by linarith)
  let g : ℝ → ℝ := fun y ↦ deriv η y + c * η y
  have hg_mono : Monotone g := fun x y hxy ↦ by
    have := intervalIntegral_eta_mul_beta (hode_Iio (y + 1)) hβ_cont.continuousOn
      (by linarith : x < y + 1) (by linarith : y < y + 1)
    have hnn : 0 ≤ ∫ s in x..y, η s * β s :=
      intervalIntegral.integral_nonneg hxy fun s _ ↦ mul_nonneg (hbounds s).1 (hbounds s).2.2.1
    dsimp [g]; linarith
  have hg_bdd : BddAbove (range g) := by
    refine ⟨1 + max c 0, ?_⟩
    rintro _ ⟨y, rfl⟩
    obtain ⟨ξ, hξ, hMVT⟩ := exists_deriv_eq_slope η (show y < y + 1 by linarith)
      hC2.continuous.continuousOn
      (fun s _ ↦ (hC2.differentiable (by norm_num)).differentiableAt.differentiableWithinAt)
    have hle : g y ≤ g ξ := hg_mono hξ.1.le
    have hd_le : deriv η ξ ≤ 1 := by
      rw [hMVT, show y + 1 - y = (1 : ℝ) by ring, div_one]
      linarith [(hbounds (y + 1)).2.1, (hbounds y).1]
    have hcη_le : c * η ξ ≤ max c 0 :=
      (mul_le_mul_of_nonneg_right (le_max_left c 0) (hbounds ξ).1).trans
        (by simpa [mul_one] using mul_le_mul_of_nonneg_left (hbounds ξ).2.1 (le_max_right c 0))
    dsimp [g] at hle ⊢; linarith
  set L : ℝ := ⨆ y, g y
  have hg_top : Tendsto g atTop (𝓝 L) := tendsto_atTop_ciSup hg_mono hg_bdd
  have hcη_top : Tendsto (fun ξ ↦ c * η ξ) atTop (𝓝 c) := by
    simpa [mul_one] using (hasRightBC_iff.mp hrbc).1.const_mul c
  have hdη_top_L : Tendsto (deriv η) atTop (𝓝 (L - c)) :=
    (hg_top.sub hcη_top).congr fun ξ ↦ by dsimp [g]; ring
  have hL_eq_c : L = c := by
    have hdiff_lim : Tendsto (fun y : ℝ ↦ η (y + 1) - η y) atTop (𝓝 0) := by
      have h1 := (hasRightBC_iff.mp hrbc).1.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
      simpa [sub_self] using h1.sub (hasRightBC_iff.mp hrbc).1
    have h_abs : ∀ ε > 0, |L - c| ≤ ε := fun ε hε ↦ by
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hdη_top_L (Metric.ball_mem_nhds _ (half_pos hε)))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hdiff_lim (Metric.ball_mem_nhds _ (half_pos hε)))
      set y : ℝ := max N₁ N₂
      obtain ⟨ξ, hξ, hMVT⟩ := exists_deriv_eq_slope η (show y < y + 1 by linarith)
        hC2.continuous.continuousOn
        (fun s _ ↦ (hC2.differentiable (by norm_num)).differentiableAt.differentiableWithinAt)
      have h1 : |deriv η ξ - (L - c)| < ε / 2 := by
        have hmem := hN₁ ξ ((le_max_left N₁ N₂).trans hξ.1.le)
        rwa [Metric.mem_ball, Real.dist_eq] at hmem
      have h2 : |η (y + 1) - η y| < ε / 2 := by
        have hmem := hN₂ y (le_max_right N₁ N₂)
        rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
      rw [show y + 1 - y = (1 : ℝ) by ring, div_one] at hMVT; rw [hMVT] at h1
      have hsub := abs_sub_le (L - c) (η (y + 1) - η y) 0
      rw [sub_zero, sub_zero, abs_sub_comm (L - c)] at hsub; linarith
    have h0 : |L - c| = 0 :=
      le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by simpa using h_abs ε hε) (abs_nonneg _)
    linarith [abs_eq_zero.mp h0]
  have hg_le_c : ∀ y : ℝ, deriv η y + c * η y ≤ c := fun y ↦ by
    have h : g y ≤ L := le_ciSup hg_bdd y
    dsimp [g] at h; rwa [hL_eq_c] at h
  rw [hL_eq_c, sub_self] at hdη_top_L; rw [hL_eq_c] at hg_top
  have hg_bot : Tendsto g atBot (𝓝 0) := by
    have hcη_bot : Tendsto (fun ξ ↦ c * η ξ) atBot (𝓝 0) := by
      simpa [mul_zero] using (hasLeftBC_iff.mp hlbc).1.const_mul c
    simpa [g, add_zero] using hdη_bot.add hcη_bot
  have hint_all : Integrable (fun s ↦ η s * β s) := by
    refine integrable_of_intervalIntegral_norm_bounded (c + 1)
      (a := fun n : ℕ ↦ -(n : ℝ)) (b := fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ (hC2.continuous.mul hβ_cont).continuousOn.integrableOn_compact isCompact_Icc
        |>.mono_set Ioc_subset_Icc_self)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop ?_
    filter_upwards [(hg_bot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
      (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with n hn
    have hnorm : ∫ s in (-(n : ℝ))..(n : ℝ), ‖η s * β s‖ =
        ∫ s in (-(n : ℝ))..(n : ℝ), η s * β s :=
      intervalIntegral.integral_congr fun s _ ↦
        Real.norm_of_nonneg (mul_nonneg (hbounds s).1 (hbounds s).2.2.1)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [hnorm, intervalIntegral_eta_mul_beta (hode_Iio ((n : ℝ) + 1)) hβ_cont.continuousOn
      (by linarith) (by linarith)]
    have hle_c : deriv η (n : ℝ) + c * η (n : ℝ) ≤ c := hg_le_c (n : ℝ)
    have hneg_gt : -1 < deriv η (-(n : ℝ)) + c * η (-(n : ℝ)) := mem_Ioi.mp hn
    linarith
  have hint_eq_c : (∫ s : ℝ, η s * β s) = c := by
    have hlim1 := intervalIntegral_tendsto_integral hint_all
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    have hlim2 : Tendsto (fun n : ℕ ↦ g (n : ℝ) - g (-(n : ℝ))) atTop (𝓝 c) := by
      simpa [sub_zero] using (hg_top.comp tendsto_natCast_atTop_atTop).sub
        (hg_bot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    refine tendsto_nhds_unique hlim1 (hlim2.congr fun n ↦ ?_)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact (intervalIntegral_eta_mul_beta (hode_Iio ((n : ℝ) + 1)) hβ_cont.continuousOn
      (by linarith) (by linarith)).symm
  have hc_pos : 0 < c := by
    refine lt_of_le_of_ne (hint_eq_c ▸ integral_nonneg fun s ↦
      mul_nonneg (hbounds s).1 (hbounds s).2.2.1) fun hc0 ↦ ?_
    have hzero_d : ∀ y : ℝ, deriv η y = 0 := fun y ↦ by
      have h1 := deriv_nonneg_of_monotoneOn_Iio (hη_mono.monotoneOn (Iio (y + 1)))
        (hC2_univ.mono (subset_univ _)) (by linarith)
      have h2 := hg_le_c y
      rw [← hc0, zero_mul, add_zero] at h2; linarith
    obtain ⟨x₁, _, x₂, _, hne⟩ := nonConstantOn_iff.mp hη_nc
    exact hne (is_const_of_deriv_eq_zero (hC2.differentiable (by norm_num)) hzero_d x₁ x₂)
  have hη_pos_deriv : ∀ ξ : ℝ, 0 < η ξ ∧ 0 < deriv η ξ := by
    obtain ⟨x₁, _, x₂, _, hne⟩ := nonConstantOn_iff.mp hη_nc
    intro ξ
    set a : ℝ := max (max x₁ x₂) ξ + 1
    have hnc_a : NonConstantOn η (Iio a) := nonConstantOn_iff.mpr
      ⟨x₁, mem_Iio.mpr (by linarith [le_max_left x₁ x₂, le_max_left (max x₁ x₂) ξ]),
       x₂, mem_Iio.mpr (by linarith [le_max_right x₁ x₂, le_max_left (max x₁ x₂) ξ]), hne⟩
    exact eta_pos_and_deriv_pos_Iio hc_pos hnc_a (hη_mono.monotoneOn _) (hβ_anti.antitoneOn _)
      (hode_Iio a) hβ_cont.continuousOn hlbc (fun s _ ↦ (hbounds s).2.2.1) ξ
      (by linarith [le_max_right (max x₁ x₂) ξ])
  exact ⟨hbounds, hdη_bot, hdη_top_L, hIic, hint_all, hint_eq_c, hc_pos, fun ξ ↦
    ⟨(hη_pos_deriv ξ).2, by nlinarith [hg_le_c ξ, (hη_pos_deriv ξ).1], (hη_pos_deriv ξ).1,
     lt_of_le_of_ne (hbounds ξ).2.1 fun h1 ↦ by
       have hmax : IsLocalMax η ξ := Filter.Eventually.of_forall fun s ↦ h1 ▸ (hbounds s).2.1
       linarith [(hη_pos_deriv ξ).2, hmax.deriv_eq_zero]⟩⟩

private theorem isSemiWavefrontNeg_Iio_of_wavefront {D c : ℝ} {η β : ℝ → ℝ}
    (hw : IsWavefront D c η β) (a : ℝ) :
    NonConstantOn η (Iio a) ∧ MonotoneOn η (Iio a) ∧ AntitoneOn β (Iio a) ∧
      IsNutrientODE c (Iio a) η β ∧ IsBacteriaWeak D c (Iio a) η β ∧ HasLeftBC η β := by
  have hcore := wavefront_nutrient_core hw
  obtain ⟨_, _, hη_mono, hβ_anti, hode, hweak, hlbc, _⟩ := isWavefront_iff.mp hw
  obtain ⟨hC2, hode_eq⟩ := isNutrientODE_iff.mp hode
  obtain ⟨hβ_cont, hβ2_ac, hβ_aediff, hββ'_loc, hweak_int⟩ := isBacteriaWeak_iff.mp hweak
  have hnc_η : NonConstantOn η (Iio a) := by
    obtain ⟨ξ₀, hξ₀⟩ := eventually_atBot.mp
      ((hasLeftBC_iff.mp hlbc).1 (Iio_mem_nhds (hcore.2.2.2.2.2.2.2 (a - 1)).2.2.1))
    set x := min ξ₀ (a - 2)
    exact nonConstantOn_iff.mpr ⟨x, mem_Iio.mpr (by linarith [min_le_right ξ₀ (a - 2)]),
      a - 1, mem_Iio.mpr (by linarith), ne_of_lt (hξ₀ x (min_le_left _ _))⟩
  refine ⟨hnc_η, hη_mono.monotoneOn _, hβ_anti.antitoneOn _, ?_, ?_, hlbc⟩
  · rw [isNutrientODE_iff]
    refine ⟨hC2.mono (subset_univ _), fun ξ hξ ↦ ?_⟩
    have h0 := hode_eq ξ (mem_univ ξ); simp only [derivWithin_univ] at h0
    have heq : derivWithin η (Iio a) =ᶠ[𝓝 ξ] deriv η := by
      filter_upwards [isOpen_Iio.mem_nhds hξ] with s hs; exact derivWithin_of_isOpen isOpen_Iio hs
    rw [derivWithin_of_isOpen isOpen_Iio hξ, derivWithin_of_isOpen isOpen_Iio hξ, heq.deriv_eq]
    exact h0
  · rw [isBacteriaWeak_iff]
    refine ⟨hβ_cont.mono (subset_univ _), hβ2_ac.mono (subset_univ _),
      ae_restrict_of_ae (by simpa using hβ_aediff), hββ'_loc.mono_set (subset_univ _),
      fun ψ hψ hsupp hsub ↦ ?_⟩
    rw [interior_Iio] at hsub
    have h0 := hweak_int ψ hψ hsupp (by simp); rw [Measure.restrict_univ] at h0; rw [← h0]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
    have hs' : s ∉ tsupport ψ := fun hmem ↦ hs (hsub hmem)
    simp [image_eq_zero_of_notMem_tsupport hs',
      image_eq_zero_of_notMem_tsupport (fun hmem ↦ hs' (tsupport_deriv_subset hmem))]

end PrivateEngines

section SemiWavefrontProperties

/-- Qualitative properties of a negative-half-line semi-wavefront on `Iio a` (`r:semi-w`). -/
theorem semiWavefront_Iio_props {D c a : ℝ} (hD : 0 < D) (hc : 0 < c) {η β : ℝ → ℝ}
    (hsw : IsSemiWavefrontNeg D c (Iio a) η β) (hβ_pos : ∀ ξ < a, 0 < β ξ) :
    Tendsto (deriv η) atBot (𝓝 0) ∧
      Tendsto (fun ξ ↦ η ξ * deriv β ξ) atBot (𝓝 0) ∧
      ∀ ξ < a, 0 < η ξ ∧ 0 < deriv η ξ ∧ 0 < β ξ ∧ β ξ < 1 ∧
        DifferentiableAt ℝ β ξ ∧ deriv β ξ < 0 := by
  obtain ⟨hη_nc, _, hη_mono, hβ_anti, hode, hweak, hbc⟩ := isSemiWavefrontNeg_iff.mp hsw
  have h := weak_to_first_integral_Iio hD hc hη_nc hη_mono hβ_anti hode hweak hbc hβ_pos
  exact ⟨h.1, h.2.1, h.2.2.2.2⟩

/-- First integral `D η β β' + c (β - 1) + η' + c η = 0` on `Iio a` (`lemma-2`, `eq-bis`). -/
theorem semiWavefront_first_integral_Iio {D c a : ℝ} (hD : 0 < D) (hc : 0 < c) {η β : ℝ → ℝ}
    (hsw : IsSemiWavefrontNeg D c (Iio a) η β) (hβ_pos : ∀ ξ < a, 0 < β ξ) :
    ∀ ξ < a, D * η ξ * β ξ * deriv β ξ + c * (β ξ - 1) + deriv η ξ + c * η ξ = 0 := by
  obtain ⟨hη_nc, _, hη_mono, hβ_anti, hode, hweak, hbc⟩ := isSemiWavefrontNeg_iff.mp hsw
  exact (weak_to_first_integral_Iio hD hc hη_nc hη_mono hβ_anti hode hweak hbc hβ_pos).2.2.2.1

/-- `C²` regularity of `β` on `Iio a` for a negative-half-line semi-wavefront (`r:betaC2`). -/
theorem semiWavefront_contDiffOn_two {D c a : ℝ} (hD : 0 < D) (hc : 0 < c) {η β : ℝ → ℝ}
    (hsw : IsSemiWavefrontNeg D c (Iio a) η β) (hβ_pos : ∀ ξ < a, 0 < β ξ) :
    ContDiffOn ℝ 2 β (Iio a) := by
  obtain ⟨hη_nc, _, hη_mono, hβ_anti, hode, hweak, hbc⟩ := isSemiWavefrontNeg_iff.mp hsw
  exact (weak_to_first_integral_Iio hD hc hη_nc hη_mono hβ_anti hode hweak hbc hβ_pos).2.2.1

/-- Qualitative properties of a negative-half-line semi-wavefront on `Iic a` (`r:semi-w`). -/
theorem semiWavefront_Iic_props {D c a : ℝ} (hD : 0 < D) (hc : 0 < c) {η β : ℝ → ℝ}
    (hsw : IsSemiWavefrontNeg D c (Iic a) η β) (hβ_pos : ∀ ξ ≤ a, 0 < β ξ) :
    Tendsto (deriv η) atBot (𝓝 0) ∧
      Tendsto (fun ξ ↦ η ξ * deriv β ξ) atBot (𝓝 0) ∧
      (∀ ξ < a, 0 < η ξ ∧ 0 < deriv η ξ ∧ 0 < β ξ ∧ β ξ < 1 ∧
        DifferentiableAt ℝ β ξ ∧ deriv β ξ < 0) ∧
      0 < η a ∧ 0 < derivWithin η (Iic a) a ∧ 0 < β a ∧ β a < 1 := by
  have hsw_Iio := isSemiWavefrontNeg_Iio_of_Iic hsw
  have hprops := semiWavefront_Iio_props hD hc hsw_Iio (fun ξ hξ ↦ hβ_pos ξ hξ.le)
  obtain ⟨_, _, hη_mono, hβ_anti, hode, hweak, _⟩ := isSemiWavefrontNeg_iff.mp hsw
  obtain ⟨hC2_Iic, _⟩ := isNutrientODE_iff.mp hode
  obtain ⟨hβ_cont_Iic, _, _, _, _⟩ := isBacteriaWeak_iff.mp hweak
  have hηa_pos : 0 < η a := lt_of_lt_of_le (hprops.2.2 (a - 1) (by linarith)).1
    (hη_mono (mem_Iic.mpr (by linarith)) (mem_Iic.mpr le_rfl) (by linarith))
  have hβa_lt : β a < 1 := lt_of_le_of_lt
    (hβ_anti (mem_Iic.mpr (by linarith)) (mem_Iic.mpr le_rfl) (by linarith))
    (hprops.2.2 (a - 1) (by linarith)).2.2.2.1
  have hdηa_pos : 0 < derivWithin η (Iic a) a := by
    have hd_cont := (hC2_Iic.derivWithin (uniqueDiffOn_Iic a)
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
    have hd_eq : ∀ s < a, derivWithin η (Iic a) s = deriv η s := fun s hs ↦
      derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Iio.mem_nhds hs) Iio_subset_Iic_self)
    obtain ⟨hC2_Iio, hode_eq⟩ := nutrientODE_Iio_deriv (isNutrientODE_Iio_of_Iic hode)
    have hC1_Iio := contDiffOn_one_deriv_Iio hC2_Iio
    let hfun : ℝ → ℝ := fun s ↦ derivWithin η (Iic a) s * Real.exp (c * s)
    have hh_cont : ContinuousOn hfun (Icc (a - 2) a) :=
      (hd_cont.mono Icc_subset_Iic_self).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hh_deriv : ∀ s ∈ Ioo (a - 2) a, HasDerivAt hfun (η s * β s * Real.exp (c * s)) s := by
      intro s hs
      have hd1 := (hC1_Iio.differentiableOn one_ne_zero).differentiableAt (isOpen_Iio.mem_nhds hs.2)
      have hde : HasDerivAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * s)) s := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_exp (c * s)).comp s ((hasDerivAt_id s).const_mul c)
      have hcongr : hfun =ᶠ[𝓝 s] fun t ↦ deriv η t * Real.exp (c * t) := by
        filter_upwards [isOpen_Iio.mem_nhds hs.2] with t ht; simp [hfun, hd_eq t ht]
      refine ((hd1.hasDerivAt.mul hde).congr_of_eventuallyEq hcongr).congr_deriv ?_
      have hode_s := hode_eq s hs.2
      linear_combination Real.exp (c * s) * hode_s
    have hint_cont : ContinuousOn (fun s ↦ η s * β s * Real.exp (c * s)) (Icc (a - 2) a) :=
      ((hC2_Iic.continuousOn.mono Icc_subset_Iic_self).mul
        (hβ_cont_Iic.mono Icc_subset_Iic_self)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : a - 2 ≤ a)
      hh_cont hh_deriv
      (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
          exact hint_cont.integrableOn_compact isCompact_Icc)
    have hint_pos : 0 < ∫ s in (a - 2)..a, η s * β s * Real.exp (c * s) :=
      intervalIntegral.integral_pos (by linarith) hint_cont
        (fun s hs ↦ mul_nonneg (mul_nonneg ((lt_or_eq_of_le hs.2).elim
          (fun h ↦ (hprops.2.2 s h).1.le) (fun h ↦ h ▸ hηa_pos.le)) (hβ_pos s hs.2).le)
          (Real.exp_pos _).le)
        ⟨a, ⟨by linarith, le_rfl⟩, mul_pos (mul_pos hηa_pos (hβ_pos a le_rfl)) (Real.exp_pos _)⟩
    have hleft_pos : 0 < hfun (a - 2) := by
      dsimp [hfun]; rw [hd_eq (a - 2) (by linarith)]
      exact mul_pos (hprops.2.2 (a - 2) (by linarith)).2.1 (Real.exp_pos _)
    dsimp [hfun] at hftc hleft_pos
    exact (mul_pos_iff_of_pos_right (Real.exp_pos (c * a))).mp (by linarith)
  exact ⟨hprops.1, hprops.2.1, hprops.2.2, hηa_pos, hdηa_pos, hβ_pos a le_rfl, hβa_lt⟩

/-- First integral on `Iic a` including the boundary point `a` (`lemma-2`, `eq-bis`). -/
theorem semiWavefront_first_integral_Iic {D c a : ℝ} (hD : 0 < D) (hc : 0 < c) {η β : ℝ → ℝ}
    (hsw : IsSemiWavefrontNeg D c (Iic a) η β) (hβ_pos : ∀ ξ ≤ a, 0 < β ξ) :
    (∀ ξ < a, D * η ξ * β ξ * deriv β ξ + c * (β ξ - 1) + deriv η ξ + c * η ξ = 0) ∧
      D * η a * β a * derivWithin β (Iic a) a + c * (β a - 1) +
        derivWithin η (Iic a) a + c * η a = 0 := by
  have hIio := semiWavefront_first_integral_Iio hD hc (isSemiWavefrontNeg_Iio_of_Iic hsw)
    (fun ξ hξ ↦ hβ_pos ξ hξ.le)
  have hprops := semiWavefront_Iic_props hD hc hsw hβ_pos
  obtain ⟨_, _, _, _, hode, hweak, _⟩ := isSemiWavefrontNeg_iff.mp hsw
  obtain ⟨hC2, _⟩ := isNutrientODE_iff.mp hode
  obtain ⟨hβ_cont, _, _, _, _⟩ := isBacteriaWeak_iff.mp hweak
  let G : ℝ → ℝ := fun s ↦ (c * (1 - β s) - derivWithin η (Iic a) s - c * η s) / (D * η s * β s)
  have hdη_cont := (hC2.derivWithin (uniqueDiffOn_Iic a)
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
  have hG_cont : ContinuousOn G (Iic a) := ContinuousOn.div
    (((continuousOn_const.mul (continuousOn_const.sub hβ_cont)).sub hdη_cont).sub
      (continuousOn_const.mul hC2.continuousOn))
    ((continuousOn_const.mul hC2.continuousOn).mul hβ_cont)
    (fun s hs ↦ (mul_pos (mul_pos hD ((lt_or_eq_of_le hs).elim
      (fun h ↦ (hprops.2.2.1 s h).1) (fun h ↦ h ▸ hprops.2.2.2.1))) (hβ_pos s hs)).ne')
  have hG_eq : ∀ s < a, deriv β s = G s := fun s hs ↦ by
    have hdηs : derivWithin η (Iic a) s = deriv η s :=
      derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Iio.mem_nhds hs) Iio_subset_Iic_self)
    dsimp [G]; rw [hdηs, eq_div_iff (mul_pos (mul_pos hD (hprops.2.2.1 s hs).1)
      (hβ_pos s hs.le)).ne']
    linarith [hIio s hs]
  have hderiv_a : HasDerivWithinAt β (G a) (Iic a) a :=
    hasDerivWithinAt_Iic_of_tendsto_deriv hβ_cont (fun s hs ↦ (hprops.2.2.1 s hs).2.2.2.2.1)
      (((hG_cont a (mem_Iic.mpr le_rfl)).mono_left (nhdsWithin_mono a Iio_subset_Iic_self)).congr'
        (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hG_eq s hs).symm))
  refine ⟨hIio, ?_⟩
  rw [hderiv_a.derivWithin (uniqueDiffOn_Iic a a (mem_Iic.mpr le_rfl))]
  dsimp [G]
  rw [mul_div_cancel₀ _ (mul_pos (mul_pos hD hprops.2.2.2.1) (hβ_pos a le_rfl)).ne']
  ring

/-- `C²` regularity of `β` on `Iic a` for a negative-half-line semi-wavefront (`r:betaC2`). -/
theorem semiWavefront_contDiffOn_two_Iic {D c a : ℝ} (hD : 0 < D) (hc : 0 < c) {η β : ℝ → ℝ}
    (hsw : IsSemiWavefrontNeg D c (Iic a) η β) (hβ_pos : ∀ ξ ≤ a, 0 < β ξ) :
    ContDiffOn ℝ 2 β (Iic a) := by
  have hIic := semiWavefront_first_integral_Iic hD hc hsw hβ_pos
  have hprops := semiWavefront_Iic_props hD hc hsw hβ_pos
  obtain ⟨_, _, _, _, hode, hweak, _⟩ := isSemiWavefrontNeg_iff.mp hsw
  obtain ⟨hC2, _⟩ := isNutrientODE_iff.mp hode
  obtain ⟨hβ_cont, _, _, _, _⟩ := isBacteriaWeak_iff.mp hweak
  let G : ℝ → ℝ := fun s ↦ (c * (1 - β s) - derivWithin η (Iic a) s - c * η s) / (D * η s * β s)
  have hden_ne : ∀ s ∈ Iic a, D * η s * β s ≠ 0 := fun s hs ↦
    (mul_pos (mul_pos hD ((lt_or_eq_of_le hs).elim
      (fun h ↦ (hprops.2.2.1 s h).1) (fun h ↦ h ▸ hprops.2.2.2.1))) (hβ_pos s hs)).ne'
  have hdβ_eq : EqOn (derivWithin β (Iic a)) G (Iic a) := fun s hs ↦ by
    rcases lt_or_eq_of_le hs with h | h
    · have hnhds : Iic a ∈ 𝓝 s :=
        Filter.mem_of_superset (isOpen_Iio.mem_nhds h) Iio_subset_Iic_self
      rw [derivWithin_of_mem_nhds hnhds]; dsimp [G]
      rw [derivWithin_of_mem_nhds hnhds, eq_div_iff (hden_ne s hs)]; linarith [hIic.1 s h]
    · subst h; dsimp [G]; rw [eq_div_iff (hden_ne s hs)]; linarith [hIic.2]
  have hdη_C1 : ContDiffOn ℝ 1 (derivWithin η (Iic a)) (Iic a) :=
    hC2.derivWithin (uniqueDiffOn_Iic a) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hG_cont : ContinuousOn G (Iic a) := ContinuousOn.div
    (((continuousOn_const.mul (continuousOn_const.sub hβ_cont)).sub hdη_C1.continuousOn).sub
      (continuousOn_const.mul hC2.continuousOn))
    ((continuousOn_const.mul hC2.continuousOn).mul hβ_cont) hden_ne
  have hdiff : DifferentiableOn ℝ β (Iic a) := fun s hs ↦ by
    rcases lt_or_eq_of_le hs with h | h
    · exact (hprops.2.2.1 s h).2.2.2.2.1.differentiableWithinAt
    · subst h
      have hlimG : Tendsto (deriv β) (𝓝[<] s) (𝓝 (G s)) :=
        ((hG_cont s (mem_Iic.mpr le_rfl)).mono_left
          (nhdsWithin_mono s Iio_subset_Iic_self)).congr' (by
            filter_upwards [self_mem_nhdsWithin] with t ht
            rw [← hdβ_eq (mem_Iio.mp ht).le, derivWithin_of_mem_nhds
              (Filter.mem_of_superset (isOpen_Iio.mem_nhds ht) Iio_subset_Iic_self)])
      exact (hasDerivWithinAt_Iic_of_tendsto_deriv hβ_cont
        (fun t ht ↦ (hprops.2.2.1 t ht).2.2.2.2.1) hlimG).differentiableWithinAt
  have hβ_C1 : ContDiffOn ℝ 1 β (Iic a) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Iic a)]
    exact ⟨hdiff, fun h ↦ absurd h (by simp), contDiffOn_zero.mpr (hG_cont.congr hdβ_eq)⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Iic a)]
  refine ⟨hdiff, fun h ↦ absurd h (by simp), ?_⟩
  have hη_C1 : ContDiffOn ℝ 1 η (Iic a) := hC2.of_le (by norm_num)
  exact (ContDiffOn.div
    (((contDiffOn_const.mul (contDiffOn_const.sub hβ_C1)).sub hdη_C1).sub
      (contDiffOn_const.mul hη_C1))
    ((contDiffOn_const.mul hη_C1).mul hβ_C1) hden_ne).congr hdβ_eq

/-- Converse of Lemma 2 on `Iic 0`: a `C¹` monotone-antitone solution of the nutrient ODE and the
first integral `eq-bis` with left boundary conditions is a semi-wavefront on `Iic 0`. -/
theorem semiWavefront_of_first_integral_Iic {D c : ℝ} {η β : ℝ → ℝ}
    (hη_nc : NonConstantOn η (Iic 0)) (hβ_nc : NonConstantOn β (Iic 0))
    (hη_mono : MonotoneOn η (Iic 0)) (hβ_anti : AntitoneOn β (Iic 0))
    (hη_ode : IsNutrientODE c (Iic 0) η β) (hβ_C1 : ContDiffOn ℝ 1 β (Iic 0))
    (hbc : HasLeftBC η β)
    (heq : ∀ ξ < 0, D * η ξ * β ξ * deriv β ξ + c * (β ξ - 1) + deriv η ξ + c * η ξ = 0) :
    IsSemiWavefrontNeg D c (Iic 0) η β := by
  rw [isSemiWavefrontNeg_iff]
  refine ⟨hη_nc, hβ_nc, hη_mono, hβ_anti, hη_ode, ?_, hbc⟩
  rw [isBacteriaWeak_iff]
  refine ⟨hβ_C1.continuousOn, ?_, ?_, ?_, ?_⟩
  · rw [locallyACOn_iff]
    intro a b hab hIcc
    exact ((hβ_C1.pow 2).mono (by rwa [uIcc_of_le hab])).absolutelyContinuousOnInterval
  · rw [← Measure.restrict_congr_set Iio_ae_eq_Iic]
    filter_upwards [ae_restrict_mem measurableSet_Iio] with ξ hξ
    exact (hβ_C1.differentiableOn one_ne_zero).differentiableAt
      (Filter.mem_of_superset (isOpen_Iio.mem_nhds hξ) Iio_subset_Iic_self)
  · have hcont_prod : ContinuousOn (fun ξ ↦ β ξ * derivWithin β (Iic 0) ξ) (Iic 0) :=
      hβ_C1.continuousOn.mul
        ((hβ_C1.derivWithin (uniqueDiffOn_Iic 0)
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn)
    rw [locallyIntegrableOn_iff isClosed_Iic.isLocallyClosed]
    intro K hK hK_comp
    have hint : IntegrableOn (fun ξ ↦ β ξ * derivWithin β (Iic 0) ξ) K :=
      (hcont_prod.mono hK).integrableOn_compact hK_comp
    refine hint.congr ?_
    have hne0 : ∀ᵐ ξ ∂(volume.restrict K), ξ ≠ (0 : ℝ) :=
      ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [ae_restrict_mem hK_comp.measurableSet, hne0] with ξ hξK hξ0
    have hξ_lt : ξ < 0 := lt_of_le_of_ne (hK hξK) hξ0
    rw [derivWithin_of_mem_nhds
      (Filter.mem_of_superset (isOpen_Iio.mem_nhds hξ_lt) Iio_subset_Iic_self)]
  · intro ψ hψ hsupp hsub
    rw [interior_Iic] at hsub
    by_cases hψ0 : ∀ ξ, ψ ξ = 0
    · have hd0 : ∀ ξ, deriv ψ ξ = 0 := fun ξ ↦ by
        rw [show ψ = fun _ ↦ 0 from funext hψ0]; simp
      simp [hψ0, hd0]
    · push Not at hψ0
      obtain ⟨A, B, hAB, hB_lt, _, hψ_out⟩ := exists_Ioo_tsupport_subset_Iio hsupp hsub hψ0
      have hsub_Iio : uIcc A B ⊆ Iio 0 := fun s hs ↦ by
        rw [uIcc_of_le hAB.le] at hs; exact hs.2.trans_lt hB_lt
      obtain ⟨hη_C2_Iio, hode_d⟩ := nutrientODE_Iio_deriv (isNutrientODE_Iio_of_Iic hη_ode)
      have hC1η := contDiffOn_one_deriv_Iio hη_C2_Iio
      have h_int_eq : ∫ ξ in Iic 0,
          ((D * η ξ * β ξ * deriv β ξ + c * β ξ) * deriv ψ ξ - η ξ * β ξ * ψ ξ) =
          ∫ ξ in A..B,
          ((D * η ξ * β ξ * deriv β ξ + c * β ξ) * deriv ψ ξ - η ξ * β ξ * ψ ξ) := by
        rw [intervalIntegral.integral_of_le hAB.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Iic.nullMeasurableSet
          (fun s hs ↦ (hs.2.trans hB_lt).le)
          (ae_of_all _ fun s hs ↦ by simp [(hψ_out s hs.2).1, (hψ_out s hs.2).2])
      rw [h_int_eq, intervalIntegral.integral_congr (g := fun ξ ↦
        c * deriv ψ ξ - ((deriv η ξ + c * η ξ) * deriv ψ ξ + (η ξ * β ξ) * ψ ξ))
        (fun ξ hξ ↦ by have h1 := heq ξ (hsub_Iio hξ); linear_combination deriv ψ ξ * h1)]
      have hcont_tot : ContinuousOn
          (fun ξ ↦ c * deriv ψ ξ - ((deriv η ξ + c * η ξ) * deriv ψ ξ + (η ξ * β ξ) * ψ ξ))
          (uIcc A B) :=
        (continuousOn_const.mul (hψ.continuous_deriv (by simp)).continuousOn).sub
          ((((hC1η.continuousOn.mono hsub_Iio).add
            (continuousOn_const.mul (hη_C2_Iio.continuousOn.mono hsub_Iio))).mul
            (hψ.continuous_deriv (by simp)).continuousOn).add
            (((hη_C2_Iio.continuousOn.mono hsub_Iio).mul
              (hβ_C1.continuousOn.mono (hsub_Iio.trans Iio_subset_Iic_self))).mul
              hψ.continuous.continuousOn))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦
        c * ψ s - (deriv η s + c * η s) * ψ s) (fun ξ hξ ↦ by
        have hξ' := hsub_Iio hξ
        have hdψ : HasDerivAt ψ (deriv ψ ξ) ξ :=
          ((hψ.differentiable (by simp)).differentiableAt).hasDerivAt
        have hd1 := (hC1η.differentiableOn one_ne_zero).differentiableAt (isOpen_Iio.mem_nhds hξ')
        have hd0 := (hη_C2_Iio.differentiableOn (by norm_num)).differentiableAt
          (isOpen_Iio.mem_nhds hξ')
        have hu : HasDerivAt (fun s ↦ deriv η s + c * η s) (η ξ * β ξ) ξ :=
          (hd1.hasDerivAt.add (hd0.hasDerivAt.const_mul c)).congr_deriv (hode_d ξ hξ')
        refine ((hdψ.const_mul c).sub (hu.mul hdψ)).congr_deriv ?_; ring)
        hcont_tot.intervalIntegrable]
      simp [(hψ_out A (fun h ↦ lt_irrefl A h.1)).1, (hψ_out B (fun h ↦ lt_irrefl B h.2)).1]

end SemiWavefrontProperties

section WavefrontLemma1And2

/-- Strict positivity `0 < c` of the wave speed for every global wavefront (`lem-1 (iii)`). -/
theorem wavefront_speed_pos {D c : ℝ} {η β : ℝ → ℝ} (hw : IsWavefront D c η β) : 0 < c :=
  (wavefront_nutrient_core hw).2.2.2.2.2.2.1

/-- Unified private core for global wavefronts with `0 < β 0`, proving `C²`, `eq-bis`, and
strict positivity/monotonicity on `ltThresholdSet (waveThreshold β)`. -/
private theorem wavefront_ltThreshold_core {D c : ℝ} (hD : 0 < D) {η β : ℝ → ℝ}
    (hw : IsWavefront D c η β) (hβ0 : 0 < β 0) :
    ContDiffOn ℝ 2 β (ltThresholdSet (waveThreshold β)) ∧
      (∀ ξ ∈ ltThresholdSet (waveThreshold β),
        D * η ξ * β ξ * deriv β ξ + c * (β ξ - 1) + deriv η ξ + c * η ξ = 0) ∧
      (∀ ξ ∈ ltThresholdSet (waveThreshold β),
        DifferentiableAt ℝ β ξ ∧ deriv β ξ < 0 ∧ 0 < β ξ ∧ β ξ < 1) := by
  have hc_pos := wavefront_speed_pos hw
  obtain ⟨_, _, _, hβ_anti, _, _, _, _⟩ := isWavefront_iff.mp hw
  have hβ_pos_le : ∀ s ≤ 0, 0 < β s := fun s hs ↦ lt_of_lt_of_le hβ0 (hβ_anti hs)
  rcases eq_or_ne (waveThreshold β) ⊤ with htop | hne
  · rw [htop, ltThresholdSet_top]
    have hlocal : ∀ a : ℝ, ContDiffOn ℝ 2 β (Iio a) ∧
        (∀ ξ < a, D * η ξ * β ξ * deriv β ξ + c * (β ξ - 1) + deriv η ξ + c * η ξ = 0) ∧
        (∀ ξ < a, DifferentiableAt ℝ β ξ ∧ deriv β ξ < 0 ∧ 0 < β ξ ∧ β ξ < 1) := fun a ↦ by
      obtain ⟨hnc, hmono, hanti, hode, hweak, hlbc⟩ := isSemiWavefrontNeg_Iio_of_wavefront hw a
      have hβ_pos : ∀ s < a, 0 < β s := fun s _ ↦
        pos_of_mem_ltThresholdSet_of_pos (hβ_anti.antitoneOn _) hβ_pos_le (by simp [htop])
      have h := weak_to_first_integral_Iio hD hc_pos hnc hmono hanti hode hweak hlbc hβ_pos
      exact ⟨h.2.2.1, h.2.2.2.1, fun s hs ↦
        let p := h.2.2.2.2 s hs; ⟨p.2.2.2.2.1, p.2.2.2.2.2, p.2.2.1, p.2.2.2.1⟩⟩
    exact ⟨fun ξ _ ↦ (((hlocal (ξ + 1)).1 ξ (mem_Iio.mpr (by linarith))).contDiffAt
      (isOpen_Iio.mem_nhds (mem_Iio.mpr (by linarith)))).contDiffWithinAt,
      fun ξ _ ↦ (hlocal (ξ + 1)).2.1 ξ (by linarith),
      fun ξ _ ↦ (hlocal (ξ + 1)).2.2 ξ (by linarith)⟩
  · lift (waveThreshold β) to ℝ≥0 using hne with t ht
    rw [ltThresholdSet_coe]
    obtain ⟨hnc, hmono, hanti, hode, hweak, hlbc⟩ := isSemiWavefrontNeg_Iio_of_wavefront hw (t : ℝ)
    have hβ_pos : ∀ s < (t : ℝ), 0 < β s := fun s hs ↦
      pos_of_mem_ltThresholdSet_of_pos (hβ_anti.antitoneOn _) hβ_pos_le
        (by rw [← ht, ltThresholdSet_coe]; exact hs)
    have h := weak_to_first_integral_Iio hD hc_pos hnc hmono hanti hode hweak hlbc hβ_pos
    exact ⟨h.2.2.1, h.2.2.2.1, fun s hs ↦
      let p := h.2.2.2.2 s hs; ⟨p.2.2.2.2.1, p.2.2.2.2.2, p.2.2.1, p.2.2.2.1⟩⟩

/-- First integral `D η β β' + c (β - 1) + η' + c η = 0` on `ltThresholdSet (waveThreshold β)`
for a global wavefront with `0 < β 0` (`lemma-2`, `eq-bis`). -/
theorem wavefront_first_integral {D c : ℝ} (hD : 0 < D) {η β : ℝ → ℝ}
    (hw : IsWavefront D c η β) (hβ0 : 0 < β 0) :
    ∀ ξ ∈ ltThresholdSet (waveThreshold β),
      D * η ξ * β ξ * deriv β ξ + c * (β ξ - 1) + deriv η ξ + c * η ξ = 0 :=
  (wavefront_ltThreshold_core hD hw hβ0).2.1

/-- `C²` regularity of `β` on `ltThresholdSet (waveThreshold β)` for a global wavefront with
`0 < β 0` (`r:betaC2`). -/
theorem wavefront_contDiffOn_two {D c : ℝ} (hD : 0 < D) {η β : ℝ → ℝ}
    (hw : IsWavefront D c η β) (hβ0 : 0 < β 0) :
    ContDiffOn ℝ 2 β (ltThresholdSet (waveThreshold β)) :=
  (wavefront_ltThreshold_core hD hw hβ0).1

/-- Lemma 1 (`lem-1`): qualitative properties, asymptotic derivative limits, integral speed
identity `c = ∫_{-∞}^τ η β > 0`, and strict monotonicity on `ltThresholdSet (waveThreshold β)`
for a global wavefront with `0 < β 0`. -/
theorem lemma1_wavefront {D c : ℝ} (hD : 0 < D) {η β : ℝ → ℝ}
    (hw : IsWavefront D c η β) (hβ0 : 0 < β 0) :
    0 < waveThreshold β ∧
      (Tendsto (deriv η) atBot (𝓝 0) ∧ Tendsto (fun ξ ↦ η ξ * deriv β ξ) atBot (𝓝 0)) ∧
      (Tendsto (deriv η) atTop (𝓝 0) ∧
        Tendsto (fun ξ ↦ β ξ * deriv β ξ) (thresholdLeftFilter (waveThreshold β)) (𝓝 0)) ∧
      (Integrable (fun s ↦ η s * β s) ∧ (∫ s : ℝ, η s * β s) = c ∧
        (∫ s in ltThresholdSet (waveThreshold β), η s * β s) = c ∧ 0 < c) ∧
      (∀ ξ : ℝ, 0 < deriv η ξ ∧ deriv η ξ < c ∧ 0 < η ξ ∧ η ξ < 1) ∧
      (∀ ξ ∈ ltThresholdSet (waveThreshold β),
        DifferentiableAt ℝ β ξ ∧ deriv β ξ < 0 ∧ 0 < β ξ ∧ β ξ < 1) := by
  obtain ⟨hbounds, hdη_bot, hdη_top, hIic, hint_all, hint_c, hc_pos, hη_all⟩ :=
    wavefront_nutrient_core hw
  obtain ⟨_, _, _, hβ_anti, hode, hweak, _, hrbc⟩ := isWavefront_iff.mp hw
  have hC2 : ContDiff ℝ 2 η := contDiffOn_univ.mp (isNutrientODE_iff.mp hode).1
  have hβ_cont : Continuous β := continuousOn_univ.mp (isBacteriaWeak_iff.mp hweak).1
  have hτ_pos : 0 < waveThreshold β := waveThreshold_pos hβ_cont.continuousAt hβ0
  have hlt_core := wavefront_ltThreshold_core hD hw hβ0
  have hηβ'_bot : Tendsto (fun ξ ↦ η ξ * deriv β ξ) atBot (𝓝 0) := by
    obtain ⟨hnc, hmono, hanti, hode0, hweak0, hlbc0⟩ := isSemiWavefrontNeg_Iio_of_wavefront hw 0
    exact (weak_to_first_integral_Iio hD hc_pos hnc hmono hanti hode0 hweak0 hlbc0
      (fun s hs ↦ lt_of_lt_of_le hβ0 (hβ_anti hs.le))).2.1
  have hlim_and_int :
      Tendsto (fun ξ ↦ β ξ * deriv β ξ) (thresholdLeftFilter (waveThreshold β)) (𝓝 0) ∧
        (∫ s in ltThresholdSet (waveThreshold β), η s * β s) = c := by
    rcases eq_or_ne (waveThreshold β) ⊤ with htop | hne
    · rw [htop, thresholdLeftFilter_top, ltThresholdSet_top, Measure.restrict_univ]
      refine ⟨?_, hint_c⟩
      have hnum : Tendsto (fun ξ ↦ c * (1 - β ξ) - deriv η ξ - c * η ξ) atTop (𝓝 0) := by
        have h1 : Tendsto (fun ξ ↦ c * (1 - β ξ)) atTop (𝓝 c) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
            (hasRightBC_iff.mp hrbc).2).const_mul c
        have h2 : Tendsto (fun ξ ↦ c * η ξ) atTop (𝓝 c) := by
          simpa [mul_one] using (hasRightBC_iff.mp hrbc).1.const_mul c
        simpa using (h1.sub hdη_top).sub h2
      have hden : Tendsto (fun ξ ↦ D * η ξ) atTop (𝓝 D) := by
        simpa [mul_one] using (hasRightBC_iff.mp hrbc).1.const_mul D
      have hdiv := hnum.div hden hD.ne'
      rw [zero_div] at hdiv
      refine hdiv.congr fun ξ ↦ ?_
      change (c * (1 - β ξ) - deriv η ξ - c * η ξ) / (D * η ξ) = β ξ * deriv β ξ
      rw [div_eq_iff (mul_pos hD (hη_all ξ).2.2.1).ne']
      linarith [hlt_core.2.1 ξ (by simp [htop])]
    · lift (waveThreshold β) to ℝ≥0 using hne with t ht
      rw [thresholdLeftFilter_coe, ltThresholdSet_coe]
      have hβt : β t = 0 := apply_waveThreshold_eq_zero ht.symm hβ_cont.continuousAt hβ0
        hβ_cont.continuousAt (hbounds t).2.2.1
      have hint_Iic : (∫ s in Iic (t : ℝ), η s * β s) = c := by
        rw [← hint_c]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
          rw [eq_zero_of_gt_waveThreshold ht.symm (not_le.mp hs) (hbounds s).2.2.1, mul_zero]
      have hsum_t : deriv η t + c * η t = c := by rw [← (hIic t).2, hint_Iic]
      refine ⟨?_, by rw [Measure.restrict_congr_set Iio_ae_eq_Iic]; exact hint_Iic⟩
      have hdη_t : Tendsto (deriv η) (𝓝[<] (t : ℝ)) (𝓝 (deriv η t)) :=
        (hC2.continuous_deriv (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hη_t : Tendsto η (𝓝[<] (t : ℝ)) (𝓝 (η t)) :=
        hC2.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hβ_t : Tendsto β (𝓝[<] (t : ℝ)) (𝓝 0) :=
        hβt ▸ hβ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hnum : Tendsto (fun ξ ↦ c * (1 - β ξ) - deriv η ξ - c * η ξ) (𝓝[<] (t : ℝ)) (𝓝 0) := by
        have h1 : Tendsto (fun ξ ↦ c * (1 - β ξ)) (𝓝[<] (t : ℝ)) (𝓝 c) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hβ_t).const_mul c
        have hlim := (h1.sub hdη_t).sub (hη_t.const_mul c)
        rwa [show c - deriv η t - c * η t = 0 by linarith] at hlim
      have hdiv := hnum.div (hη_t.const_mul D) (mul_pos hD (hη_all t).2.2.1).ne'
      rw [zero_div] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      change (c * (1 - β ξ) - deriv η ξ - c * η ξ) / (D * η ξ) = β ξ * deriv β ξ
      rw [div_eq_iff (mul_pos hD (hη_all ξ).2.2.1).ne']
      linarith [hlt_core.2.1 ξ (by rw [ltThresholdSet_coe]; exact hξ)]
  exact ⟨hτ_pos, ⟨hdη_bot, hηβ'_bot⟩, ⟨hdη_top, hlim_and_int.1⟩,
    ⟨hint_all, hint_c, hlim_and_int.2, hc_pos⟩, hη_all, hlt_core.2.2⟩

end WavefrontLemma1And2

end Papers.arxiv_2407_10218
