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
public import Papers.arxiv_2407_10218.SingularBVP

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Papers.arxiv_2407_10218.AsymptoticBounds
import Papers.arxiv_2407_10218.ForwardExtension
import Papers.arxiv_2407_10218.OriginDichotomy
import Papers.arxiv_2407_10218.PreliminaryProperties
import Papers.arxiv_2407_10218.SemiWavefrontExistence
import Papers.arxiv_2407_10218.SemiWavefrontUniqueness
import Papers.arxiv_2407_10218.SingularBVPThreshold
import Papers.arxiv_2407_10218.ThresholdRegularity

/-!
# Existence, Uniqueness, and Regularity of Global Wavefronts

Formalization under standard Lean axioms of Section 5 (Proposition `p:zbeta0` and Theorem `th-2`)
of Malaguti and Sovrano (`arXiv:2407.10218v1`).

## Main results

- `IsClassicalWavefront.shift`: spatial translation invariance of classical wavefront regularity.
- `singularBVP_lt_z_profile` (Proposition `p:zbeta0`, Eq. `e-zbeta0`): for every `c ≥ σ*`, the
  first-order profile `z_c` of the extended semi-wavefront anchored at
  `η(0) = μ / (c + σ₂(c))` satisfies `w_{σ*}(β) < z_c(β) < 0` on `(0, β₀]`, where `β₀ ∈ (1/2, 1)`.
- `theorem2_wavefront` (Theorem `th-2`): existence of a threshold wave speed
  `c₀ ∈ (max 0 (√(D / 15) - 1), 2 √(D e^D)]` such that for every `c ≥ c₀` there is a unique
  global wavefront up to spatial shift, and for every `c > c₀` the wavefront is classical.

## Source correspondence

- `MS_2024_final.tex`, Theorem `th-2` (lines 220–225) and Section 5 (lines 1246–1340).

## Formalization notes

See `README.md#formalization-notes` for the sign typo in `eq-w2` (`MS_2024_final.tex:1255`),
disproved in `SingularBVP.lean` (`not_exists_singularBVP_strictAnti`).
-/

public section

namespace Papers.arxiv_2407_10218

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

section WavefrontExistence

/-- Spatial translation invariance of classical wavefront regularity. -/
theorem IsClassicalWavefront.shift {D c : ℝ} {η β : ℝ → ℝ}
    (h : IsClassicalWavefront D c η β) (ξ₀ : ℝ) :
    IsClassicalWavefront D c (fun ξ ↦ η (ξ + ξ₀)) (fun ξ ↦ β (ξ + ξ₀)) := by
  obtain ⟨hw, hβ_diff, hAC, hae⟩ := isClassicalWavefront_iff.mp h
  rw [isClassicalWavefront_iff]
  have hderiv_β : ∀ s : ℝ, deriv (fun ξ ↦ β (ξ + ξ₀)) s = deriv β (s + ξ₀) := fun s ↦
    deriv_comp_add_const β ξ₀ s
  refine ⟨hw.shift ξ₀, hβ_diff.comp (differentiable_id.add_const ξ₀), ?_, ?_⟩
  · have hfun : (fun ξ ↦ β (ξ + ξ₀) * deriv (fun s ↦ β (s + ξ₀)) ξ) =
        (fun ξ ↦ (fun t ↦ β t * deriv β t) (ξ + ξ₀)) := by
      ext ξ; simp only [hderiv_β]
    rw [hfun]
    exact hAC.comp_add_const ξ₀
  · have hae_shift : ∀ᵐ ξ : ℝ,
        deriv (fun s ↦ D * η s * β s * deriv β s) (ξ + ξ₀) +
          c * deriv β (ξ + ξ₀) + η (ξ + ξ₀) * β (ξ + ξ₀) = 0 :=
      (measurePreserving_add_right volume ξ₀).quasiMeasurePreserving.ae hae
    filter_upwards [hae_shift] with ξ hξ
    have hfun : (fun s ↦ D * η (s + ξ₀) * β (s + ξ₀) * deriv (fun t ↦ β (t + ξ₀)) s) =
        (fun s ↦ (fun t ↦ D * η t * β t * deriv β t) (s + ξ₀)) := by
      ext s; simp only [hderiv_β]
    rw [hfun, deriv_comp_add_const (fun t ↦ D * η t * β t * deriv β t) ξ₀ ξ, hderiv_β ξ]
    exact hξ

/-- Every positive `τ : ℝ≥0∞` satisfies `(-∞, 0] ⊆ ltThresholdSet τ`. -/
private theorem Iic_zero_subset_ltThresholdSet_of_pos {τ : ℝ≥0∞} (hτ_pos : 0 < τ) :
    Iic (0 : ℝ) ⊆ ltThresholdSet τ := by
  rcases eq_or_ne τ ⊤ with rfl | hne
  · rw [ltThresholdSet_top]; exact subset_univ _
  · lift τ to ℝ≥0 using hne
    rw [ltThresholdSet_coe]
    intro x hx
    exact lt_of_le_of_lt hx (by exact_mod_cast hτ_pos)

/-- Key positivity and upper-bound estimates for `μ = -sup_{[1/2, 1]} w_{σ*}` associated with the
threshold solution `w_{σ*}` of the auxiliary singular BVP (`MS_2024_final.tex:1276–1288`). -/
private theorem singularBVP_mu_bounds {D σ_star : ℝ} (hD : 0 < D)
    {g w_star : ℝ → ℝ} (hg : IsSingularBVPWeight D g) (hw_star : IsSingularBVP g σ_star w_star) :
    let μ := -sSup (w_star '' Icc (1 / 2) 1)
    0 < μ ∧ μ < σ_star / 2 ∧ ∀ b ∈ Icc (1 / 2) 1, w_star b ≤ -μ := by
  obtain ⟨hw_cont, hw0, _, hw_neg, hw_ode⟩ := isSingularBVP_iff.mp hw_star
  have hsub : Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 2 := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hne : (Icc (1 / 2 : ℝ) 1).Nonempty := ⟨1 / 2, le_rfl, by norm_num⟩
  obtain ⟨b_max, hb_max_mem, hb_max_ge⟩ :=
    isCompact_Icc.exists_isMaxOn hne (hw_cont.mono hsub)
  have hbdd : BddAbove (w_star '' Icc (1 / 2) 1) := by
    refine ⟨w_star b_max, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact hb_max_ge hb
  have hsSup_eq : sSup (w_star '' Icc (1 / 2) 1) = w_star b_max :=
    le_antisymm (csSup_le (hne.image w_star) (by rintro _ ⟨b, hb, rfl⟩; exact hb_max_ge hb))
      (le_csSup hbdd ⟨b_max, hb_max_mem, rfl⟩)
  have hμ_pos : 0 < -sSup (w_star '' Icc (1 / 2) 1) := by
    rw [hsSup_eq]
    have hb_Ioo : b_max ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hb_max_mem.1], by linarith [hb_max_mem.2]⟩
    linarith [hw_neg b_max hb_Ioo]
  have hhalf : -(σ_star / 2) < w_star (1 / 2) := by
    let h : ℝ → ℝ := fun β ↦ w_star β + σ_star * β
    have hsub0 : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 2 := fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
    have hh_cont : ContinuousOn h (Icc 0 (1 / 2)) :=
      (hw_cont.mono hsub0).add (continuous_const.mul continuous_id).continuousOn
    have hh_deriv : ∀ β ∈ Ioo (0 : ℝ) (1 / 2), 0 < deriv h β := fun β hβ ↦ by
      have hβ2 : β ∈ Ioo (0 : ℝ) 2 := ⟨hβ.1, by linarith [hβ.2]⟩
      have hd : HasDerivAt h (-g β / w_star β) β := by
        have h1 := (hw_ode β hβ2).add ((hasDerivAt_id β).const_mul σ_star)
        exact h1.congr_deriv (by ring)
      rw [hd.deriv]
      exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (hg.pos_on_Ioo hD hβ2)) (hw_neg β hβ2)
    have hh_mono : StrictMonoOn h (Icc 0 (1 / 2)) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) hh_cont (fun β hβ ↦ by
        rw [interior_Icc] at hβ; exact hh_deriv β hβ)
    have h0lt := hh_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (0 : ℝ) < 1 / 2)
    have hh0 : h 0 = 0 := by simp [h, hw0]
    dsimp [h] at h0lt
    linarith
  have hμ_lt : -sSup (w_star '' Icc (1 / 2) 1) < σ_star / 2 := by
    rw [hsSup_eq]
    have hle : w_star (1 / 2) ≤ w_star b_max := hb_max_ge ⟨le_rfl, by norm_num⟩
    linarith
  refine ⟨hμ_pos, hμ_lt, fun b hb ↦ ?_⟩
  rw [neg_neg]
  exact le_csSup hbdd ⟨b, hb, rfl⟩

/-- Pointwise positivity, monotonicity, and first-integral identity for a semi-wavefront on
`ltThresholdSet τ`. -/
private theorem ltThresholdSet_props_and_first_integral {D c : ℝ} (hD : 0 < D) (hc : 0 < c)
    {τ : ℝ≥0∞} {η β : ℝ → ℝ}
    (hsw : IsSemiWavefrontNeg D c (ltThresholdSet τ) η β)
    (hβ_pos : ∀ ξ ∈ ltThresholdSet τ, 0 < β ξ) :
    (∀ ξ ∈ ltThresholdSet τ,
      0 < η ξ ∧ 0 < deriv η ξ ∧ 0 < β ξ ∧ β ξ < 1 ∧ deriv β ξ < 0) ∧
    (∀ ξ ∈ ltThresholdSet τ,
      D * η ξ * β ξ * deriv β ξ + c * (β ξ - 1) + deriv η ξ + c * η ξ = 0) := by
  rcases eq_or_ne τ ⊤ with rfl | hne
  · rw [ltThresholdSet_top] at hsw hβ_pos ⊢
    have hcl := semiWavefront_univ_isClassicalWavefront hD hc hsw (fun ξ ↦ hβ_pos ξ (mem_univ ξ))
    have hw : IsWavefront D c η β := (isClassicalWavefront_iff.mp hcl).1
    have hβ0_pos : 0 < β 0 := hβ_pos 0 (mem_univ 0)
    have hwt : waveThreshold β = ⊤ := by
      rw [waveThreshold_def]
      refine eq_top_iff.mpr (le_sSup_iff.mpr fun b hb ↦ ?_)
      rcases eq_or_ne b ⊤ with rfl | hb_ne
      · exact le_rfl
      · lift b to ℝ≥0 using hb_ne
        have hlt : ((b + 1 : ℝ≥0) : ℝ≥0∞) ≤ b :=
          hb ⟨(b + 1 : ℝ≥0), ⟨by positivity, hβ_pos _ (mem_univ _)⟩, by simp⟩
        exact absurd hlt (not_le.mpr (by exact_mod_cast lt_add_one (b : ℝ)))
    have hlem := lemma1_wavefront hD hw hβ0_pos
    have hfi := wavefront_first_integral hD hw hβ0_pos
    refine ⟨fun ξ _ ↦ ?_, fun ξ _ ↦ ?_⟩
    · have hξτ : ξ ∈ ltThresholdSet (waveThreshold β) := by
        rw [hwt, ltThresholdSet_top]; exact mem_univ _
      have h4 := hlem.2.2.2.2.1 ξ
      have h5 := hlem.2.2.2.2.2 ξ hξτ
      exact ⟨h4.2.2.1, h4.1, h5.2.2.1, h5.2.2.2, h5.2.1⟩
    · have hξτ : ξ ∈ ltThresholdSet (waveThreshold β) := by
        rw [hwt, ltThresholdSet_top]; exact mem_univ _
      exact hfi ξ hξτ
  · lift τ to ℝ≥0 using hne
    rw [ltThresholdSet_coe] at hsw hβ_pos ⊢
    have hprops := semiWavefront_Iio_props hD hc hsw (fun ξ hξ ↦ hβ_pos ξ hξ)
    have hfi := semiWavefront_first_integral_Iio hD hc hsw (fun ξ hξ ↦ hβ_pos ξ hξ)
    exact ⟨fun ξ hξ ↦ let p := hprops.2.2 ξ hξ; ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2⟩,
      fun ξ hξ ↦ hfi ξ hξ⟩

/-- Restricting a semi-wavefront on `ltThresholdSet τ` (`τ > 0`) to `Iic 0`. -/
private theorem isSemiWavefrontNeg_Iic_of_ltThresholdSet {D c : ℝ} (hD : 0 < D) (hc : 0 < c)
    {τ : ℝ≥0∞} (hτ_pos : 0 < τ) {η β : ℝ → ℝ}
    (hsw : IsSemiWavefrontNeg D c (ltThresholdSet τ) η β)
    (hβ_pos : ∀ ξ ∈ ltThresholdSet τ, 0 < β ξ) :
    IsSemiWavefrontNeg D c (Iic 0) η β := by
  have hsub : Iic (0 : ℝ) ⊆ ltThresholdSet τ := Iic_zero_subset_ltThresholdSet_of_pos hτ_pos
  have hopen : IsOpen (ltThresholdSet τ) := isOpen_ltThresholdSet τ
  have h0τ : (0 : ℝ) ∈ ltThresholdSet τ := hsub le_rfl
  have hprops := (ltThresholdSet_props_and_first_integral hD hc hsw hβ_pos).1
  obtain ⟨_, _, hη_mono, hβ_anti, hη_ode, hβ_wk, hbc⟩ := isSemiWavefrontNeg_iff.mp hsw
  obtain ⟨hη_C2, hη_eq⟩ := isNutrientODE_iff.mp hη_ode
  obtain ⟨hβ_cont, hβ_ac, hβ_ae, hβ_li, hβ_int⟩ := isBacteriaWeak_iff.mp hβ_wk
  obtain ⟨hη_lim, hβ_lim⟩ := hasLeftBC_iff.mp hbc
  have hη_nc : NonConstantOn η (Iic 0) := by
    rw [nonConstantOn_iff]
    have h0_pos : 0 < η 0 := (hprops 0 h0τ).1
    obtain ⟨M, hM⟩ := Filter.eventually_atBot.mp
      ((Metric.tendsto_nhds.mp hη_lim) (η 0 / 2) (half_pos h0_pos))
    refine ⟨min M 0, min_le_right _ _, 0, le_rfl, ?_⟩
    have hdist := hM (min M 0) (min_le_left _ _)
    rw [Real.dist_eq, sub_zero] at hdist
    have hle : η (min M 0) ≤ η 0 / 2 := (le_abs_self _).trans hdist.le
    linarith
  have hβ_nc : NonConstantOn β (Iic 0) := by
    rw [nonConstantOn_iff]
    have h0_lt : β 0 < 1 := (hprops 0 h0τ).2.2.2.1
    obtain ⟨M, hM⟩ := Filter.eventually_atBot.mp
      ((Metric.tendsto_nhds.mp hβ_lim) ((1 - β 0) / 2) (half_pos (sub_pos.mpr h0_lt)))
    refine ⟨min M 0, min_le_right _ _, 0, le_rfl, ?_⟩
    have hdist := hM (min M 0) (min_le_left _ _)
    rw [Real.dist_eq] at hdist
    have hge : 1 - (1 - β 0) / 2 ≤ β (min M 0) := by linarith [(neg_le_abs _).trans hdist.le]
    linarith
  have hη_ode_Iic : IsNutrientODE c (Iic 0) η β := by
    rw [isNutrientODE_iff]
    refine ⟨hη_C2.mono hsub, fun ξ hξ ↦ ?_⟩
    have hξτ : ξ ∈ ltThresholdSet τ := hsub hξ
    have hdη_eq : ∀ s ∈ Iic (0 : ℝ), derivWithin η (Iic 0) s = deriv η s := fun s hs ↦ by
      have hdiff : DifferentiableAt ℝ η s :=
        ((hη_C2.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds (hsub hs)))
      exact hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic 0 s hs)
    have hdη_open : ∀ s ∈ ltThresholdSet τ, derivWithin η (ltThresholdSet τ) s = deriv η s :=
      fun s hs ↦ derivWithin_of_isOpen hopen hs
    have hd2_eq : derivWithin (derivWithin η (Iic 0)) (Iic 0) ξ = deriv (deriv η) ξ := by
      rw [derivWithin_congr hdη_eq (hdη_eq ξ hξ)]
      have hd1_C1 : ContDiffOn ℝ 1 (deriv η) (ltThresholdSet τ) :=
        hη_C2.deriv_of_isOpen hopen (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      have hdiff2 : DifferentiableAt ℝ (deriv η) ξ :=
        (hd1_C1.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hξτ)
      exact hdiff2.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic 0 ξ hξ)
    have hode_open := hη_eq ξ hξτ
    rw [derivWithin_congr hdη_open (hdη_open ξ hξτ), derivWithin_of_isOpen hopen hξτ,
      hdη_open ξ hξτ] at hode_open
    rw [hd2_eq, hdη_eq ξ hξ]
    exact hode_open
  have hβ_wk_Iic : IsBacteriaWeak D c (Iic 0) η β := by
    rw [isBacteriaWeak_iff]
    refine ⟨hβ_cont.mono hsub, hβ_ac.mono hsub, ae_restrict_of_ae_restrict_of_subset hsub hβ_ae,
      hβ_li.mono_set hsub, fun ψ hψ_C hψ_cs hψ_supp ↦ ?_⟩
    have hψ_supp' : tsupport ψ ⊆ interior (ltThresholdSet τ) := by
      rw [hopen.interior_eq]
      exact hψ_supp.trans (interior_Iic.subset.trans (Iio_subset_Iic_self.trans hsub))
    have hzero := hβ_int ψ hψ_C hψ_cs hψ_supp'
    rw [← integral_indicator measurableSet_Iic]
    rw [← integral_indicator hopen.measurableSet] at hzero
    convert hzero using 1
    congr 1
    ext ξ
    by_cases h1 : ξ ∈ Iic (0 : ℝ)
    · simp [indicator_of_mem h1, indicator_of_mem (hsub h1)]
    · by_cases h2 : ξ ∈ ltThresholdSet τ
      · have hnot : ξ ∉ tsupport ψ := fun hmem ↦ by
          have hlt : ξ < 0 := by simpa [interior_Iic] using hψ_supp hmem
          exact h1 hlt.le
        have hψ0 : ψ ξ = 0 := image_eq_zero_of_notMem_tsupport hnot
        have hdψ0 : deriv ψ ξ = 0 := by
          have hev : ψ =ᶠ[𝓝 ξ] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
          simpa using hev.deriv_eq
        simp [indicator_of_notMem h1, indicator_of_mem h2, hψ0, hdψ0]
      · simp [indicator_of_notMem h1, indicator_of_notMem h2]
  exact isSemiWavefrontNeg_iff.mpr
    ⟨hη_nc, hβ_nc, hη_mono.mono hsub, hβ_anti.mono hsub, hη_ode_Iic, hβ_wk_Iic, hbc⟩

/-- **Proposition `p:zbeta0`** (`MS_2024_final.tex:1267–1322`, Eq. `e-zbeta0`):
Let `w_{σ*}` be the threshold solution of the auxiliary singular BVP `(eq-w)` with parameter `σ*`,
and set `μ = -sup_{[1/2, 1]} w_{σ*}`. For every wave speed `c ≥ σ*`, if `(η, β)` is a
semi-wavefront on `ltThresholdSet τ` (`τ > 0`) anchored at `η(0) = μ / (c + σ₂(c))` with
first-order reduction `(ξInv, N, z)` on `(0, 1)`, then `β₀ = β(0) ∈ (1/2, 1)` and
`w_{σ*}(β) < z(β) < 0` for all `β ∈ (0, β₀]`. -/
theorem singularBVP_lt_z_profile {D σ_star c : ℝ} (hD : 0 < D) (hσ_pos : 0 < σ_star)
    (hc_ge : σ_star ≤ c) {g w_star : ℝ → ℝ} (hg : IsSingularBVPWeight D g)
    (hw_star : IsSingularBVP g σ_star w_star) {τ : ℝ≥0∞} (hτ_pos : 0 < τ)
    {η β ξInv N z : ℝ → ℝ}
    (hsw : IsSemiWavefrontNeg D c (ltThresholdSet τ) η β)
    (hβ_pos : ∀ ξ ∈ ltThresholdSet τ, 0 < β ξ)
    (hη0 : η 0 = (-sSup (w_star '' Icc (1 / 2) 1)) / (c + sigmaTwo c))
    (hξInv : ∀ b ∈ Ioo 0 1, ξInv b ∈ ltThresholdSet τ ∧ β (ξInv b) = b)
    (hξInv_β : ∀ ξ ∈ ltThresholdSet τ, ξInv (β ξ) = ξ)
    (hNz : ∀ b ∈ Ioo 0 1, N b = η (ξInv b) ∧ z b = D * N b * b * deriv β (ξInv b))
    (hz_ode : ∀ b ∈ Ioo 0 1, z b < 0 ∧ HasDerivAt z (-c - D * N b ^ 2 * b ^ 2 / z b) b) :
    1 / 2 < β 0 ∧ β 0 < 1 ∧ ∀ b ∈ Ioc 0 (β 0), w_star b < z b ∧ z b < 0 := by
  have hc : 0 < c := lt_of_lt_of_le hσ_pos hc_ge
  have hσ2_pos : 0 < sigmaTwo c := sigmaTwo_pos hc
  obtain ⟨hμ_pos, hμ_lt, hw_le_neg_μ⟩ := singularBVP_mu_bounds hD hg hw_star
  set μ := -sSup (w_star '' Icc (1 / 2) 1) with hμ_def
  have h0τ : (0 : ℝ) ∈ ltThresholdSet τ := Iic_zero_subset_ltThresholdSet_of_pos hτ_pos le_rfl
  have hopen : IsOpen (ltThresholdSet τ) := isOpen_ltThresholdSet τ
  obtain ⟨hprops, hfi⟩ := ltThresholdSet_props_and_first_integral hD hc hsw hβ_pos
  have hsw_Iic : IsSemiWavefrontNeg D c (Iic 0) η β :=
    isSemiWavefrontNeg_Iic_of_ltThresholdSet hD hc hτ_pos hsw hβ_pos
  have hβ0_pos : 0 < β 0 := hβ_pos 0 h0τ
  have hη0_Ioo : η 0 ∈ Ioo (0 : ℝ) 1 := by
    rw [hη0]
    refine ⟨div_pos hμ_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  -- `1/2 < β 0 < 1` from Proposition `prop-2`.
  have hβ0_bounds := semiWavefront_beta0_lower_bound hD hc hsw_Iic hβ0_pos hη0_Ioo
  have hβ0_gt_half : 1 / 2 < β 0 := by
    have hmul : η 0 * (c + sigmaTwo c) = μ := by
      rw [hη0]; field_simp [(by linarith : c + sigmaTwo c ≠ 0)]
    have hdiv : μ / c < 1 / 2 := by
      rw [div_lt_iff₀ hc]
      linarith
    have h1 := hβ0_bounds.1
    rw [hmul] at h1
    linarith
  have hβ0_lt_one : β 0 < 1 := hβ0_bounds.2
  have hβ0_Ioo : β 0 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hβ0_lt_one⟩
  -- Step 1: `w_star (β 0) < z (β 0)`.
  have hdη0_le : deriv η 0 ≤ η 0 * sigmaTwo c := by
    have hexp := (semiWavefront_Iic_exp_bounds hD hc hsw_Iic hβ0_pos).2.2
    have hη_C2 := (isNutrientODE_iff.mp (isSemiWavefrontNeg_iff.mp hsw).2.2.2.2.1).1
    have hdiff0 : DifferentiableAt ℝ η 0 :=
      (hη_C2.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds h0τ)
    rw [hdiff0.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic 0 0 le_rfl)] at hexp
    exact hexp
  have hz_β0_eq : z (β 0) = D * η 0 * β 0 * deriv β 0 := by
    have h1 := hNz (β 0) hβ0_Ioo
    rw [h1.2, h1.1, hξInv_β 0 h0τ]
  have hw_lt_z_β0 : w_star (β 0) < z (β 0) := by
    have hfi0 := hfi 0 h0τ
    have hz_val : z (β 0) = c * (1 - β 0) - deriv η 0 - c * η 0 := by linarith
    have hpos_term : 0 < c * (1 - β 0) := mul_pos hc (sub_pos.mpr hβ0_lt_one)
    have hmul : η 0 * (c + sigmaTwo c) = μ := by
      rw [hη0]; field_simp [(by linarith : c + sigmaTwo c ≠ 0)]
    have hle_neg_μ : w_star (β 0) ≤ -μ := hw_le_neg_μ (β 0) ⟨hβ0_gt_half.le, hβ0_lt_one.le⟩
    linarith
  -- Step 2: `w_star b < z b < 0` on `(0, β 0]` via `lt_of_deriv_crossing_right`.
  obtain ⟨hw_cont, _, _, hw_neg, hw_ode⟩ := isSingularBVP_iff.mp hw_star
  have hη_le_sqrt := (semiWavefront_eta_le_sqrt_exp hD hc τ hsw hβ_pos).1
  have hη_strict : StrictMonoOn η (ltThresholdSet τ) := by
    have hη_C2 := (isNutrientODE_iff.mp (isSemiWavefrontNeg_iff.mp hsw).2.2.2.2.1).1
    have hconv : Convex ℝ (ltThresholdSet τ) := by
      rcases eq_or_ne τ ⊤ with rfl | hne
      · rw [ltThresholdSet_top]; exact convex_univ
      · lift τ to ℝ≥0 using hne; rw [ltThresholdSet_coe]; exact convex_Iio _
    exact strictMonoOn_of_deriv_pos hconv hη_C2.continuousOn (fun ξ hξ ↦ by
      rw [hopen.interior_eq] at hξ; exact (hprops ξ hξ).2.1)
  have hN_lt_sqrt : ∀ s ∈ Ioo (0 : ℝ) 1, N s < Real.sqrt (Real.exp D) := fun s hs ↦ by
    have hξs : ξInv s ∈ ltThresholdSet τ := (hξInv s hs).1
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen (ξInv s) hξs
    have hξ' : ξInv s + ε / 2 ∈ ltThresholdSet τ :=
      hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        simp [abs_of_pos (half_pos hε_pos), half_lt_self hε_pos])
    have hlt := hη_strict hξs hξ' (by linarith)
    rw [(hNz s hs).1]
    exact lt_of_lt_of_le hlt (hη_le_sqrt _ hξ')
  refine ⟨hβ0_gt_half, hβ0_lt_one, fun b hb ↦ ?_⟩
  have hb_Ioo : b ∈ Ioo (0 : ℝ) 1 := ⟨hb.1, lt_of_le_of_lt hb.2 hβ0_lt_one⟩
  refine ⟨?_, (hz_ode b hb_Ioo).1⟩
  rcases eq_or_lt_of_le hb.2 with rfl | hb_lt
  · exact hw_lt_z_β0
  · set a := b / 2
    have ha_pos : 0 < a := half_pos hb.1
    have ha_lt_b : a < b := half_lt_self hb.1
    have hsub01 : Icc a (β 0) ⊆ Ioo 0 1 := fun s hs ↦
      ⟨lt_of_lt_of_le ha_pos hs.1, lt_of_le_of_lt hs.2 hβ0_lt_one⟩
    have hsub02 : Icc a (β 0) ⊆ Icc 0 2 := fun s hs ↦
      ⟨(lt_of_lt_of_le ha_pos hs.1).le, by linarith [hs.2, hβ0_lt_one]⟩
    have hcmp := lt_of_deriv_crossing_right (a := a) (b := β 0) (w₁ := z) (w₂ := w_star)
      (fun s hs ↦ (hz_ode s (hsub01 hs)).2.continuousAt.continuousWithinAt)
      (hw_cont.mono hsub02)
      (fun s hs ↦ (hz_ode s (hsub01 ⟨hs.1.le, hs.2.le⟩)).2.differentiableAt)
      (fun s hs ↦
        (hw_ode s ⟨lt_trans ha_pos hs.1, by linarith [hs.2, hβ0_lt_one]⟩).differentiableAt)
      hw_lt_z_β0
      (fun s hs heq ↦ by
        have hs01 : s ∈ Ioo (0 : ℝ) 1 := hsub01 ⟨hs.1.le, hs.2.le⟩
        have hs02 : s ∈ Ioo (0 : ℝ) 2 := ⟨hs01.1, by linarith [hs01.2]⟩
        rw [(hz_ode s hs01).2.deriv, (hw_ode s hs02).deriv, ← heq]
        have hz_neg : z s < 0 := (hz_ode s hs01).1
        have hN_pos : 0 < N s := by rw [(hNz s hs01).1]; exact (hprops _ (hξInv s hs01).1).1
        have hN_sq : N s ^ 2 < Real.exp D := by
          have h1 : N s ^ 2 < Real.sqrt (Real.exp D) ^ 2 :=
            sq_lt_sq' (by linarith [Real.sqrt_nonneg (Real.exp D)]) (hN_lt_sqrt s hs01)
          rwa [Real.sq_sqrt (Real.exp_pos D).le] at h1
        have hg_eq : g s = D * Real.exp D * s ^ 2 :=
          (isSingularBVPWeight_iff.mp hg).2.1 s ⟨hs01.1.le, hs01.2.le⟩
        have hnum_lt : D * N s ^ 2 * s ^ 2 < g s := by
          rw [hg_eq]
          exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hN_sq hD) (sq_pos_of_pos hs01.1)
        have hdiv_gt : g s / z s < D * N s ^ 2 * s ^ 2 / z s := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_lt_mul_of_neg_right hnum_lt (inv_lt_zero.mpr hz_neg)
        linarith)
    exact hcmp b ⟨ha_lt_b, hb_lt.le⟩

/-- **Theorem 2** (`MS_2024_final.tex:220–225`, `th-2`; proof at lines 1324–1340):
For every diffusivity `D > 0`, there exists a threshold wave speed `c₀ > 0` satisfying
`max 0 (√(D / 15) - 1) < c₀ ≤ 2 √(D e^D)` such that:
1. for every `c ≥ c₀`, system `(eq-sys)` admits a global wavefront `(η, β)` with wave speed `c`;
2. for every `c ≥ c₀`, this wavefront is unique up to spatial shift;
3. for every `c > c₀`, every wavefront with wave speed `c` is classical. -/
theorem theorem2_wavefront {D : ℝ} (hD : 0 < D) :
    ∃ c₀ : ℝ,
      0 < c₀ ∧
      max 0 (Real.sqrt (D / 15) - 1) < c₀ ∧
      c₀ ≤ 2 * Real.sqrt (D * Real.exp D) ∧
      (∀ c : ℝ, c₀ ≤ c → ∃ η β : ℝ → ℝ, IsWavefront D c η β) ∧
      (∀ c : ℝ, c₀ ≤ c → ∀ η₁ β₁ η₂ β₂ : ℝ → ℝ,
        IsWavefront D c η₁ β₁ → IsWavefront D c η₂ β₂ →
        ∃ h : ℝ, ∀ ξ : ℝ, η₁ ξ = η₂ (ξ + h) ∧ β₁ ξ = β₂ (ξ + h)) ∧
      (∀ c : ℝ, c₀ < c → ∀ η β : ℝ → ℝ,
        IsWavefront D c η β → IsClassicalWavefront D c η β) := by
  let g : ℝ → ℝ :=
    fun s ↦ if s ≤ 1 then D * Real.exp D * s ^ 2 else D * Real.exp D * (2 - s)
  have hg : IsSingularBVPWeight D g := standardWeight_isSingularBVPWeight hD
  obtain ⟨c₀, ⟨hc₀_pos, hc₀_le, hiff, _, hslope_star, _⟩, _⟩ :=
    exists_unique_singularBVP_threshold hD hg
  obtain ⟨w_star, hw_star⟩ := (hiff c₀).mpr le_rfl
  obtain ⟨hμ_pos, hμ_lt, _⟩ := singularBVP_mu_bounds hD hg hw_star
  set μ := -sSup (w_star '' Icc (1 / 2) 1) with hμ_def
  -- Core existence + strict-speed classicality for every `c ≥ c₀`.
  have hexist : ∀ c : ℝ, c₀ ≤ c →
      ∃ η β : ℝ → ℝ, IsWavefront D c η β ∧ (c₀ < c → IsClassicalWavefront D c η β) := by
    intro c hc_ge
    have hc : 0 < c := lt_of_lt_of_le hc₀_pos hc_ge
    have hσ2_pos : 0 < sigmaTwo c := sigmaTwo_pos hc
    set η₀ := μ / (c + sigmaTwo c)
    have hη₀_Ioo : η₀ ∈ Ioo 0 (c / (c + sigmaTwo c)) := by
      refine ⟨div_pos hμ_pos (by linarith), div_lt_div_of_pos_right (by linarith) (by linarith)⟩
    obtain ⟨η₁, β₁, hsw₁, hη₁_0, hκ_lt, _, _, _⟩ :=
      exists_semiWavefront_Iic_with_eta0 hD hc hη₀_Ioo
    have hβ₁_pos : ∀ ξ ≤ 0, 0 < β₁ ξ := fun ξ hξ ↦ by
      have hκ_pos : 0 < kappaThreshold c η₀ := by
        rw [kappaThreshold_def]
        have hmul : η₀ * (c + sigmaTwo c) = μ := by
          dsimp [η₀]; field_simp [(by linarith : c + sigmaTwo c ≠ 0)]
        rw [hmul]
        have : μ / c < 1 := (div_lt_one hc).mpr (by linarith)
        linarith
      exact lt_of_lt_of_le (lt_trans hκ_pos hκ_lt)
        ((isSemiWavefrontNeg_iff.mp hsw₁).2.2.2.1 hξ le_rfl hξ)
    obtain ⟨τ, η, β, hτ_pos, _, hagree, hsw_ext, hpt, hfin⟩ :=
      exists_forward_extension_semiWavefront hD hc hsw₁ hβ₁_pos
    have hβ_pos : ∀ ξ ∈ ltThresholdSet τ, 0 < β ξ := fun ξ hξ ↦ (hpt ξ hξ).2.2.1
    rcases eq_or_ne τ ⊤ with rfl | hne
    · rw [ltThresholdSet_top] at hsw_ext hβ_pos
      have hcl := semiWavefront_univ_isClassicalWavefront hD hc hsw_ext
        (fun ξ ↦ hβ_pos ξ (mem_univ ξ))
      exact ⟨η, β, (isClassicalWavefront_iff.mp hcl).1, fun _ ↦ hcl⟩
    · lift τ to ℝ≥0 using hne
      have ht_pos : 0 < (τ : ℝ) := by exact_mod_cast hτ_pos
      obtain ⟨hβ_lim, _⟩ := hfin τ rfl
      have hβ_lim' : Tendsto β (thresholdLeftFilter (τ : ℝ≥0∞)) (𝓝 0) := by
        rwa [thresholdLeftFilter_coe]
      obtain ⟨ξInv, N, z, hξInv, hξInv_β, hξInv_lim, hNz, _, hz_ode, _,
          ⟨η_τ, hη_τ_pos, hη_lim, hN_lim⟩⟩ :=
        beta_inv_reduction hD hc hsw_ext hβ_pos hβ_lim'
      have hη_at0 : η 0 = (-sSup (w_star '' Icc (1 / 2) 1)) / (c + sigmaTwo c) := by
        rw [(hagree 0 le_rfl).1, hη₁_0]
      obtain ⟨hβ0_gt, hβ0_lt, hz_cmp⟩ :=
        singularBVP_lt_z_profile hD hc₀_pos hc_ge hg hw_star hτ_pos hsw_ext hβ_pos hη_at0
          hξInv hξInv_β hNz hz_ode
      -- Squeeze `z b → 0` as `b → 0⁺`.
      have hw_lim0 : Tendsto w_star (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hw_c := (isSingularBVP_iff.mp hw_star).1
        have hw0 := (isSingularBVP_iff.mp hw_star).2.1
        have h1 : ContinuousWithinAt w_star (Icc 0 2) 0 := hw_c 0 ⟨le_rfl, by norm_num⟩
        rw [ContinuousWithinAt, hw0, nhdsWithin_Icc_eq_nhdsGE (by norm_num : (0 : ℝ) < 2)] at h1
        exact h1.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have hz_lim0 : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hw_lim0 tendsto_const_nhds ?_ ?_
        · filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by linarith : (0 : ℝ) < β 0))] with b hb1 hb2
          exact (hz_cmp b ⟨hb1, hb2.le⟩).1.le
        · filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by linarith : (0 : ℝ) < β 0))] with b hb1 hb2
          exact (hz_cmp b ⟨hb1, hb2.le⟩).2.le
      -- Transfer to `Tendsto (fun ξ ↦ D * η ξ * β ξ * deriv β ξ) (𝓝[<] τ) (𝓝 0)`.
      have hβ_lim_gt : Tendsto β (𝓝[<] (τ : ℝ)) (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hβ_lim, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with ξ hξ
        exact hβ_pos ξ (by rw [ltThresholdSet_coe]; exact hξ)
      have hflux_lim : Tendsto (fun ξ ↦ D * η ξ * β ξ * deriv β ξ) (𝓝[<] (τ : ℝ)) (𝓝 0) := by
        refine (hz_lim0.comp hβ_lim_gt).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ξ hξ
        have hξτ : ξ ∈ ltThresholdSet (τ : ℝ≥0∞) := by rw [ltThresholdSet_coe]; exact hξ
        have hβ_Ioo : β ξ ∈ Ioo (0 : ℝ) 1 := ⟨(hpt ξ hξτ).2.2.1, (hpt ξ hξτ).2.2.2.1⟩
        have h1 := hNz (β ξ) hβ_Ioo
        dsimp [Function.comp_def]
        rw [h1.2, h1.1, hξInv_β ξ hξτ]
      rw [ltThresholdSet_coe] at hsw_ext hβ_pos
      obtain ⟨η_a, η'_a, hη_a_pos, _, hη_a_lim, _, hwf_iff, hsharp⟩ :=
        semiWavefront_finite_extension_iff hD hc hsw_ext (fun ξ hξ ↦ hβ_pos ξ hξ) hβ_lim
      have hwf := hwf_iff.mpr hflux_lim
      have hdβ_lim := (hsharp hflux_lim).2
      refine ⟨_, _, hwf, fun hc_gt ↦ ?_⟩
      -- Derive a contradiction for `c > c₀` when `τ < ∞`.
      exfalso
      let z₀ : ℝ → ℝ := fun b ↦ if b = 0 then 0 else z b
      let h : ℝ → ℝ := fun b ↦ D * N b ^ 2 * b ^ 2
      have hz₀_cont : ContinuousOn z₀ (Ico 0 (β 0)) := fun b hb ↦ by
        rcases eq_or_lt_of_le hb.1 with rfl | hb_pos
        · rw [ContinuousWithinAt, show z₀ 0 = 0 by simp [z₀], Metric.tendsto_nhds]
          intro ε hε
          obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hz_lim0) ε hε
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
          refine ⟨δ, hδ_pos, fun s hs_dist hs_mem ↦ ?_⟩
          rcases eq_or_lt_of_le hs_mem.1 with rfl | hs_pos
          · simpa [z₀] using hε
          · simpa [z₀, ne_of_gt hs_pos] using hδ hs_pos hs_dist
        · have hb01 : b ∈ Ioo (0 : ℝ) 1 := ⟨hb_pos, lt_trans hb.2 hβ0_lt⟩
          have hev : z₀ =ᶠ[𝓝 b] z := by
            filter_upwards [isOpen_Ioi.mem_nhds hb_pos] with s hs
            simp [z₀, ne_of_gt hs]
          exact ((hz_ode b hb01).2.continuousAt.congr hev.symm).continuousWithinAt
      have hz₀_neg : ∀ b ∈ Ioo 0 (β 0), z₀ b < 0 := fun b hb ↦ by
        simp only [z₀, ne_of_gt hb.1, ↓reduceIte]
        exact (hz_ode b ⟨hb.1, lt_trans hb.2 hβ0_lt⟩).1
      have hz₀_deriv : ∀ b ∈ Ioo 0 (β 0), HasDerivAt z₀ (-c - h b / z₀ b) b := fun b hb ↦ by
        have hb01 : b ∈ Ioo (0 : ℝ) 1 := ⟨hb.1, lt_trans hb.2 hβ0_lt⟩
        have hev : z₀ =ᶠ[𝓝 b] z := by
          filter_upwards [isOpen_Ioi.mem_nhds hb.1] with s hs
          simp [z₀, ne_of_gt hs]
        have hd := (hz_ode b hb01).2.congr_of_eventuallyEq hev
        simpa [z₀, h, ne_of_gt hb.1] using hd
      have hh_lim : Tendsto (fun b ↦ h b / b ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (D * η_τ ^ 2)) := by
        have h1 : Tendsto (fun b ↦ D * N b ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (D * η_τ ^ 2)) :=
          tendsto_const_nhds.mul (hN_lim.pow 2)
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with b hb
        dsimp [h]
        have hb_ne : b ≠ 0 := ne_of_gt hb
        field_simp [hb_ne]
      have hdich := tendsto_div_self_zero_or_neg_of_ode hc (by linarith : 0 < β 0)
        (mul_pos hD (sq_pos_of_pos hη_τ_pos)) hz₀_cont (by simp [z₀]) hz₀_neg hz₀_deriv hh_lim
      rcases hdich with hzero | hnegc
      · -- Subcase `z₀(b) / b → 0` contradicts `β'(τ⁻) = -c / (D η_a) < 0`.
        have hη_eq : η_τ = η_a := by
          rw [thresholdLeftFilter_coe] at hη_lim
          exact tendsto_nhds_unique hη_lim hη_a_lim
        have hdβ_zero : Tendsto (deriv β) (𝓝[<] (τ : ℝ)) (𝓝 0) := by
          have hnum : Tendsto (fun ξ ↦ z₀ (β ξ) / β ξ) (𝓝[<] (τ : ℝ)) (𝓝 0) :=
            hzero.comp hβ_lim_gt
          have hden : Tendsto (fun ξ ↦ D * η ξ) (𝓝[<] (τ : ℝ)) (𝓝 (D * η_a)) :=
            tendsto_const_nhds.mul hη_a_lim
          have hquot : Tendsto (fun ξ ↦ (z₀ (β ξ) / β ξ) / (D * η ξ)) (𝓝[<] (τ : ℝ))
              (𝓝 (0 / (D * η_a))) :=
            hnum.div hden (mul_pos hD hη_a_pos).ne'
          rw [zero_div] at hquot
          refine hquot.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ξ hξ
          have hξτ : ξ ∈ ltThresholdSet (τ : ℝ≥0∞) := by rw [ltThresholdSet_coe]; exact hξ
          have hβ_Ioo : β ξ ∈ Ioo (0 : ℝ) 1 := ⟨(hpt ξ hξτ).2.2.1, (hpt ξ hξτ).2.2.2.1⟩
          have h1 := hNz (β ξ) hβ_Ioo
          have hβ_ne : β ξ ≠ 0 := hβ_Ioo.1.ne'
          have hη_ne : η ξ ≠ 0 := (hpt ξ hξτ).1.ne'
          simp only [z₀, hβ_ne, ↓reduceIte, h1.2, h1.1, hξInv_β ξ hξτ]
          field_simp [hβ_ne, hD.ne', hη_ne]
        have heq0 : (0 : ℝ) = -c / (D * η_a) := tendsto_nhds_unique hdβ_zero hdβ_lim
        have hneg : -c / (D * η_a) < 0 :=
          div_neg_of_neg_of_pos (neg_lt_zero.mpr hc) (mul_pos hD hη_a_pos)
        linarith
      · -- Subcase `z₀(b) / b → -c` contradicts `w_star(b) < z(b)` and `w_star(b)/b → -c₀`.
        have hle_lim : -c₀ ≤ -c := by
          refine le_of_tendsto_of_tendsto (hslope_star w_star hw_star) hnegc ?_
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by linarith : (0 : ℝ) < β 0))] with b hb1 hb2
          simp only [z₀, ne_of_gt hb1, ↓reduceIte]
          exact div_le_div_of_nonneg_right (hz_cmp b ⟨hb1, hb2.le⟩).1.le hb1.le
        linarith
  -- Deduce the lower bound `max 0 (√(D / 15) - 1) < c₀` from `wavefront_speed_lower_bound`.
  obtain ⟨η_c₀, β_c₀, hw_c₀, _⟩ := hexist c₀ le_rfl
  have hc₀_gt : max 0 (Real.sqrt (D / 15) - 1) < c₀ := wavefront_speed_lower_bound hD hw_c₀
  refine ⟨c₀, hc₀_pos, hc₀_gt, hc₀_le,
    fun c hc_ge ↦ let ⟨η, β, hw, _⟩ := hexist c hc_ge; ⟨η, β, hw⟩,
    fun c _ η₁ β₁ η₂ β₂ hw₁ hw₂ ↦ wavefront_unique_up_to_shift hD hw₁ hw₂,
    fun c hc_gt η β hw ↦ ?_⟩
  obtain ⟨η', β', hw', hcl'⟩ := hexist c hc_gt.le
  obtain ⟨h, hshift⟩ := wavefront_unique_up_to_shift hD hw hw'
  have hη_eq : η = fun ξ ↦ η' (ξ + h) := funext fun ξ ↦ (hshift ξ).1
  have hβ_eq : β = fun ξ ↦ β' (ξ + h) := funext fun ξ ↦ (hshift ξ).2
  rw [hη_eq, hβ_eq]
  exact (hcl' hc_gt).shift h

end WavefrontExistence

end Papers.arxiv_2407_10218
