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
public import Papers.arxiv_2407_10218.PreliminaryProperties

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Limits, Profile Lower Bound, and Speed Estimate for Wavefronts

Asymptotic left-tail limits of `η' / η`, `β'`, and `(1 - β) / η` for semi-wavefronts and global
wavefronts, global upper bound `η' / η ≤ σ₂`, global lower comparison bound
`L(c) (1 - β) ≤ η`, and explicit positive speed lower bound `c > max {0, √(D / 15) - 1}` under
standard Lean axioms for the degenerate bacterial-growth system (`arXiv:2407.10218v1`).

## Main declarations

* `Papers.«arxiv-2407.10218».semiWavefront_tendsto_deriv_eta_div_eta`:
  `η'(ξ) / η(ξ) → σ₂ = 2 / (c + √(c² + 4))` as `ξ → -∞` for negative-half-line semi-wavefronts.
* `Papers.«arxiv-2407.10218».semiWavefront_tendsto_deriv_beta_atBot`:
  `β'(ξ) → 0` as `ξ → -∞` for negative-half-line semi-wavefronts.
* `Papers.«arxiv-2407.10218».semiWavefront_tendsto_one_sub_beta_div_eta`:
  `(1 - β(ξ)) / η(ξ) → 2 / (c² + c √(c² + 4)) + 1` as `ξ → -∞` for semi-wavefronts.
* `Papers.«arxiv-2407.10218».lemma_limits_wavefront`: all three asymptotic limits at `-∞` for any
  global wavefront.
* `Papers.«arxiv-2407.10218».wavefront_deriv_eta_div_eta_le`: global bound `η' / η ≤ σ₂`.
* `Papers.«arxiv-2407.10218».wavefront_lower_bound`: global profile comparison
  `waveBoundConst c * (1 - β) ≤ η`.
* `Papers.«arxiv-2407.10218».wavefront_speed_lower_bound`: speed estimate
  `max 0 (√(D / 15) - 1) < c`.

## Source correspondence

* `MS_2024_final.tex` (`arXiv:2407.10218v1`, Section 2):
  `l:limits`, `prop-bound` (`eq-nb`, `eq-nnp`), and `est-c`.
-/

public section

namespace Papers.arxiv_2407_10218

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

section BarrierHelpers

/-- If `f` is differentiable on `Iio R` and `0 < deriv f x` whenever `f x = lam` (`x < R`), then
either `lam < f x` for all `x < R`, or there exists `x₀ < R` with `f x ≤ lam` for all `x ≤ x₀`. -/
private theorem dichotomy_of_deriv_pos_at_level {f : ℝ → ℝ} {R lam : ℝ}
    (hdiff : ∀ x < R, DifferentiableAt ℝ f x)
    (hpos : ∀ x < R, f x = lam → 0 < deriv f x) :
    (∀ x < R, lam < f x) ∨ ∃ x₀ < R, ∀ x ≤ x₀, f x ≤ lam := by
  by_cases hall : ∀ x < R, lam < f x
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨x₀, hx₀, hfx₀⟩ := hall
    refine ⟨x₀, hx₀, fun x₁ hx₁ ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have hx₁_lt : x₁ < x₀ := lt_of_le_of_ne hx₁ (fun heq ↦ by subst heq; linarith)
    have hcont : ContinuousOn f (Icc x₁ x₀) :=
      fun x hx ↦ (hdiff x (lt_of_le_of_lt hx.2 hx₀)).continuousAt.continuousWithinAt
    let S : Set ℝ := Icc x₁ x₀ ∩ f ⁻¹' Iic lam
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    obtain ⟨xs, hxs_mem, hxs_min⟩ :=
      hS_comp.exists_isMinOn ⟨x₀, ⟨hx₁_lt.le, le_rfl⟩, hfx₀⟩ continuousOn_id
    have hxs_le_lam : f xs ≤ lam := hxs_mem.2
    have hxs_gt : x₁ < xs :=
      lt_of_le_of_ne hxs_mem.1.1 (fun heq ↦ by rw [← heq] at hxs_le_lam; linarith)
    have hxs_ltR : xs < R := lt_of_le_of_lt hxs_mem.1.2 hx₀
    have hgt_left : ∀ x ∈ Ioo x₁ xs, lam < f x := fun x hx ↦ by
      by_contra hle; push Not at hle
      exact not_le_of_gt hx.2 (hxs_min ⟨⟨hx.1.le, hx.2.le.trans hxs_mem.1.2⟩, hle⟩)
    have hmem_nhds : Ioo x₁ xs ∈ 𝓝[<] xs := Ioo_mem_nhdsLT hxs_gt
    have hfxs_eq : f xs = lam := le_antisymm hxs_le_lam <|
      ge_of_tendsto ((hdiff xs hxs_ltR).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.mem_of_superset hmem_nhds fun x hx ↦ (hgt_left x hx).le)
    have hslope : Tendsto (fun x ↦ (f x - f xs) / (x - xs)) (𝓝[<] xs) (𝓝 (deriv f xs)) := by
      have h0 := hasDerivAt_iff_tendsto_slope.mp (hdiff xs hxs_ltR).hasDerivAt
      refine (h0.mono_left (nhdsWithin_mono xs fun x hx ↦ ne_of_lt hx)).congr fun x ↦ ?_
      simp [slope_def_field]
    have hderiv_le : deriv f xs ≤ 0 :=
      le_of_tendsto hslope (Filter.mem_of_superset hmem_nhds fun x hx ↦
        (div_neg_of_pos_of_neg (by rw [hfxs_eq]; linarith [hgt_left x hx])
          (sub_neg.mpr hx.2)).le)
    linarith [hpos xs hxs_ltR hfxs_eq]

/-- Dual of `dichotomy_of_deriv_pos_at_level`: if `f` is differentiable on `Iio R` and
`deriv f x < 0` whenever `f x = lam` (`x < R`), then either `f x < lam` for all `x < R`, or
there exists `x₀ < R` with `lam ≤ f x` for all `x ≤ x₀`. -/
private theorem dichotomy_of_deriv_neg_at_level {f : ℝ → ℝ} {R lam : ℝ}
    (hdiff : ∀ x < R, DifferentiableAt ℝ f x)
    (hneg : ∀ x < R, f x = lam → deriv f x < 0) :
    (∀ x < R, f x < lam) ∨ ∃ x₀ < R, ∀ x ≤ x₀, lam ≤ f x := by
  have h := dichotomy_of_deriv_pos_at_level (f := fun x ↦ -f x) (R := R) (lam := -lam)
    (fun x hx ↦ (hdiff x hx).neg)
    (fun x hx hfx ↦ by
      have hd : HasDerivAt (fun y ↦ -f y) (-deriv f x) x := (hdiff x hx).hasDerivAt.neg
      rw [hd.deriv]
      linarith [hneg x hx (by linarith)])
  rcases h with h1 | ⟨x₀, hx₀, h2⟩
  · exact Or.inl fun x hx ↦ by linarith [h1 x hx]
  · exact Or.inr ⟨x₀, hx₀, fun x hx ↦ by linarith [h2 x hx]⟩

/-- A strictly positive differentiable function on `Iic x₀` cannot have derivative uniformly
bounded below by a positive constant `δ > 0`. -/
private theorem not_pos_of_deriv_ge_pos_Iic {g : ℝ → ℝ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hdiff : ∀ x ≤ x₀, DifferentiableAt ℝ g x)
    (hpos : ∀ x ≤ x₀, 0 < g x)
    (hge : ∀ x ≤ x₀, δ ≤ deriv g x) : False := by
  set x₁ := x₀ - (g x₀ + 1) / δ
  have hx₁ : x₁ < x₀ := by
    have : 0 < (g x₀ + 1) / δ := div_pos (by linarith [hpos x₀ le_rfl]) hδ
    linarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hx₁
    (fun x hx ↦ (hdiff x hx.2).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hdiff x hx.2.le).differentiableWithinAt)
  have h1 : δ * (x₀ - x₁) ≤ g x₀ - g x₁ :=
    (le_div_iff₀ (sub_pos.mpr hx₁)).mp (hslope ▸ hge ξ hξ.2.le)
  have h2 : δ * (x₀ - x₁) = g x₀ + 1 := by dsimp [x₁]; field_simp [hδ.ne']; ring
  linarith [hpos x₁ hx₁.le]

/-- Upper bound for positive solutions of `u' ≤ 1 - c u - u²` on `Iio R`: every `lam > sigmaTwo c`
satisfies `u x < lam` for all `x < R`. -/
private theorem riccati_lt_of_gt_sigmaTwo {u : ℝ → ℝ} {c R lam : ℝ}
    (hc : 0 < c) (hlam : sigmaTwo c < lam)
    (hdiff : ∀ x < R, DifferentiableAt ℝ u x)
    (hpos : ∀ x < R, 0 < u x)
    (hle : ∀ x < R, deriv u x ≤ 1 - c * u x - u x ^ 2) :
    ∀ x < R, u x < lam := by
  have hlam_pos : 0 < lam := (sigmaTwo_pos hc).trans hlam
  have hδ_pos : 0 < lam ^ 2 + c * lam - 1 := by
    have hsq := sigmaTwo_sq_add_mul hc; nlinarith [sigmaTwo_pos hc]
  set δ := lam ^ 2 + c * lam - 1
  set α := min 1 (δ / lam ^ 2)
  have hα_pos : 0 < α := lt_min zero_lt_one (div_pos hδ_pos (sq_pos_of_pos hlam_pos))
  have hα_le_one : α ≤ 1 := min_le_left _ _
  have hα_mul : α * lam ^ 2 ≤ δ := (le_div_iff₀ (sq_pos_of_pos hlam_pos)).mp (min_le_right _ _)
  have hquad : ∀ y : ℝ, lam ≤ y → α * y ^ 2 ≤ y ^ 2 + c * y - 1 := fun y hy ↦ by
    have h1 : (1 - α) * lam ^ 2 ≤ (1 - α) * y ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hy) (by linarith)
    nlinarith
  have hdich := dichotomy_of_deriv_neg_at_level (lam := lam) hdiff (fun x hx hux ↦ by
    have h1 := hle x hx; rw [hux] at h1; dsimp [δ] at hδ_pos; linarith)
  rcases hdich with hlt | ⟨x₀, hx₀, hge⟩
  · exact hlt
  · exfalso
    refine not_pos_of_deriv_ge_pos_Iic (g := fun x ↦ (u x)⁻¹) (x₀ := x₀) (δ := α) hα_pos
      (fun x hx ↦ (hdiff x (lt_of_le_of_lt hx hx₀)).inv (hpos x (lt_of_le_of_lt hx hx₀)).ne')
      (fun x hx ↦ inv_pos.mpr (hpos x (lt_of_le_of_lt hx hx₀)))
      (fun x hx ↦ ?_)
    have hxR : x < R := lt_of_le_of_lt hx hx₀
    have hux_pos : 0 < u x := hpos x hxR
    have hd_inv : HasDerivAt (fun y ↦ (u y)⁻¹) (-deriv u x / u x ^ 2) x :=
      (hdiff x hxR).hasDerivAt.inv hux_pos.ne'
    rw [hd_inv.deriv, le_div_iff₀ (sq_pos_of_pos hux_pos)]
    linarith [hle x hxR, hquad (u x) (hge x hx)]

/-- Riccati derivative identity for `u = deriv η / η` on an open interval `Iio a`. -/
private theorem hasDerivAt_deriv_eta_div_eta {c a : ℝ} {η β : ℝ → ℝ}
    (hode : IsNutrientODE c (Iio a) η β) (hη_pos : ∀ ξ < a, 0 < η ξ) :
    ∀ ξ < a, HasDerivAt (fun s ↦ deriv η s / η s)
      (β ξ - c * (deriv η ξ / η ξ) - (deriv η ξ / η ξ) ^ 2) ξ := by
  obtain ⟨hC2, hode_eq⟩ := isNutrientODE_iff.mp hode
  have hC1 : ContDiffOn ℝ 1 (deriv η) (Iio a) :=
    (hC2.derivWithin isOpen_Iio.uniqueDiffOn (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).congr
      fun x hx ↦ (derivWithin_of_isOpen isOpen_Iio hx).symm
  intro ξ hξ
  have hd0 : DifferentiableAt ℝ η ξ :=
    (hC2.differentiableOn (by norm_num)).differentiableAt (isOpen_Iio.mem_nhds hξ)
  have hd1 : DifferentiableAt ℝ (deriv η) ξ :=
    (hC1.differentiableOn one_ne_zero).differentiableAt (isOpen_Iio.mem_nhds hξ)
  have hode_ξ : deriv (deriv η) ξ + c * deriv η ξ = η ξ * β ξ := by
    have h0 := hode_eq ξ hξ
    have hdw1 : derivWithin η (Iio a) ξ = deriv η ξ := derivWithin_of_isOpen isOpen_Iio hξ
    have hdw2 : derivWithin (derivWithin η (Iio a)) (Iio a) ξ = deriv (deriv η) ξ := by
      rw [derivWithin_of_isOpen isOpen_Iio hξ]
      exact Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset (isOpen_Iio.mem_nhds hξ)
        fun s hs ↦ derivWithin_of_isOpen isOpen_Iio hs)
    rw [hdw1, hdw2] at h0; linarith
  refine (hd1.hasDerivAt.div hd0.hasDerivAt (hη_pos ξ hξ).ne').congr_deriv ?_
  field_simp [(hη_pos ξ hξ).ne']
  linear_combination η ξ * hode_ξ

end BarrierHelpers

section SemiWavefrontLimits

/-- Lemma (`l:limits` (i)) for negative-half-line semi-wavefronts:
`η'(ξ) / η(ξ) → σ₂ = 2 / (c + √(c² + 4))` as `ξ → -∞`. -/
theorem semiWavefront_tendsto_deriv_eta_div_eta {D c a : ℝ} (hD : 0 < D) (hc : 0 < c)
    {η β : ℝ → ℝ} (hsw : IsSemiWavefrontNeg D c (Iio a) η β) (hβ_pos : ∀ ξ < a, 0 < β ξ) :
    Tendsto (fun ξ ↦ deriv η ξ / η ξ) atBot (𝓝 (sigmaTwo c)) := by
  have hprops := semiWavefront_Iio_props hD hc hsw hβ_pos
  obtain ⟨_, _, _, _, hode, _, hbc⟩ := isSemiWavefrontNeg_iff.mp hsw
  have hβ_bot : Tendsto β atBot (𝓝 1) := (hasLeftBC_iff.mp hbc).2
  set u : ℝ → ℝ := fun ξ ↦ deriv η ξ / η ξ
  have hu_pos : ∀ ξ < a, 0 < u ξ := fun ξ hξ ↦ div_pos (hprops.2.2 ξ hξ).2.1 (hprops.2.2 ξ hξ).1
  have hu_deriv : ∀ ξ < a, HasDerivAt u (β ξ - c * u ξ - u ξ ^ 2) ξ :=
    hasDerivAt_deriv_eta_div_eta hode (fun ξ hξ ↦ (hprops.2.2 ξ hξ).1)
  have hu_diff : ∀ ξ < a, DifferentiableAt ℝ u ξ := fun ξ hξ ↦ (hu_deriv ξ hξ).differentiableAt
  rw [tendsto_order]
  refine ⟨fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · by_cases hlam0 : lam ≤ 0
    · filter_upwards [eventually_lt_atBot a] with ξ hξ
      exact lt_of_le_of_lt hlam0 (hu_pos ξ hξ)
    · push Not at hlam0
      have hgap : 0 < 1 - (c * lam + lam ^ 2) := by
        have hsq := sigmaTwo_sq_add_mul hc; nlinarith
      set δ := (1 - (c * lam + lam ^ 2)) / 2
      have hδ : 0 < δ := half_pos hgap
      have hδ_eq : 1 - δ = c * lam + lam ^ 2 + δ := by dsimp [δ]; ring
      obtain ⟨R₀, hR₀⟩ :=
        eventually_atBot.mp (hβ_bot.eventually (Ioi_mem_nhds (by linarith : 1 - δ < 1)))
      set R := min R₀ a
      have hR_le_a : R ≤ a := min_le_right _ _
      have hβ_gt : ∀ x < R, c * lam + lam ^ 2 + δ < β x := fun x hx ↦
        hδ_eq ▸ hR₀ x (lt_of_lt_of_le hx (min_le_left _ _)).le
      have hdich := dichotomy_of_deriv_pos_at_level (f := u) (R := R) (lam := lam)
        (fun x hx ↦ hu_diff x (lt_of_lt_of_le hx hR_le_a))
        (fun x hx hux ↦ by
          rw [(hu_deriv x (lt_of_lt_of_le hx hR_le_a)).deriv, hux]; linarith [hβ_gt x hx])
      rcases hdich with hall | ⟨x₀, hx₀, hle⟩
      · filter_upwards [eventually_lt_atBot R] with ξ hξ; exact hall ξ hξ
      · exfalso
        refine not_pos_of_deriv_ge_pos_Iic (g := u) (x₀ := x₀) (δ := δ) hδ
          (fun x hx ↦ hu_diff x (lt_of_lt_of_le (lt_of_le_of_lt hx hx₀) hR_le_a))
          (fun x hx ↦ hu_pos x (lt_of_lt_of_le (lt_of_le_of_lt hx hx₀) hR_le_a))
          (fun x hx ↦ ?_)
        have hxR : x < R := lt_of_le_of_lt hx hx₀
        have hxa : x < a := lt_of_lt_of_le hxR hR_le_a
        rw [(hu_deriv x hxa).deriv]
        have hsq_le : u x ^ 2 ≤ lam ^ 2 := sq_le_sq' (by linarith [hu_pos x hxa]) (hle x hx)
        nlinarith [hβ_gt x hxR, hle x hx]
  · have hlt := riccati_lt_of_gt_sigmaTwo hc hlam hu_diff hu_pos (fun x hx ↦ by
      rw [(hu_deriv x hx).deriv]; linarith [(hprops.2.2 x hx).2.2.2.1])
    filter_upwards [eventually_lt_atBot a] with ξ hξ; exact hlt ξ hξ

/-- Lemma (`l:limits` (ii)) for negative-half-line semi-wavefronts:
`β'(ξ) → 0` as `ξ → -∞`. -/
theorem semiWavefront_tendsto_deriv_beta_atBot {D c a : ℝ} (hD : 0 < D) (hc : 0 < c)
    {η β : ℝ → ℝ} (hsw : IsSemiWavefrontNeg D c (Iio a) η β) (hβ_pos : ∀ ξ < a, 0 < β ξ) :
    Tendsto (deriv β) atBot (𝓝 0) := by
  have hprops := semiWavefront_Iio_props hD hc hsw hβ_pos
  have hfi := semiWavefront_first_integral_Iio hD hc hsw hβ_pos
  obtain ⟨_, _, _, _, hode, _, hbc⟩ := isSemiWavefrontNeg_iff.mp hsw
  have hη_bot : Tendsto η atBot (𝓝 0) := (hasLeftBC_iff.mp hbc).1
  have hβ_bot : Tendsto β atBot (𝓝 1) := (hasLeftBC_iff.mp hbc).2
  set u : ℝ → ℝ := fun ξ ↦ deriv η ξ / η ξ
  set w : ℝ → ℝ := fun ξ ↦ D * β ξ * deriv β ξ
  have hu_deriv : ∀ ξ < a, HasDerivAt u (β ξ - c * u ξ - u ξ ^ 2) ξ :=
    hasDerivAt_deriv_eta_div_eta hode (fun ξ hξ ↦ (hprops.2.2 ξ hξ).1)
  have hw_eq : ∀ ξ < a, w ξ = c * (1 - β ξ) / η ξ - u ξ - c := fun ξ hξ ↦ by
    dsimp [w, u]; field_simp [(hprops.2.2 ξ hξ).1.ne']; linarith [hfi ξ hξ]
  have hw_deriv : ∀ ξ < a, HasDerivAt w (-w ξ * (c / (D * η ξ * β ξ) + u ξ) - β ξ) ξ := by
    intro ξ hξ
    have hηpos : 0 < η ξ := (hprops.2.2 ξ hξ).1
    have hβpos : 0 < β ξ := hβ_pos ξ hξ
    have hdβ : HasDerivAt β (deriv β ξ) ξ := (hprops.2.2 ξ hξ).2.2.2.2.1.hasDerivAt
    have hdη : HasDerivAt η (deriv η ξ) ξ :=
      (((isNutrientODE_iff.mp hode).1.differentiableOn (by norm_num)).differentiableAt
        (isOpen_Iio.mem_nhds hξ)).hasDerivAt
    have hnum : HasDerivAt (fun s ↦ c * (1 - β s)) (-c * deriv β ξ) ξ :=
      (((hasDerivAt_const ξ (1 : ℝ)).sub hdβ).const_mul c).congr_deriv (by ring)
    have htot := ((hnum.div hdη hηpos.ne').sub (hu_deriv ξ hξ)).sub (hasDerivAt_const ξ c)
    have hcongr : w =ᶠ[𝓝 ξ] fun s ↦ c * (1 - β s) / η s - u s - c :=
      Filter.mem_of_superset (isOpen_Iio.mem_nhds hξ) (fun s hs ↦ hw_eq s hs)
    refine (htot.congr_of_eventuallyEq hcongr).congr_deriv ?_
    have h1 : c * (1 - β ξ) = (w ξ + u ξ + c) * η ξ := by
      have h2 := hw_eq ξ hξ; field_simp [hηpos.ne'] at h2; linarith
    have h2 : deriv β ξ = w ξ / (D * β ξ) := by dsimp [w]; field_simp [hD.ne', hβpos.ne']
    have hu_eq : deriv η ξ = u ξ * η ξ := by dsimp [u]; field_simp [hηpos.ne']
    rw [h1, h2, hu_eq]; field_simp [hD.ne', hηpos.ne', hβpos.ne']; ring
  have hw_lim : Tendsto w atBot (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
    · have hprod_lim : Tendsto (fun ξ ↦ D * η ξ * β ξ) atBot (𝓝 0) := by
        simpa using ((hη_bot.const_mul D).mul hβ_bot)
      have hneg_lam : 0 < -lam := neg_pos.mpr hlam
      have heps : 0 < c * (-lam) / 2 := by positivity
      obtain ⟨R₀, hR₀⟩ := eventually_atBot.mp (hprod_lim.eventually (Iio_mem_nhds heps))
      set R := min R₀ a
      have hR_le_a : R ≤ a := min_le_right _ _
      have hdich := dichotomy_of_deriv_pos_at_level (f := w) (R := R) (lam := lam)
        (fun x hx ↦ (hw_deriv x (lt_of_lt_of_le hx hR_le_a)).differentiableAt)
        (fun x hx hwx ↦ by
          have hxa : x < a := lt_of_lt_of_le hx hR_le_a
          rw [(hw_deriv x hxa).deriv, hwx]
          have hp := hprops.2.2 x hxa
          have hden_pos : 0 < D * η x * β x := mul_pos (mul_pos hD hp.1) (hβ_pos x hxa)
          have hden_lt := hR₀ x (lt_of_lt_of_le hx (min_le_left _ _)).le
          have hfrac_gt : 2 < (-lam) * (c / (D * η x * β x)) := by
            rw [mul_div_assoc', lt_div_iff₀ hden_pos]; linarith
          have hu_pos : 0 < u x := div_pos hp.2.1 hp.1
          nlinarith [hp.2.2.2.1])
      rcases hdich with hall | ⟨x₀, hx₀, hle⟩
      · filter_upwards [eventually_lt_atBot R] with ξ hξ; exact hall ξ hξ
      · exfalso
        refine not_pos_of_deriv_ge_pos_Iic (g := fun x ↦ 1 - β x) (x₀ := x₀) (δ := -lam / D)
          (div_pos hneg_lam hD)
          (fun x hx ↦ (differentiableAt_const (1 : ℝ)).sub
            (hprops.2.2 x (lt_of_lt_of_le (lt_of_le_of_lt hx hx₀) hR_le_a)).2.2.2.2.1)
          (fun x hx ↦ sub_pos.mpr
            (hprops.2.2 x (lt_of_lt_of_le (lt_of_le_of_lt hx hx₀) hR_le_a)).2.2.2.1)
          (fun x hx ↦ ?_)
        have hxa : x < a := lt_of_lt_of_le (lt_of_le_of_lt hx hx₀) hR_le_a
        have hp := hprops.2.2 x hxa
        have hd : HasDerivAt (fun y ↦ 1 - β y) (0 - deriv β x) x :=
          (hasDerivAt_const x (1 : ℝ)).sub hp.2.2.2.2.1.hasDerivAt
        rw [hd.deriv, zero_sub, div_le_iff₀ hD]
        have hwx : D * β x * deriv β x ≤ lam := hle x hx
        have hextra : D * (1 - β x) * deriv β x ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hD.le (sub_pos.mpr hp.2.2.2.1).le)
            hp.2.2.2.2.2.le
        linarith
    · filter_upwards [eventually_lt_atBot a] with ξ hξ
      exact (mul_neg_of_pos_of_neg (mul_pos hD (hβ_pos ξ hξ))
        (hprops.2.2 ξ hξ).2.2.2.2.2).trans hlam
  have hdiv : Tendsto (fun ξ ↦ w ξ / (D * β ξ)) atBot (𝓝 (0 / (D * 1))) :=
    hw_lim.div (hβ_bot.const_mul D) (by positivity)
  rw [zero_div] at hdiv
  refine hdiv.congr' (Filter.mem_of_superset (eventually_lt_atBot a) fun ξ hξ ↦ ?_)
  dsimp [w]; field_simp [hD.ne', (hβ_pos ξ hξ).ne']

/-- Lemma (`l:limits` (iii)) for negative-half-line semi-wavefronts:
`(1 - β(ξ)) / η(ξ) → 2 / (c² + c √(c² + 4)) + 1` as `ξ → -∞`. -/
theorem semiWavefront_tendsto_one_sub_beta_div_eta {D c a : ℝ} (hD : 0 < D) (hc : 0 < c)
    {η β : ℝ → ℝ} (hsw : IsSemiWavefrontNeg D c (Iio a) η β) (hβ_pos : ∀ ξ < a, 0 < β ξ) :
    Tendsto (fun ξ ↦ (1 - β ξ) / η ξ) atBot
      (𝓝 (2 / (c ^ 2 + c * Real.sqrt (c ^ 2 + 4)) + 1)) := by
  have hprops := semiWavefront_Iio_props hD hc hsw hβ_pos
  have hfi := semiWavefront_first_integral_Iio hD hc hsw hβ_pos
  have hlim_u := semiWavefront_tendsto_deriv_eta_div_eta hD hc hsw hβ_pos
  have hlim_dβ := semiWavefront_tendsto_deriv_beta_atBot hD hc hsw hβ_pos
  have hβ_bot : Tendsto β atBot (𝓝 1) :=
    (hasLeftBC_iff.mp (isSemiWavefrontNeg_iff.mp hsw).2.2.2.2.2.2).2
  have hlim_w : Tendsto (fun ξ ↦ D * β ξ * deriv β ξ / c) atBot (𝓝 0) := by
    simpa using (((hβ_bot.const_mul D).mul hlim_dβ).div_const c)
  have hlim_rhs := (hlim_w.add (hlim_u.div_const c)).add (tendsto_const_nhds (x := (1 : ℝ)))
  have hval : 0 + sigmaTwo c / c + 1 = 2 / (c ^ 2 + c * Real.sqrt (c ^ 2 + 4)) + 1 := by
    rw [zero_add, sigmaTwo_def]
    have hden : 0 < c + Real.sqrt (c ^ 2 + 4) := by positivity
    have hden2 : 0 < c ^ 2 + c * Real.sqrt (c ^ 2 + 4) := by positivity
    field_simp [hc.ne', hden.ne', hden2.ne']
  rw [hval] at hlim_rhs
  refine hlim_rhs.congr' ?_
  filter_upwards [eventually_lt_atBot a] with ξ hξ
  field_simp [hc.ne', (hprops.2.2 ξ hξ).1.ne']
  linear_combination hfi ξ hξ

end SemiWavefrontLimits

section WavefrontLimitsAndBounds

/-- Every global wavefront satisfies `0 ≤ β ξ ≤ 1` for all `ξ ∈ ℝ`. -/
private theorem wavefront_beta_bounds {D c : ℝ} {η β : ℝ → ℝ}
    (hw : IsWavefront D c η β) (ξ : ℝ) : 0 ≤ β ξ ∧ β ξ ≤ 1 := by
  obtain ⟨_, _, _, hβ_anti, _, _, hlbc, hrbc⟩ := isWavefront_iff.mp hw
  refine ⟨le_of_tendsto (hasRightBC_iff.mp hrbc).2
      (Filter.mem_of_superset (eventually_ge_atTop ξ) fun s hs ↦ hβ_anti hs),
    ge_of_tendsto (hasLeftBC_iff.mp hlbc).2
      (Filter.mem_of_superset (eventually_le_atBot ξ) fun s hs ↦ hβ_anti hs)⟩

/-- Restrict `IsNutrientODE c univ` to any open left half-line `Iio a`. -/
private theorem isNutrientODE_Iio_of_univ {c a : ℝ} {η β : ℝ → ℝ}
    (hode : IsNutrientODE c univ η β) : IsNutrientODE c (Iio a) η β := by
  obtain ⟨hC2, hode_eq⟩ := isNutrientODE_iff.mp hode
  rw [isNutrientODE_iff]
  refine ⟨hC2.mono (subset_univ _), fun ξ hξ ↦ ?_⟩
  have hdw1 : derivWithin η (Iio a) ξ = deriv η ξ := derivWithin_of_isOpen isOpen_Iio hξ
  have hdw2 : derivWithin (derivWithin η (Iio a)) (Iio a) ξ = deriv (deriv η) ξ := by
    rw [derivWithin_of_isOpen isOpen_Iio hξ]
    exact Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset (isOpen_Iio.mem_nhds hξ)
      fun s hs ↦ derivWithin_of_isOpen isOpen_Iio hs)
  rw [hdw1, hdw2]
  simpa [derivWithin_univ] using hode_eq ξ (mem_univ _)

/-- Obtain a shift point `ξ₀` where `0 < β ξ₀` for any global wavefront. -/
private theorem exists_beta_pos_of_wavefront {D c : ℝ} {η β : ℝ → ℝ}
    (hw : IsWavefront D c η β) : ∃ ξ₀ : ℝ, 0 < β ξ₀ := by
  have hβ_bot : Tendsto β atBot (𝓝 1) := (hasLeftBC_iff.mp (isWavefront_iff.mp hw).2.2.2.2.2.2.1).2
  obtain ⟨ξ₀, hξ₀⟩ := eventually_atBot.mp (hβ_bot.eventually (Ioi_mem_nhds zero_lt_one))
  exact ⟨ξ₀, hξ₀ ξ₀ le_rfl⟩

/-- Restrict a global wavefront with `0 < β 0` to a negative-half-line semi-wavefront on `Iio 0`. -/
private theorem isSemiWavefrontNeg_Iio_zero_of_wavefront {D c : ℝ} (hD : 0 < D)
    {η β : ℝ → ℝ} (hw : IsWavefront D c η β) (hβ0 : 0 < β 0) :
    IsSemiWavefrontNeg D c (Iio 0) η β := by
  have hlem := lemma1_wavefront hD hw hβ0
  obtain ⟨_, _, hη_mono, hβ_anti, hode, hweak, hlbc, _⟩ := isWavefront_iff.mp hw
  obtain ⟨hβ_cont, hβ_ac, hβ_ae, hβ_loc, hβ_test⟩ := isBacteriaWeak_iff.mp hweak
  have hη_nc : NonConstantOn η (Iio 0) := nonConstantOn_iff.mpr
    ⟨-2, by norm_num, -1, by norm_num, ne_of_lt
      ((strictMono_of_deriv_pos fun ξ ↦ (hlem.2.2.2.2.1 ξ).1) (by norm_num))⟩
  have hβ_nc : NonConstantOn β (Iio 0) := by
    rw [nonConstantOn_iff]
    refine ⟨-2, by norm_num, -1, by norm_num, ne_of_gt ?_⟩
    have hτ_sub : Iic 0 ⊆ ltThresholdSet (waveThreshold β) :=
      Iic_zero_subset_ltThresholdSet hlem.1
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope β (by norm_num : (-2 : ℝ) < -1)
      (hβ_cont.mono (subset_univ _)) (fun x hx ↦
        (hlem.2.2.2.2.2 x (hτ_sub (mem_Iic.mpr (by linarith [hx.2])))).1.differentiableWithinAt)
    have hd_neg := (hlem.2.2.2.2.2 ξ (hτ_sub (mem_Iic.mpr (by linarith [hξ.2])))).2.1
    rw [hslope] at hd_neg; norm_num at hd_neg; linarith
  have hweak_Iio : IsBacteriaWeak D c (Iio 0) η β := by
    rw [isBacteriaWeak_iff]
    refine ⟨hβ_cont.mono (subset_univ _), hβ_ac.mono (subset_univ _),
      ae_restrict_of_ae_restrict_of_subset (subset_univ _) hβ_ae,
      hβ_loc.mono_set (subset_univ _), fun ψ hψ hsupp hsub ↦ ?_⟩
    rw [isOpen_Iio.interior_eq] at hsub
    trans ∫ ξ in univ, ((D * η ξ * β ξ * deriv β ξ + c * β ξ) * deriv ψ ξ - η ξ * β ξ * ψ ξ)
    · refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
        (subset_univ _) (ae_of_all _ fun s hs ↦ ?_)).symm
      have hnot : s ∉ tsupport ψ := fun hmem ↦ hs.2 (hsub hmem)
      have hψ0 : ψ s = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hdψ0 : deriv ψ s = 0 := by
        have h0 : ψ =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := Filter.mem_of_superset
          ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot) fun y hy ↦
            image_eq_zero_of_notMem_tsupport hy
        simpa using h0.deriv_eq
      simp [hψ0, hdψ0]
    · exact hβ_test ψ hψ hsupp (by simp)
  exact isSemiWavefrontNeg_iff.mpr ⟨hη_nc, hβ_nc, hη_mono.monotoneOn _, hβ_anti.antitoneOn _,
    isNutrientODE_Iio_of_univ hode, hweak_Iio, hlbc⟩

/-- Lemma (`l:limits`) for every global wavefront `(η, β)` with `D > 0`. -/
theorem lemma_limits_wavefront {D c : ℝ} (hD : 0 < D) {η β : ℝ → ℝ}
    (hw : IsWavefront D c η β) :
    Tendsto (fun ξ ↦ deriv η ξ / η ξ) atBot (𝓝 (sigmaTwo c)) ∧
      Tendsto (deriv β) atBot (𝓝 0) ∧
      Tendsto (fun ξ ↦ (1 - β ξ) / η ξ) atBot
        (𝓝 (2 / (c ^ 2 + c * Real.sqrt (c ^ 2 + 4)) + 1)) := by
  obtain ⟨ξ₀, hβξ₀⟩ := exists_beta_pos_of_wavefront hw
  have hw' := hw.shift ξ₀
  have hβ0' : 0 < (fun ξ ↦ β (ξ + ξ₀)) 0 := by simpa using hβξ₀
  have hc : 0 < c := wavefront_speed_pos hw'
  have hsw' := isSemiWavefrontNeg_Iio_zero_of_wavefront hD hw' hβ0'
  have hβ_pos' : ∀ ξ < (0 : ℝ), 0 < β (ξ + ξ₀) :=
    fun ξ hξ ↦ lt_of_lt_of_le hβ0' ((isWavefront_iff.mp hw').2.2.2.1 hξ.le)
  have hshift_bot : Tendsto (fun ξ : ℝ ↦ ξ - ξ₀) atBot atBot :=
    Filter.tendsto_atBot_add_const_right atBot (-ξ₀) tendsto_id
  have hC2η : ContDiff ℝ 2 η :=
    contDiffOn_univ.mp (isNutrientODE_iff.mp (isWavefront_iff.mp hw).2.2.2.2.1).1
  have hprops' := semiWavefront_Iio_props hD hc hsw' hβ_pos'
  refine ⟨?_, ?_, ?_⟩
  · refine ((semiWavefront_tendsto_deriv_eta_div_eta hD hc hsw' hβ_pos').comp hshift_bot).congr
      fun ξ ↦ ?_
    have hdiff : DifferentiableAt ℝ η ((ξ - ξ₀) + ξ₀) :=
      (hC2η.differentiable (by norm_num)).differentiableAt
    have hd := (hdiff.hasDerivAt.comp (ξ - ξ₀) ((hasDerivAt_id (ξ - ξ₀)).add_const ξ₀)).deriv
    dsimp [Function.comp_def] at hd ⊢
    rw [hd, sub_add_cancel, mul_one]
  · refine ((semiWavefront_tendsto_deriv_beta_atBot hD hc hsw' hβ_pos').comp hshift_bot).congr'
      (Filter.mem_of_superset (eventually_lt_atBot ξ₀) fun ξ hξ ↦ ?_)
    have hdiff' : DifferentiableAt ℝ (fun s ↦ β (s + ξ₀)) (ξ - ξ₀) :=
      (hprops'.2.2 (ξ - ξ₀) (sub_neg.mpr hξ)).2.2.2.2.1
    have hdiff : DifferentiableAt ℝ β ((ξ - ξ₀) + ξ₀) := by
      have h1 := hdiff'.comp ξ ((differentiableAt_id).sub_const ξ₀)
      rw [sub_add_cancel]
      convert h1 using 1; ext s; simp
    have hd := (hdiff.hasDerivAt.comp (ξ - ξ₀) ((hasDerivAt_id (ξ - ξ₀)).add_const ξ₀)).deriv
    simpa [Function.comp_def, sub_add_cancel] using hd
  · refine ((semiWavefront_tendsto_one_sub_beta_div_eta hD hc hsw' hβ_pos').comp hshift_bot).congr
      fun ξ ↦ by simp

/-- Global upper bound `η'(ξ) / η(ξ) ≤ σ₂ = 2 / (c + √(c² + 4))` (`eq-nnp`) for every global
wavefront. -/
theorem wavefront_deriv_eta_div_eta_le {D c : ℝ} (hD : 0 < D) {η β : ℝ → ℝ}
    (hw : IsWavefront D c η β) :
    ∀ ξ : ℝ, deriv η ξ / η ξ ≤ sigmaTwo c := by
  obtain ⟨ξ₀, hβξ₀⟩ := exists_beta_pos_of_wavefront hw
  have hlem' := lemma1_wavefront hD (hw.shift ξ₀) (by simpa using hβξ₀)
  have hc : 0 < c := hlem'.2.2.2.1.2.2.2
  have hC2η : ContDiff ℝ 2 η :=
    contDiffOn_univ.mp (isNutrientODE_iff.mp (isWavefront_iff.mp hw).2.2.2.2.1).1
  have hη_pos : ∀ ξ : ℝ, 0 < η ξ := fun ξ ↦ by
    simpa [sub_add_cancel] using (hlem'.2.2.2.2.1 (ξ - ξ₀)).2.2.1
  have hdη_pos : ∀ ξ : ℝ, 0 < deriv η ξ := fun ξ ↦ by
    have hdiff : DifferentiableAt ℝ η ((ξ - ξ₀) + ξ₀) :=
      (hC2η.differentiable (by norm_num)).differentiableAt
    have hd : deriv (fun s ↦ η (s + ξ₀)) (ξ - ξ₀) = deriv η ξ := by
      simpa [Function.comp_def, sub_add_cancel] using
        (hdiff.hasDerivAt.comp (ξ - ξ₀) ((hasDerivAt_id (ξ - ξ₀)).add_const ξ₀)).deriv
    rw [← hd]; exact (hlem'.2.2.2.2.1 (ξ - ξ₀)).1
  intro ξ
  refine le_of_forall_gt_imp_ge_of_dense fun lam hlam ↦ ?_
  have hu_deriv := hasDerivAt_deriv_eta_div_eta
    (isNutrientODE_Iio_of_univ (a := ξ + 1) (isWavefront_iff.mp hw).2.2.2.2.1) (fun s _ ↦ hη_pos s)
  exact (riccati_lt_of_gt_sigmaTwo hc hlam (fun s hs ↦ (hu_deriv s hs).differentiableAt)
    (fun s _ ↦ div_pos (hdη_pos s) (hη_pos s))
    (fun s hs ↦ by rw [(hu_deriv s hs).deriv]; linarith [(wavefront_beta_bounds hw s).2])
    ξ (by linarith)).le

/-- Proposition (`prop-bound`, `eq-nb`): every global wavefront satisfies
`waveBoundConst c * (1 - β ξ) ≤ η ξ` for all `ξ ∈ ℝ`. -/
theorem wavefront_lower_bound {D c : ℝ} (hD : 0 < D) {η β : ℝ → ℝ}
    (hw : IsWavefront D c η β) :
    ∀ ξ : ℝ, waveBoundConst c * (1 - β ξ) ≤ η ξ := by
  have hmain : ∀ {η' β' : ℝ → ℝ}, IsWavefront D c η' β' → 0 < β' 0 →
      ∀ ξ : ℝ, waveBoundConst c * (1 - β' ξ) ≤ η' ξ := by
    intro η' β' hw' hβ0'
    have hlem := lemma1_wavefront hD hw' hβ0'
    have hfi := wavefront_first_integral hD hw' hβ0'
    have hle_σ := wavefront_deriv_eta_div_eta_le hD hw'
    have hc : 0 < c := hlem.2.2.2.1.2.2.2
    have hL_pos : 0 < waveBoundConst c := waveBoundConst_pos hc
    have hlt_bound : ∀ ξ ∈ ltThresholdSet (waveThreshold β'),
        waveBoundConst c * (1 - β' ξ) ≤ η' ξ := fun ξ hξ ↦ by
      have hη_pos : 0 < η' ξ := (hlem.2.2.2.2.1 ξ).2.2.1
      have hp := hlem.2.2.2.2.2 ξ hξ
      have hflux_neg : D * η' ξ * β' ξ * deriv β' ξ < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (mul_pos hD hη_pos) hp.2.2.1) hp.2.1
      have h2 : deriv η' ξ ≤ sigmaTwo c * η' ξ := (div_le_iff₀ hη_pos).mp (hle_σ ξ)
      have h3 : 1 - β' ξ ≤ (1 + sigmaTwo c / c) * η' ξ := by
        have h4 : c * (1 - β' ξ) ≤ c * ((1 + sigmaTwo c / c) * η' ξ) := by
          have : c * ((1 + sigmaTwo c / c) * η' ξ) = (c + sigmaTwo c) * η' ξ := by
            field_simp [hc.ne']
          linarith [hfi ξ hξ]
        exact le_of_mul_le_mul_left h4 hc
      rw [← inv_waveBoundConst_eq hc] at h3
      have h5 := mul_le_mul_of_nonneg_left h3 hL_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul] at h5
    intro ξ
    by_cases hmem : ξ ∈ ltThresholdSet (waveThreshold β')
    · exact hlt_bound ξ hmem
    · have hne : waveThreshold β' ≠ ⊤ := fun htop ↦ by simp [htop] at hmem
      lift (waveThreshold β') to ℝ≥0 using hne with t ht
      rw [ltThresholdSet_coe, mem_Iio, not_lt] at hmem
      have hη_cont : Continuous η' :=
        (contDiffOn_univ.mp (isNutrientODE_iff.mp (isWavefront_iff.mp hw').2.2.2.2.1).1).continuous
      have hβ_cont : Continuous β' :=
        continuousOn_univ.mp (isBacteriaWeak_iff.mp (isWavefront_iff.mp hw').2.2.2.2.2.1).1
      have ht_le : waveBoundConst c * (1 - β' t) ≤ η' t := le_of_tendsto_of_tendsto
        ((tendsto_const_nhds.sub
          (hβ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).const_mul _)
        (hη_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.mem_of_superset self_mem_nhdsWithin fun s hs ↦
          hlt_bound s (by rw [ltThresholdSet_coe]; exact hs))
      have hβt : β' t = 0 := apply_waveThreshold_eq_zero ht.symm hβ_cont.continuousAt hβ0'
        hβ_cont.continuousAt (wavefront_beta_bounds hw' t).1
      have hβξ : β' ξ = 0 := (eq_or_lt_of_le hmem).elim (fun h ↦ h ▸ hβt)
        (fun hlt ↦ eq_zero_of_gt_waveThreshold ht.symm hlt (wavefront_beta_bounds hw' ξ).1)
      rw [hβt] at ht_le; rw [hβξ]
      exact ht_le.trans ((isWavefront_iff.mp hw').2.2.1 hmem)
  obtain ⟨ξ₀, hβξ₀⟩ := exists_beta_pos_of_wavefront hw
  intro ξ; simpa [sub_add_cancel] using hmain (hw.shift ξ₀) (by simpa using hβξ₀) (ξ - ξ₀)

end WavefrontLimitsAndBounds

section SpeedLowerBound

/-- Proposition (`est-c`): every global wavefront with `D > 0` satisfies
`max 0 (√(D / 15) - 1) < c`. -/
theorem wavefront_speed_lower_bound {D c : ℝ} (hD : 0 < D) {η β : ℝ → ℝ}
    (hw : IsWavefront D c η β) :
    max 0 (Real.sqrt (D / 15) - 1) < c := by
  have hmain : ∀ {η' β' : ℝ → ℝ}, IsWavefront D c η' β' → 0 < β' 0 →
      max 0 (Real.sqrt (D / 15) - 1) < c := by
    intro η' β' hw' hβ0'
    have hlem := lemma1_wavefront hD hw' hβ0'
    have hfi := wavefront_first_integral hD hw' hβ0'
    have hC2β := wavefront_contDiffOn_two hD hw' hβ0'
    have hlb := wavefront_lower_bound hD hw'
    have hc : 0 < c := hlem.2.2.2.1.2.2.2
    have hL_pos : 0 < waveBoundConst c := waveBoundConst_pos hc
    set τ := waveThreshold β'
    set J := ltThresholdSet τ
    have hJ_open : IsOpen J := isOpen_ltThresholdSet τ
    have hC2η : ContDiff ℝ 2 η' :=
      contDiffOn_univ.mp (isNutrientODE_iff.mp (isWavefront_iff.mp hw').2.2.2.2.1).1
    have hode_eq : ∀ s : ℝ, deriv (deriv η') s + c * deriv η' s = η' s * β' s := fun s ↦ by
      have h0 := (isNutrientODE_iff.mp (isWavefront_iff.mp hw').2.2.2.2.1).2 s (mem_univ _)
      simp only [derivWithin_univ] at h0; linarith
    have hβ_cont : Continuous β' :=
      continuousOn_univ.mp (isBacteriaWeak_iff.mp (isWavefront_iff.mp hw').2.2.2.2.2.1).1
    have hdβ_cont : ContinuousOn (deriv β') J :=
      (hC2β.derivWithin hJ_open.uniqueDiffOn
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn.congr fun s hs ↦
          (derivWithin_of_isOpen hJ_open hs).symm
    set F : ℝ → ℝ := fun s ↦ D * η' s * β' s * deriv β' s
    set P : ℝ → ℝ := fun y ↦ y ^ 3 / 3 - y ^ 4 / 2 + y ^ 5 / 5
    have hF_deriv : ∀ s ∈ J, HasDerivAt F (-c * deriv β' s - η' s * β' s) s := by
      intro s hs
      have hcongr : F =ᶠ[𝓝 s] fun t ↦ c * (1 - β' t) - (deriv η' t + c * η' t) :=
        Filter.mem_of_superset (hJ_open.mem_nhds hs) fun t ht ↦ by dsimp [F]; linarith [hfi t ht]
      have hdβ : HasDerivAt β' (deriv β' s) s := (hlem.2.2.2.2.2 s hs).1.hasDerivAt
      have hdη0 := (hC2η.differentiable (by norm_num)).differentiableAt (x := s) |>.hasDerivAt
      have hdη1 := ((ContDiff.deriv' hC2η).differentiable one_ne_zero).differentiableAt (x := s)
        |>.hasDerivAt
      have h1 : HasDerivAt (fun t ↦ c * (1 - β' t)) (-c * deriv β' s) s :=
        (((hasDerivAt_const s (1 : ℝ)).sub hdβ).const_mul c).congr_deriv (by ring)
      have h2 := (hdη1.add (hdη0.const_mul c)).congr_deriv (hode_eq s)
      exact (h1.sub h2).congr_of_eventuallyEq hcongr
    have hsub_J : ∀ {a b : ℝ}, b ∈ J → a ≤ b → Icc a b ⊆ J := fun hb _ s hs ↦
      mem_ltThresholdSet_iff.mpr fun t ht ↦ lt_of_le_of_lt hs.2 (mem_ltThresholdSet_iff.mp hb t ht)
    have hcomp_ineq : ∀ {a b : ℝ}, b ∈ J → a ≤ b →
        D * waveBoundConst c ^ 2 * (P (β' a) - P (β' b)) ≤
          c * (c + F b * β' b - F a * β' a + c / 2 * (β' b ^ 2 - β' a ^ 2)) +
            F b ^ 2 / 2 - F a ^ 2 / 2 := by
      intro a b hb hab
      have hIcc : Icc a b ⊆ J := hsub_J hb hab
      have huIcc : uIcc a b ⊆ J := by rwa [uIcc_of_le hab]
      have hdβ_uIcc : ContinuousOn (deriv β') (uIcc a b) := hdβ_cont.mono huIcc
      have hη_uIcc : ContinuousOn η' (uIcc a b) := hC2η.continuous.continuousOn
      have hβ_uIcc : ContinuousOn β' (uIcc a b) := hβ_cont.continuousOn
      have hI1_cont : ContinuousOn (fun s ↦ D * η' s * β' s * deriv β' s ^ 2) (uIcc a b) :=
        (((continuousOn_const.mul hη_uIcc).mul hβ_uIcc).mul (hdβ_uIcc.pow 2))
      have hI2_cont : ContinuousOn (fun s ↦ η' s * β' s ^ 2) (uIcc a b) :=
        hη_uIcc.mul (hβ_uIcc.pow 2)
      have hI4_cont : ContinuousOn (fun s ↦ D * (-deriv β' s) * η' s ^ 2 * β' s ^ 2) (uIcc a b) :=
        (((continuousOn_const.mul hdβ_uIcc.neg).mul (hη_uIcc.pow 2)).mul (hβ_uIcc.pow 2))
      have hI5_cont : ContinuousOn
          (fun s ↦ D * (-deriv β' s) * (waveBoundConst c * (1 - β' s)) ^ 2 * β' s ^ 2)
          (uIcc a b) :=
        (((continuousOn_const.mul hdβ_uIcc.neg).mul
          ((continuousOn_const.mul (continuousOn_const.sub hβ_uIcc)).pow 2)).mul (hβ_uIcc.pow 2))
      have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ F s * β' s + c * (β' s ^ 2 / 2))
        (f' := fun s ↦ D * η' s * β' s * deriv β' s ^ 2 - η' s * β' s ^ 2)
        (fun s hs ↦ by
          have hdβ := (hlem.2.2.2.2.2 s (huIcc hs)).1.hasDerivAt
          have h2 : HasDerivAt (fun t ↦ c * (β' t ^ 2 / 2)) (c * β' s * deriv β' s) s :=
            (((hdβ.pow 2).div_const 2).const_mul c).congr_deriv (by ring)
          refine (((hF_deriv s (huIcc hs)).mul hdβ).add h2).congr_deriv ?_
          dsimp [F]; ring)
        (hI1_cont.sub hI2_cont).intervalIntegrable
      have hηβ2_le_c : ∫ s in a..b, η' s * β' s ^ 2 ≤ c := by
        have hstep1 : ∫ s in a..b, η' s * β' s ^ 2 ≤ ∫ s in a..b, η' s * β' s :=
          intervalIntegral.integral_mono_on hab hI2_cont.intervalIntegrable
            (hη_uIcc.mul hβ_uIcc).intervalIntegrable fun s hs ↦ by
              have hp := hlem.2.2.2.2.2 s (hIcc hs)
              have hsq : β' s ^ 2 ≤ β' s := by nlinarith [hp.2.2.1, hp.2.2.2]
              exact mul_le_mul_of_nonneg_left hsq (hlem.2.2.2.2.1 s).2.2.1.le
        have hstep2 : ∫ s in a..b, η' s * β' s ≤ ∫ s : ℝ, η' s * β' s := by
          rw [intervalIntegral.integral_of_le hab]
          exact setIntegral_le_integral hlem.2.2.2.1.1 (ae_of_all _ fun s ↦
            mul_nonneg (hlem.2.2.2.2.1 s).2.2.1.le (wavefront_beta_bounds hw' s).1)
        linarith [hlem.2.2.2.1.2.1]
      have hbound1 : ∫ s in a..b, D * η' s * β' s * deriv β' s ^ 2 ≤
          c + F b * β' b - F a * β' a + c / 2 * (β' b ^ 2 - β' a ^ 2) := by
        rw [intervalIntegral.integral_sub hI1_cont.intervalIntegrable hI2_cont.intervalIntegrable]
          at hftc1
        linarith
      have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ F s ^ 2 / 2)
        (f' := fun s ↦ -c * (D * η' s * β' s * deriv β' s ^ 2) +
          D * (-deriv β' s) * η' s ^ 2 * β' s ^ 2)
        (fun s hs ↦ (((hF_deriv s (huIcc hs)).pow 2).div_const 2).congr_deriv (by dsimp [F]; ring))
        ((continuousOn_const.mul hI1_cont).add hI4_cont).intervalIntegrable
      have heq2 : ∫ s in a..b, D * (-deriv β' s) * η' s ^ 2 * β' s ^ 2 =
          c * (∫ s in a..b, D * η' s * β' s * deriv β' s ^ 2) + F b ^ 2 / 2 - F a ^ 2 / 2 := by
        rw [intervalIntegral.integral_add (hI1_cont.intervalIntegrable.const_mul (-c))
          hI4_cont.intervalIntegrable, intervalIntegral.integral_const_mul] at hftc2
        linarith
      have hftc3 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ -(D * waveBoundConst c ^ 2 * P (β' s)))
        (f' := fun s ↦ D * (-deriv β' s) * (waveBoundConst c * (1 - β' s)) ^ 2 * β' s ^ 2)
        (fun s hs ↦ by
          have hdβ := (hlem.2.2.2.2.2 s (huIcc hs)).1.hasDerivAt
          have hdP : HasDerivAt P ((1 - β' s) ^ 2 * β' s ^ 2) (β' s) :=
            ((((hasDerivAt_pow 3 (β' s)).div_const 3).sub
              ((hasDerivAt_pow 4 (β' s)).div_const 2)).add
              ((hasDerivAt_pow 5 (β' s)).div_const 5)).congr_deriv (by ring)
          exact (((hdP.comp s hdβ).const_mul (D * waveBoundConst c ^ 2)).neg).congr_deriv (by ring))
        hI5_cont.intervalIntegrable
      have hcomp_int : ∫ s in a..b,
            D * (-deriv β' s) * (waveBoundConst c * (1 - β' s)) ^ 2 * β' s ^ 2 ≤
          ∫ s in a..b, D * (-deriv β' s) * η' s ^ 2 * β' s ^ 2 :=
        intervalIntegral.integral_mono_on hab hI5_cont.intervalIntegrable
          hI4_cont.intervalIntegrable fun s hs ↦ by
          have hp := hlem.2.2.2.2.2 s (hIcc hs)
          have h1 : 0 ≤ waveBoundConst c * (1 - β' s) :=
            mul_nonneg hL_pos.le (sub_pos.mpr hp.2.2.2).le
          have hsq : (waveBoundConst c * (1 - β' s)) ^ 2 ≤ η' s ^ 2 :=
            sq_le_sq' (by linarith [hlb s]) (hlb s)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq (mul_nonneg hD.le (neg_pos.mpr hp.2.1).le)) (sq_nonneg _)
      nlinarith
    have hP_cont : Continuous P := by fun_prop
    have hP1 : P 1 = 1 / 30 := by dsimp [P]; norm_num
    have hP0 : P 0 = 0 := by dsimp [P]; norm_num
    have hβ_bot : Tendsto β' atBot (𝓝 1) :=
      (hasLeftBC_iff.mp (isWavefront_iff.mp hw').2.2.2.2.2.2.1).2
    have hF_bot : Tendsto F atBot (𝓝 0) := by
      have h0 : Tendsto (fun s ↦ D * β' s * (η' s * deriv β' s)) atBot (𝓝 (D * 1 * 0)) :=
        (hβ_bot.const_mul D).mul hlem.2.1.2
      simpa [F, mul_assoc, mul_left_comm] using h0
    have hfixed_b : ∀ b ∈ J, D * waveBoundConst c ^ 2 * (1 / 30 - P (β' b)) ≤
        c * (c + F b * β' b + c / 2 * (β' b ^ 2 - 1)) + F b ^ 2 / 2 := by
      intro b hb
      have hlhs : Tendsto (fun a ↦ D * waveBoundConst c ^ 2 * (P (β' a) - P (β' b))) atBot
          (𝓝 (D * waveBoundConst c ^ 2 * (1 / 30 - P (β' b)))) := by
        simpa [hP1, Function.comp_def] using
          (((hP_cont.tendsto 1).comp hβ_bot).sub tendsto_const_nhds).const_mul
            (D * waveBoundConst c ^ 2)
      have hrhs : Tendsto (fun a ↦
          c * (c + F b * β' b - F a * β' a + c / 2 * (β' b ^ 2 - β' a ^ 2)) +
            F b ^ 2 / 2 - F a ^ 2 / 2) atBot
          (𝓝 (c * (c + F b * β' b + c / 2 * (β' b ^ 2 - 1)) + F b ^ 2 / 2)) := by
        have h1 : Tendsto (fun a ↦ F a * β' a) atBot (𝓝 0) := by simpa using hF_bot.mul hβ_bot
        have h2 : Tendsto (fun a ↦ β' b ^ 2 - β' a ^ 2) atBot (𝓝 (β' b ^ 2 - 1)) := by
          simpa using tendsto_const_nhds.sub (hβ_bot.pow 2)
        have h3 : Tendsto (fun a ↦ F a ^ 2 / 2) atBot (𝓝 0) := by
          simpa using (hF_bot.pow 2).div_const 2
        have htot := ((((tendsto_const_nhds (x := c + F b * β' b)).sub h1).add
          (h2.const_mul (c / 2))).const_mul c).add ((tendsto_const_nhds (x := F b ^ 2 / 2)).sub h3)
        have hval : c * (c + F b * β' b - 0 + c / 2 * (β' b ^ 2 - 1)) + (F b ^ 2 / 2 - 0) =
            c * (c + F b * β' b + c / 2 * (β' b ^ 2 - 1)) + F b ^ 2 / 2 := by ring
        rw [hval] at htot; exact htot.congr fun a ↦ by ring
      exact le_of_tendsto_of_tendsto hlhs hrhs
        (Filter.mem_of_superset (eventually_le_atBot b) fun a ha ↦ hcomp_ineq hb ha)
    have hτ_filt : (thresholdLeftFilter τ).NeBot := thresholdLeftFilter_neBot τ
    have hmem_J : ∀ᶠ b in thresholdLeftFilter τ, b ∈ J := by
      rcases eq_or_ne τ ⊤ with htop | hne
      · simp [J, htop]
      · lift τ to ℝ≥0 using hne with t ht
        have hJ_eq : J = Iio (t : ℝ) := by dsimp [J]; rw [← ht, ltThresholdSet_coe]
        rw [hJ_eq, thresholdLeftFilter_coe]; exact self_mem_nhdsWithin
    have hβ_τ : Tendsto β' (thresholdLeftFilter τ) (𝓝 0) := by
      rcases eq_or_ne τ ⊤ with htop | hne
      · rw [htop, thresholdLeftFilter_top]
        exact (hasRightBC_iff.mp (isWavefront_iff.mp hw').2.2.2.2.2.2.2).2
      · lift τ to ℝ≥0 using hne with t ht
        rw [thresholdLeftFilter_coe]
        have hβt := apply_waveThreshold_eq_zero ht.symm hβ_cont.continuousAt hβ0'
          hβ_cont.continuousAt (wavefront_beta_bounds hw' t).1
        exact hβt ▸ hβ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hF_τ : Tendsto F (thresholdLeftFilter τ) (𝓝 0) := by
      have hη_τ : ∃ η_lim : ℝ, Tendsto η' (thresholdLeftFilter τ) (𝓝 η_lim) := by
        rcases eq_or_ne τ ⊤ with htop | hne
        · rw [htop, thresholdLeftFilter_top]
          exact ⟨1, (hasRightBC_iff.mp (isWavefront_iff.mp hw').2.2.2.2.2.2.2).1⟩
        · lift τ to ℝ≥0 using hne with t ht
          rw [thresholdLeftFilter_coe]
          exact ⟨η' t, hC2η.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
      obtain ⟨η_lim, hη_lim⟩ := hη_τ
      have h0 : Tendsto (fun b ↦ D * η' b * (β' b * deriv β' b)) (thresholdLeftFilter τ)
          (𝓝 (D * η_lim * 0)) := (hη_lim.const_mul D).mul hlem.2.2.1.2
      simpa [F, mul_assoc] using h0
    have hfinal_ineq : D * waveBoundConst c ^ 2 / 30 ≤ c ^ 2 / 2 := by
      have hlhs : Tendsto (fun b ↦ D * waveBoundConst c ^ 2 * (1 / 30 - P (β' b)))
          (thresholdLeftFilter τ) (𝓝 (D * waveBoundConst c ^ 2 / 30)) := by
        have h0 := ((tendsto_const_nhds (x := (1 / 30 : ℝ))).sub
          ((hP_cont.tendsto 0).comp hβ_τ)).const_mul (D * waveBoundConst c ^ 2)
        rw [show D * waveBoundConst c ^ 2 * (1 / 30 - P 0) =
          D * waveBoundConst c ^ 2 / 30 by rw [hP0]; ring] at h0
        simpa [Function.comp_def] using h0
      have hrhs : Tendsto (fun b ↦
          c * (c + F b * β' b + c / 2 * (β' b ^ 2 - 1)) + F b ^ 2 / 2)
          (thresholdLeftFilter τ) (𝓝 (c ^ 2 / 2)) := by
        have h1 : Tendsto (fun b ↦ F b * β' b) (thresholdLeftFilter τ) (𝓝 0) := by
          simpa using hF_τ.mul hβ_τ
        have h2 : Tendsto (fun b ↦ β' b ^ 2 - 1) (thresholdLeftFilter τ) (𝓝 (-1)) := by
          simpa using (hβ_τ.pow 2).sub tendsto_const_nhds
        have h3 : Tendsto (fun b ↦ F b ^ 2 / 2) (thresholdLeftFilter τ) (𝓝 0) := by
          simpa using (hF_τ.pow 2).div_const 2
        have htot := ((((tendsto_const_nhds (x := c)).add h1).add
          (h2.const_mul (c / 2))).const_mul c).add h3
        rwa [show c * (c + 0 + c / 2 * (-1)) + 0 = c ^ 2 / 2 by ring] at htot
      exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.mem_of_superset hmem_J hfixed_b)
    have hdiv15 : D / 15 ≤ (c + sigmaTwo c) ^ 2 := by
      have h2 : D / 15 ≤ (c * (waveBoundConst c)⁻¹) ^ 2 := by
        rw [← div_eq_mul_inv, div_pow]
        exact (le_div_iff₀ (sq_pos_of_pos hL_pos)).mpr (by linarith)
      rwa [show c * (waveBoundConst c)⁻¹ = c + sigmaTwo c by
        rw [inv_waveBoundConst_eq hc]; field_simp [hc.ne']] at h2
    have hlt_sq : D / 15 < (c + 1) ^ 2 :=
      lt_of_le_of_lt hdiv15 (by nlinarith [sigmaTwo_pos hc, sigmaTwo_lt_one hc])
    exact max_lt hc (by linarith [(Real.sqrt_lt' (by linarith : (0 : ℝ) < c + 1)).mpr hlt_sq])
  obtain ⟨ξ₀, hβξ₀⟩ := exists_beta_pos_of_wavefront hw
  exact hmain (hw.shift ξ₀) (by simpa using hβξ₀)

end SpeedLowerBound

end Papers.arxiv_2407_10218
