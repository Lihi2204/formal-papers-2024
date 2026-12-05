module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming-Sheng Liu, Hao XU, "On the elliptic
   harmonic mappings and sense-preserving harmonic mappings", arXiv:2404.07666,
   https://arxiv.org/abs/2404.07666, DOI: https://doi.org/10.1007/s00605-024-02019-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Basic
public import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
public import Papers.arxiv_2404_07666.Classes

import PaperLib.Analysis.HarmonicMapping.Bloch
import PaperLib.Analysis.UnivalentFunctions.Subordination
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2404_07666.KeyLemmas
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Theorem A: Sharp Bounded-Stretch Harmonic Landau Theorem

This module proves Theorem A (`HLP-lem1`) from Section 1 of M.-S. Liu and H. Xu,
*On the elliptic harmonic mappings and sense-preserving harmonic mappings*
(`main.tex`, lines 369–381):

1. **Unit-stretch case (`Λ_f ≤ 1`)** (`Papers.arxiv_2404_07666.landau_bounded_stretch_one`,
   sharpness `Papers.arxiv_2404_07666.landau_bounded_stretch_one_sharp`): a harmonic mapping `f`
   on `Metric.ball 0 1` with `f 0 = 0`, `minDirectionalStretch f 0 = 1`, and
   `maxDirectionalStretch f z ≤ 1` is univalent on `Metric.ball 0 1` and covers `Metric.ball 0 1`.
2. **General-stretch case (`Λ_f < Λ`)** (`Papers.arxiv_2404_07666.landau_bounded_stretch`,
   sharpness `Papers.arxiv_2404_07666.landau_bounded_stretch_sharp`): if
   `maxDirectionalStretch f z < Λ` on `Metric.ball 0 1`, then `1 < Λ`, `f` is univalent on
   `Metric.ball 0 (1 / Λ)`, and `f` covers the schlicht disk
   `Metric.ball 0 (Λ + (Λ^3 - Λ) * ln (1 - 1 / Λ^2))`, sharply attained by
   `Papers.arxiv_2404_07666.landauBoundedStretchExtremal Λ`.

## Main declarations

* `Papers.arxiv_2404_07666.landau_bounded_stretch_one`,
  `Papers.arxiv_2404_07666.landau_bounded_stretch_one_sharp`: Theorem A, Part 1 (`Λ_f ≤ 1`).
* `Papers.arxiv_2404_07666.landau_bounded_stretch`,
  `Papers.arxiv_2404_07666.landau_bounded_stretch_sharp`: Theorem A, Part 2 (`Λ_f < Λ`).

## Source correspondence

Corresponds to `main.tex`, Section 1, Theorem A (`\label{HLP-lem1}`,
lines 369–381): `landau_bounded_stretch_one`, `landau_bounded_stretch`,
`landau_bounded_stretch_one_sharp`, `landau_bounded_stretch_sharp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_07666

open Complex Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate Topology

section TheoremA

private lemma one_sub_conj_mul_ne_zeroA {a z : ℂ} (h : ‖a‖ * ‖z‖ < 1) : 1 - conj a * z ≠ 0 := by
  intro h0
  have h1 : ‖conj a * z‖ = 1 := by
    rw [sub_eq_zero] at h0
    simp [← h0]
  rw [norm_mul, RCLike.norm_conj] at h1
  exact h.ne h1

private lemma norm_mobius_le_oneA {a z : ℂ} (ha : ‖a‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (h : ‖a‖ * ‖z‖ < 1) : ‖(z - a) / (1 - conj a * z)‖ ≤ 1 := by
  have hden : 0 < ‖1 - conj a * z‖ := norm_pos_iff.mpr (one_sub_conj_mul_ne_zeroA h)
  have hid : ‖1 - conj a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im,
      one_re, one_im]
    ring
  have hnn : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z])
  rw [norm_div, div_le_one hden]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- **Theorem A, Part 1 (`Λ_f ≤ 1`)**: if `f` is harmonic on `Metric.ball 0 1` with
`f 0 = 0`, `minDirectionalStretch f 0 = 1`, and `maxDirectionalStretch f z ≤ 1` for all
`z ∈ Metric.ball 0 1`, then `f` is univalent on `Metric.ball 0 1` and `f '' Metric.ball 0 1`
equals (and hence contains the schlicht disk) `Metric.ball 0 1`. -/
theorem landau_bounded_stretch_one {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball 0 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hmax : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ 1) :
    Set.InjOn f (ball 0 1) ∧ IsSchlichtDisk f 0 1 ∧ ball (0 : ℂ) 1 ⊆ f '' ball 0 1 := by
  obtain ⟨h, g, hh, hg, hg0, hfg⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hh0 : h 0 = 0 := by
    have := hfg 0 h0
    rw [hf0, hg0, map_zero, add_zero] at this
    exact this.symm
  have hf_diff_h : DifferentiableOn ℂ h (ball 0 1) := hh.differentiableOn
  have hf_diff_g : DifferentiableOn ℂ g (ball 0 1) := hg.differentiableOn
  have hlam0' : |‖deriv h 0‖ - ‖deriv g 0‖| = 1 := by
    have hev : f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ h z + conj (g z) :=
      eventually_of_mem (isOpen_ball.mem_nhds h0) hfg
    rw [minDirectionalStretch_apply, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj (hh 0 h0).differentiableAt (hg 0 h0).differentiableAt,
      planarWirtingerDerivBar_add_conj (hh 0 h0).differentiableAt (hg 0 h0).differentiableAt,
      norm_conj] at hlam0
    exact hlam0
  have hmax_hg : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ + ‖deriv g z‖ ≤ 1 := fun z hz ↦ by
    have hev : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) hfg
    have hhz := hmax z hz
    rw [maxDirectionalStretch_apply, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
      planarWirtingerDerivBar_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
      norm_conj] at hhz
    exact hhz
  have hf_const : ∀ μ : ℂ, ‖μ‖ = 1 → EqOn (fun z ↦ deriv h z + μ * deriv g z)
      (fun _ ↦ deriv h 0 + μ * deriv g 0) (ball 0 1) := by
    intro μ hμ
    let Fμ : ℂ → ℂ := fun z ↦ deriv h z + μ * deriv g z
    have hFμ_diff : DifferentiableOn ℂ Fμ (ball 0 1) :=
      (hf_diff_h.deriv isOpen_ball).add ((hf_diff_g.deriv isOpen_ball).const_mul μ)
    have hFμ_le : ∀ z ∈ ball (0 : ℂ) 1, ‖Fμ z‖ ≤ 1 := fun z hz ↦ by
      calc ‖Fμ z‖ ≤ ‖deriv h z‖ + ‖μ * deriv g z‖ := norm_add_le _ _
        _ = ‖deriv h z‖ + ‖deriv g z‖ := by rw [norm_mul, hμ, one_mul]
        _ ≤ 1 := hmax_hg z hz
    have hFμ0_ge : 1 ≤ ‖Fμ 0‖ := by
      have hrev := abs_norm_sub_norm_le (deriv h 0) (-(μ * deriv g 0))
      rw [sub_neg_eq_add, norm_neg, norm_mul, hμ, one_mul, hlam0'] at hrev
      exact hrev
    have hFμ0_eq : ‖Fμ 0‖ = 1 := le_antisymm (hFμ_le 0 h0) hFμ0_ge
    exact eq_const_of_exists_max hFμ_diff h0 fun z hz ↦ by
      simp only [Function.comp_apply, hFμ0_eq]; exact hFμ_le z hz
  have hh_deriv_const : ∀ z ∈ ball (0 : ℂ) 1, deriv h z = deriv h 0 := fun z hz ↦ by
    have h1 := hf_const 1 norm_one hz; have hm1 := hf_const (-1) (by simp) hz
    dsimp only at h1 hm1; linear_combination (h1 + hm1) / 2
  have hg_deriv_const : ∀ z ∈ ball (0 : ℂ) 1, deriv g z = deriv g 0 := fun z hz ↦ by
    have h1 := hf_const 1 norm_one hz; have hm1 := hf_const (-1) (by simp) hz
    dsimp only at h1 hm1; linear_combination (h1 - hm1) / 2
  have hh_eq : ∀ z ∈ ball (0 : ℂ) 1, h z = deriv h 0 * z := fun z hz ↦ by
    have hd_sub : ∀ w ∈ ball (0 : ℂ) 1, deriv (fun u ↦ h u - deriv h 0 * u) w = 0 := fun w hw ↦ by
      have hdw : HasDerivAt (fun u ↦ h u - deriv h 0 * u) (deriv h w - deriv h 0) w :=
        (hh w hw).differentiableAt.hasDerivAt.sub
          (by simpa using (hasDerivAt_id w).const_mul (deriv h 0))
      rw [hdw.deriv, hh_deriv_const w hw, sub_self]
    have hconst : h z - deriv h 0 * z = h 0 - deriv h 0 * 0 :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        (hf_diff_h.sub (differentiableOn_id.const_mul _)) hd_sub hz h0
    rw [hh0, mul_zero, sub_zero] at hconst; exact eq_of_sub_eq_zero hconst
  have hg_eq : ∀ z ∈ ball (0 : ℂ) 1, g z = deriv g 0 * z := fun z hz ↦ by
    have hd_sub : ∀ w ∈ ball (0 : ℂ) 1, deriv (fun u ↦ g u - deriv g 0 * u) w = 0 := fun w hw ↦ by
      have hdw : HasDerivAt (fun u ↦ g u - deriv g 0 * u) (deriv g w - deriv g 0) w :=
        (hg w hw).differentiableAt.hasDerivAt.sub
          (by simpa using (hasDerivAt_id w).const_mul (deriv g 0))
      rw [hdw.deriv, hg_deriv_const w hw, sub_self]
    have hconst : g z - deriv g 0 * z = g 0 - deriv g 0 * 0 :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        (hf_diff_g.sub (differentiableOn_id.const_mul _)) hd_sub hz h0
    rw [hg0, mul_zero, sub_zero] at hconst; exact eq_of_sub_eq_zero hconst
  have h_prod0 : ‖deriv h 0‖ * ‖deriv g 0‖ = 0 := by
    have hsum : ‖deriv h 0‖ + ‖deriv g 0‖ ≤ 1 := hmax_hg 0 h0
    have hsq : (‖deriv h 0‖ - ‖deriv g 0‖) ^ 2 = 1 := by rw [← sq_abs, hlam0', one_pow]
    nlinarith [norm_nonneg (deriv h 0), norm_nonneg (deriv g 0)]
  have hlin : (∃ a : ℂ, ‖a‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, f z = a * z) ∨
      (∃ b : ℂ, ‖b‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, f z = b * conj z) := by
    rcases mul_eq_zero.mp h_prod0 with hha | hga
    · have hhb : ‖deriv g 0‖ = 1 := by
        rw [hha, zero_sub, abs_neg, abs_of_nonneg (norm_nonneg _)] at hlam0'; exact hlam0'
      right; refine ⟨conj (deriv g 0), by simpa using hhb, fun z hz ↦ ?_⟩
      rw [hfg z hz, hh_eq z hz, hg_eq z hz, norm_eq_zero.mp hha, zero_mul, zero_add, map_mul]
    · have hha : ‖deriv h 0‖ = 1 := by
        rw [hga, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlam0'; exact hlam0'
      left; refine ⟨deriv h 0, hha, fun z hz ↦ ?_⟩
      rw [hfg z hz, hh_eq z hz, hg_eq z hz, norm_eq_zero.mp hga, zero_mul, map_zero, add_zero]
  rcases hlin with ⟨a, ha, hfa⟩ | ⟨b, hb, hfb⟩
  · have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
    have hinj : Set.InjOn f (ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
      rw [hfa z₁ hz₁, hfa z₂ hz₂] at heq; exact mul_left_cancel₀ ha_ne heq
    have hcov : ball (0 : ℂ) 1 ⊆ f '' ball 0 1 := fun w hw ↦ by
      have hw' : w / a ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_div, ha, div_one]; exact mem_ball_zero_iff.mp hw
      exact ⟨w / a, hw', by rw [hfa (w / a) hw']; exact mul_div_cancel₀ _ ha_ne⟩
    refine ⟨hinj, ⟨one_pos, ball (0 : ℂ) 1, Subset.rfl, isOpen_ball, isConnected_ball one_pos,
      hinj, ?_⟩, hcov⟩
    ext w; refine ⟨fun ⟨z, hz, hzw⟩ ↦ ?_, fun hw ↦ hcov hw⟩
    rw [← hzw, hfa z hz, mem_ball_zero_iff, norm_mul, ha, one_mul]; exact mem_ball_zero_iff.mp hz
  · have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)
    have hinj : Set.InjOn f (ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
      rw [hfb z₁ hz₁, hfb z₂ hz₂] at heq
      exact (starRingEnd ℂ).injective (mul_left_cancel₀ hb_ne heq)
    have hcov : ball (0 : ℂ) 1 ⊆ f '' ball 0 1 := fun w hw ↦ by
      have hw' : conj (w / b) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_conj, norm_div, hb, div_one]; exact mem_ball_zero_iff.mp hw
      exact ⟨conj (w / b), hw', by
        rw [hfb (conj (w / b)) hw', conj_conj]; exact mul_div_cancel₀ _ hb_ne⟩
    refine ⟨hinj, ⟨one_pos, ball (0 : ℂ) 1, Subset.rfl, isOpen_ball, isConnected_ball one_pos,
      hinj, ?_⟩, hcov⟩
    ext w; refine ⟨fun ⟨z, hz, hzw⟩ ↦ ?_, fun hw ↦ hcov hw⟩
    rw [← hzw, hfb z hz, mem_ball_zero_iff, norm_mul, hb, one_mul, norm_conj]
    exact mem_ball_zero_iff.mp hz

private lemma hasDerivAt_radialPrimA {Λ t : ℝ} (hΛ : 0 < Λ) (ht : t < Λ) :
    HasDerivAt (fun s : ℝ ↦ Λ ^ 2 * s + (Λ ^ 3 - Λ) * Real.log (1 - s / Λ))
      (Λ * (1 - Λ * t) / (Λ - t)) t := by
  have h_pos : 0 < 1 - t / Λ := by rw [sub_pos, div_lt_one hΛ]; exact ht
  have h1 : HasDerivAt (fun s : ℝ ↦ Λ ^ 2 * s) (Λ ^ 2) t := by
    simpa using (hasDerivAt_id t).const_mul (Λ ^ 2)
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s / Λ) (-Λ⁻¹) t := by
    simpa [div_eq_inv_mul] using ((hasDerivAt_id t).const_mul Λ⁻¹).const_sub 1
  have h3 : HasDerivAt (fun s : ℝ ↦ (Λ ^ 3 - Λ) * Real.log (1 - s / Λ))
      ((Λ ^ 3 - Λ) * (-Λ⁻¹ / (1 - t / Λ))) t :=
    (h2.log h_pos.ne').const_mul (Λ ^ 3 - Λ)
  convert h1.add h3 using 1
  have hsub : Λ - t ≠ 0 := (sub_pos.mpr ht).ne'
  have hsub' : 1 - t / Λ ≠ 0 := h_pos.ne'
  field_simp; ring

private lemma norm_deriv_sub_one_le_of_bound {Φ : ℂ → ℂ} {Λ : ℝ} {z : ℂ}
    (hΦ : DifferentiableOn ℂ Φ (ball 0 1)) (hΦ0 : deriv Φ 0 = 1) (hΛ : 1 < Λ)
    (hΦΛ : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv Φ w‖ ≤ Λ) (hz : z ∈ ball 0 1) :
    ‖deriv Φ z - 1‖ ≤ (Λ ^ 2 - 1) / (Λ - ‖z‖) * ‖z‖ := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let mob : ℂ → ℂ := fun w ↦ (w - (Λ : ℂ)⁻¹) / (1 - (Λ : ℂ)⁻¹ * w)
  let g : ℂ → ℂ := fun w ↦ mob (deriv Φ w / Λ)
  have hg0 : g 0 = 0 := by simp [g, mob, hΦ0]
  have h_prod_lt : ∀ w ∈ ball (0 : ℂ) 1, ‖(Λ : ℂ)⁻¹‖ * ‖deriv Φ w / Λ‖ < 1 := fun w hw ↦ by
    have h1' : ‖(Λ : ℂ)⁻¹‖ < 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hΛ0.le]; exact inv_lt_one_of_one_lt₀ hΛ
    have h2 : ‖deriv Φ w / Λ‖ ≤ 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hΛ0.le, div_le_one hΛ0]; exact hΦΛ w hw
    exact (mul_le_of_le_one_right (norm_nonneg _) h2).trans_lt h1'
  have h_schwarz : ‖g z‖ ≤ ‖z‖ := by
    have hg_maps : MapsTo g (ball 0 1) (closedBall 0 1) := fun w hw ↦ by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖(Λ : ℂ)⁻¹‖ ≤ 1 := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hΛ0.le]
        exact (inv_lt_one_of_one_lt₀ hΛ).le
      have h2 : ‖deriv Φ w / Λ‖ ≤ 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hΛ0.le, div_le_one hΛ0]
        exact hΦΛ w hw
      simpa [g, mob, map_inv₀, conj_ofReal] using norm_mobius_le_oneA h1 h2 (h_prod_lt w hw)
    have hg_diff : DifferentiableOn ℂ g (ball 0 1) := fun w hw ↦ by
      have hden : 1 - (Λ : ℂ)⁻¹ * (deriv Φ w / Λ) ≠ 0 := by
        simpa [conj_ofReal] using one_sub_conj_mul_ne_zeroA (a := (Λ : ℂ)⁻¹)
          (z := deriv Φ w / Λ) (h_prod_lt w hw)
      have hdΦ := ((hΦ.deriv isOpen_ball).div_const (Λ : ℂ)).differentiableAt
        (isOpen_ball.mem_nhds hw)
      exact ((hdΦ.sub_const _).div ((hdΦ.const_mul _).const_sub 1) hden).differentiableWithinAt
    exact norm_le_norm_of_mapsTo_ball hg_diff (by simpa [hg0] using hg_maps) hg0 hz_norm
  have hΛc : (Λ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hΛ0.ne'
  have hden1 : 1 - (Λ : ℂ)⁻¹ * (deriv Φ z / Λ) ≠ 0 := by
    simpa [conj_ofReal] using one_sub_conj_mul_ne_zeroA (a := (Λ : ℂ)⁻¹)
      (z := deriv Φ z / Λ) (h_prod_lt z hz)
  have h_alg : ((Λ : ℂ) + g z) * (deriv Φ z - 1) = ((Λ : ℂ) ^ 2 - 1) * g z := by
    dsimp only [g, mob]
    have hden2 : (Λ : ℂ) ^ 2 - deriv Φ z ≠ 0 := fun h0 ↦ by
      have heq := congrArg norm (sub_eq_zero.mp h0).symm
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hΛ0.le] at heq
      nlinarith [hΦΛ z hz]
    field_simp [hΛc, hden1, hden2]; ring
  have h_norm_eq : ‖(Λ : ℂ) + g z‖ * ‖deriv Φ z - 1‖ = (Λ ^ 2 - 1) * ‖g z‖ := by
    have h := congrArg norm h_alg
    have hΛ2 : 0 ≤ Λ ^ 2 - 1 := by nlinarith
    rw [norm_mul, norm_mul, ← ofReal_pow, ← ofReal_one, ← ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg hΛ2] at h
    exact h
  have h_sub_pos : 0 < Λ - ‖z‖ := by linarith
  have h_tri : Λ - ‖z‖ ≤ ‖(Λ : ℂ) + g z‖ := by
    have h1 : ‖(Λ : ℂ)‖ - ‖g z‖ ≤ ‖(Λ : ℂ) + g z‖ := by
      simpa using norm_sub_norm_le (Λ : ℂ) (-g z)
    rw [Complex.norm_real, Real.norm_of_nonneg hΛ0.le] at h1; linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h_sub_pos, mul_comm]
  calc (Λ - ‖z‖) * ‖deriv Φ z - 1‖ ≤ ‖(Λ : ℂ) + g z‖ * ‖deriv Φ z - 1‖ := by gcongr
    _ = (Λ ^ 2 - 1) * ‖g z‖ := h_norm_eq
    _ ≤ (Λ ^ 2 - 1) * ‖z‖ := mul_le_mul_of_nonneg_left h_schwarz (by nlinarith)

private lemma re_deriv_ge_of_bound {Φ : ℂ → ℂ} {Λ : ℝ} {z : ℂ}
    (hΦ : DifferentiableOn ℂ Φ (ball 0 1)) (hΦ0 : deriv Φ 0 = 1) (hΛ : 1 < Λ)
    (hΦΛ : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv Φ w‖ ≤ Λ) (hz : z ∈ ball 0 1) :
    Λ * (1 - Λ * ‖z‖) / (Λ - ‖z‖) ≤ (deriv Φ z).re := by
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h_sub_pos : 0 < Λ - ‖z‖ := by linarith
  have h_dev := norm_deriv_sub_one_le_of_bound hΦ hΦ0 hΛ hΦΛ hz
  have h_re : 1 - (deriv Φ z).re ≤ ‖deriv Φ z - 1‖ := by
    have h := re_le_norm (1 - deriv Φ z)
    rwa [norm_sub_rev, sub_re, one_re] at h
  have h_eq : Λ * (1 - Λ * ‖z‖) / (Λ - ‖z‖) = 1 - (Λ ^ 2 - 1) / (Λ - ‖z‖) * ‖z‖ := by
    field_simp [h_sub_pos.ne']; ring
  linarith

private lemma norm_ge_radial_prim_of_bound {Φ : ℂ → ℂ} {Λ r : ℝ} {z' : ℂ}
    (hΦ : DifferentiableOn ℂ Φ (ball 0 1)) (hΦ_zero : Φ 0 = 0) (hΦ0 : deriv Φ 0 = 1)
    (hΛ : 1 < Λ) (hΦΛ : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv Φ w‖ ≤ Λ) (hr : r < 1)
    (hz' : z' ∈ sphere (0 : ℂ) r) :
    Λ ^ 2 * r + (Λ ^ 3 - Λ) * Real.log (1 - r / Λ) ≤ ‖Φ z'‖ := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  have hzr : ‖z'‖ = r := mem_sphere_zero_iff_norm.mp hz'
  have hr₀ : 0 ≤ r := hzr ▸ norm_nonneg z'
  rcases eq_or_lt_of_le hr₀ with rfl | hr_pos
  · simp [norm_eq_zero.mp hzr, hΦ_zero]
  have hz'_ne : z' ≠ 0 := norm_pos_iff.mp (hzr.symm ▸ hr_pos)
  have h_mem : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z' ∈ ball 0 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hzr]
    nlinarith [ht.1, ht.2]
  let G : ℝ → ℝ := fun t ↦
    r * (z'⁻¹ * Φ ((t : ℂ) * z')).re -
      (Λ ^ 2 * (r * t) + (Λ ^ 3 - Λ) * Real.log (1 - r * t / Λ))
  have hG_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt G
        (r * ((deriv Φ ((t : ℂ) * z')).re - Λ * (1 - Λ * (r * t)) / (Λ - r * t))) t := fun t ht ↦ by
    have h1_seg : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z') z' t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z'
    have h2_Φ : HasDerivAt Φ (deriv Φ ((t : ℂ) * z')) ((t : ℂ) * z') :=
      (hΦ.differentiableAt (isOpen_ball.mem_nhds (h_mem t ht))).hasDerivAt
    have h3_mul : HasDerivAt (fun s : ℝ ↦ z'⁻¹ * Φ ((s : ℂ) * z'))
        (deriv Φ ((t : ℂ) * z')) t := by
      simpa [inv_mul_cancel_left₀ hz'_ne] using (h2_Φ.scomp t h1_seg).const_mul z'⁻¹
    have h1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h3_mul).const_mul r
    have h2 := (hasDerivAt_radialPrimA (t := r * t) hΛ0
      (by nlinarith [ht.1, ht.2])).comp t (by simpa using (hasDerivAt_id t).const_mul r)
    refine (h1.sub h2).congr_deriv ?_
    simp only [Complex.reCLM_apply]; ring
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope G
    (fun t ↦ r * ((deriv Φ ((t : ℂ) * z')).re - Λ * (1 - Λ * (r * t)) / (Λ - r * t)))
    zero_lt_one (fun t ht ↦ (hG_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hG_deriv t (Ioo_subset_Icc_self ht))
  have hc_Icc : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  have hnorm_cz : ‖(c : ℂ) * z'‖ = r * c := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_Icc.1, hzr, mul_comm]
  have h_re_c : Λ * (1 - Λ * (r * c)) / (Λ - r * c) ≤ (deriv Φ ((c : ℂ) * z')).re := by
    rw [← hnorm_cz]; exact re_deriv_ge_of_bound hΦ hΦ0 hΛ hΦΛ (h_mem c hc_Icc)
  have hG1 : G 1 ≤ ‖Φ z'‖ - (Λ ^ 2 * r + (Λ ^ 3 - Λ) * Real.log (1 - r / Λ)) := by
    have h1 : (z'⁻¹ * Φ z').re ≤ ‖Φ z'‖ / r := by
      simpa [norm_mul, norm_inv, hzr, div_eq_inv_mul] using re_le_norm (z'⁻¹ * Φ z')
    have h2 : r * (z'⁻¹ * Φ z').re ≤ ‖Φ z'‖ := (le_div_iff₀' hr_pos).mp h1
    dsimp [G]; simp only [one_mul, mul_one]; linarith
  rw [show G 0 = 0 by simp [G, hΦ_zero], sub_zero, sub_zero, div_one] at hc_eq
  have h_nonneg : 0 ≤ G 1 := hc_eq ▸ mul_nonneg hr_pos.le (sub_nonneg.mpr h_re_c)
  linarith

/-- **Theorem A, Part 2 (`Λ_f < Λ`)**: if `f` is harmonic on `Metric.ball 0 1` with `f 0 = 0`,
`minDirectionalStretch f 0 = 1`, and `maxDirectionalStretch f z < Λ` for all `z ∈ Metric.ball 0 1`,
then `1 < Λ`, `f` is univalent on `Metric.ball 0 (1 / Λ)`, and `f '' Metric.ball 0 (1 / Λ)`
contains the schlicht disk `Metric.ball 0 R` of radius
`R = Λ + (Λ ^ 3 - Λ) * Real.log (1 - 1 / Λ ^ 2)`. -/
theorem landau_bounded_stretch {f : ℂ → ℂ} {Λ : ℝ}
    (hf : HarmonicOnNhd f (ball 0 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hmax : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z < Λ) :
    1 < Λ ∧
      let ρ := 1 / Λ
      let R := Λ + (Λ ^ 3 - Λ) * Real.log (1 - 1 / Λ ^ 2)
      0 < R ∧ Set.InjOn f (ball 0 ρ) ∧ ball (0 : ℂ) R ⊆ f '' ball 0 ρ ∧
        IsSchlichtDisk f 0 R := by
  obtain ⟨h, g, hh, hg, hg0, hfg⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hh0 : h 0 = 0 := by
    have := hfg 0 h0; rw [hf0, hg0, map_zero, add_zero] at this; exact this.symm
  have hΛ : 1 < Λ := by
    have h1 : minDirectionalStretch f 0 ≤ maxDirectionalStretch f 0 := by
      rw [minDirectionalStretch_apply, maxDirectionalStretch_apply]
      rcases abs_cases (‖planarWirtingerDeriv f 0‖ - ‖planarWirtingerDerivBar f 0‖) with
        ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [norm_nonneg (planarWirtingerDeriv f 0),
          norm_nonneg (planarWirtingerDerivBar f 0)]
    linarith [hmax 0 h0]
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  set ρ := 1 / Λ
  have hρ0 : 0 < ρ := div_pos one_pos hΛ0
  have hρ1 : ρ < 1 := (div_lt_one hΛ0).mpr hΛ
  set R := Λ + (Λ ^ 3 - Λ) * Real.log (1 - 1 / Λ ^ 2)
  have hlam0' : |‖deriv h 0‖ - ‖deriv g 0‖| = 1 := by
    have hev : f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ h z + conj (g z) :=
      eventually_of_mem (isOpen_ball.mem_nhds h0) hfg
    rw [minDirectionalStretch_apply, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj (hh 0 h0).differentiableAt (hg 0 h0).differentiableAt,
      planarWirtingerDerivBar_add_conj (hh 0 h0).differentiableAt (hg 0 h0).differentiableAt,
      norm_conj] at hlam0
    exact hlam0
  have hmax_hg : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ + ‖deriv g z‖ < Λ := fun z hz ↦ by
    have hev : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) hfg
    have hhz := hmax z hz
    rw [maxDirectionalStretch_apply, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
      planarWirtingerDerivBar_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
      norm_conj] at hhz
    exact hhz
  have h_rad_pos : 0 < R := by
    have h1 := log_gt_half_sub_inv (x := 1 - 1 / Λ ^ 2)
      (by rw [sub_pos, div_lt_one (sq_pos_of_pos hΛ0)]; nlinarith)
      (by linarith [div_pos (one_pos : (0 : ℝ) < 1) (sq_pos_of_pos hΛ0)])
    have h_alg : Λ + (Λ ^ 3 - Λ) * (((1 - 1 / Λ ^ 2) - (1 - 1 / Λ ^ 2)⁻¹) / 2) =
        1 / (2 * Λ) := by
      rw [one_div, one_div]; field_simp [hΛ0.ne', show Λ ^ 2 - 1 ≠ 0 by nlinarith]; ring
    have hΛ3 : 0 < Λ ^ 3 - Λ := by nlinarith
    have h_gt : 1 / (2 * Λ) < R := by
      calc 1 / (2 * Λ) = Λ + (Λ ^ 3 - Λ) * (((1 - 1 / Λ ^ 2) - (1 - 1 / Λ ^ 2)⁻¹) / 2) :=
            h_alg.symm
        _ < Λ + (Λ ^ 3 - Λ) * Real.log (1 - 1 / Λ ^ 2) := by gcongr
    exact (div_pos one_pos (by positivity)).trans h_gt
  have h_hol : ∀ μ : ℂ, ‖μ‖ = 1 →
      Set.InjOn (fun z ↦ h z + μ * g z) (ball 0 ρ) ∧
        ball (0 : ℂ) R ⊆ (fun z ↦ h z + μ * g z) '' ball 0 ρ := by
    intro μ hμ
    let Fμ : ℂ → ℂ := fun z ↦ h z + μ * g z
    set c := deriv h 0 + μ * deriv g 0
    have hc_ge : 1 ≤ ‖c‖ := by
      have hrev := abs_norm_sub_norm_le (deriv h 0) (-(μ * deriv g 0))
      rw [sub_neg_eq_add, norm_neg, norm_mul, hμ, one_mul, hlam0'] at hrev; exact hrev
    have hc_pos : 0 < ‖c‖ := zero_lt_one.trans_le hc_ge
    have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp hc_pos.ne'
    let Φ : ℂ → ℂ := fun z ↦ Fμ z / c
    have hFμ_diff : DifferentiableOn ℂ Fμ (ball 0 1) :=
      hh.differentiableOn.add (hg.differentiableOn.const_mul μ)
    have hΦ_diff : DifferentiableOn ℂ Φ (ball 0 1) := hFμ_diff.div_const c
    have hΦ0 : Φ 0 = 0 := by simp [Φ, Fμ, hh0, hg0]
    have hdΦ0 : deriv Φ 0 = 1 := by
      have hhd := (hh 0 h0).differentiableAt.hasDerivAt
      have hgd := (hg 0 h0).differentiableAt.hasDerivAt
      have hΦd : HasDerivAt Φ (c / c) 0 := (hhd.add (hgd.const_mul μ)).div_const c
      rw [hΦd.deriv, div_self hc_ne]
    have hdΦ_le : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv Φ z‖ ≤ Λ := fun z hz ↦ by
      have hhd := (hh z hz).differentiableAt.hasDerivAt
      have hgd := (hg z hz).differentiableAt.hasDerivAt
      have hΦd : HasDerivAt Φ ((deriv h z + μ * deriv g z) / c) z :=
        (hhd.add (hgd.const_mul μ)).div_const c
      rw [hΦd.deriv, norm_div]
      have hnum : ‖deriv h z + μ * deriv g z‖ ≤ Λ := by
        calc ‖deriv h z + μ * deriv g z‖ ≤ ‖deriv h z‖ + ‖μ * deriv g z‖ := norm_add_le _ _
          _ = ‖deriv h z‖ + ‖deriv g z‖ := by rw [norm_mul, hμ, one_mul]
          _ ≤ Λ := (hmax_hg z hz).le
      exact (div_le_self (norm_nonneg _) hc_ge).trans hnum
    have h_re_pos : ∀ z ∈ ball (0 : ℂ) ρ, 0 < (deriv Φ z).re := fun z hz ↦ by
      have h_lb := re_deriv_ge_of_bound hΦ_diff hdΦ0 hΛ hdΦ_le (ball_subset_ball hρ1.le hz)
      have hz_norm : ‖z‖ < ρ := mem_ball_zero_iff.mp hz
      have h1 : 0 < 1 - Λ * ‖z‖ := by
        have := mul_lt_mul_of_pos_left hz_norm hΛ0
        rw [show Λ * ρ = 1 by dsimp [ρ]; field_simp [hΛ0.ne']] at this; linarith
      have h2 : 0 < Λ - ‖z‖ := by linarith [hz_norm.trans hρ1]
      exact lt_of_lt_of_le (div_pos (mul_pos hΛ0 h1) h2) h_lb
    have hinj_Φ : Set.InjOn Φ (ball 0 ρ) :=
      (convex_ball (0 : ℂ) ρ).injOn_of_re_mul_deriv_pos (1 : ℂ) fun z hz ↦ by
        simpa using h_re_pos z hz
    have hinj_Fμ : Set.InjOn Fμ (ball 0 ρ) := fun z₁ hz₁ z₂ hz₂ heq ↦
      hinj_Φ hz₁ hz₂ (by simp [Φ, heq])
    have hsphere : ∀ z' ∈ sphere (0 : ℂ) ρ, R ≤ ‖Fμ z' - Fμ 0‖ := fun z' hz' ↦ by
      have hΦ_lb := norm_ge_radial_prim_of_bound hΦ_diff hΦ0 hdΦ0 hΛ hdΦ_le hρ1 hz'
      have hR_eq : Λ ^ 2 * ρ + (Λ ^ 3 - Λ) * Real.log (1 - ρ / Λ) = R := by
        dsimp [ρ, R]; field_simp [hΛ0.ne']
      rw [hR_eq] at hΦ_lb
      rw [show Fμ 0 = 0 by simp [Fμ, hh0, hg0], sub_zero,
        show ‖Fμ z'‖ = ‖c‖ * ‖Φ z'‖ by dsimp [Φ]; rw [norm_div, mul_div_cancel₀ _ hc_pos.ne']]
      exact hΦ_lb.trans (le_mul_of_one_le_left (norm_nonneg _) hc_ge)
    refine ⟨hinj_Fμ, ?_⟩
    simpa [show Fμ 0 = 0 by simp [Fμ, hh0, hg0]] using
      ball_subset_image_ball_of_continuousOn_of_injOn hρ0
        (hFμ_diff.continuousOn.mono (closedBall_subset_ball hρ1)) hinj_Fμ hsphere
  have h_harm := (injOn_and_ball_subset_image_add_conj_iff hρ0 hρ1.le h_rad_pos
    hh.differentiableOn hg.differentiableOn hh0 hg0).mp h_hol 1 norm_one
  have heq_f : EqOn (fun z ↦ h z + (1 : ℂ) * conj (g z)) f (ball 0 1) :=
    fun z hz ↦ by simp [hfg z hz]
  have hinj_f : Set.InjOn f (ball 0 ρ) := h_harm.1.congr (heq_f.mono (ball_subset_ball hρ1.le))
  have hcov_f : ball (0 : ℂ) R ⊆ f '' ball 0 ρ := by
    rw [← image_congr (heq_f.mono (ball_subset_ball hρ1.le))]; exact h_harm.2
  have hschlicht : IsSchlichtDisk f 0 R := by
    obtain ⟨hΩ_sub, hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩ :=
      exists_open_connected_preimage_ball_of_continuousOn_of_injOn isOpen_ball
        (hf.continuousOn.mono (ball_subset_ball hρ1.le)) hinj_f h_rad_pos hcov_f
    exact ⟨h_rad_pos, _, hΩ_sub.trans (ball_subset_ball hρ1.le), hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩
  exact ⟨hΛ, h_rad_pos, hinj_f, hcov_f, hschlicht⟩

/-- Sharpness of Theorem A (`Λ ≤ 1`): the identity mapping `(id : ℂ → ℂ)` satisfies all
hypotheses of `landau_bounded_stretch_one`, and neither its univalence radius `1` (within
`ball 0 1`) nor its schlicht disk radius `1` can be enlarged
(`∀ R > 1, ¬ (ball 0 R ⊆ id '' ball 0 1)`). -/
theorem landau_bounded_stretch_one_sharp :
    HarmonicOnNhd (id : ℂ → ℂ) (ball 0 1) ∧ (id : ℂ → ℂ) 0 = 0 ∧
      minDirectionalStretch (id : ℂ → ℂ) 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch (id : ℂ → ℂ) z ≤ 1) ∧
      ∀ R : ℝ, 1 < R → ¬ (ball (0 : ℂ) R ⊆ (id : ℂ → ℂ) '' ball 0 1) := by
  have hid_harm : HarmonicOnNhd (id : ℂ → ℂ) (ball 0 1) := by
    have hsum := harmonicOnNhd_add_conj_of_analyticOnNhd (U := ball (0 : ℂ) 1) analyticOnNhd_id
      (analyticOnNhd_const (v := (0 : ℂ)))
    have hfun : (fun z : ℂ ↦ z + conj (0 : ℂ)) = (id : ℂ → ℂ) := by ext z; simp
    rwa [← hfun]
  refine ⟨hid_harm, rfl, ?_, ?_, fun R hR hsub ↦ ?_⟩
  · simp [minDirectionalStretch_apply]
  · intro z _; simp [maxDirectionalStretch_apply]
  · have h1 : (1 : ℂ) ∈ ball (0 : ℂ) R := by simpa [mem_ball_zero_iff] using hR
    have := hsub h1
    simp only [image_id, mem_ball_zero_iff, norm_one] at this
    exact lt_irrefl 1 this

/-- Sharpness of Theorem A (`Λ > 1`): for every `1 < Λ`, `f_1 = landauBoundedStretchExtremal Λ`
satisfies the hypotheses of `landau_bounded_stretch`, fails injectivity on `ball 0 r` for every
`r > 1 / Λ`, and fails to cover `R = Λ + (Λ ^ 3 - Λ) * Real.log (1 - 1 / Λ ^ 2)` on
`ball 0 (1 / Λ)` (so neither `1 / Λ` nor `R` can be enlarged). -/
theorem landau_bounded_stretch_sharp {Λ : ℝ} (hΛ : 1 < Λ) :
    let f := landauBoundedStretchExtremal Λ
    let ρ := 1 / Λ
    let R := Λ + (Λ ^ 3 - Λ) * Real.log (1 - 1 / Λ ^ 2)
    HarmonicOnNhd f (ball 0 1) ∧ f 0 = 0 ∧ minDirectionalStretch f 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z < Λ) ∧
      (∀ r : ℝ, ρ < r → ¬ Set.InjOn f (ball 0 r)) ∧
      ((R : ℂ) ∉ f '' ball 0 ρ) ∧
      ∀ R' : ℝ, R < R' → ¬ (ball (0 : ℂ) R' ⊆ f '' ball 0 ρ) := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  set f := landauBoundedStretchExtremal Λ
  set ρ := 1 / Λ
  set R := Λ + (Λ ^ 3 - Λ) * Real.log (1 - 1 / Λ ^ 2)
  have hf_diff := differentiableOn_landauBoundedStretchExtremal hΛ.le
  have hf_harm : HarmonicOnNhd f (ball 0 1) := by
    simpa only [map_zero, add_zero] using
      harmonicOnNhd_add_conj_of_analyticOnNhd (hf_diff.analyticOnNhd isOpen_ball)
        (analyticOnNhd_const (v := (0 : ℂ)))
  have hmin0 : minDirectionalStretch f 0 = 1 := by
    have hda := hf_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    rw [minDirectionalStretch_apply, planarWirtingerDeriv_of_differentiableAt hda,
      planarWirtingerDerivBar_of_differentiableAt hda,
      deriv_landauBoundedStretchExtremal_zero hΛ.le, norm_one, norm_zero, sub_zero, abs_one]
  have hmax : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z < Λ := fun z hz ↦ by
    have hda := hf_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    rw [maxDirectionalStretch_apply, planarWirtingerDeriv_of_differentiableAt hda,
      planarWirtingerDerivBar_of_differentiableAt hda, norm_zero, add_zero]
    exact norm_deriv_landauBoundedStretchExtremal_lt hΛ hz
  have ⟨_, _, hinj_f, _, _⟩ :=
    landau_bounded_stretch hf_harm (landauBoundedStretchExtremal_zero Λ) hmin0 hmax
  have hρ0 : 0 < ρ := div_pos one_pos hΛ0
  have hρ1 : ρ < 1 := (div_lt_one hΛ0).mpr hΛ
  let P : ℝ → ℝ := fun x ↦ Λ ^ 2 * x + (Λ ^ 3 - Λ) * Real.log (1 - x / Λ)
  have hP_deriv : ∀ x : ℝ, x < Λ → HasDerivAt P (Λ * (1 - Λ * x) / (Λ - x)) x :=
    fun x hx ↦ hasDerivAt_radialPrimA hΛ0 hx
  have hP_mono_sub : ∀ a b : ℝ, b ≤ ρ → StrictMonoOn P (Icc a b) := fun a b hb ↦ by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun x hx ↦
        (hP_deriv x (hx.2.trans_lt (hb.trans_lt (hρ1.trans hΛ)))).continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hlt : x < Λ := hx.2.trans (hb.trans_lt (hρ1.trans hΛ))
    rw [(hP_deriv x hlt).deriv]
    have h1 : 0 < 1 - Λ * x := by
      have := mul_lt_mul_of_pos_left (hx.2.trans_le hb) hΛ0
      rw [show Λ * ρ = 1 by dsimp [ρ]; field_simp [hΛ0.ne']] at this; linarith
    exact div_pos (mul_pos hΛ0 h1) (sub_pos.mpr hlt)
  have hP_anti : StrictAntiOn P (Ico ρ 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico ρ 1)
      (fun x hx ↦ (hP_deriv x (hx.2.trans hΛ)).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ico] at hx; rw [(hP_deriv x (hx.2.trans hΛ)).deriv]
    have h1 : 1 - Λ * x < 0 := by
      have := mul_lt_mul_of_pos_left hx.1 hΛ0
      rw [show Λ * ρ = 1 by dsimp [ρ]; field_simp [hΛ0.ne']] at this; linarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hΛ0 h1) (by linarith [hx.2])
  have hnot_inj : ∀ r : ℝ, ρ < r → ¬ Set.InjOn f (ball 0 r) := fun r hr hinj_r ↦ by
    set s := min r 1
    have hρs : ρ < s := lt_min hr hρ1
    set δ := min (ρ / 2) ((s - ρ) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hρ0) (half_pos (sub_pos.mpr hρs))
    set x₁ : ℝ := ρ - δ; set x₂ : ℝ := ρ + δ
    have hx₁_lo : 0 ≤ x₁ := by linarith [min_le_left (ρ / 2) ((s - ρ) / 2)]
    have hx₂_hi : x₂ < 1 := by linarith [min_le_right (ρ / 2) ((s - ρ) / 2), min_le_right r 1]
    have hP_lt1 : P x₁ < P ρ :=
      hP_mono_sub x₁ ρ le_rfl ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    have hP_lt2 : P x₂ < P ρ := hP_anti ⟨le_rfl, hρ1⟩ ⟨by linarith, hx₂_hi⟩ (by linarith)
    have hP_cont : ContinuousOn P (Icc x₁ ρ) := fun x hx ↦
      (hP_deriv x (hx.2.trans_lt (hρ1.trans hΛ))).continuousAt.continuousWithinAt
    have hP_cont2 : ContinuousOn P (Icc ρ x₂) := fun x hx ↦
      (hP_deriv x (hx.2.trans_lt (hx₂_hi.trans hΛ))).continuousAt.continuousWithinAt
    set y := max (P x₁) (P x₂)
    have hy_lt : y < P ρ := max_lt hP_lt1 hP_lt2
    obtain ⟨u₁, hu₁, hu₁_eq⟩ := intermediate_value_Icc (by linarith : x₁ ≤ ρ) hP_cont
      ⟨le_max_left _ _, hy_lt.le⟩
    obtain ⟨u₂, hu₂, hu₂_eq⟩ := intermediate_value_Icc' (by linarith : ρ ≤ x₂) hP_cont2
      ⟨le_max_right _ _, hy_lt.le⟩
    have hu₁_lt_ρ : u₁ < ρ := lt_of_le_of_ne hu₁.2 fun h_eq ↦ by linarith [h_eq ▸ hu₁_eq, hy_lt]
    have hρ_lt_u₂ : ρ < u₂ :=
      lt_of_le_of_ne hu₂.1 fun h_eq ↦ by linarith [h_eq.symm ▸ hu₂_eq, hy_lt]
    have hu₁_abs : |u₁| < r := abs_lt.mpr ⟨by linarith [hu₁.1, hx₁_lo, hr], hu₁_lt_ρ.trans hr⟩
    have hu₂_abs : |u₂| < r := abs_lt.mpr
      ⟨by linarith [hu₂.1, hρ0.trans hr], by
        linarith [hu₂.2, min_le_right (ρ / 2) ((s - ρ) / 2), min_le_left r 1]⟩
    have hu₁_1 : |u₁| < 1 := abs_lt.mpr ⟨by linarith [hu₁.1, hx₁_lo], hu₁_lt_ρ.trans hρ1⟩
    have hu₂_1 : |u₂| < 1 := abs_lt.mpr ⟨by linarith [hu₂.1, hρ0], by linarith [hu₂.2, hx₂_hi]⟩
    have hfu₁ : f (u₁ : ℂ) = (y : ℂ) := by
      rw [show f = landauBoundedStretchExtremal Λ from rfl,
        landauBoundedStretchExtremal_ofReal hΛ.le hu₁_1]
      exact congrArg ((↑) : ℝ → ℂ) hu₁_eq
    have hfu₂ : f (u₂ : ℂ) = (y : ℂ) := by
      rw [show f = landauBoundedStretchExtremal Λ from rfl,
        landauBoundedStretchExtremal_ofReal hΛ.le hu₂_1]
      exact congrArg ((↑) : ℝ → ℂ) hu₂_eq
    have heq_u := hinj_r (by simpa [mem_ball_zero_iff] using hu₁_abs)
      (by simpa [mem_ball_zero_iff] using hu₂_abs) (hfu₁.trans hfu₂.symm)
    linarith [ofReal_injective heq_u]
  have hRnmem : (R : ℂ) ∉ f '' ball 0 ρ := by
    rintro ⟨z, hz, hfz⟩
    have hz_ball1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hρ1.le hz
    have hconj_eq : f (conj z) = f z := by
      dsimp only [f]; rw [landauBoundedStretchExtremal_conj hΛ.le hz_ball1]
      change conj (f z) = f z; rw [hfz, conj_ofReal]
    have hz_conj : conj z = z := by
      have hz_c : conj z ∈ ball (0 : ℂ) ρ := by
        rw [mem_ball_zero_iff, norm_conj]
        exact mem_ball_zero_iff.mp hz
      exact hinj_f hz_c hz hconj_eq
    have hz_im : z.im = 0 := by
      have := congrArg Complex.im hz_conj; simp only [conj_im] at this; linarith
    have hz_eq_re : z = (z.re : ℂ) := Complex.ext rfl hz_im
    have hz_re_abs : |z.re| < ρ := by
      rw [mem_ball_zero_iff, hz_eq_re, Complex.norm_real, Real.norm_eq_abs] at hz
      exact hz
    have hfz_real : P z.re = R := by
      have h1 := landauBoundedStretchExtremal_ofReal hΛ.le (hz_re_abs.trans hρ1)
      rw [← hz_eq_re] at h1; exact ofReal_injective (h1.symm.trans hfz)
    have hP_lt_R : P z.re < R := by
      have hR_eq : R = P ρ := by dsimp [R, P, ρ]; field_simp [hΛ0.ne']
      rw [hR_eq]
      exact hP_mono_sub z.re ρ le_rfl ⟨le_rfl, (abs_lt.mp hz_re_abs).2.le⟩
        ⟨(abs_lt.mp hz_re_abs).2.le, le_rfl⟩ (abs_lt.mp hz_re_abs).2
    linarith
  refine ⟨hf_harm, landauBoundedStretchExtremal_zero Λ, hmin0, hmax, hnot_inj, hRnmem, ?_⟩
  intro R' hR' hsub
  have hR_pos : 0 ≤ R :=
    (landau_bounded_stretch hf_harm (landauBoundedStretchExtremal_zero Λ) hmin0 hmax).2.1.le
  have hR_mem : (R : ℂ) ∈ ball (0 : ℂ) R' := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hR_pos]; exact hR'
  exact hRnmem (hsub hR_mem)

end TheoremA

end Papers.arxiv_2404_07666
