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
public import Papers.arxiv_2404_07666.Classes
public import Papers.arxiv_2404_07666.EllipticLandau

import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Schwarz
import Papers.arxiv_2404_07666.KeyLemmas
import TauCeti.Analysis.Calculus.Deriv.InjOn

/-!
# Theorems C and D: Allu-Kumar Elliptic and Quasiregular Landau-Bloch Theorems

This module formalizes Theorems C and D (`[AK2022, Theorems 2.5 and 2.7]`) cited in Section 1 of
M.-S. Liu and H. Xu, *On the elliptic harmonic mappings and sense-preserving harmonic mappings*
(`main.tex`, lines 405–422):

1. **Theorem C (`[AK2022, Theorem 2.5]`)** (`Papers.arxiv_2404_07666.alluKumar_elliptic_landau`):
   for any $(K, K')$-elliptic harmonic mapping `f` on `Metric.ball 0 1` with `f 0 = 0`,
   `minDirectionalStretch f 0 = 1`, and `minDirectionalStretch f z ≤ Λ` on `Metric.ball 0 1`,
   `f` is univalent on `Metric.ball 0 ρ₁` and covers the schlicht disk `Metric.ball 0 R₁`, where
   `ρ₁ = alluKumarEllipticRadius K K' Λ` and
   `R₁ = alluKumarEllipticSchlichtRadius K K' Λ`.
2. **Theorem D (`[AK2022, Theorem 2.7]`)**
   (`Papers.arxiv_2404_07666.alluKumar_quasiregular_landau`): for any $K$-quasiregular harmonic
   mapping `f` on `Metric.ball 0 1` with `f 0 = 0`, `complexJacobian f 0 = 1`, and
   `minDirectionalStretch f z ≤ Λ` on `Metric.ball 0 1`, `f` is univalent on `Metric.ball 0 ρ₂`
   and covers the schlicht disk `Metric.ball 0 R₂`, where `ρ₂ = alluKumarJacobianRadius K Λ` and
   `R₂ = alluKumarJacobianSchlichtRadius K Λ`.

## Source correspondence

Corresponds to `main.tex`, Section 1, Theorems C and D (lines
405–422).
-/

public section

namespace Papers.arxiv_2404_07666

open Complex Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate Topology

section Helpers

private lemma one_sub_conj_mul_ne_zeroC {a z : ℂ} (h : ‖a‖ * ‖z‖ < 1) : 1 - conj a * z ≠ 0 := by
  intro h0
  have h1 : ‖conj a * z‖ = 1 := by
    rw [sub_eq_zero] at h0
    simp [← h0]
  rw [norm_mul, RCLike.norm_conj] at h1
  exact h.ne h1

private lemma norm_mobius_le_oneC {a z : ℂ} (ha : ‖a‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (h : ‖a‖ * ‖z‖ < 1) : ‖(z - a) / (1 - conj a * z)‖ ≤ 1 := by
  have hden : 0 < ‖1 - conj a * z‖ := norm_pos_iff.mpr (one_sub_conj_mul_ne_zeroC h)
  have hid : ‖1 - conj a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im,
      one_re, one_im]
    ring
  have hnn : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z])
  rw [norm_div, div_le_one hden]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

private lemma norm_deriv_sub_one_le_alluKumar {Φ : ℂ → ℂ} {X : ℝ} {z : ℂ}
    (hΦ : DifferentiableOn ℂ Φ (ball 0 1)) (hΦ0 : deriv Φ 0 = 1) (hX : 1 ≤ X)
    (hΦX : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv Φ w‖ ≤ X) (hz : z ∈ ball 0 1) :
    ‖deriv Φ z - 1‖ ≤ X * ‖z‖ / (1 - ‖z‖) := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rcases hX.eq_or_lt with rfl | hX1
  · have hconst : EqOn (deriv Φ) (fun _ ↦ (1 : ℂ)) (ball 0 1) := by
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hc := eq_const_of_exists_max (hΦ.deriv isOpen_ball) h0 fun w hw ↦ by
        simpa [hΦ0] using hΦX w hw
      exact fun w hw ↦ (hc hw).trans hΦ0
    rw [hconst hz, sub_self, norm_zero]
    positivity
  · let mob : ℂ → ℂ := fun w ↦ (w - (X : ℂ)⁻¹) / (1 - (X : ℂ)⁻¹ * w)
    let g : ℂ → ℂ := fun w ↦ mob (deriv Φ w / X)
    have hg0 : g 0 = 0 := by simp [g, mob, hΦ0]
    have h_prod_lt : ∀ w ∈ ball (0 : ℂ) 1, ‖(X : ℂ)⁻¹‖ * ‖deriv Φ w / X‖ < 1 := fun w hw ↦ by
      have h1' : ‖(X : ℂ)⁻¹‖ < 1 := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hX0.le]
        exact inv_lt_one_of_one_lt₀ hX1
      have h2 : ‖deriv Φ w / X‖ ≤ 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hX0.le, div_le_one hX0]
        exact hΦX w hw
      exact (mul_le_of_le_one_right (norm_nonneg _) h2).trans_lt h1'
    have h_schwarz : ‖g z‖ ≤ ‖z‖ := by
      have hg_maps : MapsTo g (ball 0 1) (closedBall 0 1) := fun w hw ↦ by
        rw [mem_closedBall_zero_iff]
        have h1 : ‖(X : ℂ)⁻¹‖ ≤ 1 := by
          rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hX0.le]
          exact (inv_lt_one_of_one_lt₀ hX1).le
        have h2 : ‖deriv Φ w / X‖ ≤ 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hX0.le, div_le_one hX0]
          exact hΦX w hw
        simpa [g, mob, map_inv₀, conj_ofReal] using norm_mobius_le_oneC h1 h2 (h_prod_lt w hw)
      have hg_diff : DifferentiableOn ℂ g (ball 0 1) := fun w hw ↦ by
        have hden : 1 - (X : ℂ)⁻¹ * (deriv Φ w / X) ≠ 0 := by
          simpa [conj_ofReal] using one_sub_conj_mul_ne_zeroC (a := (X : ℂ)⁻¹)
            (z := deriv Φ w / X) (h_prod_lt w hw)
        have hdΦ := ((hΦ.deriv isOpen_ball).div_const (X : ℂ)).differentiableAt
          (isOpen_ball.mem_nhds hw)
        exact ((hdΦ.sub_const _).div ((hdΦ.const_mul _).const_sub 1) hden).differentiableWithinAt
      exact norm_le_norm_of_mapsTo_ball hg_diff (by simpa [hg0] using hg_maps) hg0 hz_norm
    have hXc : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX0.ne'
    have hden1 : 1 - (X : ℂ)⁻¹ * (deriv Φ z / X) ≠ 0 := by
      simpa [conj_ofReal] using one_sub_conj_mul_ne_zeroC (a := (X : ℂ)⁻¹)
        (z := deriv Φ z / X) (h_prod_lt z hz)
    have h_alg : ((X : ℂ) + g z) * (deriv Φ z - 1) = ((X : ℂ) ^ 2 - 1) * g z := by
      dsimp only [g, mob]
      have hden2 : (X : ℂ) ^ 2 - deriv Φ z ≠ 0 := fun h0 ↦ by
        have heq := congrArg norm (sub_eq_zero.mp h0).symm
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hX0.le] at heq
        nlinarith [hΦX z hz]
      field_simp [hXc, hden1, hden2]; ring
    have h_norm_eq : ‖(X : ℂ) + g z‖ * ‖deriv Φ z - 1‖ = (X ^ 2 - 1) * ‖g z‖ := by
      have h := congrArg norm h_alg
      have hX2 : 0 ≤ X ^ 2 - 1 := by nlinarith
      rw [norm_mul, norm_mul, ← ofReal_pow, ← ofReal_one, ← ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg hX2] at h
      exact h
    have h_sub_pos : 0 < X - ‖z‖ := by linarith
    have h_tri : X - ‖z‖ ≤ ‖(X : ℂ) + g z‖ := by
      have h1 : ‖(X : ℂ)‖ - ‖g z‖ ≤ ‖(X : ℂ) + g z‖ := by
        simpa using norm_sub_norm_le (X : ℂ) (-g z)
      rw [Complex.norm_real, Real.norm_of_nonneg hX0.le] at h1; linarith
    have h_sp : ‖deriv Φ z - 1‖ ≤ (X ^ 2 - 1) / (X - ‖z‖) * ‖z‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h_sub_pos, mul_comm]
      calc (X - ‖z‖) * ‖deriv Φ z - 1‖ ≤ ‖(X : ℂ) + g z‖ * ‖deriv Φ z - 1‖ := by gcongr
        _ = (X ^ 2 - 1) * ‖g z‖ := h_norm_eq
        _ ≤ (X ^ 2 - 1) * ‖z‖ := mul_le_mul_of_nonneg_left h_schwarz (by nlinarith)
    have h_cmp : (X ^ 2 - 1) / (X - ‖z‖) ≤ X / (1 - ‖z‖) := by
      rw [div_le_div_iff₀ h_sub_pos (sub_pos.mpr hz_norm)]
      have h_nn : 0 ≤ ‖z‖ * X * (X - 1) :=
        mul_nonneg (mul_nonneg (norm_nonneg z) hX0.le) (by linarith)
      nlinarith [norm_nonneg z]
    calc ‖deriv Φ z - 1‖ ≤ (X ^ 2 - 1) / (X - ‖z‖) * ‖z‖ := h_sp
      _ ≤ (X / (1 - ‖z‖)) * ‖z‖ := mul_le_mul_of_nonneg_right h_cmp (norm_nonneg z)
      _ = X * ‖z‖ / (1 - ‖z‖) := by ring

private lemma landau_bounded_stretch_alluKumar {X : ℝ} (hX : 1 ≤ X) {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball 0 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hmax : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ X) :
    let ρ := 1 / (1 + X)
    let R := 1 + X * Real.log (1 - ρ)
    0 < R ∧ Set.InjOn f (ball 0 ρ) ∧ ball (0 : ℂ) R ⊆ f '' ball 0 ρ ∧
      IsSchlichtDisk f 0 R := by
  obtain ⟨h, g, hh, hg, hg0, hfg⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hh0 : h 0 = 0 := by
    have := hfg 0 h0
    rw [hf0, hg0, map_zero, add_zero] at this
    exact this.symm
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  set ρ : ℝ := 1 / (1 + X)
  set R : ℝ := 1 + X * Real.log (1 - ρ)
  have hρ0 : 0 < ρ := div_pos one_pos (by linarith)
  have hρ1 : ρ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h_arg_eq : 1 - ρ = X / (1 + X) := by
    dsimp [ρ]; field_simp [show (1 : ℝ) + X ≠ 0 by linarith]; ring
  have hR_pos : 0 < R := by
    have hlog := log_gt_half_sub_inv (x := 1 - ρ)
      (by rw [h_arg_eq]; positivity) (by linarith)
    have h_alg : 1 + X * (((1 - ρ) - (1 - ρ)⁻¹) / 2) = 1 / (2 * (1 + X)) := by
      rw [h_arg_eq]; field_simp [hX0.ne', show (1 : ℝ) + X ≠ 0 by linarith]; ring
    have h_gt : 1 / (2 * (1 + X)) < R := by
      calc 1 / (2 * (1 + X)) = 1 + X * (((1 - ρ) - (1 - ρ)⁻¹) / 2) := h_alg.symm
        _ < 1 + X * Real.log (1 - ρ) := by gcongr
    exact (div_pos one_pos (by positivity)).trans h_gt
  have hlam0' : |‖deriv h 0‖ - ‖deriv g 0‖| = 1 := by
    have hev : f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ h z + conj (g z) :=
      eventually_of_mem (isOpen_ball.mem_nhds h0) hfg
    rw [minDirectionalStretch_apply, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj (hh 0 h0).differentiableAt (hg 0 h0).differentiableAt,
      planarWirtingerDerivBar_add_conj (hh 0 h0).differentiableAt (hg 0 h0).differentiableAt,
      norm_conj] at hlam0
    exact hlam0
  have hmax_hg : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ + ‖deriv g z‖ ≤ X := fun z hz ↦ by
    have hev : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) hfg
    have hhz := hmax z hz
    rw [maxDirectionalStretch_apply, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
      planarWirtingerDerivBar_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
      norm_conj] at hhz
    exact hhz
  have h_hol : ∀ μ : ℂ, ‖μ‖ = 1 →
      Set.InjOn (fun z ↦ h z + μ * g z) (ball 0 ρ) ∧
        ball (0 : ℂ) R ⊆ (fun z ↦ h z + μ * g z) '' ball 0 ρ := by
    intro μ hμ
    let Fμ : ℂ → ℂ := fun z ↦ h z + μ * g z
    set c := deriv h 0 + μ * deriv g 0
    have hc_ge : 1 ≤ ‖c‖ := by
      have hrev := abs_norm_sub_norm_le (deriv h 0) (-(μ * deriv g 0))
      rw [sub_neg_eq_add, norm_neg, norm_mul, hμ, one_mul, hlam0'] at hrev
      exact hrev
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
    have hdΦ_le : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv Φ z‖ ≤ X := fun z hz ↦ by
      have hhd := (hh z hz).differentiableAt.hasDerivAt
      have hgd := (hg z hz).differentiableAt.hasDerivAt
      have hΦd : HasDerivAt Φ ((deriv h z + μ * deriv g z) / c) z :=
        (hhd.add (hgd.const_mul μ)).div_const c
      rw [hΦd.deriv, norm_div]
      have hnum : ‖deriv h z + μ * deriv g z‖ ≤ X := by
        calc ‖deriv h z + μ * deriv g z‖ ≤ ‖deriv h z‖ + ‖μ * deriv g z‖ := norm_add_le _ _
          _ = ‖deriv h z‖ + ‖deriv g z‖ := by rw [norm_mul, hμ, one_mul]
          _ ≤ X := hmax_hg z hz
      exact (div_le_self (norm_nonneg _) hc_ge).trans hnum
    have h_re_lb : ∀ z ∈ ball (0 : ℂ) 1, 1 - X * ‖z‖ / (1 - ‖z‖) ≤ (deriv Φ z).re := fun z hz ↦ by
      have h_dev := norm_deriv_sub_one_le_alluKumar hΦ_diff hdΦ0 hX hdΦ_le hz
      have h_re : 1 - (deriv Φ z).re ≤ ‖deriv Φ z - 1‖ := by
        have h := Complex.re_le_norm (1 - deriv Φ z)
        rwa [norm_sub_rev, sub_re, one_re] at h
      linarith
    have h_re_pos : ∀ z ∈ ball (0 : ℂ) ρ, 0 < (deriv Φ z).re := fun z hz ↦ by
      have hz_norm : ‖z‖ < ρ := mem_ball_zero_iff.mp hz
      have h_lt1 : ‖z‖ < 1 := hz_norm.trans hρ1
      have h1 : X * ‖z‖ < 1 - ‖z‖ := by
        have := mul_lt_mul_of_pos_left hz_norm (by linarith : (0 : ℝ) < 1 + X)
        rw [show (1 + X) * ρ = 1 by
          dsimp [ρ]; field_simp [show (1 : ℝ) + X ≠ 0 by linarith]] at this
        linarith
      have h_pos : 0 < 1 - X * ‖z‖ / (1 - ‖z‖) := by
        rw [sub_pos, div_lt_one (sub_pos.mpr h_lt1)]; exact h1
      exact h_pos.trans_le (h_re_lb z (ball_subset_ball hρ1.le hz))
    have hinj_Φ : Set.InjOn Φ (ball 0 ρ) :=
      (convex_ball (0 : ℂ) ρ).injOn_of_re_mul_deriv_pos (1 : ℂ) fun z hz ↦ by
        simpa using h_re_pos z hz
    have hinj_Fμ : Set.InjOn Fμ (ball 0 ρ) := fun z₁ hz₁ z₂ hz₂ heq ↦
      hinj_Φ hz₁ hz₂ (by simp [Φ, heq])
    have hsphere : ∀ z' ∈ sphere (0 : ℂ) ρ, R ≤ ‖Fμ z' - Fμ 0‖ := fun z' hz' ↦ by
      have hzr : ‖z'‖ = ρ := mem_sphere_zero_iff_norm.mp hz'
      have hz'_ne : z' ≠ 0 := norm_pos_iff.mp (hzr.symm ▸ hρ0)
      have h_mem : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z' ∈ ball 0 1 := fun t ht ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hzr]
        exact (mul_le_of_le_one_left hρ0.le ht.2).trans_lt hρ1
      let G : ℝ → ℝ := fun t ↦
        ρ * (z'⁻¹ * Φ ((t : ℂ) * z')).re -
          ((1 + X) * (ρ * t) + X * Real.log (1 - ρ * t))
      have hG_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt G
            (ρ * ((deriv Φ ((t : ℂ) * z')).re - (1 - X * (ρ * t) / (1 - ρ * t)))) t := by
        intro t ht
        have h_sub_pos : 0 < 1 - ρ * t := by nlinarith [ht.1, ht.2]
        have h1_seg : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z') z' t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z'
        have h2_Φ : HasDerivAt Φ (deriv Φ ((t : ℂ) * z')) ((t : ℂ) * z') :=
          (hΦ_diff.differentiableAt (isOpen_ball.mem_nhds (h_mem t ht))).hasDerivAt
        have h3_mul : HasDerivAt (fun s : ℝ ↦ z'⁻¹ * Φ ((s : ℂ) * z'))
            (deriv Φ ((t : ℂ) * z')) t := by
          simpa [inv_mul_cancel_left₀ hz'_ne] using (h2_Φ.scomp t h1_seg).const_mul z'⁻¹
        have h_lhs := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h3_mul).const_mul ρ
        have ha : HasDerivAt (fun s : ℝ ↦ (1 + X) * (ρ * s)) ((1 + X) * ρ) t := by
          simpa [mul_assoc] using ((hasDerivAt_id t).const_mul ρ).const_mul (1 + X)
        have hb : HasDerivAt (fun s : ℝ ↦ X * Real.log (1 - ρ * s))
            (X * (-ρ / (1 - ρ * t))) t := by
          have hb0 : HasDerivAt (fun s : ℝ ↦ 1 - ρ * s) (-ρ) t := by
            simpa using ((hasDerivAt_id t).const_mul ρ).const_sub 1
          exact (hb0.log h_sub_pos.ne').const_mul X
        refine (h_lhs.sub (ha.add hb)).congr_deriv ?_
        simp only [Complex.reCLM_apply]
        dsimp [ρ]
        field_simp [h_sub_pos.ne', show (1 : ℝ) + X ≠ 0 by linarith,
          show (1 : ℝ) + X - t ≠ 0 by linarith [ht.1, ht.2, hX]]
        ring
      obtain ⟨t₀, ht₀, ht₀_eq⟩ := exists_hasDerivAt_eq_slope G
        (fun t ↦ ρ * ((deriv Φ ((t : ℂ) * z')).re - (1 - X * (ρ * t) / (1 - ρ * t))))
        zero_lt_one (fun t ht ↦ (hG_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hG_deriv t (Ioo_subset_Icc_self ht))
      have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht₀
      have hnorm_tz : ‖(t₀ : ℂ) * z'‖ = ρ * t₀ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀_Icc.1, hzr, mul_comm]
      have h_re_t₀ : 1 - X * (ρ * t₀) / (1 - ρ * t₀) ≤ (deriv Φ ((t₀ : ℂ) * z')).re := by
        rw [← hnorm_tz]; exact h_re_lb _ (h_mem t₀ ht₀_Icc)
      have hG1 : G 1 ≤ ‖Φ z'‖ - R := by
        have h1 : (z'⁻¹ * Φ z').re ≤ ‖Φ z'‖ / ρ := by
          simpa [norm_mul, norm_inv, hzr, div_eq_inv_mul] using re_le_norm (z'⁻¹ * Φ z')
        have h2 : ρ * (z'⁻¹ * Φ z').re ≤ ‖Φ z'‖ := (le_div_iff₀' hρ0).mp h1
        have h_val : (1 + X) * (ρ * 1) + X * Real.log (1 - ρ * 1) = R := by
          dsimp [R, ρ]; field_simp [show (1 : ℝ) + X ≠ 0 by linarith]
        dsimp [G]; rw [one_mul, h_val]; linarith
      rw [show G 0 = 0 by simp [G, hΦ0], sub_zero, sub_zero, div_one] at ht₀_eq
      have h_nn : 0 ≤ G 1 := ht₀_eq ▸ mul_nonneg hρ0.le (sub_nonneg.mpr h_re_t₀)
      have hΦ_lb : R ≤ ‖Φ z'‖ := by linarith
      rw [show Fμ 0 = 0 by simp [Fμ, hh0, hg0], sub_zero,
        show ‖Fμ z'‖ = ‖c‖ * ‖Φ z'‖ by dsimp [Φ]; rw [norm_div, mul_div_cancel₀ _ hc_pos.ne']]
      exact hΦ_lb.trans (le_mul_of_one_le_left (norm_nonneg _) hc_ge)
    refine ⟨hinj_Fμ, ?_⟩
    simpa [show Fμ 0 = 0 by simp [Fμ, hh0, hg0]] using
      ball_subset_image_ball_of_continuousOn_of_injOn hρ0
        (hFμ_diff.continuousOn.mono (closedBall_subset_ball hρ1)) hinj_Fμ hsphere
  have h_harm := (injOn_and_ball_subset_image_add_conj_iff hρ0 hρ1.le hR_pos
    hh.differentiableOn hg.differentiableOn hh0 hg0).mp h_hol 1 norm_one
  have heq_f : EqOn (fun z ↦ h z + (1 : ℂ) * conj (g z)) f (ball 0 1) :=
    fun z hz ↦ by simp [hfg z hz]
  have hinj_f : Set.InjOn f (ball 0 ρ) := h_harm.1.congr (heq_f.mono (ball_subset_ball hρ1.le))
  have hcov_f : ball (0 : ℂ) R ⊆ f '' ball 0 ρ := by
    rw [← image_congr (heq_f.mono (ball_subset_ball hρ1.le))]; exact h_harm.2
  have hschlicht : IsSchlichtDisk f 0 R := by
    obtain ⟨hΩ_sub, hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩ :=
      exists_open_connected_preimage_ball_of_continuousOn_of_injOn isOpen_ball
        (hf.continuousOn.mono (ball_subset_ball hρ1.le)) hinj_f hR_pos hcov_f
    exact ⟨hR_pos, _, hΩ_sub.trans (ball_subset_ball hρ1.le), hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩
  exact ⟨hR_pos, hinj_f, hcov_f, hschlicht⟩

end Helpers

section TheoremsCD

/-- **Theorem C** (`[AK2022, Theorem 2.5]`, `main.tex:405–413`): let `f` be a $(K, K')$-elliptic
harmonic mapping on `Metric.ball 0 1` with `f 0 = 0`, `minDirectionalStretch f 0 = 1`, and
`minDirectionalStretch f z ≤ Λ` for all `z ∈ Metric.ball 0 1`. Then `f` is univalent on
`Metric.ball 0 (alluKumarEllipticRadius K K' Λ)` and covers the schlicht disk
`Metric.ball 0 (alluKumarEllipticSchlichtRadius K K' Λ)`. -/
theorem alluKumar_elliptic_landau {K K' Λ : ℝ} {f : ℂ → ℂ}
    (hf : IsEllipticHarmonicOn K K' f (ball 0 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hlam : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ Λ) :
    let ρ₁ := alluKumarEllipticRadius K K' Λ
    let R₁ := alluKumarEllipticSchlichtRadius K K' Λ
    0 < R₁ ∧ Set.InjOn f (ball 0 ρ₁) ∧ ball (0 : ℂ) R₁ ⊆ f '' ball 0 ρ₁ ∧
      IsSchlichtDisk f 0 R₁ := by
  have hK : 1 ≤ K := hf.one_le
  have hK' : 0 ≤ K' := hf.k'_nonneg
  have hΛ : 1 ≤ Λ := by have := hlam 0 (mem_ball_self one_pos); linarith
  set X : ℝ := K * Λ + Real.sqrt K'
  have hX : 1 ≤ X := by dsimp [X]; nlinarith [Real.sqrt_nonneg K']
  have hmax : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ X := fun z hz ↦ by
    have hq := hf.maxDirectionalStretch_le hz (hlam z hz)
    have hsq : Real.sqrt ((K * Λ) ^ 2 + 4 * K') ≤ K * Λ + 2 * Real.sqrt K' := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hK'_sq : Real.sqrt K' ^ 2 = K' := Real.sq_sqrt hK'
      nlinarith [mul_nonneg (by positivity : 0 ≤ K * Λ) (Real.sqrt_nonneg K')]
    calc maxDirectionalStretch f z ≤ (K * Λ + Real.sqrt ((K * Λ) ^ 2 + 4 * K')) / 2 := hq
      _ ≤ (K * Λ + (K * Λ + 2 * Real.sqrt K')) / 2 := by gcongr
      _ = X := by dsimp [X]; ring
  have h_res := landau_bounded_stretch_alluKumar hX hf.harmonicOnNhd hf0 hlam0 hmax
  dsimp only at h_res
  simpa only [alluKumarEllipticRadius_def, alluKumarEllipticSchlichtRadius_def, X, add_assoc] using
    h_res

/-- **Theorem D** (`[AK2022, Theorem 2.7]`, `main.tex:417–422`): let `f` be a $K$-quasiregular
harmonic mapping on `Metric.ball 0 1` with `f 0 = 0`, `complexJacobian f 0 = 1`, and
`minDirectionalStretch f z ≤ Λ` for all `z ∈ Metric.ball 0 1`. Then `f` is univalent on
`Metric.ball 0 (alluKumarJacobianRadius K Λ)` and covers the schlicht disk
`Metric.ball 0 (alluKumarJacobianSchlichtRadius K Λ)`. -/
theorem alluKumar_quasiregular_landau {K Λ : ℝ} {f : ℂ → ℂ}
    (hf : IsQuasiregularHarmonicOn K f (ball 0 1)) (hf0 : f 0 = 0)
    (hJ0 : complexJacobian f 0 = 1)
    (hlam : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ Λ) :
    let ρ₂ := alluKumarJacobianRadius K Λ
    let R₂ := alluKumarJacobianSchlichtRadius K Λ
    0 < R₂ ∧ Set.InjOn f (ball 0 ρ₂) ∧ ball (0 : ℂ) R₂ ⊆ f '' ball 0 ρ₂ ∧
      IsSchlichtDisk f 0 R₂ := by
  have hK : 1 ≤ K := hf.one_le
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hsqrtK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK0
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hLam0_sq : maxDirectionalStretch f 0 ^ 2 ≤ K := by
    have := hf.stretch_sq_le h0; rwa [hJ0, mul_one] at this
  have hLam0_le : maxDirectionalStretch f 0 ≤ Real.sqrt K := by
    rw [← Real.sqrt_sq (maxDirectionalStretch_nonneg f 0)]; exact Real.sqrt_le_sqrt hLam0_sq
  have hJ0_fac : maxDirectionalStretch f 0 * minDirectionalStretch f 0 = 1 := by
    have hpos_J0 : 0 < complexJacobian f 0 := by linarith
    have h_lt := (complexJacobian_pos_iff_norm_lt f 0).mp hpos_J0
    rw [maxDirectionalStretch_apply, minDirectionalStretch_apply, abs_of_pos (sub_pos.mpr h_lt)]
    have hsq : (‖planarWirtingerDeriv f 0‖ + ‖planarWirtingerDerivBar f 0‖) *
        (‖planarWirtingerDeriv f 0‖ - ‖planarWirtingerDerivBar f 0‖) =
        complexJacobian f 0 := by rw [complexJacobian_apply]; ring
    linarith
  have hLam0_pos : 0 < maxDirectionalStretch f 0 := by
    by_contra hle
    have hzero : maxDirectionalStretch f 0 = 0 :=
      le_antisymm (not_lt.mp hle) (maxDirectionalStretch_nonneg f 0)
    rw [hzero, zero_mul] at hJ0_fac; exact zero_ne_one hJ0_fac
  have hlam0_pos : 0 < minDirectionalStretch f 0 := by
    by_contra hle
    have hzero : minDirectionalStretch f 0 = 0 :=
      le_antisymm (not_lt.mp hle) (minDirectionalStretch_nonneg f 0)
    rw [hzero, mul_zero] at hJ0_fac; exact zero_ne_one hJ0_fac
  have hlam0_ge : 1 / Real.sqrt K ≤ minDirectionalStretch f 0 := by
    have h_eq : minDirectionalStretch f 0 = 1 / maxDirectionalStretch f 0 := by
      field_simp [hLam0_pos.ne']; linarith
    rw [h_eq]; exact div_le_div_of_nonneg_left one_pos.le hLam0_pos hLam0_le
  set lam₀ : ℝ := minDirectionalStretch f 0
  let F : ℂ → ℂ := fun z ↦ f z / (lam₀ : ℂ)
  obtain ⟨h, g, hh, hg, -, hfg⟩ :=
    exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf.harmonicOnNhd
  have hF_harm : HarmonicOnNhd F (ball 0 1) := by
    intro z hz
    have hh' : AnalyticOnNhd ℂ (fun w ↦ h w / (lam₀ : ℂ)) (ball 0 1) :=
      hh.div analyticOnNhd_const fun _ _ ↦ ofReal_ne_zero.mpr hlam0_pos.ne'
    have hg' : AnalyticOnNhd ℂ (fun w ↦ g w / (lam₀ : ℂ)) (ball 0 1) :=
      hg.div analyticOnNhd_const fun _ _ ↦ ofReal_ne_zero.mpr hlam0_pos.ne'
    exact (harmonicAt_congr_nhds (eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by
      simp [F, hfg w hw, map_div₀, conj_ofReal, add_div])).mp
      (harmonicOnNhd_add_conj_of_analyticOnNhd hh' hg' z hz)
  have hF0 : F 0 = 0 := by simp [F, hf0]
  have hF_wirt : ∀ z ∈ ball (0 : ℂ) 1,
      maxDirectionalStretch F z = maxDirectionalStretch f z / lam₀ ∧
      minDirectionalStretch F z = minDirectionalStretch f z / lam₀ := by
    intro z hz
    have hev_f : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) hfg
    have hev_F : F =ᶠ[𝓝 z] fun w ↦ (h w / (lam₀ : ℂ)) + conj (g w / (lam₀ : ℂ)) :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by
        simp [F, hfg w hw, map_div₀, conj_ofReal, add_div]
    have hda := (hh z hz).differentiableAt; have hdb := (hg z hz).differentiableAt
    have hda' : DifferentiableAt ℂ (fun w ↦ h w / (lam₀ : ℂ)) z := hda.div_const _
    have hdb' : DifferentiableAt ℂ (fun w ↦ g w / (lam₀ : ℂ)) z := hdb.div_const _
    have hd_h : deriv (fun w ↦ h w / (lam₀ : ℂ)) z = deriv h z / (lam₀ : ℂ) :=
      (hda.hasDerivAt.div_const (lam₀ : ℂ)).deriv
    have hd_g : deriv (fun w ↦ g w / (lam₀ : ℂ)) z = deriv g z / (lam₀ : ℂ) :=
      (hdb.hasDerivAt.div_const (lam₀ : ℂ)).deriv
    rw [maxDirectionalStretch_apply, hev_F.planarWirtingerDeriv, hev_F.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj hda' hdb', planarWirtingerDerivBar_add_conj hda' hdb',
      norm_conj, hd_h, hd_g, norm_div, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hlam0_pos.le, maxDirectionalStretch_apply, hev_f.planarWirtingerDeriv,
      hev_f.planarWirtingerDerivBar, planarWirtingerDeriv_add_conj hda hdb,
      planarWirtingerDerivBar_add_conj hda hdb, norm_conj]
    rw [minDirectionalStretch_apply, hev_F.planarWirtingerDeriv, hev_F.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj hda' hdb', planarWirtingerDerivBar_add_conj hda' hdb',
      norm_conj, hd_h, hd_g, norm_div, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hlam0_pos.le, minDirectionalStretch_apply, hev_f.planarWirtingerDeriv,
      hev_f.planarWirtingerDerivBar, planarWirtingerDeriv_add_conj hda hdb,
      planarWirtingerDerivBar_add_conj hda hdb, norm_conj]
    exact ⟨by ring, by rw [← sub_div, abs_div, abs_of_pos hlam0_pos]⟩
  have hF_lam0 : minDirectionalStretch F 0 = 1 := by
    rw [(hF_wirt 0 h0).2]; exact div_self hlam0_pos.ne'
  set X := K * Real.sqrt K * Λ
  have hΛ_ge : 1 / Real.sqrt K ≤ Λ := hlam0_ge.trans (hlam 0 h0)
  have hX_ge1 : 1 ≤ X := by
    have h1 : 1 ≤ Real.sqrt K * Λ := by
      have := mul_le_mul_of_nonneg_left hΛ_ge hsqrtK.le
      rwa [mul_one_div_cancel hsqrtK.ne'] at this
    dsimp [X]; nlinarith [h1]
  have hlam_inv : 1 / lam₀ ≤ Real.sqrt K := by
    rw [div_le_iff₀ hlam0_pos, mul_comm]; rw [div_le_iff₀ hsqrtK] at hlam0_ge; exact hlam0_ge
  have hF_max : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch F z ≤ X := fun z hz ↦ by
    rw [(hF_wirt z hz).1]
    have hlt := hf.maxDirectionalStretch_le hz (hlam z hz)
    have hKΛ_nn : 0 ≤ K * Λ := mul_nonneg hK0.le ((div_pos one_pos hsqrtK).trans_le hΛ_ge).le
    calc maxDirectionalStretch f z / lam₀ ≤ (K * Λ) / lam₀ := div_le_div_of_nonneg_right hlt
            hlam0_pos.le
      _ = (1 / lam₀) * (K * Λ) := by ring
      _ ≤ Real.sqrt K * (K * Λ) := mul_le_mul_of_nonneg_right hlam_inv hKΛ_nn
      _ = X := by dsimp [X]; ring
  obtain ⟨hR_pos, hinj_F, hcov_F, _⟩ :=
    landau_bounded_stretch_alluKumar hX_ge1 hF_harm hF0 hF_lam0 hF_max
  set ρ₂ := alluKumarJacobianRadius K Λ
  set R₂ := alluKumarJacobianSchlichtRadius K Λ
  have hρ_eq : ρ₂ = 1 / (1 + X) := by dsimp [ρ₂]; rw [alluKumarJacobianRadius_def]
  have hR₂_eq : R₂ = (1 / Real.sqrt K) * (1 + X * Real.log (1 - 1 / (1 + X))) := by
    dsimp [R₂]
    rw [alluKumarJacobianSchlichtRadius_def, alluKumarJacobianRadius_def]
    dsimp [X]; field_simp [hsqrtK.ne']
  have hR₂_pos : 0 < R₂ := by rw [hR₂_eq]; exact mul_pos (div_pos one_pos hsqrtK) hR_pos
  have hρ₂_lt1 : ρ₂ < 1 := by
    rw [hρ_eq, div_lt_one (by linarith)]; linarith
  have hinj_f : Set.InjOn f (ball 0 ρ₂) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    rw [← hρ_eq] at hinj_F; apply hinj_F hz₁ hz₂; simp [F, heq]
  have hcov_f : ball (0 : ℂ) R₂ ⊆ f '' ball 0 ρ₂ := fun w hw ↦ by
    have hw_F : w / (lam₀ : ℂ) ∈ ball (0 : ℂ) (1 + X * Real.log (1 - 1 / (1 + X))) := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hlam0_pos.le,
        div_lt_iff₀ hlam0_pos]
      have h1 : R₂ ≤ (1 + X * Real.log (1 - 1 / (1 + X))) * lam₀ := by
        rw [hR₂_eq, mul_comm _ lam₀]; exact mul_le_mul_of_nonneg_right hlam0_ge hR_pos.le
      exact (mem_ball_zero_iff.mp hw).trans_le h1
    obtain ⟨z, hz, hz_eq⟩ := hcov_F hw_F
    rw [← hρ_eq] at hz
    refine ⟨z, hz, ?_⟩
    exact (div_left_inj₀ (ofReal_ne_zero.mpr hlam0_pos.ne')).mp hz_eq
  have hsch_f : IsSchlichtDisk f 0 R₂ := by
    obtain ⟨hΩ_sub, hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩ :=
      exists_open_connected_preimage_ball_of_continuousOn_of_injOn isOpen_ball
        (hf.harmonicOnNhd.continuousOn.mono (ball_subset_ball hρ₂_lt1.le)) hinj_f hR₂_pos hcov_f
    exact ⟨hR₂_pos, _, hΩ_sub.trans (ball_subset_ball hρ₂_lt1.le), hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩
  exact ⟨hR₂_pos, hinj_f, hcov_f, hsch_f⟩

end TheoremsCD

end Papers.arxiv_2404_07666
