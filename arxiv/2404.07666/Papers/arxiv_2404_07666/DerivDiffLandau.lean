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
public import PaperLib.Analysis.HarmonicMapping.Bloch

import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2404_07666.KeyLemmas
import Papers.arxiv_2404_07666.ParsevalBounds

/-!
# Theorem 8 and Theorem B: Derivative-Difference and Series Landau-Bloch Theorems

This module formalizes Theorem 8, the Remark after Theorem 8, and Theorem B
(`[LLL2020, Theorem 3.5]`) from Sections 1, 2, and 4.7 of M.-S. Liu and H. Xu,
*On the elliptic harmonic mappings and sense-preserving harmonic mappings*
(`main.tex`, lines 389–399, 648–664, and 973–1035):

1. **Theorem 8 (`HLP-th0`)** (`Papers.arxiv_2404_07666.harmonic_landau_deriv_diff_bound`,
   sharpness `Papers.arxiv_2404_07666.harmonic_landau_deriv_diff_bound_sharp`): any harmonic
   mapping $f = h + \overline{g}$ on `Metric.ball 0 1` with `f 0 = 0`,
   `minDirectionalStretch f 0 = 1`, and
   `‖h'(z) - h'(0)‖ + ‖g'(z) - g'(0)‖ ≤ (M^2 - 1) * (2 * M * ‖z‖ - ‖z‖^2) / (M - ‖z‖)^2` on
   `Metric.ball 0 (classicalLandauRadius M)` (`M > 1`) is univalent on `Metric.ball 0 r₀` and
   covers the sharp schlicht disk `Metric.ball 0 (M * r₀^2)` (attained by
   `Complex.classicalLandauExtremal M`).
2. **Remark** (`Papers.arxiv_2404_07666.norm_deriv_sub_zero_add_le_tsum`): for
   `z ∈ Metric.ball 0 1`,
   `‖h'(z) - h'(0)‖ + ‖g'(z) - g'(0)‖ ≤ ∑' k, (k+2)(‖a_{k+2}‖ + ‖b_{k+2}‖) ‖z‖^{k+1}`.
3. **Theorem B (`[LLL2020, Theorem 3.5]`)**
   (`Papers.arxiv_2404_07666.liuLuoLuo_landau_series_bound`, sharpness
   `Papers.arxiv_2404_07666.liuLuoLuo_landau_series_bound_sharp`): specialization to the
   majorant series hypothesis
   `∑_{n=2}^∞ n (‖a_n‖ + ‖b_n‖) r^{n-1} ≤ (M^2 - 1)(2Mr - r^2)/(M - r)^2`.

## Source correspondence

Corresponds to `main.tex`, Theorem B (lines 389–399), Theorem 8
(`\label{HLP-th0}`, lines 648–658 and 973–1035), and the Remark after Theorem 8 (lines 660–664).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_07666

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ComplexConjugate Topology

section Theorem8

/-- **Theorem 8 (`HLP-th0`)**: suppose `1 < M`, `f = h + conj g` is harmonic on `Metric.ball 0 1`
with `f 0 = 0`, `minDirectionalStretch f 0 = 1`, and for all
`z ∈ Metric.ball 0 (classicalLandauRadius M)`,
`‖deriv h z - deriv h 0‖ + ‖deriv g z - deriv g 0‖ ≤`
`(M^2 - 1) * (2 * M * ‖z‖ - ‖z‖^2) / (M - ‖z‖)^2`.
Then `f` is univalent on `Metric.ball 0 (classicalLandauRadius M)` and covers the schlicht disk
`Metric.ball 0 (classicalLandauSchlichtRadius M)`. -/
theorem harmonic_landau_deriv_diff_bound {M : ℝ} (hM : 1 < M) {f h g : ℂ → ℂ}
    (hf0 : f 0 = 0) (hlam0 : minDirectionalStretch f 0 = 1)
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hbound : ∀ z ∈ ball (0 : ℂ) (classicalLandauRadius M),
      ‖deriv h z - deriv h 0‖ + ‖deriv g z - deriv g 0‖ ≤
        (M ^ 2 - 1) * (2 * M * ‖z‖ - ‖z‖ ^ 2) / (M - ‖z‖) ^ 2) :
    let r₀ := classicalLandauRadius M
    let R₀ := classicalLandauSchlichtRadius M
    Set.InjOn f (ball 0 r₀) ∧ ball (0 : ℂ) R₀ ⊆ f '' ball 0 r₀ ∧ IsSchlichtDisk f 0 R₀ := by
  set r₀ := classicalLandauRadius M
  set R₀ := classicalLandauSchlichtRadius M
  have hr₀_pos : 0 < r₀ := classicalLandauRadius_pos hM.le
  have hr₀_le1 : r₀ ≤ 1 := classicalLandauRadius_le_one hM.le
  have hr₀_lt1 : r₀ < 1 := by
    dsimp [r₀, classicalLandauRadius_def]
    have hsq := Real.sqrt_pos.mpr (by nlinarith : 0 < M ^ 2 - 1)
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hr₀_lt_M : r₀ < M := hr₀_lt1.trans hM
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hquad : r₀ ^ 2 - 2 * M * r₀ + 1 = 0 := classicalLandauRadius_sq_sub_two_mul_add_one hM.le
  have h_den_r₀ : M - r₀ ≠ 0 := (sub_pos.mpr hr₀_lt_M).ne'
  have h_val_r₀ : (M ^ 2 - 1) * (2 * M * r₀ - r₀ ^ 2) / (M - r₀) ^ 2 = 1 := by
    have h1 : 2 * M * r₀ - r₀ ^ 2 = 1 := by linarith
    have h2 : (M - r₀) ^ 2 = M ^ 2 - 1 := by nlinarith
    rw [h1, mul_one, h2, div_self (by nlinarith : M ^ 2 - 1 ≠ 0)]
  have h_mono : ∀ t : ℝ, 0 ≤ t → t < r₀ →
      (M ^ 2 - 1) * (2 * M * t - t ^ 2) / (M - t) ^ 2 < 1 := by
    intro t ht0 htr₀
    have hMt : 0 < M - t := by linarith
    have hMr : 0 < M - r₀ := by linarith
    have h_id (s : ℝ) (hs : M - s ≠ 0) :
        (M ^ 2 - 1) * (2 * M * s - s ^ 2) / (M - s) ^ 2 =
          (M ^ 2 - 1) * (M ^ 2 / (M - s) ^ 2 - 1) := by
      field_simp [hs]; ring
    have h_lhs := h_id t hMt.ne'
    have h_rhs := h_id r₀ hMr.ne'
    have hsq_lt : (M - r₀) ^ 2 < (M - t) ^ 2 := by nlinarith
    have hdiv_lt : M ^ 2 / (M - t) ^ 2 < M ^ 2 / (M - r₀) ^ 2 :=
      div_lt_div_of_pos_left (sq_pos_of_pos hM0) (sq_pos_of_pos hMr) hsq_lt
    have hM2_pos : 0 < M ^ 2 - 1 := by nlinarith
    nlinarith
  let h₁ : ℂ → ℂ := fun z ↦ h z - h 0
  let g₁ : ℂ → ℂ := fun z ↦ g z - g 0
  have hh₁ : DifferentiableOn ℂ h₁ (ball 0 1) :=
    hh.differentiableOn.sub (differentiableOn_const _)
  have hg₁ : DifferentiableOn ℂ g₁ (ball 0 1) :=
    hg.differentiableOn.sub (differentiableOn_const _)
  have hh₁0 : h₁ 0 = 0 := sub_self _
  have hg₁0 : g₁ 0 = 0 := sub_self _
  have hev0 : f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ h z + conj (g z) :=
    eventually_of_mem (isOpen_ball.mem_nhds h0) hfg
  have hda0 := (hh 0 h0).differentiableAt
  have hdb0 := (hg 0 h0).differentiableAt
  have hlam0' : |‖deriv h 0‖ - ‖deriv g 0‖| = 1 := by
    rw [minDirectionalStretch_apply, hev0.planarWirtingerDeriv, hev0.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj hda0 hdb0, planarWirtingerDerivBar_add_conj hda0 hdb0,
      norm_conj] at hlam0
    exact hlam0
  have hd_eq_h : ∀ z : ℂ, deriv h₁ z = deriv h z := fun z ↦ by
    simp [h₁]
  have hd_eq_g : ∀ z : ℂ, deriv g₁ z = deriv g z := fun z ↦ by
    simp [g₁]
  have h_hol : ∀ μ : ℂ, ‖μ‖ = 1 →
      Set.InjOn (fun z ↦ h₁ z + μ * g₁ z) (ball 0 r₀) ∧
        ball (0 : ℂ) R₀ ⊆ (fun z ↦ h₁ z + μ * g₁ z) '' ball 0 r₀ := by
    intro μ hμ
    let fμ : ℂ → ℂ := fun z ↦ h₁ z + μ * g₁ z
    have hfμ_diff : DifferentiableOn ℂ fμ (ball 0 1) := hh₁.add (hg₁.const_mul μ)
    have hfμ_deriv_tail : ∀ z ∈ ball (0 : ℂ) r₀,
        ‖deriv fμ z - (deriv h 0 + μ * deriv g 0)‖ < 1 := by
      intro z hz
      have hz_1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr₀_le1 hz
      have hd_fμ : deriv fμ z = deriv h z + μ * deriv g z := by
        have h1 := ((hh₁.differentiableAt (isOpen_ball.mem_nhds hz_1)).hasDerivAt.add
          ((hg₁.differentiableAt (isOpen_ball.mem_nhds hz_1)).hasDerivAt.const_mul μ))
        dsimp only [fμ]
        rw [show (fun w ↦ h₁ w + μ * g₁ w) = h₁ + fun w ↦ μ * g₁ w from rfl,
          h1.deriv, hd_eq_h z, hd_eq_g z]
      rw [hd_fμ, show (deriv h z + μ * deriv g z) - (deriv h 0 + μ * deriv g 0) =
        (deriv h z - deriv h 0) + μ * (deriv g z - deriv g 0) by ring]
      calc ‖(deriv h z - deriv h 0) + μ * (deriv g z - deriv g 0)‖
          ≤ ‖deriv h z - deriv h 0‖ + ‖μ * (deriv g z - deriv g 0)‖ := norm_add_le _ _
        _ = ‖deriv h z - deriv h 0‖ + ‖deriv g z - deriv g 0‖ := by rw [norm_mul, hμ, one_mul]
        _ ≤ (M ^ 2 - 1) * (2 * M * ‖z‖ - ‖z‖ ^ 2) / (M - ‖z‖) ^ 2 := hbound z hz
        _ < 1 := h_mono ‖z‖ (norm_nonneg z) (mem_ball_zero_iff.mp hz)
    have h_c_ge : 1 ≤ ‖deriv h 0 + μ * deriv g 0‖ := by
      have hrev := abs_norm_sub_norm_le (deriv h 0) (-(μ * deriv g 0))
      rw [sub_neg_eq_add, norm_neg, norm_mul, hμ, one_mul, hlam0'] at hrev
      exact hrev
    have hinj : Set.InjOn fμ (ball 0 r₀) := by
      intro z₁ hz₁ z₂ hz₂ heq
      by_contra hne
      let γ : ℝ → ℂ := fun t ↦ z₂ + (t : ℂ) * (z₁ - z₂)
      have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) r₀ := fun t ht ↦ by
        have hcomb : (1 - t) • z₂ + t • z₁ = γ t := by
          simp only [γ, Complex.real_smul, ofReal_sub, ofReal_one]; ring
        exact hcomb ▸ convex_ball (0 : ℂ) r₀ hz₂ hz₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hderiv_γ : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ fμ (γ s)) (deriv fμ (γ t) * (z₁ - z₂)) t := fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        have h1 : HasDerivAt γ (z₁ - z₂) t := by
          simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z₁ - z₂)).const_add z₂
        have h2 := (hfμ_diff.differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball hr₀_le1 (hγ_mem t ht)))).hasDerivAt
        exact (h2.scomp t h1).congr_deriv (by rw [smul_eq_mul, mul_comm])
      have hcont_γ : ContinuousOn (fun t : ℝ ↦ deriv fμ (γ t) * (z₁ - z₂)) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact (((hfμ_diff.deriv isOpen_ball).continuousOn.comp (by fun_prop)
          fun t ht ↦ ball_subset_ball hr₀_le1 (hγ_mem t ht))).mul continuousOn_const
      have hftc :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_γ hcont_γ.intervalIntegrable
      have hγ0 : γ 0 = z₂ := by simp [γ]
      have hγ1 : γ 1 = z₁ := by simp [γ]
      rw [hγ1, hγ0, heq, sub_self] at hftc
      let c := deriv h 0 + μ * deriv g 0
      let err : ℝ → ℂ := fun t ↦ (deriv fμ (γ t) - c) * (z₁ - z₂)
      have hcont_err : ContinuousOn err (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact ((((hfμ_diff.deriv isOpen_ball).continuousOn.comp (by fun_prop)
          fun t ht ↦ ball_subset_ball hr₀_le1 (hγ_mem t ht)).sub continuousOn_const)).mul
          continuousOn_const
      have hsplit : (∫ t in (0 : ℝ)..1, deriv fμ (γ t) * (z₁ - z₂)) =
          c * (z₁ - z₂) + ∫ t in (0 : ℝ)..1, err t := by
        have hcongr : EqOn (fun t : ℝ ↦ deriv fμ (γ t) * (z₁ - z₂))
            (fun t : ℝ ↦ c * (z₁ - z₂) + err t) (uIcc 0 1) := fun t _ ↦ by
          dsimp [err, c]; ring
        rw [intervalIntegral.integral_congr hcongr,
          intervalIntegral.integral_add intervalIntegrable_const hcont_err.intervalIntegrable]
        simp
      have hc_eq : c * (z₁ - z₂) = -(∫ t in (0 : ℝ)..1, err t) :=
        eq_neg_of_add_eq_zero_left (hsplit.symm.trans hftc)
      have hnorm_eq : ‖c‖ * ‖z₁ - z₂‖ = ‖∫ t in (0 : ℝ)..1, err t‖ := by
        simpa [norm_mul, norm_neg] using congrArg norm hc_eq
      have h_lt_err : ‖∫ t in (0 : ℝ)..1, err t‖ < 1 * ‖z₁ - z₂‖ := by
        have h_est : ‖∫ t in (0 : ℝ)..1, err t‖ ≤ ∫ t in (0 : ℝ)..1, ‖err t‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
        have h_cont_n : ContinuousOn (fun t : ℝ ↦ ‖err t‖) (Icc 0 1) :=
          continuous_norm.comp_continuousOn (by simpa [uIcc_of_le zero_le_one] using hcont_err)
        have h_strict : ‖err 0‖ < ‖z₁ - z₂‖ := by
          dsimp [err]
          rw [norm_mul]
          exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
            (hfμ_deriv_tail _ (hγ_mem 0 ⟨le_rfl, zero_le_one⟩))
        have h_le_all : ∀ t ∈ Ioc (0 : ℝ) 1, ‖err t‖ ≤ ‖z₁ - z₂‖ := fun t ht ↦ by
          dsimp [err]
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (hfμ_deriv_tail _ (hγ_mem t ⟨ht.1.le, ht.2⟩)).le
        have h_lt_int : (∫ t in (0 : ℝ)..1, ‖err t‖) < ∫ _ in (0 : ℝ)..1, ‖z₁ - z₂‖ :=
          intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
            h_cont_n continuousOn_const h_le_all ⟨0, ⟨le_rfl, zero_le_one⟩, h_strict⟩
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h_lt_int
        linarith
      have h_ge : 1 * ‖z₁ - z₂‖ ≤ ‖c‖ * ‖z₁ - z₂‖ :=
        mul_le_mul_of_nonneg_right h_c_ge (norm_nonneg _)
      linarith
    have hsphere : ∀ z' ∈ sphere (0 : ℂ) r₀, R₀ ≤ ‖fμ z' - fμ 0‖ := by
      intro z' hz'
      have hz'_norm : ‖z'‖ = r₀ := mem_sphere_zero_iff_norm.mp hz'
      have hfμ0 : fμ 0 = 0 := by simp [fμ, hh₁0, hg₁0]
      rw [hfμ0, sub_zero]
      have h_seg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z' ∈ ball (0 : ℂ) r₀ ∨ t = 1 := fun t ht ↦ by
        rcases ht.2.eq_or_lt with rfl | ht1
        · right; rfl
        · left
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hz'_norm]
          exact mul_lt_of_lt_one_left hr₀_pos ht1
      let γ : ℝ → ℂ := fun t ↦ (t : ℂ) * z'
      have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hz'_norm]
        exact (mul_le_of_le_one_left hr₀_pos.le ht.2).trans_lt hr₀_lt1
      have hderiv_γ : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ fμ (γ s)) (deriv fμ (γ t) * z') t := fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        have h1 : HasDerivAt γ z' t := by
          simpa [γ] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z'
        have h2 := (hfμ_diff.differentiableAt (isOpen_ball.mem_nhds (hγ_ball t ht))).hasDerivAt
        exact (h2.scomp t h1).congr_deriv (by rw [smul_eq_mul, mul_comm])
      have hcont_γ : ContinuousOn (fun t : ℝ ↦ deriv fμ (γ t) * z') (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact ((hfμ_diff.deriv isOpen_ball).continuousOn.comp (by fun_prop) hγ_ball).mul
          continuousOn_const
      have hftc :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_γ hcont_γ.intervalIntegrable
      have hfμ_z' : fμ z' = (deriv h 0 + μ * deriv g 0) * z' +
          ∫ t in (0 : ℝ)..1, (deriv fμ (γ t) - (deriv h 0 + μ * deriv g 0)) * z' := by
        have h1 : fμ z' - fμ 0 = fμ z' := by rw [hfμ0, sub_zero]
        have hγ0 : γ 0 = 0 := by simp [γ]
        have hγ1 : γ 1 = z' := by simp [γ]
        let c := deriv h 0 + μ * deriv g 0
        have hcongr : EqOn (fun t : ℝ ↦ deriv fμ (γ t) * z')
            (fun t : ℝ ↦ c * z' + (deriv fμ (γ t) - c) * z') (uIcc 0 1) := fun t _ ↦ by ring
        have hcont_e : ContinuousOn (fun t : ℝ ↦ (deriv fμ (γ t) - c) * z') (uIcc 0 1) := by
          rw [uIcc_of_le zero_le_one]
          exact (((hfμ_diff.deriv isOpen_ball).continuousOn.comp (by fun_prop) hγ_ball).sub
            continuousOn_const).mul continuousOn_const
        have h_int_split :
            (∫ t in (0 : ℝ)..1, deriv fμ (γ t) * z') =
              c * z' + ∫ t in (0 : ℝ)..1, (deriv fμ (γ t) - c) * z' := by
          rw [intervalIntegral.integral_congr hcongr,
            intervalIntegral.integral_add intervalIntegrable_const hcont_e.intervalIntegrable]
          simp
        rw [hγ1, hγ0, h1] at hftc
        exact hftc.symm.trans h_int_split
      have h_int_ub : ‖∫ t in (0 : ℝ)..1, (deriv fμ (γ t) - (deriv h 0 + μ * deriv g 0)) * z'‖ ≤
          (M ^ 2 - 1) * r₀ ^ 2 / (M - r₀) := by
        have h_est : ‖∫ t in (0 : ℝ)..1, (deriv fμ (γ t) - (deriv h 0 + μ * deriv g 0)) * z'‖ ≤
            ∫ t in (0 : ℝ)..1, ‖(deriv fμ (γ t) - (deriv h 0 + μ * deriv g 0)) * z'‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
        have h_pt_ub : ∀ t ∈ Ico (0 : ℝ) 1,
            ‖(deriv fμ (γ t) - (deriv h 0 + μ * deriv g 0)) * z'‖ ≤
              r₀ * ((M ^ 2 - 1) * (2 * M * (t * r₀) - (t * r₀) ^ 2) / (M - t * r₀) ^ 2) := by
          intro t ht
          have ht_ball : γ t ∈ ball (0 : ℂ) r₀ := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hz'_norm]
            exact mul_lt_of_lt_one_left hr₀_pos ht.2
          have h_bd := hbound (γ t) ht_ball
          have h_norm_γt : ‖γ t‖ = t * r₀ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hz'_norm]
          rw [h_norm_γt] at h_bd
          have hz1 := ball_subset_ball hr₀_le1 ht_ball
          have hd_fμ : deriv fμ (γ t) = deriv h (γ t) + μ * deriv g (γ t) := by
            have h1 := ((hh₁.differentiableAt (isOpen_ball.mem_nhds hz1)).hasDerivAt.add
              ((hg₁.differentiableAt (isOpen_ball.mem_nhds hz1)).hasDerivAt.const_mul μ))
            dsimp only [fμ]
            rw [show (fun w ↦ h₁ w + μ * g₁ w) = h₁ + fun w ↦ μ * g₁ w from rfl,
              h1.deriv, hd_eq_h _, hd_eq_g _]
          rw [norm_mul, hz'_norm, hd_fμ,
            show (deriv h (γ t) + μ * deriv g (γ t)) - (deriv h 0 + μ * deriv g 0) =
              (deriv h (γ t) - deriv h 0) + μ * (deriv g (γ t) - deriv g 0) by ring]
          have htri : ‖(deriv h (γ t) - deriv h 0) + μ * (deriv g (γ t) - deriv g 0)‖ ≤
              ‖deriv h (γ t) - deriv h 0‖ + ‖deriv g (γ t) - deriv g 0‖ :=
            (norm_add_le _ _).trans_eq (by rw [norm_mul, hμ, one_mul])
          rw [mul_comm r₀]
          exact mul_le_mul_of_nonneg_right (htri.trans h_bd) hr₀_pos.le
        let F_ant : ℝ → ℝ := fun t ↦ (M ^ 2 - 1) * ((t * r₀) ^ 2 / (M - t * r₀))
        have hF_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
            HasDerivAt F_ant
              (r₀ * ((M ^ 2 - 1) * (2 * M * (t * r₀) - (t * r₀) ^ 2) / (M - t * r₀) ^ 2)) t := by
          intro t ht
          have hMt : 0 < M - t * r₀ := by nlinarith [ht.1, ht.2]
          have hd_num : HasDerivAt (fun s : ℝ ↦ (s * r₀) ^ 2) (2 * r₀ * (t * r₀)) t := by
            have h1 : HasDerivAt (fun s : ℝ ↦ s * r₀) r₀ t := by
              simpa using (hasDerivAt_id t).mul_const r₀
            convert h1.pow 2 using 1
            ring
          have hd_den : HasDerivAt (fun s : ℝ ↦ M - s * r₀) (-r₀) t := by
            have h1 : HasDerivAt (fun s : ℝ ↦ s * r₀) r₀ t := by
              simpa using (hasDerivAt_id t).mul_const r₀
            simpa using h1.const_sub M
          have hq := (hd_num.div hd_den hMt.ne').const_mul (M ^ 2 - 1)
          convert hq using 1
          field_simp [hMt.ne']
          ring
        have h_cont_ub : ContinuousOn
            (fun t : ℝ ↦ r₀ * ((M ^ 2 - 1) * (2 * M * (t * r₀) - (t * r₀) ^ 2) / (M - t * r₀) ^ 2))
            (Icc 0 1) := by
          refine ContinuousOn.mul continuousOn_const
            ((ContinuousOn.mul continuousOn_const (by fun_prop)).div (by fun_prop) fun t ht ↦ ?_)
          exact pow_ne_zero 2 (by nlinarith [ht.1, ht.2])
        have h_cont_norm : ContinuousOn
            (fun t : ℝ ↦ ‖(deriv fμ (γ t) - (deriv h 0 + μ * deriv g 0)) * z'‖) (Icc 0 1) :=
          continuous_norm.comp_continuousOn
            ((((hfμ_diff.deriv isOpen_ball).continuousOn.comp (by fun_prop) hγ_ball).sub
              continuousOn_const).mul continuousOn_const)
        have h_le_Icc : ∀ t ∈ Icc (0 : ℝ) 1,
            ‖(deriv fμ (γ t) - (deriv h 0 + μ * deriv g 0)) * z'‖ ≤
              r₀ * ((M ^ 2 - 1) * (2 * M * (t * r₀) - (t * r₀) ^ 2) / (M - t * r₀) ^ 2) := by
          intro t ht
          rcases ht.2.eq_or_lt with rfl | ht1
          · have h_tend1 :=
              (h_cont_norm 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left
                (nhdsWithin_mono 1 Ioo_subset_Icc_self)
            have h_tend2 :=
              (h_cont_ub 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left
                (nhdsWithin_mono 1 Ioo_subset_Icc_self)
            have h_nebot : NeBot (𝓝[Ioo (0 : ℝ) 1] 1) :=
              mem_closure_iff_nhdsWithin_neBot.mp
                (by simp [closure_Ioo zero_ne_one])
            have hev_n :
                ∀ᶠ s in 𝓝[Ioo (0 : ℝ) 1] 1,
                  ‖(deriv fμ (γ s) - (deriv h 0 + μ * deriv g 0)) * z'‖ ≤
                    r₀ * ((M ^ 2 - 1) * (2 * M * (s * r₀) - (s * r₀) ^ 2) / (M - s * r₀) ^ 2) :=
              eventually_nhdsWithin_of_forall fun s hs ↦ h_pt_ub s ⟨hs.1.le, hs.2⟩
            exact le_of_tendsto_of_tendsto h_tend1 h_tend2 hev_n
          · exact h_pt_ub t ⟨ht.1, ht1⟩
        have h_cont_norm_u : ContinuousOn
            (fun t : ℝ ↦ ‖(deriv fμ (γ t) - (deriv h 0 + μ * deriv g 0)) * z'‖) (uIcc 0 1) := by
          rwa [uIcc_of_le zero_le_one]
        have h_cont_ub_u : ContinuousOn
            (fun t : ℝ ↦ r₀ * ((M ^ 2 - 1) * (2 * M * (t * r₀) - (t * r₀) ^ 2) / (M - t * r₀) ^ 2))
            (uIcc 0 1) := by
          rwa [uIcc_of_le zero_le_one]
        have h_int_mono :
            (∫ t in (0 : ℝ)..1, ‖(deriv fμ (γ t) - (deriv h 0 + μ * deriv g 0)) * z'‖) ≤
              ∫ t in (0 : ℝ)..1,
                r₀ * ((M ^ 2 - 1) * (2 * M * (t * r₀) - (t * r₀) ^ 2) / (M - t * r₀) ^ 2) :=
          intervalIntegral.integral_mono_on zero_le_one h_cont_norm_u.intervalIntegrable
            h_cont_ub_u.intervalIntegrable h_le_Icc
        have h_ftc_F := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hF_deriv t (by rwa [uIcc_of_le zero_le_one] at ht))
          h_cont_ub_u.intervalIntegrable
        have hF_eval : F_ant 1 - F_ant 0 = (M ^ 2 - 1) * r₀ ^ 2 / (M - r₀) := by
          simp [F_ant]
          ring
        linarith
      have h_rev : ‖(deriv h 0 + μ * deriv g 0) * z'‖ -
          ‖∫ t in (0 : ℝ)..1, (deriv fμ (γ t) - (deriv h 0 + μ * deriv g 0)) * z'‖ ≤ ‖fμ z'‖ := by
        have htri := norm_sub_norm_le ((deriv h 0 + μ * deriv g 0) * z')
          (-∫ t in (0 : ℝ)..1, (deriv fμ (γ t) - (deriv h 0 + μ * deriv g 0)) * z')
        have h_eq' : (deriv h 0 + μ * deriv g 0) * z' -
            (-∫ t in (0 : ℝ)..1, (deriv fμ (γ t) - (deriv h 0 + μ * deriv g 0)) * z') = fμ z' := by
          rw [sub_neg_eq_add, hfμ_z']
        rw [h_eq', norm_neg] at htri
        exact htri
      have h_main_ge : r₀ ≤ ‖(deriv h 0 + μ * deriv g 0) * z'‖ := by
        rw [norm_mul, hz'_norm]
        exact le_mul_of_one_le_left hr₀_pos.le h_c_ge
      have hR₀_eq : R₀ = r₀ - (M ^ 2 - 1) * r₀ ^ 2 / (M - r₀) := by
        dsimp [R₀, classicalLandauSchlichtRadius_def]
        have h2 : M ^ 2 - 1 = (M - r₀) ^ 2 := by nlinarith
        rw [h2, show (M - r₀) ^ 2 * r₀ ^ 2 / (M - r₀) = (M - r₀) * r₀ ^ 2 by
          field_simp [h_den_r₀]]
        nlinarith [hquad]
      linarith
    refine ⟨hinj, ?_⟩
    simpa [show fμ 0 = 0 by simp [fμ, hh₁0, hg₁0]] using
      ball_subset_image_ball_of_continuousOn_of_injOn hr₀_pos
        (hfμ_diff.continuousOn.mono (closedBall_subset_ball hr₀_lt1)) hinj hsphere
  have hR₀_pos : 0 < R₀ := classicalLandauSchlichtRadius_pos hM.le
  have h_harm := (injOn_and_ball_subset_image_add_conj_iff hr₀_pos hr₀_lt1.le hR₀_pos
    hh₁ hg₁ hh₁0 hg₁0).mp h_hol 1 norm_one
  have hf_shift : ∀ z ∈ ball (0 : ℂ) 1, f z = h₁ z + (1 : ℂ) * conj (g₁ z) := by
    intro z hz
    have h0_eq : h 0 + conj (g 0) = 0 := (hfg 0 h0).symm.trans hf0
    have hfz := hfg z hz
    dsimp only [h₁, g₁]
    rw [one_mul, map_sub, hfz, show (h z - h 0) + (conj (g z) - conj (g 0)) =
      (h z + conj (g z)) - (h 0 + conj (g 0)) by ring, h0_eq, sub_zero]
  have hinj_f : Set.InjOn f (ball 0 r₀) :=
    h_harm.1.congr (fun z hz ↦ (hf_shift z (ball_subset_ball hr₀_le1 hz)).symm)
  have hcov_f : ball (0 : ℂ) R₀ ⊆ f '' ball 0 r₀ := by
    rw [← image_congr (fun z hz ↦ (hf_shift z (ball_subset_ball hr₀_le1 hz)).symm)]
    exact h_harm.2
  have hharm_f : HarmonicOnNhd f (ball 0 1) := fun z hz ↦
    (harmonicAt_congr_nhds (eventually_of_mem (isOpen_ball.mem_nhds hz)
      fun w hw ↦ (hfg w hw).symm)).mp (harmonicOnNhd_add_conj_of_analyticOnNhd hh hg z hz)
  have hschlicht : IsSchlichtDisk f 0 R₀ := by
    obtain ⟨hΩ_sub, hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩ :=
      exists_open_connected_preimage_ball_of_continuousOn_of_injOn isOpen_ball
        (hharm_f.continuousOn.mono (ball_subset_ball hr₀_le1)) hinj_f hR₀_pos hcov_f
    exact ⟨hR₀_pos, _, hΩ_sub.trans (ball_subset_ball hr₀_le1), hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩
  exact ⟨hinj_f, hcov_f, hschlicht⟩

/-- Sharpness of Theorem 8 (`HLP-th0`) via `f₀ = classicalLandauExtremal M`. -/
theorem harmonic_landau_deriv_diff_bound_sharp {M : ℝ} (hM : 1 < M) :
    let f₀ := classicalLandauExtremal M
    let r₀ := classicalLandauRadius M
    let R₀ := classicalLandauSchlichtRadius M
    f₀ 0 = 0 ∧ minDirectionalStretch f₀ 0 = 1 ∧ AnalyticOnNhd ℂ f₀ (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) r₀,
        ‖deriv f₀ z - deriv f₀ 0‖ +
          ‖deriv (fun _ : ℂ ↦ (0 : ℂ)) z - deriv (fun _ : ℂ ↦ (0 : ℂ)) 0‖ ≤
          (M ^ 2 - 1) * (2 * M * ‖z‖ - ‖z‖ ^ 2) / (M - ‖z‖) ^ 2) ∧
      (∀ r : ℝ, r₀ < r → ¬ Set.InjOn f₀ (ball 0 r)) ∧
      ((R₀ : ℂ) ∉ f₀ '' ball 0 r₀) ∧
      ∀ R' : ℝ, R₀ < R' → ¬ (ball (0 : ℂ) R' ⊆ f₀ '' ball 0 r₀) := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hMc : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hM0.ne'
  set f₀ := classicalLandauExtremal M
  set r₀ := classicalLandauRadius M
  set R₀ := classicalLandauSchlichtRadius M
  have hf₀_diff := differentiableOn_classicalLandauExtremal hM
  have hf₀_an : AnalyticOnNhd ℂ f₀ (ball 0 1) := hf₀_diff.analyticOnNhd isOpen_ball
  have hf₀0 := classicalLandauExtremal_zero M
  have hdf₀0 := deriv_classicalLandauExtremal_zero hM
  have hlam0 : minDirectionalStretch f₀ 0 = 1 := by
    have hda := hf₀_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    rw [minDirectionalStretch_apply, planarWirtingerDeriv_of_differentiableAt hda,
      planarWirtingerDerivBar_of_differentiableAt hda, hdf₀0, norm_one, norm_zero, sub_zero,
      abs_one]
  have hf₀_deriv : ∀ z ∈ ball (0 : ℂ) 1,
      deriv f₀ z - 1 =
        ((-(M : ℂ) ^ 2 + 1) * (2 * (M : ℂ) * z - z ^ 2)) / ((M : ℂ) - z) ^ 2 := by
    intro z hz
    have hden : (M : ℂ) - z ≠ 0 := fun h0 ↦ by
      have hnorm := congrArg norm (sub_eq_zero.mp h0).symm
      rw [Complex.norm_real, Real.norm_of_nonneg hM0.le] at hnorm
      linarith [mem_ball_zero_iff.mp hz]
    have hd : HasDerivAt f₀
        ((M : ℂ) * (((1 - (M : ℂ) * z) / ((M : ℂ) - z)) +
          z * ((-(M : ℂ) * ((M : ℂ) - z) - (1 - (M : ℂ) * z) * (-1)) /
            ((M : ℂ) - z) ^ 2))) z := by
      dsimp only [f₀]
      rw [classicalLandauExtremal_def]
      have h1 : HasDerivAt (fun w : ℂ ↦ (M : ℂ) * w) (M : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (M : ℂ)
      have h2 : HasDerivAt (fun w : ℂ ↦ (1 - (M : ℂ) * w) / ((M : ℂ) - w))
          ((-(M : ℂ) * ((M : ℂ) - z) - (1 - (M : ℂ) * z) * (-1)) / ((M : ℂ) - z) ^ 2) z := by
        have ha : HasDerivAt (fun w : ℂ ↦ 1 - (M : ℂ) * w) (-(M : ℂ)) z := by
          simpa using ((hasDerivAt_id z).const_mul (M : ℂ)).const_sub 1
        have hb : HasDerivAt (fun w : ℂ ↦ (M : ℂ) - w) (-1) z := by
          simpa using (hasDerivAt_id z).const_sub (M : ℂ)
        exact ha.div hb hden
      have hp := h1.fun_mul h2
      refine hp.congr_deriv ?_
      ring
    rw [hd.deriv]
    field_simp [hden]
    ring
  have hf₀_bound : ∀ z ∈ ball (0 : ℂ) r₀,
      ‖deriv f₀ z - deriv f₀ 0‖ +
        ‖deriv (fun _ : ℂ ↦ (0 : ℂ)) z - deriv (fun _ : ℂ ↦ (0 : ℂ)) 0‖ ≤
        (M ^ 2 - 1) * (2 * M * ‖z‖ - ‖z‖ ^ 2) / (M - ‖z‖) ^ 2 := by
    intro z hz
    have hr₀_lt1 : r₀ < 1 := by
      dsimp [r₀, classicalLandauRadius_def]
      have hsq := Real.sqrt_pos.mpr (by nlinarith : 0 < M ^ 2 - 1)
      exact (div_lt_one (by linarith)).mpr (by linarith)
    have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr₀_lt1.le hz
    have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz1
    have h_zero : ‖deriv (fun _ : ℂ ↦ (0 : ℂ)) z - deriv (fun _ : ℂ ↦ (0 : ℂ)) 0‖ = 0 := by simp
    rw [h_zero, add_zero, hdf₀0, hf₀_deriv z hz1]
    have h_num_fac : -(M : ℂ) ^ 2 + 1 = -(((M : ℂ) ^ 2 - 1)) := by ring
    have hden_ne : (M : ℂ) - z ≠ 0 := fun h0 ↦ by
      have hnorm := congrArg norm (sub_eq_zero.mp h0).symm
      rw [Complex.norm_real, Real.norm_of_nonneg hM0.le] at hnorm
      linarith
    have hden_pos : 0 < ‖(M : ℂ) - z‖ := norm_pos_iff.mpr hden_ne
    have hMr_pos : 0 < M - ‖z‖ := by linarith
    have hM2_pos : 0 < M ^ 2 - 1 := by nlinarith
    rw [h_num_fac, norm_div, norm_mul, norm_neg, norm_pow,
      show (M : ℂ) ^ 2 - 1 = ((M ^ 2 - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hM2_pos.le, mul_div_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hM2_pos.le
    rw [div_le_div_iff₀ (sq_pos_of_pos hden_pos) (sq_pos_of_pos hMr_pos)]
    have h_nn1 : 0 ≤ ‖2 * (M : ℂ) * z - z ^ 2‖ * (M - ‖z‖) ^ 2 := by positivity
    have h_nn2 : 0 ≤ (2 * M * ‖z‖ - ‖z‖ ^ 2) * ‖(M : ℂ) - z‖ ^ 2 :=
      mul_nonneg (by nlinarith [norm_nonneg z]) (sq_nonneg _)
    refine (sq_le_sq₀ h_nn1 h_nn2).mp ?_
    set d : ℝ := M * (‖z‖ - z.re)
    have hd_nn : 0 ≤ d := mul_nonneg hM0.le (sub_nonneg.mpr (Complex.re_le_norm z))
    have hz_sq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have h_norm_den : ‖(M : ℂ) - z‖ ^ 2 = (M - ‖z‖) ^ 2 + 2 * d := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [sub_re, sub_im, ofReal_re, ofReal_im]
      dsimp only [d]
      linarith [hz_sq]
    have h_norm_num : ‖2 * (M : ℂ) * z - z ^ 2‖ ^ 2 =
        ‖z‖ ^ 2 * ((2 * M - ‖z‖) ^ 2 + 4 * d) := by
      rw [show 2 * (M : ℂ) * z - z ^ 2 = z * (2 * (M : ℂ) - z) by ring, norm_mul, mul_pow]
      congr 1
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat]
      dsimp only [d]
      linarith [hz_sq]
    rw [mul_pow, mul_pow, h_norm_num, h_norm_den]
    have h_diff_id : (2 * M * ‖z‖ - ‖z‖ ^ 2) ^ 2 * ((M - ‖z‖) ^ 2 + 2 * d) ^ 2 -
        ‖z‖ ^ 2 * ((2 * M - ‖z‖) ^ 2 + 4 * d) * ((M - ‖z‖) ^ 2) ^ 2 =
        ‖z‖ ^ 2 * (4 * d * (M - ‖z‖) ^ 2 * M * (3 * M - 2 * ‖z‖) +
          4 * d ^ 2 * (2 * M - ‖z‖) ^ 2) := by ring
    have h_rhs_nn : 0 ≤ ‖z‖ ^ 2 * (4 * d * (M - ‖z‖) ^ 2 * M * (3 * M - 2 * ‖z‖) +
        4 * d ^ 2 * (2 * M - ‖z‖) ^ 2) := by
      have h3M : 0 ≤ 3 * M - 2 * ‖z‖ := by linarith
      positivity
    linarith
  have hnot_inj : ∀ r : ℝ, r₀ < r → ¬ Set.InjOn f₀ (ball 0 r) :=
    fun _ hr ↦ not_injOn_ball_classicalLandauExtremal_of_gt hM hr
  have hnmem := classicalLandauSchlichtRadius_notMem_image_classicalLandauExtremal hM
  refine ⟨hf₀0, hlam0, hf₀_an, hf₀_bound, hnot_inj, hnmem, fun R' hR' hsub ↦ ?_⟩
  have hR₀_pos := (classicalLandauSchlichtRadius_pos hM.le).le
  have hmem : (R₀ : ℂ) ∈ ball (0 : ℂ) R' := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hR₀_pos]
    exact hR'
  exact hnmem (hsub hmem)

end Theorem8

section TheoremBAndRemark

private lemma hasSum_deriv_sub_zero_tail {h : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hz : z ∈ ball 0 1) :
    HasSum (fun k : ℕ ↦ ((k + 2 : ℂ) *
        (iteratedDeriv (k + 2) h 0 / ((k + 2).factorial : ℂ))) * z ^ (k + 1))
      (deriv h z - deriv h 0) := by
  have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_deriv_taylorCoeff_mul_pow hh hz)
  rw [Finset.sum_range_one] at hshift
  simp only [Nat.cast_zero, zero_add, one_mul, iteratedDeriv_one, Nat.factorial_one,
    Nat.cast_one, div_one, pow_zero, mul_one] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  push_cast
  ring

/-- **Remark after Theorem 8** (`main.tex:660–664`): for holomorphic `h, g` on `Metric.ball 0 1`
and `z ∈ Metric.ball 0 1`, the majorant series `∑_{n=2}^∞ n (‖a_n‖ + ‖b_n‖) ‖z‖^{n-1}` is
summable and bounds `‖deriv h z - deriv h 0‖ + ‖deriv g z - deriv g 0‖`. -/
theorem norm_deriv_sub_zero_add_le_tsum {h g : ℂ → ℂ} {z : ℂ}
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hz : z ∈ ball 0 1) :
    let a := fun n : ℕ ↦ iteratedDeriv n h 0 / (n.factorial : ℂ)
    let b := fun n : ℕ ↦ iteratedDeriv n g 0 / (n.factorial : ℂ)
    Summable (fun k : ℕ ↦ ((k + 2 : ℝ)) * (‖a (k + 2)‖ + ‖b (k + 2)‖) * ‖z‖ ^ (k + 1)) ∧
      ‖deriv h z - deriv h 0‖ + ‖deriv g z - deriv g 0‖ ≤
        ∑' k : ℕ, ((k + 2 : ℝ)) * (‖a (k + 2)‖ + ‖b (k + 2)‖) * ‖z‖ ^ (k + 1) := by
  have hsum_h := hasSum_deriv_sub_zero_tail hh.differentiableOn hz
  have hsum_g := hasSum_deriv_sub_zero_tail hg.differentiableOn hz
  have hs_h : Summable (fun k : ℕ ↦
      ((k + 2 : ℝ)) * ‖iteratedDeriv (k + 2) h 0 / ((k + 2).factorial : ℂ)‖ *
        ‖z‖ ^ (k + 1)) := by
    refine hsum_h.summable.norm.congr fun k ↦ ?_
    rw [norm_mul, norm_mul, norm_pow,
      show (k : ℂ) + 2 = ((k + 2 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; rfl
  have hs_g : Summable (fun k : ℕ ↦
      ((k + 2 : ℝ)) * ‖iteratedDeriv (k + 2) g 0 / ((k + 2).factorial : ℂ)‖ *
        ‖z‖ ^ (k + 1)) := by
    refine hsum_g.summable.norm.congr fun k ↦ ?_
    rw [norm_mul, norm_mul, norm_pow,
      show (k : ℂ) + 2 = ((k + 2 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; rfl
  have hle_h : ‖deriv h z - deriv h 0‖ ≤ ∑' k : ℕ,
      ((k + 2 : ℝ)) * ‖iteratedDeriv (k + 2) h 0 / ((k + 2).factorial : ℂ)‖ * ‖z‖ ^ (k + 1) := by
    rw [← hsum_h.tsum_eq]
    refine (norm_tsum_le_tsum_norm hsum_h.summable.norm).trans_eq (tsum_congr fun k ↦ ?_)
    rw [norm_mul, norm_mul, norm_pow,
      show (k : ℂ) + 2 = ((k + 2 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; rfl
  have hle_g : ‖deriv g z - deriv g 0‖ ≤ ∑' k : ℕ,
      ((k + 2 : ℝ)) * ‖iteratedDeriv (k + 2) g 0 / ((k + 2).factorial : ℂ)‖ * ‖z‖ ^ (k + 1) := by
    rw [← hsum_g.tsum_eq]
    refine (norm_tsum_le_tsum_norm hsum_g.summable.norm).trans_eq (tsum_congr fun k ↦ ?_)
    rw [norm_mul, norm_mul, norm_pow,
      show (k : ℂ) + 2 = ((k + 2 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; rfl
  have h_sum_eq : (fun k : ℕ ↦ ((k + 2 : ℝ)) *
      (‖iteratedDeriv (k + 2) h 0 / ((k + 2).factorial : ℂ)‖ +
        ‖iteratedDeriv (k + 2) g 0 / ((k + 2).factorial : ℂ)‖) * ‖z‖ ^ (k + 1)) =
      fun k : ℕ ↦ ((k + 2 : ℝ) * ‖iteratedDeriv (k + 2) h 0 / ((k + 2).factorial : ℂ)‖ *
        ‖z‖ ^ (k + 1)) +
        ((k + 2 : ℝ) * ‖iteratedDeriv (k + 2) g 0 / ((k + 2).factorial : ℂ)‖ *
          ‖z‖ ^ (k + 1)) := funext fun k ↦ by ring
  refine ⟨h_sum_eq ▸ hs_h.add hs_g, ?_⟩
  calc ‖deriv h z - deriv h 0‖ + ‖deriv g z - deriv g 0‖
      ≤ (∑' k : ℕ, ((k + 2 : ℝ)) *
          ‖iteratedDeriv (k + 2) h 0 / ((k + 2).factorial : ℂ)‖ * ‖z‖ ^ (k + 1)) +
        (∑' k : ℕ, ((k + 2 : ℝ)) *
          ‖iteratedDeriv (k + 2) g 0 / ((k + 2).factorial : ℂ)‖ * ‖z‖ ^ (k + 1)) :=
          add_le_add hle_h hle_g
    _ = ∑' k : ℕ, ((k + 2 : ℝ)) *
          (‖iteratedDeriv (k + 2) h 0 / ((k + 2).factorial : ℂ)‖ +
            ‖iteratedDeriv (k + 2) g 0 / ((k + 2).factorial : ℂ)‖) * ‖z‖ ^ (k + 1) := by
          rw [← hs_h.tsum_add hs_g]
          refine tsum_congr fun k ↦ by ring

/-- **Theorem B** (`[LLL2020, Theorem 3.5]`, `main.tex:389–399`): suppose `1 < M`, `f = h + conj g`
is harmonic on `Metric.ball 0 1` with `f 0 = 0`, `minDirectionalStretch f 0 = 1`, and for all
`0 ≤ r ≤ classicalLandauRadius M`,
`∑_{n=2}^∞ n (‖a_n‖ + ‖b_n‖) r^{n-1} ≤ (M^2 - 1) * (2 * M * r - r^2) / (M - r)^2`.
Then `f` is univalent on `Metric.ball 0 (classicalLandauRadius M)` and covers the schlicht disk
`Metric.ball 0 (classicalLandauSchlichtRadius M)`. -/
theorem liuLuoLuo_landau_series_bound {M : ℝ} (hM : 1 < M) {f h g : ℂ → ℂ}
    (hf0 : f 0 = 0) (hlam0 : minDirectionalStretch f 0 = 1)
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hseries : ∀ r : ℝ, 0 ≤ r → r ≤ classicalLandauRadius M →
      let a := fun n : ℕ ↦ iteratedDeriv n h 0 / (n.factorial : ℂ)
      let b := fun n : ℕ ↦ iteratedDeriv n g 0 / (n.factorial : ℂ)
      (∑' k : ℕ, ((k + 2 : ℝ)) * (‖a (k + 2)‖ + ‖b (k + 2)‖) * r ^ (k + 1)) ≤
        (M ^ 2 - 1) * (2 * M * r - r ^ 2) / (M - r) ^ 2) :
    let r₀ := classicalLandauRadius M
    let R₀ := classicalLandauSchlichtRadius M
    Set.InjOn f (ball 0 r₀) ∧ ball (0 : ℂ) R₀ ⊆ f '' ball 0 r₀ ∧ IsSchlichtDisk f 0 R₀ := by
  refine harmonic_landau_deriv_diff_bound hM hf0 hlam0 hh hg hfg fun z hz ↦ ?_
  have hr₀_lt1 : classicalLandauRadius M < 1 := by
    rw [classicalLandauRadius_def]
    have hsq := Real.sqrt_pos.mpr (by nlinarith : 0 < M ^ 2 - 1)
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr₀_lt1.le hz
  exact (norm_deriv_sub_zero_add_le_tsum hh hg hz1).2.trans
    (hseries ‖z‖ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)

/-- Sharpness of Theorem B (`[LLL2020, Theorem 3.5]`) via `f₀ = classicalLandauExtremal M`,
attaining exact equality in the series bound for all `0 ≤ r ≤ classicalLandauRadius M`. -/
theorem liuLuoLuo_landau_series_bound_sharp {M : ℝ} (hM : 1 < M) :
    let f₀ := classicalLandauExtremal M
    let r₀ := classicalLandauRadius M
    let R₀ := classicalLandauSchlichtRadius M
    f₀ 0 = 0 ∧ minDirectionalStretch f₀ 0 = 1 ∧ AnalyticOnNhd ℂ f₀ (ball 0 1) ∧
      (∀ r : ℝ, 0 ≤ r → r ≤ r₀ →
        (∑' k : ℕ, ((k + 2 : ℝ)) *
            (‖iteratedDeriv (k + 2) f₀ 0 / ((k + 2).factorial : ℂ)‖ +
              ‖iteratedDeriv (k + 2) (fun _ : ℂ ↦ (0 : ℂ)) 0 / ((k + 2).factorial : ℂ)‖) *
            r ^ (k + 1)) =
          (M ^ 2 - 1) * (2 * M * r - r ^ 2) / (M - r) ^ 2) ∧
      (∀ r : ℝ, r₀ < r → ¬ Set.InjOn f₀ (ball 0 r)) ∧
      ((R₀ : ℂ) ∉ f₀ '' ball 0 r₀) ∧
      ∀ R' : ℝ, R₀ < R' → ¬ (ball (0 : ℂ) R' ⊆ f₀ '' ball 0 r₀) := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hMc : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hM0.ne'
  set f₀ := classicalLandauExtremal M
  set r₀ := classicalLandauRadius M
  set R₀ := classicalLandauSchlichtRadius M
  obtain ⟨hf₀0, hlam0, hf₀_an, _, hnot_inj, hnmem, hnot_cov⟩ :=
    harmonic_landau_deriv_diff_bound_sharp hM
  let c : ℕ → ℂ := fun n ↦
    if n = 0 then 0 else if n = 1 then 1 else -((((M ^ 2 - 1) / M ^ (n - 1) : ℝ) : ℂ))
  have hc_hasSum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (f₀ z) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hzm_lt : ‖z / (M : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM0.le, div_lt_one hM0]
      exact hz1.trans hM
    have hgeo := hasSum_geometric_of_norm_lt_one hzm_lt
    have hden_ne : (M : ℂ) - z ≠ 0 := fun h0 ↦ by
      have hnorm := congrArg norm (sub_eq_zero.mp h0).symm
      rw [Complex.norm_real, Real.norm_of_nonneg hM0.le] at hnorm; linarith
    have h1zm_ne : (1 : ℂ) - z / (M : ℂ) ≠ 0 := fun h0 ↦
      hden_ne (by
        rw [sub_eq_zero] at h0
        have h1 := congrArg ((M : ℂ) * ·) h0
        rw [mul_one, mul_div_cancel₀ _ hMc] at h1
        exact sub_eq_zero.mpr h1)
    have h_alg : f₀ z =
        z + (-(((M : ℂ) ^ 2 - 1) / (M : ℂ)) * z ^ 2) * (1 - z / (M : ℂ))⁻¹ := by
      dsimp only [f₀]
      rw [classicalLandauExtremal_def]
      field_simp [hMc, hden_ne, h1zm_ne]
      ring
    have h_tail : HasSum (fun k : ℕ ↦ c (k + 2) * z ^ (k + 2))
        ((-(((M : ℂ) ^ 2 - 1) / (M : ℂ)) * z ^ 2) * (1 - z / (M : ℂ))⁻¹) := by
      refine (hgeo.mul_left (-(((M : ℂ) ^ 2 - 1) / (M : ℂ)) * z ^ 2)).congr_fun fun k ↦ ?_
      dsimp only [c]
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        Nat.reduceEqDiff]
      rw [show k + 2 - 1 = k + 1 by omega, div_pow, pow_succ]
      push_cast
      ring
    refine (hasSum_nat_add_iff' 2).mp ?_
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [c, ↓reduceIte, zero_mul, Nat.one_ne_zero, one_mul, pow_zero, pow_one, zero_add]
    rw [h_alg, add_sub_cancel_left]
    exact h_tail
  have h_coeff (n : ℕ) : iteratedDeriv n f₀ 0 / (n.factorial : ℂ) = c n :=
    (coeff_eq_taylorCoeff_of_hasSum_pow hc_hasSum n).symm
  refine ⟨hf₀0, hlam0, hf₀_an, fun r hr0 hrr₀ ↦ ?_, hnot_inj, hnmem, hnot_cov⟩
  have hr₀_lt1 : r₀ < 1 := by
    dsimp [r₀, classicalLandauRadius_def]
    have hsq := Real.sqrt_pos.mpr (by nlinarith : 0 < M ^ 2 - 1)
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact hrr₀.trans_lt hr₀_lt1
  have h_tail_r := hasSum_deriv_sub_zero_tail hf₀_an.differentiableOn hr_ball
  have h_re_sum : HasSum (fun k : ℕ ↦
      ((k + 2 : ℝ)) * (‖iteratedDeriv (k + 2) f₀ 0 / ((k + 2).factorial : ℂ)‖ +
        ‖iteratedDeriv (k + 2) (fun _ : ℂ ↦ (0 : ℂ)) 0 / ((k + 2).factorial : ℂ)‖) *
        r ^ (k + 1))
      (-(deriv f₀ (r : ℂ) - deriv f₀ 0).re) := by
    have hre := (Complex.reCLM.hasSum h_tail_r).neg
    refine hre.congr_fun fun k ↦ ?_
    have hg0 : iteratedDeriv (k + 2) (fun _ : ℂ ↦ (0 : ℂ)) 0 = 0 := by
      rw [iteratedDeriv_const]; simp
    have hck : iteratedDeriv (k + 2) f₀ 0 / ((k + 2).factorial : ℂ) =
        -((((M ^ 2 - 1) / M ^ (k + 1) : ℝ) : ℂ)) := by
      rw [h_coeff (k + 2)]
      dsimp only [c]
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        Nat.reduceEqDiff]
      rw [show k + 2 - 1 = k + 1 by omega]
    have h_pos_coef : 0 ≤ (M ^ 2 - 1) / M ^ (k + 1) := by
      have : 0 ≤ M ^ 2 - 1 := by nlinarith
      positivity
    rw [hg0, zero_div, norm_zero, add_zero, hck, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg h_pos_coef]
    simp only [Complex.reCLM_apply, mul_neg, neg_mul, Complex.neg_re, neg_neg]
    have h_term_eq : ((k + 2 : ℂ) * (((M ^ 2 - 1) / M ^ (k + 1) : ℝ) : ℂ)) * (r : ℂ) ^ (k + 1) =
        (((k + 2 : ℝ) * ((M ^ 2 - 1) / M ^ (k + 1)) * r ^ (k + 1) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h_term_eq, Complex.ofReal_re]
  have hden_ne : (M : ℂ) - (r : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (by linarith [hrr₀.trans_lt hr₀_lt1])
  have hf₀_deriv_r : deriv f₀ (r : ℂ) - deriv f₀ 0 =
      ((-(M : ℂ) ^ 2 + 1) * (2 * (M : ℂ) * (r : ℂ) - (r : ℂ) ^ 2)) /
        ((M : ℂ) - (r : ℂ)) ^ 2 := by
    rw [deriv_classicalLandauExtremal_zero hM]
    have hd : HasDerivAt f₀
        ((M : ℂ) * (((1 - (M : ℂ) * (r : ℂ)) / ((M : ℂ) - (r : ℂ))) +
          (r : ℂ) * ((-(M : ℂ) * ((M : ℂ) - (r : ℂ)) -
            (1 - (M : ℂ) * (r : ℂ)) * (-1)) / ((M : ℂ) - (r : ℂ)) ^ 2))) (r : ℂ) := by
      dsimp only [f₀]
      rw [classicalLandauExtremal_def]
      have h1 : HasDerivAt (fun w : ℂ ↦ (M : ℂ) * w) (M : ℂ) (r : ℂ) := by
        simpa using (hasDerivAt_id (r : ℂ)).const_mul (M : ℂ)
      have h2 : HasDerivAt (fun w : ℂ ↦ (1 - (M : ℂ) * w) / ((M : ℂ) - w))
          ((-(M : ℂ) * ((M : ℂ) - (r : ℂ)) - (1 - (M : ℂ) * (r : ℂ)) * (-1)) /
            ((M : ℂ) - (r : ℂ)) ^ 2) (r : ℂ) := by
        have ha : HasDerivAt (fun w : ℂ ↦ 1 - (M : ℂ) * w) (-(M : ℂ)) (r : ℂ) := by
          simpa using ((hasDerivAt_id (r : ℂ)).const_mul (M : ℂ)).const_sub 1
        have hb : HasDerivAt (fun w : ℂ ↦ (M : ℂ) - w) (-1) (r : ℂ) := by
          simpa using (hasDerivAt_id (r : ℂ)).const_sub (M : ℂ)
        exact ha.div hb hden_ne
      exact (h1.fun_mul h2).congr_deriv (by ring)
    rw [hd.deriv]
    field_simp [hden_ne]
    ring
  rw [h_re_sum.tsum_eq, hf₀_deriv_r]
  have hcast : (((-(M ^ 2 - 1) * (2 * M * r - r ^ 2) / (M - r) ^ 2 : ℝ) : ℂ)) =
      ((-(M : ℂ) ^ 2 + 1) * (2 * (M : ℂ) * (r : ℂ) - (r : ℂ) ^ 2)) /
        ((M : ℂ) - (r : ℂ)) ^ 2 := by
    push_cast; ring
  rw [← hcast, Complex.ofReal_re]
  ring

end TheoremBAndRemark

end Papers.arxiv_2404_07666
