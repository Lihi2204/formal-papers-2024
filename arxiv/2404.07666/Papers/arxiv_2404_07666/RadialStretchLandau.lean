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

import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2404_07666.BoundedStretchLandau
import Papers.arxiv_2404_07666.KeyLemmas
import Papers.arxiv_2404_07666.ParsevalBounds

/-!
# Theorem 9: Radial-Stretch Harmonic Landau-Bloch Theorem

This module formalizes Theorem 9 from Sections 2 and 4.8 of M.-S. Liu and
H. Xu, *On the elliptic harmonic mappings and sense-preserving harmonic mappings*
(`main.tex`, lines 666–675 and 1037–1101): any harmonic mapping
$f = h + \overline{g}$ on `Metric.ball 0 1` with `f 0 = 0`, `minDirectionalStretch f 0 = 1`,
`‖z * f_z(z) + conj z * f_{\bar z}(z)‖ < Λ` on `Metric.ball 0 1`, and disjoint Taylor supports
`a_n * b_n = 0` for `n ≥ 2` satisfies `1 ≤ Λ`, is univalent on `Metric.ball 0 (1 / Λ)`, and
covers the schlicht disk `Metric.ball 0 (Λ - √(Λ^2 - 1))`. Sharpness of `r₉ = 1 / Λ` for `1 < Λ`
holds via `landauBoundedStretchExtremal Λ`, and sharpness of `σ₉ = 1` at `Λ = 1` holds via `id`.

## Main declarations

* `Papers.arxiv_2404_07666.harmonic_landau_radial_stretch`: Theorem 9 (`HLP-th10`).
* `Papers.arxiv_2404_07666.harmonic_landau_radial_stretch_sharp`: sharpness for `1 < Λ` via
  `landauBoundedStretchExtremal Λ` and for `Λ = 1` via `id`.

## Source correspondence

Corresponds to `main.tex`, Theorem 9 (`\label{HLP-th10}`, lines
666–675 and 1037–1101).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_07666

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ComplexConjugate Topology

section Theorem9

/-- **Theorem 9 (`HLP-th10`)**: let `f = h + conj g` be harmonic on `Metric.ball 0 1` with
`f 0 = 0`, `minDirectionalStretch f 0 = 1`, `‖z * deriv h z + conj z * conj (deriv g z)‖ < Λ` for
all `z ∈ Metric.ball 0 1`, and `a_n * b_n = 0` for all `n ≥ 2`. Then `1 ≤ Λ`, `f` is univalent on
`Metric.ball 0 (1 / Λ)`, and `f '' Metric.ball 0 (1 / Λ)` contains the schlicht disk
`Metric.ball 0 (Λ - √(Λ^2 - 1))`. -/
theorem harmonic_landau_radial_stretch {Λ : ℝ} {f h g : ℂ → ℂ}
    (hf0 : f 0 = 0) (hlam0 : minDirectionalStretch f 0 = 1)
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖z * deriv h z + conj z * conj (deriv g z)‖ < Λ)
    (hprod : ∀ n : ℕ, 2 ≤ n →
      (iteratedDeriv n h 0 / (n.factorial : ℂ)) * (iteratedDeriv n g 0 / (n.factorial : ℂ)) = 0) :
    1 ≤ Λ ∧
      let r₉ := 1 / Λ
      let σ₉ := Λ - Real.sqrt (Λ ^ 2 - 1)
      0 < σ₉ ∧ Set.InjOn f (ball 0 r₉) ∧ ball (0 : ℂ) σ₉ ⊆ f '' ball 0 r₉ ∧
        IsSchlichtDisk f 0 σ₉ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hev_lam :
      minDirectionalStretch f 0 = minDirectionalStretch (fun z ↦ h z + conj (g z)) 0 := by
    have hev : f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ h z + conj (g z) :=
      eventually_of_mem (isOpen_ball.mem_nhds h0) hfg
    rw [minDirectionalStretch_apply, minDirectionalStretch_apply,
      hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar]
  have hlam0' : minDirectionalStretch (fun z ↦ h z + conj (g z)) 0 = 1 :=
    hev_lam.symm.trans hlam0
  obtain ⟨hΛ1, _⟩ := sum_sq_mul_taylorCoeff_le_of_radial_stretch_le
    hh.differentiableOn hg.differentiableOn hlam0' (fun z hz ↦ (hbound z hz).le)
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ1
  set r₉ := 1 / Λ
  set σ₉ := Λ - Real.sqrt (Λ ^ 2 - 1)
  have hr₉_pos : 0 < r₉ := div_pos one_pos hΛ0
  have hr₉_le1 : r₉ ≤ 1 := (div_le_one hΛ0).mpr hΛ1
  have hσ₉_pos : 0 < σ₉ := by
    dsimp [σ₉]
    have hsq : Real.sqrt (Λ ^ 2 - 1) < Λ := by
      rw [Real.sqrt_lt' hΛ0]
      linarith
    linarith
  let h₁ : ℂ → ℂ := fun z ↦ h z - h 0
  let g₁ : ℂ → ℂ := fun z ↦ g z - g 0
  have hh₁ : DifferentiableOn ℂ h₁ (ball 0 1) := hh.differentiableOn.sub (differentiableOn_const _)
  have hg₁ : DifferentiableOn ℂ g₁ (ball 0 1) := hg.differentiableOn.sub (differentiableOn_const _)
  have hh₁0 : h₁ 0 = 0 := sub_self _
  have hg₁0 : g₁ 0 = 0 := sub_self _
  have h_eq_sub : ∀ (r : ℝ), 0 < r → r < r₉ →
      ∀ μ : ℂ, ‖μ‖ = 1 →
        Set.InjOn (fun z ↦ h₁ z + μ * g₁ z) (ball 0 r) ∧
          ball (0 : ℂ) (r + Real.sqrt (Λ ^ 2 - 1) * (Real.sqrt (1 - r ^ 2) - 1)) ⊆
            (fun z ↦ h₁ z + μ * g₁ z) '' ball 0 r := by
    intro r hr0 hr_lt μ hμ
    have hr1 : r < 1 := hr_lt.trans_le hr₉_le1
    let fμ : ℂ → ℂ := fun z ↦ h₁ z + μ * g₁ z
    have hfμ_diff : DifferentiableOn ℂ fμ (ball 0 1) := hh₁.add (hg₁.const_mul μ)
    have h_deriv_tail : ∀ z ∈ closedBall (0 : ℂ) r,
        ‖deriv fμ z - (deriv h 0 + μ * deriv g 0)‖ ≤
          Real.sqrt (Λ ^ 2 - 1) * r / Real.sqrt (1 - r ^ 2) := by
      intro z hz
      have hz1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hz
      have hd_fμ : deriv fμ z = deriv h z + μ * deriv g z := by
        have hd1 := ((hh₁.differentiableAt (isOpen_ball.mem_nhds hz1)).hasDerivAt.add
          ((hg₁.differentiableAt (isOpen_ball.mem_nhds hz1)).hasDerivAt.const_mul μ))
        dsimp only [fμ]
        rw [show (fun w ↦ h₁ w + μ * g₁ w) = h₁ + fun w ↦ μ * g₁ w from rfl, hd1.deriv]
        simp [h₁, g₁]
      rw [hd_fμ]
      exact norm_deriv_add_sub_zero_le_of_radial_stretch_le hh.differentiableOn
        hg.differentiableOn hlam0' (fun w hw ↦ (hbound w hw).le) hprod hr0.le hr1 hμ hz
    have h_rad_lt1 : Real.sqrt (Λ ^ 2 - 1) * r / Real.sqrt (1 - r ^ 2) < 1 := by
      have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
      rw [div_lt_one (Real.sqrt_pos.mpr h1r2_pos)]
      have h_num_sq : (Real.sqrt (Λ ^ 2 - 1) * r) ^ 2 = (Λ ^ 2 - 1) * r ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith : 0 ≤ Λ ^ 2 - 1)]
      have hrΛ : Λ * r < 1 := by
        have h1 := mul_lt_mul_of_pos_left hr_lt hΛ0
        rwa [show Λ * r₉ = 1 by dsimp [r₉]; field_simp [hΛ0.ne']] at h1
      have h_sq_lt : (Λ * r) ^ 2 < 1 := by nlinarith [mul_nonneg hΛ0.le hr0.le]
      have h_ineq : (Real.sqrt (Λ ^ 2 - 1) * r) ^ 2 < Real.sqrt (1 - r ^ 2) ^ 2 := by
        rw [h_num_sq, Real.sq_sqrt h1r2_pos.le]
        nlinarith
      exact (sq_lt_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hr0.le) (Real.sqrt_nonneg _)).mp h_ineq
    have h_c_ge : 1 ≤ ‖deriv h 0 + μ * deriv g 0‖ := by
      have hda0 := (hh 0 h0).differentiableAt
      have hdb0 := (hg 0 h0).differentiableAt
      have hlam0'' : |‖deriv h 0‖ - ‖deriv g 0‖| = 1 := by
        simpa only [minDirectionalStretch_add_conj hda0 hdb0] using hlam0'
      have hrev := abs_norm_sub_norm_le (deriv h 0) (-(μ * deriv g 0))
      rw [sub_neg_eq_add, norm_neg, norm_mul, hμ, one_mul, hlam0''] at hrev
      exact hrev
    have hinj : Set.InjOn fμ (ball 0 r) := by
      intro z₁ hz₁ z₂ hz₂ heq
      by_contra hne
      let γ : ℝ → ℂ := fun t ↦ z₂ + (t : ℂ) * (z₁ - z₂)
      have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) r := fun t ht ↦ by
        have hcomb : (1 - t) • z₂ + t • z₁ = γ t := by
          simp only [γ, Complex.real_smul, ofReal_sub, ofReal_one]; ring
        exact hcomb ▸ convex_ball (0 : ℂ) r hz₂ hz₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hderiv_γ : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ fμ (γ s)) (deriv fμ (γ t) * (z₁ - z₂)) t := fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        have h1 : HasDerivAt γ (z₁ - z₂) t := by
          simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z₁ - z₂)).const_add z₂
        have h2 := (hfμ_diff.differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball hr1.le (hγ_mem t ht)))).hasDerivAt
        exact (h2.scomp t h1).congr_deriv (by rw [smul_eq_mul, mul_comm])
      have hcont_γ : ContinuousOn (fun t : ℝ ↦ deriv fμ (γ t) * (z₁ - z₂)) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact (((hfμ_diff.deriv isOpen_ball).continuousOn.comp (by fun_prop)
          fun t ht ↦ ball_subset_ball hr1.le (hγ_mem t ht))).mul continuousOn_const
      have hftc :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_γ hcont_γ.intervalIntegrable
      rw [show γ 1 = z₁ by simp [γ], show γ 0 = z₂ by simp [γ], heq, sub_self] at hftc
      let c := deriv h 0 + μ * deriv g 0
      let err : ℝ → ℂ := fun t ↦ (deriv fμ (γ t) - c) * (z₁ - z₂)
      have hcont_err : ContinuousOn err (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact (((hfμ_diff.deriv isOpen_ball).continuousOn.comp (by fun_prop)
          fun t ht ↦ ball_subset_ball hr1.le (hγ_mem t ht)).sub continuousOn_const).mul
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
      have h_int_err : ‖∫ t in (0 : ℝ)..1, err t‖ ≤
          (Real.sqrt (Λ ^ 2 - 1) * r / Real.sqrt (1 - r ^ 2)) * ‖z₁ - z₂‖ := by
        have h_est := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := 1)
          (C := (Real.sqrt (Λ ^ 2 - 1) * r / Real.sqrt (1 - r ^ 2)) * ‖z₁ - z₂‖)
          (f := err) fun t ht ↦ by
            rw [Set.uIoc_of_le zero_le_one] at ht
            dsimp [err]
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right
              (h_deriv_tail (γ t) (ball_subset_closedBall (hγ_mem t ⟨ht.1.le, ht.2⟩)))
              (norm_nonneg _)
        simpa using h_est
      have hz_pos : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have h_lt :
          (Real.sqrt (Λ ^ 2 - 1) * r / Real.sqrt (1 - r ^ 2)) * ‖z₁ - z₂‖ < ‖c‖ * ‖z₁ - z₂‖ :=
        mul_lt_mul_of_pos_right (h_rad_lt1.trans_le h_c_ge) hz_pos
      linarith
    have hsphere : ∀ z' ∈ sphere (0 : ℂ) r,
        r + Real.sqrt (Λ ^ 2 - 1) * (Real.sqrt (1 - r ^ 2) - 1) ≤ ‖fμ z' - fμ 0‖ := by
      intro z' hz'
      have hz'_norm : ‖z'‖ = r := mem_sphere_zero_iff_norm.mp hz'
      have hfμ0 : fμ 0 = 0 := by simp [fμ, hh₁0, hg₁0]
      rw [hfμ0, sub_zero]
      let γ : ℝ → ℂ := fun t ↦ (t : ℂ) * z'
      have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hz'_norm]
        exact (mul_le_of_le_one_left hr0.le ht.2).trans_lt hr1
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
      let c := deriv h 0 + μ * deriv g 0
      have hfμ_z' : fμ z' = c * z' + ∫ t in (0 : ℝ)..1, (deriv fμ (γ t) - c) * z' := by
        have h1 : fμ z' - fμ 0 = fμ z' := by rw [hfμ0, sub_zero]
        have hγ0 : γ 0 = 0 := by simp [γ]
        have hγ1 : γ 1 = z' := by simp [γ]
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
      have h_int_ub : ‖∫ t in (0 : ℝ)..1, (deriv fμ (γ t) - c) * z'‖ ≤
          Real.sqrt (Λ ^ 2 - 1) * (1 - Real.sqrt (1 - r ^ 2)) := by
        have h_est : ‖∫ t in (0 : ℝ)..1, (deriv fμ (γ t) - c) * z'‖ ≤
            ∫ t in (0 : ℝ)..1, ‖(deriv fμ (γ t) - c) * z'‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
        have h_pt_ub : ∀ t ∈ Icc (0 : ℝ) 1,
            ‖(deriv fμ (γ t) - c) * z'‖ ≤
              r * (Real.sqrt (Λ ^ 2 - 1) * (t * r) / Real.sqrt (1 - (t * r) ^ 2)) := by
          intro t ht
          have h_norm_γt : ‖γ t‖ = t * r := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hz'_norm]
          have h_tr_lt1 : t * r < 1 := (mul_le_of_le_one_left hr0.le ht.2).trans_lt hr1
          have hz_cb : γ t ∈ closedBall (0 : ℂ) (t * r) := by
            rw [mem_closedBall_zero_iff, h_norm_γt]
          have h_bd := norm_deriv_add_sub_zero_le_of_radial_stretch_le hh.differentiableOn
            hg.differentiableOn hlam0' (fun w hw ↦ (hbound w hw).le) hprod
            (mul_nonneg ht.1 hr0.le) h_tr_lt1 hμ hz_cb
          have hγ_ball' : γ t ∈ ball (0 : ℂ) 1 := hγ_ball t ht
          have hd_fμ : deriv fμ (γ t) = deriv h (γ t) + μ * deriv g (γ t) := by
            have hd1 := ((hh₁.differentiableAt (isOpen_ball.mem_nhds hγ_ball')).hasDerivAt.add
              ((hg₁.differentiableAt (isOpen_ball.mem_nhds hγ_ball')).hasDerivAt.const_mul μ))
            dsimp only [fμ]
            rw [show (fun w ↦ h₁ w + μ * g₁ w) = h₁ + fun w ↦ μ * g₁ w from rfl, hd1.deriv]
            simp [h₁, g₁]
          rw [hd_fμ, norm_mul, hz'_norm, mul_comm]
          exact mul_le_mul_of_nonneg_left h_bd hr0.le
        let G_ant : ℝ → ℝ := fun t ↦ -Real.sqrt (Λ ^ 2 - 1) * Real.sqrt (1 - (t * r) ^ 2)
        have hG_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
            HasDerivAt G_ant
              (r * (Real.sqrt (Λ ^ 2 - 1) * (t * r) / Real.sqrt (1 - (t * r) ^ 2))) t := by
          intro t ht
          have h_tr_lt1 : t * r < 1 := (mul_le_of_le_one_left hr0.le ht.2).trans_lt hr1
          have h_pos : 0 < 1 - (t * r) ^ 2 := by nlinarith [mul_nonneg ht.1 hr0.le]
          have h1 : HasDerivAt (fun s : ℝ ↦ 1 - (s * r) ^ 2) (-2 * r * (t * r)) t := by
            have hlin : HasDerivAt (fun s : ℝ ↦ s * r) r t := by
              simpa using (hasDerivAt_id t).mul_const r
            convert (hlin.pow 2).const_sub 1 using 1
            ring
          have hsqrt := (h1.sqrt h_pos.ne').const_mul (-Real.sqrt (Λ ^ 2 - 1))
          refine hsqrt.congr_deriv ?_
          field_simp [(Real.sqrt_pos.mpr h_pos).ne']
        have h_cont_ub : ContinuousOn
            (fun t : ℝ ↦ r * (Real.sqrt (Λ ^ 2 - 1) * (t * r) / Real.sqrt (1 - (t * r) ^ 2)))
            (Icc 0 1) := by
          refine ContinuousOn.mul continuousOn_const
            ((ContinuousOn.mul continuousOn_const (by fun_prop)).div ?_ fun t ht ↦ ?_)
          · exact ContinuousOn.sqrt (by fun_prop)
          · have h_tr_lt1 : t * r < 1 := (mul_le_of_le_one_left hr0.le ht.2).trans_lt hr1
            exact (Real.sqrt_pos.mpr (by nlinarith [mul_nonneg ht.1 hr0.le])).ne'
        have h_cont_n : ContinuousOn (fun t : ℝ ↦ ‖(deriv fμ (γ t) - c) * z'‖) (Icc 0 1) :=
          continuous_norm.comp_continuousOn
            ((((hfμ_diff.deriv isOpen_ball).continuousOn.comp (by fun_prop) hγ_ball).sub
              continuousOn_const).mul continuousOn_const)
        have h_cont_n_u : ContinuousOn (fun t : ℝ ↦ ‖(deriv fμ (γ t) - c) * z'‖) (uIcc 0 1) := by
          rwa [uIcc_of_le zero_le_one]
        have h_cont_ub_u : ContinuousOn
            (fun t : ℝ ↦ r * (Real.sqrt (Λ ^ 2 - 1) * (t * r) / Real.sqrt (1 - (t * r) ^ 2)))
            (uIcc 0 1) := by
          rwa [uIcc_of_le zero_le_one]
        have h_int_mono :
            (∫ t in (0 : ℝ)..1, ‖(deriv fμ (γ t) - c) * z'‖) ≤
              ∫ t in (0 : ℝ)..1,
                r * (Real.sqrt (Λ ^ 2 - 1) * (t * r) / Real.sqrt (1 - (t * r) ^ 2)) :=
          intervalIntegral.integral_mono_on zero_le_one h_cont_n_u.intervalIntegrable
            h_cont_ub_u.intervalIntegrable h_pt_ub
        have h_ftc_G := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hG_deriv t (by rwa [uIcc_of_le zero_le_one] at ht))
          h_cont_ub_u.intervalIntegrable
        have hG_eval : G_ant 1 - G_ant 0 =
            Real.sqrt (Λ ^ 2 - 1) * (1 - Real.sqrt (1 - r ^ 2)) := by
          simp [G_ant]
          ring
        linarith
      have h_rev : ‖c * z'‖ - ‖∫ t in (0 : ℝ)..1, (deriv fμ (γ t) - c) * z'‖ ≤ ‖fμ z'‖ := by
        have htri := norm_sub_norm_le (c * z') (-∫ t in (0 : ℝ)..1, (deriv fμ (γ t) - c) * z')
        have h_eq' : c * z' - -∫ t in (0 : ℝ)..1, (deriv fμ (γ t) - c) * z' = fμ z' := by
          rw [sub_neg_eq_add, hfμ_z']
        rw [h_eq', norm_neg] at htri
        exact htri
      have h_main_ge : r ≤ ‖c * z'‖ := by
        rw [norm_mul, hz'_norm]
        exact le_mul_of_one_le_left hr0.le h_c_ge
      linarith
    refine ⟨hinj, ?_⟩
    simpa [show fμ 0 = 0 by simp [fμ, hh₁0, hg₁0]] using
      ball_subset_image_ball_of_continuousOn_of_injOn hr0
        (hfμ_diff.continuousOn.mono (closedBall_subset_ball hr1)) hinj hsphere
  have h_harm_sub : ∀ r ∈ Ioo (0 : ℝ) r₉,
      ∀ μ : ℂ, ‖μ‖ = 1 →
        Set.InjOn (fun z ↦ h₁ z + μ * conj (g₁ z)) (ball 0 r) ∧
          ball (0 : ℂ) (r + Real.sqrt (Λ ^ 2 - 1) * (Real.sqrt (1 - r ^ 2) - 1)) ⊆
            (fun z ↦ h₁ z + μ * conj (g₁ z)) '' ball 0 r := by
    intro r ⟨hr0, hr_lt⟩
    set s := r + Real.sqrt (Λ ^ 2 - 1) * (Real.sqrt (1 - r ^ 2) - 1)
    by_cases hs_pos : 0 < s
    · exact (injOn_and_ball_subset_image_add_conj_iff hr0 (hr_lt.le.trans hr₉_le1) hs_pos
        hh₁ hg₁ hh₁0 hg₁0).mp (h_eq_sub r hr0 hr_lt)
    · intro μ hμ
      have h_inj_all : Set.InjOn (fun z ↦ h₁ z + μ * conj (g₁ z)) (ball 0 r) := by
        intro z₁ hz₁ z₂ hz₂ heq
        dsimp only at heq
        by_cases hdg : g₁ z₁ - g₁ z₂ = 0
        · have hg_eq : g₁ z₁ = g₁ z₂ := sub_eq_zero.mp hdg
          have h1_nu := (h_eq_sub r hr0 hr_lt 1 norm_one).1
          apply h1_nu hz₁ hz₂
          dsimp only
          rw [one_mul, one_mul, hg_eq]
          have heq' : h₁ z₁ + μ * conj (g₁ z₂) = h₁ z₂ + μ * conj (g₁ z₂) := by
            simpa [hg_eq] using heq
          have hh_eq := add_right_cancel heq'
          rw [hh_eq]
        · let ν : ℂ := μ * conj (g₁ z₁ - g₁ z₂) / (g₁ z₁ - g₁ z₂)
          have hν : ‖ν‖ = 1 := by
            rw [norm_div, norm_mul, hμ, one_mul, norm_conj,
              div_self (norm_ne_zero_iff.mpr hdg)]
          have hrel : ν * (g₁ z₁ - g₁ z₂) = μ * conj (g₁ z₁ - g₁ z₂) :=
            div_mul_cancel₀ _ hdg
          apply (h_eq_sub r hr0 hr_lt ν hν).1 hz₁ hz₂
          dsimp only
          have hsub : h₁ z₁ - h₁ z₂ = -(μ * conj (g₁ z₁ - g₁ z₂)) := by
            rw [map_sub, mul_sub]
            linear_combination heq
          rw [mul_sub] at hrel
          linear_combination hsub + hrel
      refine ⟨h_inj_all, ?_⟩
      rw [Metric.ball_eq_empty.mpr (not_lt.mp hs_pos)]
      exact empty_subset _
  have hf_shift : ∀ z ∈ ball (0 : ℂ) 1, f z = h₁ z + (1 : ℂ) * conj (g₁ z) := by
    intro z hz
    have h0_eq : h 0 + conj (g 0) = 0 := (hfg 0 h0).symm.trans hf0
    have hfz := hfg z hz
    dsimp only [h₁, g₁]
    rw [one_mul, map_sub, hfz, show (h z - h 0) + (conj (g z) - conj (g 0)) =
      (h z + conj (g z)) - (h 0 + conj (g 0)) by ring, h0_eq, sub_zero]
  have hinj_f : Set.InjOn f (ball 0 r₉) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hr_max : max ‖z₁‖ ‖z₂‖ < r₉ :=
      max_lt (mem_ball_zero_iff.mp hz₁) (mem_ball_zero_iff.mp hz₂)
    set r := (max ‖z₁‖ ‖z₂‖ + r₉) / 2
    have hr0 : 0 < r := by
      dsimp [r]
      linarith [le_max_left ‖z₁‖ ‖z₂‖, norm_nonneg z₁]
    have hr_lt : r < r₉ := by
      dsimp [r]
      linarith
    have hz₁_r : z₁ ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]
      dsimp [r]
      linarith [le_max_left ‖z₁‖ ‖z₂‖]
    have hz₂_r : z₂ ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]
      dsimp [r]
      linarith [le_max_right ‖z₁‖ ‖z₂‖]
    have h_inj := (h_harm_sub r ⟨hr0, hr_lt⟩ 1 norm_one).1
    have h_eq' : h₁ z₁ + (1 : ℂ) * conj (g₁ z₁) = h₁ z₂ + (1 : ℂ) * conj (g₁ z₂) := by
      rw [← hf_shift z₁ (ball_subset_ball (hr_lt.le.trans hr₉_le1) hz₁_r),
        ← hf_shift z₂ (ball_subset_ball (hr_lt.le.trans hr₉_le1) hz₂_r), heq]
    exact h_inj hz₁_r hz₂_r h_eq'
  have hcov_f : ball (0 : ℂ) σ₉ ⊆ f '' ball 0 r₉ := by
    intro w hw
    have hw_lt : ‖w‖ < σ₉ := mem_ball_zero_iff.mp hw
    have h_tend : Tendsto (fun r : ℝ ↦ r + Real.sqrt (Λ ^ 2 - 1) * (Real.sqrt (1 - r ^ 2) - 1))
        (𝓝[<] r₉) (𝓝 (r₉ + Real.sqrt (Λ ^ 2 - 1) * (Real.sqrt (1 - r₉ ^ 2) - 1))) :=
      (Continuous.continuousWithinAt (by fun_prop))
    have h_lim_eq : r₉ + Real.sqrt (Λ ^ 2 - 1) * (Real.sqrt (1 - r₉ ^ 2) - 1) = σ₉ := by
      dsimp [r₉, σ₉]
      have h1 : 1 - (1 / Λ) ^ 2 = (Λ ^ 2 - 1) / Λ ^ 2 := by field_simp [hΛ0.ne']
      rw [h1, Real.sqrt_div (by nlinarith : 0 ≤ Λ ^ 2 - 1), Real.sqrt_sq hΛ0.le]
      have hsq : Real.sqrt (Λ ^ 2 - 1) * Real.sqrt (Λ ^ 2 - 1) = Λ ^ 2 - 1 :=
        Real.mul_self_sqrt (by nlinarith)
      field_simp [hΛ0.ne']
      linarith
    rw [h_lim_eq] at h_tend
    obtain ⟨r, hr_lt, hr_pos, hw_lt_s⟩ :=
      (Filter.Eventually.and (self_mem_nhdsWithin (s := Iio r₉))
        (Filter.Eventually.and
          (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by positivity : (0 : ℝ) < r₉)))
          (h_tend (Ioi_mem_nhds hw_lt)))).exists
    have hr_mem : r ∈ Ioo (0 : ℝ) r₉ := ⟨hr_pos, hr_lt⟩
    have hw_s : w ∈ ball (0 : ℂ) (r + Real.sqrt (Λ ^ 2 - 1) * (Real.sqrt (1 - r ^ 2) - 1)) := by
      simpa [mem_ball_zero_iff] using hw_lt_s
    obtain ⟨z, hz_r, hfz⟩ := (h_harm_sub r hr_mem 1 norm_one).2 hw_s
    refine ⟨z, ball_subset_ball hr_lt.le hz_r, ?_⟩
    rw [hf_shift z (ball_subset_ball (hr_lt.le.trans hr₉_le1) hz_r)]
    exact hfz
  have hharm_f : HarmonicOnNhd f (ball 0 1) := fun z hz ↦
    (harmonicAt_congr_nhds (eventually_of_mem (isOpen_ball.mem_nhds hz)
      fun w hw ↦ (hfg w hw).symm)).mp (harmonicOnNhd_add_conj_of_analyticOnNhd hh hg z hz)
  have hschlicht : IsSchlichtDisk f 0 σ₉ := by
    obtain ⟨hΩ_sub, hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩ :=
      exists_open_connected_preimage_ball_of_continuousOn_of_injOn isOpen_ball
        (hharm_f.continuousOn.mono (ball_subset_ball hr₉_le1)) hinj_f hσ₉_pos hcov_f
    exact ⟨hσ₉_pos, _, hΩ_sub.trans (ball_subset_ball hr₉_le1), hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩
  exact ⟨hΛ1, hσ₉_pos, hinj_f, hcov_f, hschlicht⟩

/-- Sharpness of Theorem 9 (`HLP-th10`):
1. For `1 < Λ`, `f_1 = landauBoundedStretchExtremal Λ` satisfies all hypotheses of Theorem 9 and
   fails injectivity on `Metric.ball 0 r` for every `r > 1 / Λ`.
2. When `Λ = 1`, `id` satisfies all hypotheses with `r₉ = σ₉ = 1`, and neither `1` nor `σ₉ = 1`
   can be enlarged. -/
theorem harmonic_landau_radial_stretch_sharp :
    (∀ Λ : ℝ, 1 < Λ →
      let f₁ := landauBoundedStretchExtremal Λ
      f₁ 0 = 0 ∧ minDirectionalStretch f₁ 0 = 1 ∧ AnalyticOnNhd ℂ f₁ (ball 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1,
          ‖z * deriv f₁ z + conj z * conj (deriv (fun _ : ℂ ↦ (0 : ℂ)) z)‖ < Λ) ∧
        (∀ n : ℕ, 2 ≤ n →
          (iteratedDeriv n f₁ 0 / (n.factorial : ℂ)) *
            (iteratedDeriv n (fun _ : ℂ ↦ (0 : ℂ)) 0 / (n.factorial : ℂ)) = 0) ∧
        ∀ r : ℝ, 1 / Λ < r → ¬ Set.InjOn f₁ (ball 0 r)) ∧
    ((id : ℂ → ℂ) 0 = 0 ∧ minDirectionalStretch (id : ℂ → ℂ) 0 = 1 ∧
      AnalyticOnNhd ℂ (id : ℂ → ℂ) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        ‖z * deriv (id : ℂ → ℂ) z + conj z * conj (deriv (fun _ : ℂ ↦ (0 : ℂ)) z)‖ < 1) ∧
      (∀ n : ℕ, 2 ≤ n →
        (iteratedDeriv n (id : ℂ → ℂ) 0 / (n.factorial : ℂ)) *
          (iteratedDeriv n (fun _ : ℂ ↦ (0 : ℂ)) 0 / (n.factorial : ℂ)) = 0) ∧
      ∀ R : ℝ, 1 < R → ¬ (ball (0 : ℂ) R ⊆ (id : ℂ → ℂ) '' ball 0 1)) := by
  constructor
  · intro Λ hΛ
    obtain ⟨_, hf0, hmin0, hmax, hnot_inj, _, _⟩ := landau_bounded_stretch_sharp hΛ
    have hd := differentiableOn_landauBoundedStretchExtremal hΛ.le
    have h_an : AnalyticOnNhd ℂ (landauBoundedStretchExtremal Λ) (ball 0 1) :=
      hd.analyticOnNhd isOpen_ball
    refine ⟨hf0, hmin0, h_an, fun z hz ↦ ?_, fun n hn ↦ by simp, hnot_inj⟩
    have hda := hd.differentiableAt (isOpen_ball.mem_nhds hz)
    have h_lt := hmax z hz
    rw [maxDirectionalStretch_apply, planarWirtingerDeriv_of_differentiableAt hda,
      planarWirtingerDerivBar_of_differentiableAt hda, norm_zero, add_zero] at h_lt
    simp only [deriv_const', map_zero, mul_zero, add_zero, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp hz).le).trans_lt h_lt
  · refine ⟨rfl, by simp [minDirectionalStretch_apply], analyticOnNhd_id, fun z hz ↦ ?_,
      fun n hn ↦ by simp, fun R hR hsub ↦ ?_⟩
    · simpa using mem_ball_zero_iff.mp hz
    · have h1 : (1 : ℂ) ∈ ball (0 : ℂ) R := by simpa [mem_ball_zero_iff] using hR
      have := hsub h1
      simp only [image_id, mem_ball_zero_iff, norm_one] at this
      exact lt_irrefl 1 this

end Theorem9

end Papers.arxiv_2404_07666
