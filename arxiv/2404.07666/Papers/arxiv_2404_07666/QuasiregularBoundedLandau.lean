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
import Papers.arxiv_2404_07666.BoundedStretchLandau
import Papers.arxiv_2404_07666.KeyLemmas

/-!
# Theorem 7: Landau-Bloch Theorem for Quasiregular Harmonic Mappings with Bounded Holomorphic Part

This module formalizes Theorem 7 from Sections 2 and 4.6 of M.-S. Liu and
H. Xu, *On the elliptic harmonic mappings and sense-preserving harmonic mappings*
(`main.tex`, lines 633–639 and 937–968): any $K$-quasiregular
harmonic mapping $f = h + \overline{g}$ on `Metric.ball 0 1` with `f 0 = 0`,
`minDirectionalStretch f 0 = 1`, and `‖h z‖ ≤ M` throughout `Metric.ball 0 1` satisfies `1 ≤ M`,
is univalent on `Metric.ball 0 ((K + 1) / (8 * K * M))`, and covers the schlicht disk centered
at `0` of radius
$\sigma_7 = \frac{2KM}{K+1}\bigl\{1 + ((4KM/(K+1))^2 - 1)\ln(1 - (K+1)^2/(16K^2M^2))\bigr\}$.

## Main declarations

* `Papers.arxiv_2404_07666.quasiregularBoundedLandauRadius`,
  `Papers.arxiv_2404_07666.quasiregularBoundedLandauRadius_def`: univalence radius
  $r_7 = (K + 1)/(8KM)$.
* `Papers.arxiv_2404_07666.quasiregularBoundedLandauSchlichtRadius`,
  `Papers.arxiv_2404_07666.quasiregularBoundedLandauSchlichtRadius_def`: schlicht-disk radius
  $\sigma_7$.
* `Papers.arxiv_2404_07666.quasiregular_landau_bounded_h`: Theorem 7 (`HLP-th7`).

## Source correspondence

Corresponds to `main.tex`, Theorem 7 (`\label{HLP-th7}`, lines
633–639 and 937–968).

## Formalization Notes

None for the theorem statement; in `lines 634, 636`, `R_7` and `\sigma_7` denote the same
schlicht-disk radius, and Schwarz-Pick gives `‖h'(z)‖ ≤ M / (1 - ‖z‖^2) ≤ M / (1 - ‖z‖)`
directly without requiring `h 0 = 0`.
-/

public section

namespace Papers.arxiv_2404_07666

open Complex Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate Topology

section Theorem7

/-- Univalence radius $r_7 = (K + 1) / (8 K M)$ in Theorem 7 (`HLP-th7`). -/
@[expose] noncomputable def quasiregularBoundedLandauRadius (K M : ℝ) : ℝ :=
  (K + 1) / (8 * K * M)

/-- Definitional formula for `quasiregularBoundedLandauRadius`. -/
lemma quasiregularBoundedLandauRadius_def (K M : ℝ) :
    quasiregularBoundedLandauRadius K M = (K + 1) / (8 * K * M) := rfl

/-- Schlicht-disk radius
$\sigma_7 = \frac{2 K M}{K + 1}\{1 + ((4 K M / (K + 1))^2 - 1)
\ln(1 - (K + 1)^2 / (16 K^2 M^2))\}$ in Theorem 7 (`HLP-th7`). -/
@[expose] noncomputable def quasiregularBoundedLandauSchlichtRadius (K M : ℝ) : ℝ :=
  (2 * K * M) / (K + 1) *
    (1 + ((4 * K * M / (K + 1)) ^ 2 - 1) * Real.log (1 - (K + 1) ^ 2 / (16 * K ^ 2 * M ^ 2)))

/-- Definitional formula for `quasiregularBoundedLandauSchlichtRadius`. -/
lemma quasiregularBoundedLandauSchlichtRadius_def (K M : ℝ) :
    quasiregularBoundedLandauSchlichtRadius K M =
      (2 * K * M) / (K + 1) *
        (1 + ((4 * K * M / (K + 1)) ^ 2 - 1) *
          Real.log (1 - (K + 1) ^ 2 / (16 * K ^ 2 * M ^ 2))) := rfl

private lemma norm_deriv_le_div_one_sub_norm_sqQ {h : ℂ → ℂ} {M : ℝ} {z : ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hM : ∀ w ∈ ball (0 : ℂ) 1, ‖h w‖ ≤ M)
    (hz : z ∈ ball 0 1) :
    ‖deriv h z‖ ≤ M / (1 - ‖z‖ ^ 2) := by
  have hM0 : 0 ≤ M := (norm_nonneg (h 0)).trans (hM 0 (mem_ball_self one_pos))
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rcases eq_or_lt_of_le hM0 with rfl | hM_pos
  · have hconst : EqOn h (fun _ ↦ 0) (ball 0 1) := fun w hw ↦ norm_le_zero_iff.mp (hM w hw)
    have hdz : deriv h z = 0 := by
      rw [(hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq, deriv_const]
    simp [hdz]
  · let a : ℂ := -z
    have ha_lt : ‖a‖ < 1 := by simpa [a] using hz_norm
    let φ : ℂ → ℂ := fun w ↦ (w - a) / (1 - conj a * w)
    have hφ_maps : MapsTo φ (ball 0 1) (ball 0 1) := fun w hw ↦ by
      rw [mem_ball_zero_iff]
      have hden : 1 - conj a * w ≠ 0 := by
        intro h0
        have h1 : ‖conj a * w‖ = 1 := by rw [sub_eq_zero] at h0; simp [← h0]
        rw [norm_mul, norm_conj] at h1
        nlinarith [norm_nonneg a, norm_nonneg w, mem_ball_zero_iff.mp hw]
      have hid : ‖1 - conj a * w‖ ^ 2 - ‖w - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
        simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, mul_im,
          conj_re, conj_im, one_re, one_im]
        ring
      have hpos : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
        mul_pos (by nlinarith [norm_nonneg a])
          (by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw])
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hden)]
      exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) := fun w hw ↦ by
      have hden : 1 - conj a * w ≠ 0 := by
        intro h0
        have h1 : ‖conj a * w‖ = 1 := by rw [sub_eq_zero] at h0; simp [← h0]
        rw [norm_mul, norm_conj] at h1
        nlinarith [norm_nonneg a, norm_nonneg w, mem_ball_zero_iff.mp hw]
      exact ((differentiableAt_id.sub_const a).div
        ((differentiableAt_id.const_mul (conj a)).const_sub 1) hden).differentiableWithinAt
    have hφ0 : φ 0 = z := by simp [φ, a]
    have hφ_d0 : HasDerivAt φ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) 0 := by
      have h1 : HasDerivAt (fun w : ℂ ↦ w - a) 1 0 := (hasDerivAt_id 0).sub_const a
      have h2 : HasDerivAt (fun w : ℂ ↦ 1 - conj a * w) (-conj a) 0 := by
        simpa using ((hasDerivAt_id 0).const_mul (conj a)).const_sub 1
      have hq := h1.div h2 (by simp)
      refine hq.congr_deriv ?_
      simp only [a, map_neg, neg_neg, mul_zero, sub_zero, one_mul, sub_neg_eq_add, one_pow,
        div_one, zero_add]
      rw [mul_comm z (conj z), conj_mul']
      push_cast
      ring
    let ψ : ℂ → ℂ := fun w ↦ h (φ w) / (M : ℂ)
    have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) := (hh.comp hφ_diff hφ_maps).div_const (M : ℂ)
    have hψ_le : ∀ w ∈ ball (0 : ℂ) 1, ‖ψ w‖ ≤ 1 := fun w hw ↦ by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM_pos.le, div_le_one hM_pos]
      exact hM _ (hφ_maps hw)
    have h_lemmas := norm_taylorCoeff_le_one_sub_sq_of_norm_le hψ_diff hψ_le le_rfl
    have hψ0_deriv : iteratedDeriv 1 ψ 0 / ((1 : ℕ).factorial : ℂ) =
        deriv h z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (M : ℂ) := by
      simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
      have hd_h : HasDerivAt h (deriv h z) (φ 0) := by
        rw [hφ0]; exact (hh.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hd_comp : HasDerivAt ψ (deriv h z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (M : ℂ)) 0 :=
        (hd_h.comp 0 hφ_d0).div_const (M : ℂ)
      exact hd_comp.deriv
    rw [hψ0_deriv, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hz_pos.le,
      Complex.norm_real, Real.norm_of_nonneg hM_pos.le] at h_lemmas
    have h_le1 : ‖deriv h z‖ * (1 - ‖z‖ ^ 2) / M ≤ 1 :=
      h_lemmas.trans (by linarith [sq_nonneg ‖ψ 0‖])
    rw [div_le_one hM_pos] at h_le1
    rw [le_div_iff₀ hz_pos]
    exact h_le1

/-- **Theorem 7 (`HLP-th7`)**: let `f` be a $K$-quasiregular harmonic mapping on
`Metric.ball 0 1` with `f 0 = 0`, `minDirectionalStretch f 0 = 1`, and canonical decomposition
`f = h + conj g` on `Metric.ball 0 1` satisfying `‖h z‖ ≤ M` for all `z ∈ Metric.ball 0 1`.
Then `1 ≤ M`, `f` is univalent on `Metric.ball 0 (quasiregularBoundedLandauRadius K M)`, and
`f '' Metric.ball 0 (quasiregularBoundedLandauRadius K M)` contains the schlicht disk
`Metric.ball 0 (quasiregularBoundedLandauSchlichtRadius K M)`. -/
theorem quasiregular_landau_bounded_h {K M : ℝ} {f h g : ℂ → ℂ}
    (hf : IsQuasiregularHarmonicOn K f (ball 0 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M) :
    1 ≤ M ∧
      let r₇ := quasiregularBoundedLandauRadius K M
      let σ₇ := quasiregularBoundedLandauSchlichtRadius K M
      0 < σ₇ ∧ Set.InjOn f (ball 0 r₇) ∧ ball (0 : ℂ) σ₇ ⊆ f '' ball 0 r₇ ∧
        IsSchlichtDisk f 0 σ₇ := by
  have hK : 1 ≤ K := hf.one_le
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hev0 : f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ h z + conj (g z) :=
    eventually_of_mem (isOpen_ball.mem_nhds h0) hfg
  have hda0 := (hh 0 h0).differentiableAt
  have hdb0 := (hg 0 h0).differentiableAt
  have hh0_le : ‖deriv h 0‖ ≤ M := by
    have hsp := norm_deriv_le_div_one_sub_norm_sqQ hh.differentiableOn hbound h0
    simpa using hsp
  have hlam0' : |‖deriv h 0‖ - ‖deriv g 0‖| = 1 := by
    rw [minDirectionalStretch_apply, hev0.planarWirtingerDeriv, hev0.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj hda0 hdb0, planarWirtingerDerivBar_add_conj hda0 hdb0,
      norm_conj] at hlam0
    exact hlam0
  have hbar0 : ‖deriv g 0‖ ≤ ‖deriv h 0‖ := by
    have hb := (hf.norm_deriv_bar_le h0).2
    rwa [hev0.planarWirtingerDeriv, hev0.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj hda0 hdb0, planarWirtingerDerivBar_add_conj hda0 hdb0,
      norm_conj] at hb
  have hM1 : 1 ≤ M := by
    have h1 : ‖deriv h 0‖ - ‖deriv g 0‖ = 1 := by
      rwa [abs_of_nonneg (sub_nonneg.mpr hbar0)] at hlam0'
    linarith [norm_nonneg (deriv g 0)]
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  let P : ℂ → ℂ := fun z ↦ 2 * f (z / 2)
  have hP_harm : HarmonicOnNhd P (ball 0 1) := by
    have h_div2_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ w / (2 : ℂ)) (ball 0 1) :=
      analyticOnNhd_id.div analyticOnNhd_const fun _ _ ↦ two_ne_zero
    have h_maps : MapsTo (fun w : ℂ ↦ w / 2) (ball 0 1) (ball 0 1) := fun w hw ↦ by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
      linarith [mem_ball_zero_iff.mp hw]
    have hh' : AnalyticOnNhd ℂ (fun z ↦ 2 * h (z / 2)) (ball 0 1) :=
      analyticOnNhd_const.mul (hh.comp h_div2_an h_maps)
    have hg' : AnalyticOnNhd ℂ (fun z ↦ 2 * g (z / 2)) (ball 0 1) :=
      analyticOnNhd_const.mul (hg.comp h_div2_an h_maps)
    have h_eq : ∀ z ∈ ball (0 : ℂ) 1, P z = 2 * h (z / 2) + conj (2 * g (z / 2)) := by
      intro z hz
      simp [P, hfg (z / 2) (h_maps hz), map_mul, map_ofNat]
      ring
    exact fun z hz ↦ (harmonicAt_congr_nhds (eventually_of_mem (isOpen_ball.mem_nhds hz)
      fun w hw ↦ (h_eq w hw).symm)).mp (harmonicOnNhd_add_conj_of_analyticOnNhd hh' hg' z hz)
  have hP0 : P 0 = 0 := by simp [P, hf0]
  have hP_stretch : ∀ z ∈ ball (0 : ℂ) 1,
      maxDirectionalStretch P z = maxDirectionalStretch f (z / 2) ∧
      minDirectionalStretch P z = minDirectionalStretch f (z / 2) := by
    intro z hz
    have hz2 : z / 2 ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
      linarith [mem_ball_zero_iff.mp hz]
    have hev_f : f =ᶠ[𝓝 (z / 2)] fun w ↦ h w + conj (g w) :=
      eventually_of_mem (isOpen_ball.mem_nhds hz2) hfg
    have hev_P : P =ᶠ[𝓝 z] fun w ↦ 2 * h (w / 2) + conj (2 * g (w / 2)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have hw2 : w / 2 ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
        linarith [mem_ball_zero_iff.mp hw]
      simp [P, hfg (w / 2) hw2, map_mul, map_ofNat]; ring
    have hda := (hh (z / 2) hz2).differentiableAt
    have hdb := (hg (z / 2) hz2).differentiableAt
    have hda' : DifferentiableAt ℂ (fun w ↦ 2 * h (w / 2)) z :=
      (hda.comp z (differentiableAt_id.div_const 2)).const_mul 2
    have hdb' : DifferentiableAt ℂ (fun w ↦ 2 * g (w / 2)) z :=
      (hdb.comp z (differentiableAt_id.div_const 2)).const_mul 2
    have hd_h : deriv (fun w ↦ 2 * h (w / 2)) z = deriv h (z / 2) := by
      have hd1 : HasDerivAt (fun w : ℂ ↦ w / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
      have hd2 := ((hda.hasDerivAt).comp z hd1).const_mul (2 : ℂ)
      rw [show (fun w ↦ 2 * h (w / 2)) = fun y ↦ 2 * (h ∘ fun w ↦ w / 2) y from rfl, hd2.deriv]
      ring
    have hd_g : deriv (fun w ↦ 2 * g (w / 2)) z = deriv g (z / 2) := by
      have hd1 : HasDerivAt (fun w : ℂ ↦ w / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
      have hd2 := ((hdb.hasDerivAt).comp z hd1).const_mul (2 : ℂ)
      rw [show (fun w ↦ 2 * g (w / 2)) = fun y ↦ 2 * (g ∘ fun w ↦ w / 2) y from rfl, hd2.deriv]
      ring
    rw [maxDirectionalStretch_apply, minDirectionalStretch_apply,
      hev_P.planarWirtingerDeriv, hev_P.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj hda' hdb', planarWirtingerDerivBar_add_conj hda' hdb',
      norm_conj, hd_h, hd_g,
      maxDirectionalStretch_apply, minDirectionalStretch_apply,
      hev_f.planarWirtingerDeriv, hev_f.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj hda hdb, planarWirtingerDerivBar_add_conj hda hdb, norm_conj]
    exact ⟨rfl, rfl⟩
  have hP_lam0 : minDirectionalStretch P 0 = 1 := by
    rw [(hP_stretch 0 h0).2]
    simpa using hlam0
  set Λ_P := 4 * K * M / (K + 1)
  have hK1_pos : 0 < K + 1 := by linarith
  have hΛ_P_gt1 : 1 < Λ_P := by
    dsimp [Λ_P]
    rw [lt_div_iff₀ hK1_pos]
    nlinarith
  have hP_max_lt : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch P z < Λ_P := by
    intro z hz
    have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hz2 : z / 2 ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
      linarith
    have hev_f : f =ᶠ[𝓝 (z / 2)] fun w ↦ h w + conj (g w) :=
      eventually_of_mem (isOpen_ball.mem_nhds hz2) hfg
    have hda := (hh (z / 2) hz2).differentiableAt
    have hdb := (hg (z / 2) hz2).differentiableAt
    have hbar := (hf.norm_deriv_bar_le hz2).1
    rw [hev_f.planarWirtingerDeriv, hev_f.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj hda hdb, planarWirtingerDerivBar_add_conj hda hdb,
      norm_conj] at hbar
    have hmax_f : maxDirectionalStretch f (z / 2) ≤ 2 * K / (K + 1) * ‖deriv h (z / 2)‖ := by
      rw [maxDirectionalStretch_apply, hev_f.planarWirtingerDeriv, hev_f.planarWirtingerDerivBar,
        planarWirtingerDeriv_add_conj hda hdb, planarWirtingerDerivBar_add_conj hda hdb,
        norm_conj]
      calc ‖deriv h (z / 2)‖ + ‖deriv g (z / 2)‖
          ≤ ‖deriv h (z / 2)‖ + ((K - 1) / (K + 1)) * ‖deriv h (z / 2)‖ := by linarith
        _ = 2 * K / (K + 1) * ‖deriv h (z / 2)‖ := by
            field_simp [hK1_pos.ne']
            ring
    have h_deriv_sp := norm_deriv_le_div_one_sub_norm_sqQ hh.differentiableOn hbound hz2
    have h_den_le : 1 - ‖z / 2‖ ≤ 1 - ‖z / 2‖ ^ 2 := by
      have hz2_lt : ‖z / 2‖ < 1 := mem_ball_zero_iff.mp hz2
      nlinarith [norm_nonneg (z / 2)]
    have h_half_pos : 1 / 2 < 1 - ‖z / 2‖ := by
      rw [norm_div, Complex.norm_ofNat]
      linarith
    have h_deriv_lt : ‖deriv h (z / 2)‖ < 2 * M := by
      calc ‖deriv h (z / 2)‖ ≤ M / (1 - ‖z / 2‖ ^ 2) := h_deriv_sp
        _ ≤ M / (1 - ‖z / 2‖) := div_le_div_of_nonneg_left hM0.le (by linarith) h_den_le
        _ < M / (1 / 2) := div_lt_div_of_pos_left hM0 (by norm_num) h_half_pos
        _ = 2 * M := by ring
    rw [(hP_stretch z hz).1]
    calc maxDirectionalStretch f (z / 2) ≤ 2 * K / (K + 1) * ‖deriv h (z / 2)‖ := hmax_f
      _ < 2 * K / (K + 1) * (2 * M) := mul_lt_mul_of_pos_left h_deriv_lt (by positivity)
      _ = Λ_P := by dsimp [Λ_P]; ring
  obtain ⟨_, hRP_pos, hinj_P, hcov_P, _⟩ :=
    landau_bounded_stretch hP_harm hP0 hP_lam0 hP_max_lt
  set r₇ := quasiregularBoundedLandauRadius K M
  set σ₇ := quasiregularBoundedLandauSchlichtRadius K M
  have hr₇_eq : r₇ = (1 / Λ_P) / 2 := by
    dsimp [r₇, quasiregularBoundedLandauRadius, Λ_P]
    field_simp [hK0.ne', hM0.ne', hK1_pos.ne']
    ring
  have hσ₇_eq : σ₇ = (Λ_P + (Λ_P ^ 3 - Λ_P) * Real.log (1 - 1 / Λ_P ^ 2)) / 2 := by
    have h_arg : 1 - 1 / Λ_P ^ 2 = 1 - (K + 1) ^ 2 / (16 * K ^ 2 * M ^ 2) := by
      dsimp [Λ_P]
      field_simp [hK0.ne', hM0.ne', hK1_pos.ne']
      ring
    dsimp [σ₇, quasiregularBoundedLandauSchlichtRadius]
    rw [← h_arg]
    dsimp [Λ_P]
    field_simp [hK0.ne', hM0.ne', hK1_pos.ne']
    ring
  have hσ₇_pos : 0 < σ₇ := by
    rw [hσ₇_eq]
    exact half_pos hRP_pos
  have hinj_f : Set.InjOn f (ball 0 r₇) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 : 2 * z₁ ∈ ball (0 : ℂ) (1 / Λ_P) := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]
      have h1' := mem_ball_zero_iff.mp hz₁
      rw [hr₇_eq] at h1'
      linarith
    have h2 : 2 * z₂ ∈ ball (0 : ℂ) (1 / Λ_P) := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]
      have h2' := mem_ball_zero_iff.mp hz₂
      rw [hr₇_eq] at h2'
      linarith
    have hP_eq : P (2 * z₁) = P (2 * z₂) := by
      simp [P, heq]
    have h_eq2 := hinj_P h1 h2 hP_eq
    exact mul_left_cancel₀ two_ne_zero h_eq2
  have hcov_f : ball (0 : ℂ) σ₇ ⊆ f '' ball 0 r₇ := by
    intro w hw
    have hw2 : 2 * w ∈ ball (0 : ℂ) (Λ_P + (Λ_P ^ 3 - Λ_P) * Real.log (1 - 1 / Λ_P ^ 2)) := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]
      have hw' := mem_ball_zero_iff.mp hw
      rw [hσ₇_eq] at hw'
      linarith
    obtain ⟨u, hu, hu_eq⟩ := hcov_P hw2
    refine ⟨u / 2, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat, hr₇_eq]
      exact div_lt_div_of_pos_right (mem_ball_zero_iff.mp hu) two_pos
    · have hPu : P u = 2 * f (u / 2) := rfl
      rw [hPu] at hu_eq
      exact mul_left_cancel₀ two_ne_zero hu_eq
  have hr₇_le1 : r₇ ≤ 1 := by
    dsimp [r₇, quasiregularBoundedLandauRadius]
    rw [div_le_one (by positivity)]
    nlinarith
  have hsch_f : IsSchlichtDisk f 0 σ₇ := by
    obtain ⟨hΩ_sub, hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩ :=
      exists_open_connected_preimage_ball_of_continuousOn_of_injOn isOpen_ball
        (hf.harmonicOnNhd.continuousOn.mono (ball_subset_ball hr₇_le1)) hinj_f hσ₇_pos hcov_f
    exact ⟨hσ₇_pos, _, hΩ_sub.trans (ball_subset_ball hr₇_le1), hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩
  exact ⟨hM1, hσ₇_pos, hinj_f, hcov_f, hsch_f⟩

end Theorem7

end Papers.arxiv_2404_07666
