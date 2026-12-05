module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyong Long, "Some coefficient estimates on
   complex valued kernel $\alpha$-harmonic mappings", arXiv:2401.10434v1,
   https://arxiv.org/abs/2401.10434v1, DOI: https://doi.org/10.1007/s00605-026-02245-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import Papers.arxiv_2401_10434.Kernel
public import Papers.arxiv_2401_10434.SmoothRKCFourier
public import Papers.arxiv_2401_10434.SmoothRKCHopf

import PaperLib.Analysis.HarmonicMapping.Basic
import PaperLib.Analysis.HarmonicMapping.Colonna

/-!
# Positivity of the Complex Jacobian for Smooth Circle Extensions (Choquet's Argument)

This module proves that for any $\theta \in C^3(\mathbb{R})$ with
$\theta(\varphi + 2\pi) = \theta(\varphi) + 2\pi$ and $\theta'(\varphi) > 0$, the complex Jacobian
$J_u(z)$ of the harmonic ($\alpha = 0$) Poisson extension `rkcPoisson θ` is strictly positive
everywhere on `Complex.openUnitDisk`, following Choquet's Hardy-space and chord-separation argument
(Step 3 of the smooth Radó--Kneser--Choquet theorem, supporting `SmoothRKC.lean`):

- `complexJacobian_rkcPoisson_ne_zero`: $J_u(z_0) \ne 0$ at every $z_0 \in \mathbb{D}$.
- `complexJacobian_rkcPoisson_pos`: connectedness and intermediate value against the Hopf
  radial boundary point of `rkc_hopf_inj_near_one` yield $J_u(z) > 0$ on all of $\mathbb{D}$.

All declarations are formalized under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2401_10434

/-! ### Unit-Circle Chord Separation and Möbius Cross-Ratio Identities -/

private lemma unitCircle_line_inter {ζ₁ ζ₂ ζ : ℂ} (h1 : ‖ζ₁‖ = 1) (h2 : ‖ζ₂‖ = 1)
    (hz : ‖ζ‖ = 1) (h12 : ζ₁ ≠ ζ₂)
    (hre : ((ζ - ζ₁) * star (Complex.I * (ζ₂ - ζ₁))).re = 0) :
    ζ = ζ₁ ∨ ζ = ζ₂ := by
  have hdz_ne : ζ₂ - ζ₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have hst_ne : star (ζ₂ - ζ₁) ≠ 0 := star_ne_zero.mpr hdz_ne
  let q : ℂ := (ζ - ζ₁) / (ζ₂ - ζ₁)
  have hq_im : q.im = 0 := by
    have hII : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    have hnum : (ζ - ζ₁) * star (ζ₂ - ζ₁) =
        Complex.I * ((ζ - ζ₁) * star (Complex.I * (ζ₂ - ζ₁))) := by
      rw [star_mul, Complex.star_def, Complex.conj_I]
      calc (ζ - ζ₁) * (starRingEnd ℂ) (ζ₂ - ζ₁)
          = (ζ - ζ₁) * (starRingEnd ℂ) (ζ₂ - ζ₁) * (Complex.I * (-Complex.I)) := by
              rw [hII, mul_one]
        _ = Complex.I * ((ζ - ζ₁) * ((starRingEnd ℂ) (ζ₂ - ζ₁) * -Complex.I)) := by ring
    have hq_eq : q = ((ζ - ζ₁) * star (ζ₂ - ζ₁)) / (((‖ζ₂ - ζ₁‖ ^ 2 : ℝ) : ℂ)) := by
      dsimp only [q]
      have hconj : (ζ₂ - ζ₁) * star (ζ₂ - ζ₁) = (((‖ζ₂ - ζ₁‖ ^ 2 : ℝ) : ℂ)) := by
        change (ζ₂ - ζ₁) * (starRingEnd ℂ) (ζ₂ - ζ₁) = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← hconj]
      field_simp [hdz_ne, hst_ne]
    rw [hq_eq, hnum, Complex.div_ofReal_im, Complex.I_mul_im, hre, zero_div]
  let t : ℝ := q.re
  have hq_real : q = (t : ℂ) := Complex.ext rfl hq_im
  have hζ_eq : ζ = ((1 - t : ℝ) : ℂ) * ζ₁ + (t : ℂ) * ζ₂ := by
    have hmul : ζ - ζ₁ = (t : ℂ) * (ζ₂ - ζ₁) := (div_eq_iff hdz_ne).mp hq_real
    push_cast at hmul ⊢
    linear_combination hmul
  have hnormSq_id :
      ‖((1 - t : ℝ) : ℂ) * ζ₁ + (t : ℂ) * ζ₂‖ ^ 2 =
        1 - t * (1 - t) * ‖ζ₁ - ζ₂‖ ^ 2 := by
    have h1s : ‖ζ₁‖ ^ 2 = 1 := by rw [h1, one_pow]
    have h2s : ‖ζ₂‖ ^ 2 = 1 := by rw [h2, one_pow]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1s h2s ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination (1 - t) * h1s + t * h2s
  rw [← hζ_eq, hz, one_pow] at hnormSq_id
  have hprod0 : t * (1 - t) * ‖ζ₁ - ζ₂‖ ^ 2 = 0 := by linarith
  have hdz_sq : ‖ζ₁ - ζ₂‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h12))
  have ht01 : t * (1 - t) = 0 := (mul_eq_zero.mp hprod0).resolve_right hdz_sq
  rcases mul_eq_zero.mp ht01 with ht0 | h1t
  · left; rw [hζ_eq, ht0]; simp
  · right; have ht1 : t = 1 := by linarith
    rw [hζ_eq, ht1]; simp

private lemma scaledDiskAut_inv_unitCircle {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    {ζ : ℂ} (hζ : ζ ∈ Complex.unitCircleSet) :
    Complex.scaledDiskAut 1 (-z₀) (Complex.scaledDiskAut 1 z₀ ζ) = ζ ∧
    Complex.scaledDiskAut 1 z₀ (Complex.scaledDiskAut 1 (-z₀) ζ) = ζ ∧
    Complex.scaledDiskAut 1 z₀ ζ ∈ Complex.unitCircleSet ∧
    Complex.scaledDiskAut 1 (-z₀) ζ ∈ Complex.unitCircleSet := by
  have hmz₀ : -z₀ ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff, norm_neg] using hz₀
  have hζ_cb : ζ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]; exact (Complex.mem_unitCircleSet_iff.mp hζ).le
  have hd1 : (1 : ℂ) + star z₀ * ζ ≠ 0 := by
    simpa only [← Complex.star_def, Complex.ofReal_one] using
      Complex.add_conj_mul_ne_zero_of_mem_closedBall hz₀ hζ_cb
  have hd2 : (1 : ℂ) + star (-z₀) * ζ ≠ 0 := by
    simpa only [← Complex.star_def, Complex.ofReal_one] using
      Complex.add_conj_mul_ne_zero_of_mem_closedBall hmz₀ hζ_cb
  have hnorm_formula (c w : ℂ) (hc : c ∈ ball (0 : ℂ) 1) (hw : ‖w‖ = 1) :
      ‖Complex.scaledDiskAut 1 c w‖ = 1 := by
    have hw_cb : w ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff, hw]
    have hden : (1 : ℂ) + star c * w ≠ 0 := by
      simpa only [← Complex.star_def, Complex.ofReal_one] using
        Complex.add_conj_mul_ne_zero_of_mem_closedBall hc hw_cb
    have hdiff : ‖(1 : ℂ) + star c * w‖ ^ 2 - ‖c + w‖ ^ 2 = (1 - ‖c‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im]
      ring
    rw [hw, one_pow, sub_self, mul_zero] at hdiff
    have heq_sq : ‖c + w‖ ^ 2 = ‖(1 : ℂ) + star c * w‖ ^ 2 := by linarith
    have heq_n : ‖c + w‖ = ‖(1 : ℂ) + star c * w‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq_sq
    rw [Complex.scaledDiskAut_apply, Complex.ofReal_one, one_mul, one_mul, norm_div, heq_n,
      ← Complex.star_def, div_self (norm_ne_zero_iff.mpr hden)]
  have hmem1 : Complex.scaledDiskAut 1 z₀ ζ ∈ Complex.unitCircleSet :=
    Complex.mem_unitCircleSet_iff.mpr
      (hnorm_formula z₀ ζ hz₀ (Complex.mem_unitCircleSet_iff.mp hζ))
  have hmem2 : Complex.scaledDiskAut 1 (-z₀) ζ ∈ Complex.unitCircleSet :=
    Complex.mem_unitCircleSet_iff.mpr
      (hnorm_formula (-z₀) ζ hmz₀ (Complex.mem_unitCircleSet_iff.mp hζ))
  have hm1_cb : Complex.scaledDiskAut 1 z₀ ζ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]; exact (Complex.mem_unitCircleSet_iff.mp hmem1).le
  have hm2_cb : Complex.scaledDiskAut 1 (-z₀) ζ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]; exact (Complex.mem_unitCircleSet_iff.mp hmem2).le
  have hd12 : (1 : ℂ) + star (-z₀) * Complex.scaledDiskAut 1 z₀ ζ ≠ 0 := by
    simpa only [← Complex.star_def, Complex.ofReal_one] using
      Complex.add_conj_mul_ne_zero_of_mem_closedBall hmz₀ hm1_cb
  have hd21 : (1 : ℂ) + star z₀ * Complex.scaledDiskAut 1 (-z₀) ζ ≠ 0 := by
    simpa only [← Complex.star_def, Complex.ofReal_one] using
      Complex.add_conj_mul_ne_zero_of_mem_closedBall hz₀ hm2_cb
  have hinv_id (c : ℂ) (hc : c ∈ ball (0 : ℂ) 1)
      (hdc : (1 : ℂ) + star c * ζ ≠ 0)
      (hdm : (1 : ℂ) + star (-c) * Complex.scaledDiskAut 1 c ζ ≠ 0) :
      Complex.scaledDiskAut 1 (-c) (Complex.scaledDiskAut 1 c ζ) = ζ := by
    have hcz : (1 : ℂ) - c * star c ≠ 0 := by
      have heq : (1 : ℂ) - c * star c = (((1 - ‖c‖ ^ 2 : ℝ) : ℂ)) := by
        have h : c * star c = (((‖c‖ ^ 2 : ℝ) : ℂ)) := by
          change c * (starRingEnd ℂ) c = _
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h]; push_cast; rfl
      rw [heq, Complex.ofReal_ne_zero]
      have hc1 : ‖c‖ < 1 := mem_ball_zero_iff.mp hc
      nlinarith [norm_nonneg c]
    simp only [Complex.scaledDiskAut_apply, Complex.ofReal_one, one_mul, ← Complex.star_def,
      star_neg] at hdc hdm ⊢
    rw [div_eq_iff hdm]
    have hdc' : (1 : ℂ) + ζ * star c ≠ 0 := by rwa [mul_comm]
    field_simp [hdc']
    ring
  refine ⟨hinv_id z₀ hz₀ hd1 hd12, ?_, hmem1, hmem2⟩
  simpa [neg_neg] using hinv_id (-z₀) hmz₀ hd2 (by simpa [neg_neg] using hd21)

private lemma scaledDiskAut_crossRatio {z₀ w w₁ w₂ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hw : ‖w‖ = 1) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) (hw₂' : w ≠ w₂) :
    ((Complex.scaledDiskAut 1 (-z₀) w - Complex.scaledDiskAut 1 (-z₀) w₁) /
        (Complex.scaledDiskAut 1 (-z₀) w - Complex.scaledDiskAut 1 (-z₀) w₂)) =
      (((1 - star z₀ * w₂) / (1 - star z₀ * w₁)) : ℂ) * ((w - w₁) / (w - w₂)) := by
  have hmz₀ : -z₀ ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff, norm_neg] using hz₀
  have hd (u : ℂ) (hu : ‖u‖ = 1) : (1 : ℂ) - star z₀ * u ≠ 0 := by
    have hu_cb : u ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff, hu]
    simpa only [← Complex.star_def, Complex.ofReal_one, star_neg, neg_mul,
      ← sub_eq_add_neg] using Complex.add_conj_mul_ne_zero_of_mem_closedBall hmz₀ hu_cb
  have hdw := hd w hw
  have hdw₁ := hd w₁ hw₁
  have hdw₂ := hd w₂ hw₂
  have hcz : (1 : ℂ) - z₀ * star z₀ ≠ 0 := by
    have h : z₀ * star z₀ = (((‖z₀‖ ^ 2 : ℝ) : ℂ)) := by
      change z₀ * (starRingEnd ℂ) z₀ = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    have hz1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
    nlinarith [norm_nonneg z₀]
  have hdiff (u v : ℂ) (hu : (1 : ℂ) - star z₀ * u ≠ 0) (hv : (1 : ℂ) - star z₀ * v ≠ 0) :
      Complex.scaledDiskAut 1 (-z₀) u - Complex.scaledDiskAut 1 (-z₀) v =
        ((1 - z₀ * star z₀) * (u - v)) / ((1 - star z₀ * u) * (1 - star z₀ * v)) := by
    rw [Complex.scaledDiskAut_apply, Complex.scaledDiskAut_apply]
    simp only [Complex.ofReal_one, one_mul, ← Complex.star_def, star_neg, neg_mul,
      ← sub_eq_add_neg]
    rw [div_sub_div _ _ hu hv]
    congr 1; ring
  have hw2_sub : w - w₂ ≠ 0 := sub_ne_zero.mpr hw₂'
  rw [hdiff w w₁ hdw hdw₁, hdiff w w₂ hdw hdw₂]
  field_simp [hdw, hdw₁, hdw₂, hcz, hw2_sub]

private lemma unitCircleParam_sub_div_sub (φ φ₁ φ₂ : ℝ)
    (h12 : Complex.unitCircleParam φ ≠ Complex.unitCircleParam φ₂) :
    (Complex.unitCircleParam φ - Complex.unitCircleParam φ₁) /
        (Complex.unitCircleParam φ - Complex.unitCircleParam φ₂) =
      Complex.exp (Complex.I * (((φ₁ - φ₂) / 2 : ℝ) : ℂ)) *
        ((Real.sin ((φ - φ₁) / 2) / Real.sin ((φ - φ₂) / 2) : ℝ) : ℂ) := by
  have hsin_eq (a b : ℝ) :
      Complex.unitCircleParam a - Complex.unitCircleParam b =
        2 * Complex.I * Complex.exp (Complex.I * (((a + b) / 2 : ℝ) : ℂ)) *
          (Real.sin ((a - b) / 2) : ℂ) := by
    rw [Complex.unitCircleParam_def, Complex.unitCircleParam_def]
    have ha : Complex.I * (a : ℂ) =
        Complex.I * (((a + b) / 2 : ℝ) : ℂ) + (((a - b) / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hb : Complex.I * (b : ℂ) =
        Complex.I * (((a + b) / 2 : ℝ) : ℂ) + (-(((a - b) / 2 : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [ha, hb, Complex.exp_add, Complex.exp_add, ← mul_sub, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [hsin_eq φ φ₁, hsin_eq φ φ₂]
  have hsin2_ne : (Real.sin ((φ - φ₂) / 2) : ℂ) ≠ 0 := by
    intro h0
    apply h12
    have hsub0 : Complex.unitCircleParam φ - Complex.unitCircleParam φ₂ = 0 := by
      rw [hsin_eq φ φ₂, h0, mul_zero]
    exact sub_eq_zero.mp hsub0
  have hexp_ne : Complex.exp (Complex.I * (((φ + φ₂) / 2 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have h_exp : Complex.exp (Complex.I * (((φ + φ₁) / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((φ + φ₂) / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((φ₁ - φ₂) / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h_exp]
  push_cast
  field_simp [h2I, hexp_ne, hsin2_ne]

private lemma rkc_hardy_test_setup {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi)
    (hθ_deriv : ∀ φ : ℝ, 0 < deriv θ φ) {z₀ v : ℂ} (hz₀ : z₀ ∈ Complex.openUnitDisk)
    (hv_norm : ‖v‖ = 1) (hv_deriv : star v * rkcHolDeriv θ z₀ + v * rkcAntiDeriv θ z₀ = 0) :
    let σ := Complex.scaledDiskAut 1 z₀
    let Φ : ℂ → ℂ := fun ζ ↦ star v * rkcHol θ (σ ζ) + v * rkcAnti θ (σ ζ)
    ContinuousOn Φ (closedBall (0 : ℂ) 1) ∧
      Complex.IsInUnitDiskHardy Φ ∧
      deriv Φ 0 = 0 ∧
      (∀ ζ : ℂ, (Φ ζ).re = (star v * rkcExt θ (σ ζ)).re) ∧
      |(Φ 0).re| < 1 := by
  intro σ Φ
  have hσ_ball : MapsTo σ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    Complex.mapsTo_scaledDiskAut_ball hz₀
  have hσ_cb : MapsTo σ (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
    intro ζ hζ
    have hlt := mem_closedBall_zero_iff.mp hζ
    rcases eq_or_lt_of_le hlt with heq | hlt'
    · have hmem := (scaledDiskAut_inv_unitCircle hz₀ (Complex.mem_unitCircleSet_iff.mpr heq)).2.2.1
      rw [mem_closedBall_zero_iff]; exact (Complex.mem_unitCircleSet_iff.mp hmem).le
    · exact ball_subset_closedBall (hσ_ball (mem_ball_zero_iff.mpr hlt'))
  have hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1) := by
    have hσ_eq : σ = fun ζ : ℂ ↦ (z₀ + ζ) / (1 + star z₀ * ζ) := by
      ext ζ
      simp [σ, Complex.scaledDiskAut_apply]
    rw [hσ_eq]
    refine ContinuousOn.div (continuous_const.add continuous_id).continuousOn
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun ζ hζ ↦ ?_
    simpa only [← Complex.star_def, Complex.ofReal_one] using
      Complex.add_conj_mul_ne_zero_of_mem_closedBall hz₀ hζ
  have hc := continuousOn_rkcExt_closedBall hθ_c3 hθ_per
  have hΦ_cont : ContinuousOn Φ (closedBall (0 : ℂ) 1) :=
    (continuousOn_const.mul (hc.1.comp hσ_cont hσ_cb)).add
      (continuousOn_const.mul (hc.2.1.comp hσ_cont hσ_cb))
  have ha := analyticOnNhd_rkcHol_anti_ball hθ_c3 hθ_per
  have hσ_an := Complex.analyticOnNhd_scaledDiskAut_ball (r := 1) hz₀
  have hΦ_diff : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1) := by
    intro ζ hζ
    have hdh := (ha.2.2.1 (σ ζ) (hσ_ball hζ)).comp ζ
      (hσ_an ζ hζ).differentiableAt.hasDerivAt
    have hda := (ha.2.2.2 (σ ζ) (hσ_ball hζ)).comp ζ
      (hσ_an ζ hζ).differentiableAt.hasDerivAt
    exact ((hdh.const_mul (star v)).add (hda.const_mul v)).differentiableAt.differentiableWithinAt
  have hΦ_hardy : Complex.IsInUnitDiskHardy Φ :=
    Complex.isInUnitDiskHardy_of_continuousOn_closedBall
      (by simpa only [Complex.closedUnitDisk_def] using hΦ_cont)
      (by simpa only [Complex.openUnitDisk_def] using hΦ_diff)
  have hΦ_deriv0 : deriv Φ 0 = 0 := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
    have hσ0 : σ 0 = z₀ := Complex.scaledDiskAut_zero one_ne_zero z₀
    have hdh := ha.2.2.1 z₀ hz₀
    have hda := ha.2.2.2 z₀ hz₀
    have hdσ : HasDerivAt σ (deriv σ 0) 0 := (hσ_an 0 h0).differentiableAt.hasDerivAt
    rw [← hσ0] at hdh hda
    have htot := ((hdh.comp 0 hdσ).const_mul (star v)).add ((hda.comp 0 hdσ).const_mul v)
    rw [hσ0] at htot
    have htot' : HasDerivAt Φ
        (star v * (rkcHolDeriv θ z₀ * deriv σ 0) + v * (rkcAntiDeriv θ z₀ * deriv σ 0)) 0 :=
      htot
    rw [htot'.deriv]
    calc star v * (rkcHolDeriv θ z₀ * deriv σ 0) + v * (rkcAntiDeriv θ z₀ * deriv σ 0)
        = (star v * rkcHolDeriv θ z₀ + v * rkcAntiDeriv θ z₀) * deriv σ 0 := by ring
      _ = 0 * deriv σ 0 := by rw [hv_deriv]
      _ = 0 := zero_mul _
  have hΦ_re_eq (ζ : ℂ) : (Φ ζ).re = (star v * rkcExt θ (σ ζ)).re := by
    dsimp only [Φ]
    rw [rkcExt_apply, mul_add, Complex.add_re, Complex.add_re]
    congr 1
    have hstar_eq : v * rkcAnti θ (σ ζ) = star (star v * star (rkcAnti θ (σ ζ))) := by
      rw [star_mul, star_star, star_star, mul_comm]
    rw [hstar_eq, Complex.star_def, Complex.conj_re]
  have hk_lt : |(Φ 0).re| < 1 := by
    have hΦ0 : (Φ 0).re = (star v * rkcPoisson θ z₀).re := by
      rw [hΦ_re_eq, show σ 0 = z₀ from Complex.scaledDiskAut_zero one_ne_zero z₀,
        rkcPoisson_eq_rkcExt hθ_c3 hθ_per hz₀]
    rw [hΦ0]
    have h1 := Complex.abs_re_le_norm (star v * rkcPoisson θ z₀)
    have h2 : ‖star v * rkcPoisson θ z₀‖ = ‖rkcPoisson θ z₀‖ := by
      rw [norm_mul, norm_star, hv_norm, one_mul]
    exact (h1.trans_eq h2).trans_lt (norm_rkcPoisson_lt_one hθ_c3 hθ_per hθ_deriv hz₀)
  exact ⟨hΦ_cont, hΦ_hardy, hΦ_deriv0, hΦ_re_eq, hk_lt⟩

private lemma rkc_chord_points_exist {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi)
    (hθ_deriv : ∀ φ : ℝ, 0 < deriv θ φ) (α₀ : ℝ) {k : ℝ} (hk_mem : k ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ φ₀ φ_mid φ₁ φ₂ : ℝ,
      φ₀ < φ₁ ∧ φ₁ < φ_mid ∧ φ_mid < φ₂ ∧ φ₂ < φ₀ + 2 * Real.pi ∧
      θ φ₀ = α₀ ∧ θ φ_mid = α₀ + Real.pi ∧
      Real.cos (θ φ₁ - α₀) = k ∧ Real.cos (θ φ₂ - α₀) = k := by
  have hsm : StrictMono θ := strictMono_of_deriv_pos hθ_deriv
  have hθ_surj : ∃ φ₀ : ℝ, θ φ₀ = α₀ := by
    have hlow : ∃ n : ℤ, θ 0 + (n : ℝ) * (2 * Real.pi) ≤ α₀ := by
      obtain ⟨N, hN⟩ := exists_nat_gt ((θ 0 - α₀) / (2 * Real.pi))
      refine ⟨-(N : ℤ), ?_⟩
      rw [Int.cast_neg, Int.cast_natCast]
      have h1 : θ 0 - α₀ < (N : ℝ) * (2 * Real.pi) := (div_lt_iff₀ Real.two_pi_pos).mp hN
      linarith
    have hhigh : ∃ m : ℤ, α₀ ≤ θ 0 + (m : ℝ) * (2 * Real.pi) := by
      obtain ⟨M, hM⟩ := exists_nat_gt ((α₀ - θ 0) / (2 * Real.pi))
      refine ⟨(M : ℤ), ?_⟩
      rw [Int.cast_natCast]
      have h1 : α₀ - θ 0 < (M : ℝ) * (2 * Real.pi) := (div_lt_iff₀ Real.two_pi_pos).mp hM
      linarith
    obtain ⟨n, hn⟩ := hlow
    obtain ⟨m, hm⟩ := hhigh
    have hθ_int (j : ℤ) : θ ((j : ℝ) * (2 * Real.pi)) = θ 0 + (j : ℝ) * (2 * Real.pi) := by
      induction j using Int.induction_on with
      | zero => simp
      | succ k ih =>
          rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hθ_per, ih]
      | pred k ih =>
          have h := hθ_per (((-k : ℤ) : ℝ) * (2 * Real.pi) - 2 * Real.pi)
          rw [sub_add_cancel] at h
          have h2 : θ ((((-k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) =
              θ (((-k : ℤ) : ℝ) * (2 * Real.pi) - 2 * Real.pi) := by
            congr 1; push_cast; ring
          rw [h2]
          push_cast at h ih ⊢
          linarith [ih, h]
    have hle_ab : ((n : ℝ) * (2 * Real.pi)) ≤ (m : ℝ) * (2 * Real.pi) := by
      have : θ ((n : ℝ) * (2 * Real.pi)) ≤ θ ((m : ℝ) * (2 * Real.pi)) := by
        rw [hθ_int, hθ_int]; exact hn.trans hm
      exact hsm.le_iff_le.mp this
    have hmem : α₀ ∈ Set.Icc (θ ((n : ℝ) * (2 * Real.pi))) (θ ((m : ℝ) * (2 * Real.pi))) := by
      rw [hθ_int, hθ_int]; exact ⟨hn, hm⟩
    obtain ⟨φ₀, _, hφ₀⟩ := intermediate_value_Icc hle_ab hθ_c3.continuous.continuousOn hmem
    exact ⟨φ₀, hφ₀⟩
  obtain ⟨φ₀, hφ₀⟩ := hθ_surj
  have hφ_mid : ∃ φ_mid ∈ Set.Ioo φ₀ (φ₀ + 2 * Real.pi), θ φ_mid = α₀ + Real.pi := by
    have hmem : α₀ + Real.pi ∈ Set.Icc (θ φ₀) (θ (φ₀ + 2 * Real.pi)) := by
      rw [hθ_per, hφ₀]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨φm, hφm_mem, hφm_eq⟩ := intermediate_value_Icc (by linarith [Real.two_pi_pos])
      hθ_c3.continuous.continuousOn hmem
    refine ⟨φm, ⟨lt_of_le_of_ne hφm_mem.1 fun h ↦ ?_, lt_of_le_of_ne hφm_mem.2 fun h ↦ ?_⟩, hφm_eq⟩
    · rw [← h, hφ₀] at hφm_eq; linarith [Real.pi_pos]
    · rw [h, hθ_per, hφ₀] at hφm_eq; linarith [Real.pi_pos]
  obtain ⟨φ_mid, hφ_mid_mem, hφ_mid_eq⟩ := hφ_mid
  have hφ₁ : ∃ φ₁ ∈ Set.Ioo φ₀ φ_mid, Real.cos (θ φ₁ - α₀) = k := by
    have hmem : k ∈ Set.Icc (Real.cos (θ φ_mid - α₀)) (Real.cos (θ φ₀ - α₀)) := by
      rw [hφ₀, hφ_mid_eq, sub_self, add_sub_cancel_left, Real.cos_zero, Real.cos_pi]
      exact ⟨hk_mem.1.le, hk_mem.2.le⟩
    obtain ⟨φ₁, h1_mem, h1_eq⟩ := intermediate_value_Icc' hφ_mid_mem.1.le
      (Real.continuous_cos.comp (hθ_c3.continuous.sub continuous_const)).continuousOn hmem
    dsimp only [Function.comp_apply, Pi.sub_apply] at h1_eq
    refine ⟨φ₁, ⟨lt_of_le_of_ne h1_mem.1 fun h ↦ ?_, lt_of_le_of_ne h1_mem.2 fun h ↦ ?_⟩, h1_eq⟩
    · rw [← h, hφ₀, sub_self, Real.cos_zero] at h1_eq; linarith [hk_mem.2]
    · rw [h, hφ_mid_eq, add_sub_cancel_left, Real.cos_pi] at h1_eq; linarith [hk_mem.1]
  have hφ₂ : ∃ φ₂ ∈ Set.Ioo φ_mid (φ₀ + 2 * Real.pi), Real.cos (θ φ₂ - α₀) = k := by
    have hmem : k ∈ Set.Icc (Real.cos (θ φ_mid - α₀)) (Real.cos (θ (φ₀ + 2 * Real.pi) - α₀)) := by
      rw [hθ_per, hφ₀, hφ_mid_eq, add_sub_cancel_left, add_sub_cancel_left, Real.cos_pi,
        Real.cos_two_pi]
      exact ⟨hk_mem.1.le, hk_mem.2.le⟩
    obtain ⟨φ₂, h2_mem, h2_eq⟩ := intermediate_value_Icc hφ_mid_mem.2.le
      (Real.continuous_cos.comp (hθ_c3.continuous.sub continuous_const)).continuousOn hmem
    dsimp only [Function.comp_apply, Pi.sub_apply] at h2_eq
    refine ⟨φ₂, ⟨lt_of_le_of_ne h2_mem.1 fun h ↦ ?_, lt_of_le_of_ne h2_mem.2 fun h ↦ ?_⟩, h2_eq⟩
    · rw [← h, hφ_mid_eq, add_sub_cancel_left, Real.cos_pi] at h2_eq; linarith [hk_mem.1]
    · rw [h, hθ_per, hφ₀, add_sub_cancel_left, Real.cos_two_pi] at h2_eq; linarith [hk_mem.2]
  obtain ⟨φ₁, hφ₁_mem, hφ₁_eq⟩ := hφ₁
  obtain ⟨φ₂, hφ₂_mem, hφ₂_eq⟩ := hφ₂
  exact ⟨φ₀, φ_mid, φ₁, φ₂, hφ₁_mem.1, hφ₁_mem.2, hφ₂_mem.1, hφ₂_mem.2,
    hφ₀, hφ_mid_eq, hφ₁_eq, hφ₂_eq⟩

private lemma rkc_chord_nonneg {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi)
    (hθ_deriv : ∀ φ : ℝ, 0 < deriv θ φ) {z₀ v : ℂ} (hz₀ : z₀ ∈ Complex.openUnitDisk)
    (α₀ : ℝ) (hα₀ : Complex.unitCircleParam α₀ = v) {k : ℝ} (hk_mem : k ∈ Set.Ioo (-1 : ℝ) 1)
    {φ₀ φ_mid φ₁ φ₂ : ℝ} (h01 : φ₀ < φ₁) (h1m : φ₁ < φ_mid) (hm2 : φ_mid < φ₂)
    (h2p : φ₂ < φ₀ + 2 * Real.pi) (hφ₀ : θ φ₀ = α₀) (hφ_mid_eq : θ φ_mid = α₀ + Real.pi)
    (hφ₁_eq : Real.cos (θ φ₁ - α₀) = k) (hφ₂_eq : Real.cos (θ φ₂ - α₀) = k) :
    let σ := Complex.scaledDiskAut 1 z₀
    let M := Complex.scaledDiskAut 1 (-z₀)
    let ζ₀ := M (Complex.unitCircleParam φ₀)
    let ζ₁ := M (Complex.unitCircleParam φ₁)
    let ζ₂ := M (Complex.unitCircleParam φ₂)
    let T : ℂ → ℝ := fun ζ ↦ ((ζ - ζ₁) * star (Complex.I * (ζ₂ - ζ₁))).re
    (0 < T ζ₀ * T ζ₀ * ((star v * rkcExt θ (σ ζ₀)).re - k)) ∧
      (∀ ζ ∈ Complex.unitCircleSet, 0 ≤ T ζ * T ζ₀ * ((star v * rkcExt θ (σ ζ)).re - k)) := by
  intro σ M ζ₀ ζ₁ ζ₂ T
  have hsm : StrictMono θ := strictMono_of_deriv_pos hθ_deriv
  let w₀ : ℂ := Complex.unitCircleParam φ₀
  let w₁ : ℂ := Complex.unitCircleParam φ₁
  let w₂ : ℂ := Complex.unitCircleParam φ₂
  have hw₀_circ : w₀ ∈ Complex.unitCircleSet := Complex.unitCircleParam_mem_unitCircleSet φ₀
  have hw₁_circ : w₁ ∈ Complex.unitCircleSet := Complex.unitCircleParam_mem_unitCircleSet φ₁
  have hw₂_circ : w₂ ∈ Complex.unitCircleSet := Complex.unitCircleParam_mem_unitCircleSet φ₂
  have hζ₀_circ : ζ₀ ∈ Complex.unitCircleSet := (scaledDiskAut_inv_unitCircle hz₀ hw₀_circ).2.2.2
  have hζ₁_circ : ζ₁ ∈ Complex.unitCircleSet := (scaledDiskAut_inv_unitCircle hz₀ hw₁_circ).2.2.2
  have hζ₂_circ : ζ₂ ∈ Complex.unitCircleSet := (scaledDiskAut_inv_unitCircle hz₀ hw₂_circ).2.2.2
  have hσζ₀ : σ ζ₀ = w₀ := (scaledDiskAut_inv_unitCircle hz₀ hw₀_circ).2.1
  have hσζ₁ : σ ζ₁ = w₁ := (scaledDiskAut_inv_unitCircle hz₀ hw₁_circ).2.1
  have hσζ₂ : σ ζ₂ = w₂ := (scaledDiskAut_inv_unitCircle hz₀ hw₂_circ).2.1
  have hw₁₂_ne : w₁ ≠ w₂ := fun h ↦ by
    have := rkc_unitCircleParam_injOn_Ico φ₀ ⟨h01.le, by linarith⟩
      ⟨h01.le.trans (h1m.le.trans hm2.le), h2p⟩ h
    linarith [h1m, hm2]
  have hw₀₁_ne : w₀ ≠ w₁ := fun h ↦ by
    have := rkc_unitCircleParam_injOn_Ico φ₀ ⟨le_rfl, by linarith [Real.two_pi_pos]⟩
      ⟨h01.le, by linarith⟩ h
    linarith
  have hw₀₂_ne : w₀ ≠ w₂ := fun h ↦ by
    have := rkc_unitCircleParam_injOn_Ico φ₀ ⟨le_rfl, by linarith [Real.two_pi_pos]⟩
      ⟨h01.le.trans (h1m.le.trans hm2.le), h2p⟩ h
    linarith
  have hζ₁₂_ne : ζ₁ ≠ ζ₂ := fun h ↦ hw₁₂_ne (by rw [← hσζ₁, ← hσζ₂, h])
  have hζ₀₁_ne : ζ₀ ≠ ζ₁ := fun h ↦ hw₀₁_ne (by rw [← hσζ₀, ← hσζ₁, h])
  have hζ₀₂_ne : ζ₀ ≠ ζ₂ := fun h ↦ hw₀₂_ne (by rw [← hσζ₀, ← hσζ₂, h])
  have hT₀_ne : T ζ₀ ≠ 0 := by
    intro h0
    rcases unitCircle_line_inter (Complex.mem_unitCircleSet_iff.mp hζ₁_circ)
      (Complex.mem_unitCircleSet_iff.mp hζ₂_circ)
      (Complex.mem_unitCircleSet_iff.mp hζ₀_circ) hζ₁₂_ne h0 with h | h
    · exact hζ₀₁_ne h
    · exact hζ₀₂_ne h
  have hcos_eq (φ : ℝ) : (star v * rkcBoundary θ φ).re = Real.cos (θ φ - α₀) := by
    rw [← hα₀, rkcBoundary_apply, Complex.star_unitCircleParam, Complex.unitCircleParam_def,
      Complex.unitCircleParam_def, ← Complex.exp_add,
      show Complex.I * ((-α₀ : ℝ) : ℂ) + Complex.I * (θ φ : ℂ) =
        ((θ φ - α₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have h_pos_pt : 0 < T ζ₀ * T ζ₀ * ((star v * rkcExt θ (σ ζ₀)).re - k) := by
    have hre0 : (star v * rkcExt θ (σ ζ₀)).re = 1 := by
      rw [hσζ₀, rkcExt_unitCircleParam hθ_c3 hθ_per, hcos_eq, hφ₀, sub_self, Real.cos_zero]
    rw [hre0]
    exact mul_pos (mul_self_pos.mpr hT₀_ne) (by linarith [hk_mem.2])
  have hT_im_q (ζ : ℂ) (hζ₂ : ζ ≠ ζ₂) :
      T ζ = -(‖ζ - ζ₂‖ ^ 2) * (((ζ - ζ₁) / (ζ - ζ₂)).im) := by
    have hdz2 : ζ - ζ₂ ≠ 0 := sub_ne_zero.mpr hζ₂
    have hst2 : star (ζ - ζ₂) ≠ 0 := star_ne_zero.mpr hdz2
    have hq_eq : (ζ - ζ₁) / (ζ - ζ₂) =
        ((ζ - ζ₁) * star (ζ - ζ₂)) / (((‖ζ - ζ₂‖ ^ 2 : ℝ) : ℂ)) := by
      have hconj : (ζ - ζ₂) * star (ζ - ζ₂) = (((‖ζ - ζ₂‖ ^ 2 : ℝ) : ℂ)) := by
        change (ζ - ζ₂) * (starRingEnd ℂ) (ζ - ζ₂) = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← hconj]; field_simp [hdz2, hst2]
    have him : ((ζ - ζ₁) / (ζ - ζ₂)).im =
        ((ζ - ζ₁) * star (ζ - ζ₂)).im / ‖ζ - ζ₂‖ ^ 2 := by
      rw [hq_eq, Complex.div_ofReal_im]
    have hprod_im : ((ζ - ζ₁) * star (ζ - ζ₂)).im = -T ζ := by
      dsimp only [T]
      have hsub : ζ - ζ₂ = (ζ - ζ₁) - (ζ₂ - ζ₁) := by ring
      have hnorm1 : ((ζ - ζ₁) * star (ζ - ζ₁)).im = 0 := by
        change ((ζ - ζ₁) * (starRingEnd ℂ) (ζ - ζ₁)).im = 0
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_im]
      rw [hsub, star_sub, mul_sub, Complex.sub_im, hnorm1, zero_sub]
      have hstar_I : star (Complex.I * (ζ₂ - ζ₁)) = -Complex.I * star (ζ₂ - ζ₁) := by
        rw [star_mul, Complex.star_def, Complex.conj_I]; ring
      rw [hstar_I, show (ζ - ζ₁) * (-Complex.I * star (ζ₂ - ζ₁)) =
        -(Complex.I * ((ζ - ζ₁) * star (ζ₂ - ζ₁))) by ring, Complex.neg_re, Complex.I_mul_re]
      ring
    have hdn_pos : ‖ζ - ζ₂‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hdz2)
    rw [him, hprod_im]
    field_simp [hdn_pos]
  refine ⟨h_pos_pt, fun ζ hζ_circ ↦ ?_⟩
  let w := σ ζ
  have hw_circ : w ∈ Complex.unitCircleSet := (scaledDiskAut_inv_unitCircle hz₀ hζ_circ).2.2.1
  have hζ_eq : ζ = M w := (scaledDiskAut_inv_unitCircle hz₀ hζ_circ).1.symm
  obtain ⟨φ, hφ_mem, hφ_eq⟩ :=
    rkc_exists_unitCircleParam_mem_Ico (Complex.mem_unitCircleSet_iff.mp hw_circ) φ₀
  have hreζ : (star v * rkcExt θ (σ ζ)).re = Real.cos (θ φ - α₀) := by
    change (star v * rkcExt θ w).re = Real.cos (θ φ - α₀)
    rw [← hφ_eq, rkcExt_unitCircleParam hθ_c3 hθ_per, hcos_eq]
  by_cases hp1 : φ = φ₁
  · have hw1 : w = w₁ := by rw [← hφ_eq, hp1]
    have hζ1 : ζ = ζ₁ := by rw [hζ_eq, hw1]
    rw [hζ1]
    dsimp only [T]
    rw [sub_self, zero_mul, Complex.zero_re, zero_mul, zero_mul]
  by_cases hp2 : φ = φ₂
  · have hw2 : w = w₂ := by rw [← hφ_eq, hp2]
    have hζ2 : ζ = ζ₂ := by rw [hζ_eq, hw2]
    have hTζ2 : T ζ₂ = 0 := by
      dsimp only [T]
      rw [star_mul, Complex.star_def, Complex.conj_I]
      rw [show (ζ₂ - ζ₁) * ((starRingEnd ℂ) (ζ₂ - ζ₁) * -Complex.I) =
        -Complex.I * ((ζ₂ - ζ₁) * (starRingEnd ℂ) (ζ₂ - ζ₁)) by ring,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [-Complex.ofReal_pow]
    rw [hζ2, hTζ2, zero_mul, zero_mul]
  have hw_ne2 : w ≠ w₂ := fun h ↦ hp2 <| rkc_unitCircleParam_injOn_Ico φ₀ hφ_mem
    ⟨h01.le.trans (h1m.le.trans hm2.le), h2p⟩ (hφ_eq.trans h)
  have hζ_ne2 : ζ ≠ ζ₂ := fun h ↦ hw_ne2 (by dsimp only [w]; rw [h, hσζ₂])
  have hcr : ((ζ - ζ₁) / (ζ - ζ₂)) / ((ζ₀ - ζ₁) / (ζ₀ - ζ₂)) =
      (((Real.sin ((φ - φ₁) / 2) / Real.sin ((φ - φ₂) / 2)) /
        (Real.sin ((φ₀ - φ₁) / 2) / Real.sin ((φ₀ - φ₂) / 2)) : ℝ) : ℂ) := by
    rw [hζ_eq]
    dsimp only [ζ₀, ζ₁, ζ₂]
    rw [scaledDiskAut_crossRatio hz₀ (Complex.mem_unitCircleSet_iff.mp hw_circ)
        (Complex.mem_unitCircleSet_iff.mp hw₁_circ)
        (Complex.mem_unitCircleSet_iff.mp hw₂_circ) hw_ne2,
      scaledDiskAut_crossRatio hz₀ (Complex.mem_unitCircleSet_iff.mp hw₀_circ)
        (Complex.mem_unitCircleSet_iff.mp hw₁_circ)
        (Complex.mem_unitCircleSet_iff.mp hw₂_circ) hw₀₂_ne]
    have hmz₀ : -z₀ ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff, norm_neg] using hz₀
    have hdw₁ : (1 : ℂ) - star z₀ * w₁ ≠ 0 := by
      simpa only [← Complex.star_def, Complex.ofReal_one, star_neg, neg_mul,
        ← sub_eq_add_neg] using Complex.add_conj_mul_ne_zero_of_mem_closedBall hmz₀
          (by rw [mem_closedBall_zero_iff]; exact (Complex.mem_unitCircleSet_iff.mp hw₁_circ).le)
    have hdw₂ : (1 : ℂ) - star z₀ * w₂ ≠ 0 := by
      simpa only [← Complex.star_def, Complex.ofReal_one, star_neg, neg_mul,
        ← sub_eq_add_neg] using Complex.add_conj_mul_ne_zero_of_mem_closedBall hmz₀
          (by rw [mem_closedBall_zero_iff]; exact (Complex.mem_unitCircleSet_iff.mp hw₂_circ).le)
    have hc_ne : ((1 - star z₀ * w₂) / (1 - star z₀ * w₁)) ≠ 0 := div_ne_zero hdw₂ hdw₁
    rw [mul_div_mul_left _ _ hc_ne, ← hφ_eq]
    dsimp only [w₀, w₁, w₂]
    rw [unitCircleParam_sub_div_sub φ φ₁ φ₂ (by rw [hφ_eq]; exact hw_ne2),
      unitCircleParam_sub_div_sub φ₀ φ₁ φ₂ hw₀₂_ne,
      mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
    simp only [Complex.ofReal_div]
  let r : ℝ := (Real.sin ((φ - φ₁) / 2) / Real.sin ((φ - φ₂) / 2)) /
    (Real.sin ((φ₀ - φ₁) / 2) / Real.sin ((φ₀ - φ₂) / 2))
  have hq_mul : (ζ - ζ₁) / (ζ - ζ₂) = (r : ℂ) * ((ζ₀ - ζ₁) / (ζ₀ - ζ₂)) := by
    have hden_ne : (ζ₀ - ζ₁) / (ζ₀ - ζ₂) ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr hζ₀₁_ne) (sub_ne_zero.mpr hζ₀₂_ne)
    exact (div_eq_iff hden_ne).mp hcr
  have him_eq : ((ζ - ζ₁) / (ζ - ζ₂)).im = r * ((ζ₀ - ζ₁) / (ζ₀ - ζ₂)).im := by
    rw [hq_mul, Complex.im_ofReal_mul]
  have hT_rel : T ζ * T ζ₀ = (‖ζ - ζ₂‖ ^ 2 / ‖ζ₀ - ζ₂‖ ^ 2) * r * (T ζ₀) ^ 2 := by
    have h1 := hT_im_q ζ hζ_ne2
    have h2 := hT_im_q ζ₀ hζ₀₂_ne
    have hdn_ne : ‖ζ₀ - ζ₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hζ₀₂_ne)
    rw [h1, him_eq]
    calc (-(‖ζ - ζ₂‖ ^ 2) * (r * ((ζ₀ - ζ₁) / (ζ₀ - ζ₂)).im)) * T ζ₀
        = (‖ζ - ζ₂‖ ^ 2 / ‖ζ₀ - ζ₂‖ ^ 2) * r *
            ((-(‖ζ₀ - ζ₂‖ ^ 2) * ((ζ₀ - ζ₁) / (ζ₀ - ζ₂)).im) * T ζ₀) := by
          field_simp [hdn_ne]
      _ = (‖ζ - ζ₂‖ ^ 2 / ‖ζ₀ - ζ₂‖ ^ 2) * r * (T ζ₀) ^ 2 := by rw [← h2]; ring
  have hr_fac_nn : 0 ≤ (‖ζ - ζ₂‖ ^ 2 / ‖ζ₀ - ζ₂‖ ^ 2) * (T ζ₀) ^ 2 := by positivity
  have hs01 : Real.sin ((φ₀ - φ₁) / 2) < 0 := by
    rw [← neg_pos, ← Real.sin_neg]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs02 : Real.sin ((φ₀ - φ₂) / 2) < 0 := by
    rw [← neg_pos, ← Real.sin_neg]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hden_r_pos : 0 < Real.sin ((φ₀ - φ₁) / 2) / Real.sin ((φ₀ - φ₂) / 2) :=
    div_pos_of_neg_of_neg hs01 hs02
  have hcos_gt_of_lt1 (hlt : φ < φ₁) : k < Real.cos (θ φ - α₀) := by
    rw [← hφ₁_eq]
    refine Real.strictAntiOn_cos ⟨by linarith [hφ₀, hsm.monotone hφ_mem.1],
      by linarith [hφ_mid_eq, hsm.monotone (hlt.le.trans h1m.le)]⟩
      ⟨by linarith [hφ₀, hsm.monotone h01.le],
        by linarith [hφ_mid_eq, hsm.monotone h1m.le]⟩ (sub_lt_sub_right (hsm hlt) α₀)
  have hcos_gt_of_gt2 (hgt : φ₂ < φ) : k < Real.cos (θ φ - α₀) := by
    have heq1 : Real.cos (θ φ - α₀) = Real.cos (α₀ + 2 * Real.pi - θ φ) := by
      rw [show α₀ + 2 * Real.pi - θ φ = 2 * Real.pi - (θ φ - α₀) by ring, Real.cos_two_pi_sub]
    have heq2 : Real.cos (θ φ₂ - α₀) = Real.cos (α₀ + 2 * Real.pi - θ φ₂) := by
      rw [show α₀ + 2 * Real.pi - θ φ₂ = 2 * Real.pi - (θ φ₂ - α₀) by ring, Real.cos_two_pi_sub]
    rw [← hφ₂_eq, heq1, heq2]
    refine Real.strictAntiOn_cos ⟨by linarith [hθ_per φ₀, hφ₀, hsm.monotone hφ_mem.2.le],
      by linarith [hφ_mid_eq, hsm.monotone (hm2.le.trans hgt.le)]⟩
      ⟨by linarith [hθ_per φ₀, hφ₀, hsm.monotone h2p.le],
        by linarith [hφ_mid_eq, hsm.monotone hm2.le]⟩ (by linarith [hsm hgt])
  have hcos_lt_of_mid (h1 : φ₁ < φ) (h2 : φ < φ₂) : Real.cos (θ φ - α₀) < k := by
    rcases le_or_gt φ φ_mid with hm | hm
    · rw [← hφ₁_eq]
      refine Real.strictAntiOn_cos ⟨by linarith [hφ₀, hsm.monotone h01.le],
        by linarith [hφ_mid_eq, hsm.monotone h1m.le]⟩
        ⟨by linarith [hφ₀, hsm.monotone (h01.le.trans h1.le)],
          by linarith [hφ_mid_eq, hsm.monotone hm]⟩ (sub_lt_sub_right (hsm h1) α₀)
    · have heq1 : Real.cos (θ φ - α₀) = Real.cos (α₀ + 2 * Real.pi - θ φ) := by
        rw [show α₀ + 2 * Real.pi - θ φ = 2 * Real.pi - (θ φ - α₀) by ring, Real.cos_two_pi_sub]
      have heq2 : Real.cos (θ φ₂ - α₀) = Real.cos (α₀ + 2 * Real.pi - θ φ₂) := by
        rw [show α₀ + 2 * Real.pi - θ φ₂ = 2 * Real.pi - (θ φ₂ - α₀) by ring, Real.cos_two_pi_sub]
      rw [← hφ₂_eq, heq1, heq2]
      refine Real.strictAntiOn_cos ⟨by linarith [hθ_per φ₀, hφ₀, hsm.monotone h2p.le],
        by linarith [hφ_mid_eq, hsm.monotone hm2.le]⟩
        ⟨by linarith [hθ_per φ₀, hφ₀, hsm.monotone (h2.le.trans h2p.le)],
          by linarith [hφ_mid_eq, hsm.monotone hm.le]⟩ (by linarith [hsm h2])
  rw [hT_rel, hreζ]
  rcases lt_or_gt_of_ne hp1 with hlt1 | hgt1
  · have hs1 : Real.sin ((φ - φ₁) / 2) < 0 := by
      rw [← neg_pos, ← Real.sin_neg]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hφ_mem.1])
    have hs2 : Real.sin ((φ - φ₂) / 2) < 0 := by
      rw [← neg_pos, ← Real.sin_neg]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hφ_mem.1])
    have hr_pos : 0 < r := div_pos (div_pos_of_neg_of_neg hs1 hs2) hden_r_pos
    have hdiff_pos : 0 < Real.cos (θ φ - α₀) - k := sub_pos.mpr (hcos_gt_of_lt1 hlt1)
    rw [mul_right_comm _ r]
    exact mul_nonneg (mul_nonneg hr_fac_nn hr_pos.le) hdiff_pos.le
  · rcases lt_or_gt_of_ne hp2 with hlt2 | hgt2
    · have hs1 : 0 < Real.sin ((φ - φ₁) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hs2 : Real.sin ((φ - φ₂) / 2) < 0 := by
        rw [← neg_pos, ← Real.sin_neg]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hr_neg : r < 0 := div_neg_of_neg_of_pos (div_neg_of_pos_of_neg hs1 hs2) hden_r_pos
      have hdiff_neg : Real.cos (θ φ - α₀) - k < 0 := sub_neg.mpr (hcos_lt_of_mid hgt1 hlt2)
      rw [mul_right_comm _ r, mul_assoc]
      exact mul_nonneg hr_fac_nn (mul_nonneg_of_nonpos_of_nonpos hr_neg.le hdiff_neg.le)
    · have hs1 : 0 < Real.sin ((φ - φ₁) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hφ_mem.2])
      have hs2 : 0 < Real.sin ((φ - φ₂) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hφ_mem.2])
      have hr_pos : 0 < r := div_pos (div_pos hs1 hs2) hden_r_pos
      have hdiff_pos : 0 < Real.cos (θ φ - α₀) - k := sub_pos.mpr (hcos_gt_of_gt2 hgt2)
      rw [mul_right_comm _ r]
      exact mul_nonneg (mul_nonneg hr_fac_nn hr_pos.le) hdiff_pos.le

private lemma rkc_hardy_chord_integral_zero {Φ : ℂ → ℂ}
    (hΦ_cont : ContinuousOn Φ (closedBall (0 : ℂ) 1)) (hΦ_hardy : Complex.IsInUnitDiskHardy Φ)
    (hΦ_deriv0 : deriv Φ 0 = 0) (n : ℂ) (c t₀ : ℝ) :
    ∫ ζ, ((star n * ζ).re - c) * t₀ * ((Φ ζ).re - (Φ 0).re) ∂Complex.unitCircleMeasure = 0 := by
  have : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  let k : ℝ := (Φ 0).re
  have hΦ_int : Integrable Φ Complex.unitCircleMeasure := hΦ_hardy.integrable_unitCircleMeasure
  have hΦre_int : Integrable (fun ζ ↦ (Φ ζ).re) Complex.unitCircleMeasure :=
    Complex.reCLM.integrable_comp hΦ_int
  have hk_int : Integrable (fun _ : ℂ ↦ k) Complex.unitCircleMeasure := integrable_const k
  have hΦ_0 : ∫ ζ, Φ ζ ∂Complex.unitCircleMeasure = Φ 0 :=
    Complex.integral_unitCircleMeasure_disk hΦ_hardy
  have h_const_term : ∫ ζ, ((Φ ζ).re - k) ∂Complex.unitCircleMeasure = 0 := by
    have hre_int_eq : ∫ a, (Φ a).re ∂Complex.unitCircleMeasure = k := by
      simpa [Complex.reCLM_apply, hΦ_0, k] using Complex.reCLM.integral_comp_comm hΦ_int
    rw [integral_sub hΦre_int hk_int, integral_const, smul_eq_mul,
      show Complex.unitCircleMeasure.real Set.univ = 1 by simp [Measure.real],
      one_mul, hre_int_eq, sub_self]
  have hΦ_diff : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1) := by
    simpa only [Complex.openUnitDisk_def] using hΦ_hardy.differentiableOn
  have hζΦ_hardy : Complex.IsInUnitDiskHardy (fun ζ ↦ ζ * Φ ζ) := by
    refine Complex.isInUnitDiskHardy_of_continuousOn_closedBall ?_ ?_
    · rw [Complex.closedUnitDisk_def]; exact continuousOn_id.mul hΦ_cont
    · rw [Complex.openUnitDisk_def]; exact differentiableOn_id.mul hΦ_diff
  have hζΦ_0 : ∫ ζ, ζ * Φ ζ ∂Complex.unitCircleMeasure = 0 := by
    simpa using Complex.integral_unitCircleMeasure_disk hζΦ_hardy
  have hstarΦ : ∫ ζ, star ζ * Φ ζ ∂Complex.unitCircleMeasure = 0 := by
    simpa [hΦ_deriv0] using Complex.integral_star_smul_unitCircleMeasure_disk hΦ_hardy
  have hζ_id_hardy : Complex.IsInUnitDiskHardy (fun ζ : ℂ ↦ star n * ζ) :=
    Complex.isInUnitDiskHardy_id.smul (star n)
  have hstar_lin : ∫ ζ, (star n * ζ).re ∂Complex.unitCircleMeasure = 0 := by
    have hi : Integrable (fun ζ : ℂ ↦ star n * ζ) Complex.unitCircleMeasure :=
      hζ_id_hardy.integrable_unitCircleMeasure
    have heq := Complex.reCLM.integral_comp_comm hi
    have h0 : ∫ ζ : ℂ, star n * ζ ∂Complex.unitCircleMeasure = star n * 0 :=
      Complex.integral_unitCircleMeasure_disk hζ_id_hardy
    rw [h0, mul_zero, map_zero] at heq
    simpa [Complex.reCLM_apply] using heq
  have hcross : ∫ ζ, (star n * ζ).re * (Φ ζ).re ∂Complex.unitCircleMeasure = 0 := by
    have hint_prod : Integrable (fun ζ ↦ ((star n * ζ).re : ℂ) * Φ ζ)
        Complex.unitCircleMeasure := by
      have hcont_re : ContinuousOn (fun ζ : ℂ ↦ ((star n * ζ).re : ℂ)) Complex.unitCircleSet :=
        (Complex.continuous_ofReal.comp
          (Complex.continuous_re.comp (continuous_const.mul continuous_id))).continuousOn
      simpa [smul_eq_mul] using hΦ_hardy.integrable_smul_unitCircleMeasure hcont_re
    have heq_c : ∫ ζ, ((star n * ζ).re : ℂ) * Φ ζ ∂Complex.unitCircleMeasure = 0 := by
      have hsplit : (fun ζ : ℂ ↦ ((star n * ζ).re : ℂ) * Φ ζ) =
          fun ζ ↦ (2⁻¹ : ℂ) * (star n * (ζ * Φ ζ) + n * (star ζ * Φ ζ)) := by
        ext ζ
        simp only [Complex.re_eq_add_conj, Complex.star_def, map_mul, starRingEnd_self_apply]
        ring
      rw [hsplit, integral_const_mul]
      have hi1 : Integrable (fun ζ ↦ star n * (ζ * Φ ζ)) Complex.unitCircleMeasure :=
        hζΦ_hardy.integrable_unitCircleMeasure.const_mul _
      have hi2 : Integrable (fun ζ ↦ n * (star ζ * Φ ζ)) Complex.unitCircleMeasure := by
        have hs := hΦ_hardy.integrable_smul_unitCircleMeasure
          (continuous_star.continuousOn : ContinuousOn star Complex.unitCircleSet)
        simpa [smul_eq_mul] using hs.const_mul n
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, hζΦ_0, hstarΦ]
      simp
    have hre := Complex.reCLM.integral_comp_comm hint_prod
    rw [heq_c, map_zero] at hre
    rw [← hre]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    simp [Complex.reCLM_apply]
  have heq_fn : (fun ζ ↦ ((star n * ζ).re - c) * t₀ * ((Φ ζ).re - k)) =
      fun ζ ↦ t₀ * ((star n * ζ).re * (Φ ζ).re - k * (star n * ζ).re -
        c * ((Φ ζ).re - k)) := by
    ext ζ; ring
  have hiA : Integrable (fun ζ ↦ (star n * ζ).re * (Φ ζ).re) Complex.unitCircleMeasure := by
    have hcont_re : ContinuousOn (fun ζ : ℂ ↦ ((star n * ζ).re : ℂ)) Complex.unitCircleSet :=
      (Complex.continuous_ofReal.comp
        (Complex.continuous_re.comp (continuous_const.mul continuous_id))).continuousOn
    simpa [Complex.re_ofReal_mul, smul_eq_mul] using
      Complex.reCLM.integrable_comp (hΦ_hardy.integrable_smul_unitCircleMeasure hcont_re)
  have hiB : Integrable (fun ζ ↦ k * (star n * ζ).re) Complex.unitCircleMeasure :=
    (Complex.reCLM.integrable_comp hζ_id_hardy.integrable_unitCircleMeasure).const_mul k
  have hiAB : Integrable (fun ζ ↦ (star n * ζ).re * (Φ ζ).re - k * (star n * ζ).re)
      Complex.unitCircleMeasure := hiA.sub hiB
  have hiC : Integrable (fun ζ ↦ c * ((Φ ζ).re - k)) Complex.unitCircleMeasure :=
    (hΦre_int.sub hk_int).const_mul c
  rw [heq_fn, integral_const_mul]
  rw [integral_sub hiAB hiC, integral_sub hiA hiB,
    integral_const_mul, integral_const_mul, hcross, hstar_lin, h_const_term]
  simp

/-- Nonvanishing of the complex Jacobian `Complex.complexJacobian (rkcPoisson θ) z₀` on
`Complex.openUnitDisk`. -/
theorem complexJacobian_rkcPoisson_ne_zero {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi)
    (hθ_deriv : ∀ φ : ℝ, 0 < deriv θ φ) {z₀ : ℂ} (hz₀ : z₀ ∈ Complex.openUnitDisk) :
    Complex.complexJacobian (rkcPoisson θ) z₀ ≠ 0 := by
  intro hzero
  rw [complexJacobian_rkcPoisson_eq hθ_c3 hθ_per hz₀, sub_eq_zero] at hzero
  have hnorm_eq : ‖rkcHolDeriv θ z₀‖ = ‖rkcAntiDeriv θ z₀‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hzero
  have hv_ex : ∃ v : ℂ, ‖v‖ = 1 ∧
      star v * rkcHolDeriv θ z₀ + v * rkcAntiDeriv θ z₀ = 0 := by
    by_cases hg0 : rkcAntiDeriv θ z₀ = 0
    · have hh0 : rkcHolDeriv θ z₀ = 0 := by
        rw [hg0, norm_zero, norm_eq_zero] at hnorm_eq; exact hnorm_eq
      refine ⟨1, norm_one, ?_⟩
      rw [hh0, hg0]
      simp
    · let w : ℂ := -(rkcHolDeriv θ z₀ / rkcAntiDeriv θ z₀)
      have hw1 : ‖w‖ = 1 := by
        dsimp only [w]
        rw [norm_neg, norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hg0)]
      let v : ℂ := Complex.exp (Complex.I * ((w.arg / 2 : ℝ) : ℂ))
      have hv_norm : ‖v‖ = 1 := by
        dsimp only [v]
        rw [show Complex.I * ((w.arg / 2 : ℝ) : ℂ) = ((w.arg / 2 : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I]
      have hv_sq : v ^ 2 = w := by
        dsimp only [v]
        rw [← Complex.exp_nat_mul, show (2 : ℕ) * (Complex.I * ((w.arg / 2 : ℝ) : ℂ)) =
          (w.arg : ℂ) * Complex.I by push_cast; ring]
        have h := Complex.norm_mul_exp_arg_mul_I w
        rwa [hw1, Complex.ofReal_one, one_mul] at h
      have hv_star : star v = v⁻¹ := by
        dsimp only [v]
        rw [← Complex.unitCircleParam_def, Complex.inv_unitCircleParam]
      refine ⟨v, hv_norm, ?_⟩
      have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero)
      rw [hv_star]
      calc v⁻¹ * rkcHolDeriv θ z₀ + v * rkcAntiDeriv θ z₀
          = v⁻¹ * (rkcHolDeriv θ z₀ + v ^ 2 * rkcAntiDeriv θ z₀) := by field_simp [hv_ne]
        _ = v⁻¹ * (rkcHolDeriv θ z₀ + w * rkcAntiDeriv θ z₀) := by rw [hv_sq]
        _ = 0 := by dsimp only [w]; field_simp [hg0]; ring
  obtain ⟨v, hv_norm, hv_deriv⟩ := hv_ex
  obtain ⟨hΦ_cont, hΦ_hardy, hΦ_deriv0, hΦ_re_eq, hk_lt⟩ :=
    rkc_hardy_test_setup hθ_c3 hθ_per hθ_deriv hz₀ hv_norm hv_deriv
  let σ := Complex.scaledDiskAut 1 z₀
  let Φ : ℂ → ℂ := fun ζ ↦ star v * rkcHol θ (σ ζ) + v * rkcAnti θ (σ ζ)
  let k : ℝ := (Φ 0).re
  have hk_mem : k ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hk_lt
  obtain ⟨α₀, _, hα₀⟩ := rkc_exists_unitCircleParam_mem_Ico hv_norm 0
  obtain ⟨φ₀, φ_mid, φ₁, φ₂, h01, h1m, hm2, h2p, hφ₀, hφ_mid, hφ₁, hφ₂⟩ :=
    rkc_chord_points_exist hθ_c3 hθ_per hθ_deriv α₀ hk_mem
  obtain ⟨h_pos_pt, h_nn_circle⟩ :=
    rkc_chord_nonneg hθ_c3 hθ_per hθ_deriv hz₀ α₀ hα₀ hk_mem h01 h1m hm2 h2p
      hφ₀ hφ_mid hφ₁ hφ₂
  let M := Complex.scaledDiskAut 1 (-z₀)
  let ζ₀ := M (Complex.unitCircleParam φ₀)
  let ζ₁ := M (Complex.unitCircleParam φ₁)
  let ζ₂ := M (Complex.unitCircleParam φ₂)
  let n : ℂ := Complex.I * (ζ₂ - ζ₁)
  let c : ℝ := (star n * ζ₁).re
  let T : ℂ → ℝ := fun ζ ↦ ((ζ - ζ₁) * star n).re
  have hT_eq (ζ : ℂ) : T ζ = (star n * ζ).re - c := by
    dsimp only [T, c]
    rw [sub_mul, Complex.sub_re, mul_comm ζ (star n), mul_comm ζ₁ (star n)]
  have hζ₀_circ : ζ₀ ∈ Complex.unitCircleSet :=
    (scaledDiskAut_inv_unitCircle hz₀ (Complex.unitCircleParam_mem_unitCircleSet φ₀)).2.2.2
  have hInt_pos : 0 < ∫ ζ, T ζ * T ζ₀ * ((Φ ζ).re - k) ∂Complex.unitCircleMeasure := by
    rw [Complex.integral_unitCircleMeasure_eq, smul_eq_mul]
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ :=
      rkc_exists_unitCircleParam_mem_Ico (Complex.mem_unitCircleSet_iff.mp hζ₀_circ) 0
    have hf_cont : Continuous fun t : ℝ ↦
        T (Complex.unitCircleParam t) * T ζ₀ * ((Φ (Complex.unitCircleParam t)).re - k) := by
      have h_circ : ContinuousOn (fun ζ : ℂ ↦ T ζ * T ζ₀ * ((Φ ζ).re - k))
          Complex.unitCircleSet := by
        have hΦ_uc : ContinuousOn Φ Complex.unitCircleSet :=
          hΦ_cont.mono fun ζ hζ ↦ by
            rw [mem_closedBall_zero_iff]; exact (Complex.mem_unitCircleSet_iff.mp hζ).le
        have hT_cont : Continuous T := by
          dsimp only [T]
          fun_prop
        exact (hT_cont.continuousOn.mul continuousOn_const).mul
          ((Complex.continuous_re.comp_continuousOn hΦ_uc).sub continuousOn_const)
      exact h_circ.comp_continuous Complex.continuous_unitCircleParam
        Complex.unitCircleParam_mem_unitCircleSet
    have hnn_param : ∀ t : ℝ,
        0 ≤ T (Complex.unitCircleParam t) * T ζ₀ * ((Φ (Complex.unitCircleParam t)).re - k) :=
      fun t ↦ by
        have h1 := h_nn_circle _ (Complex.unitCircleParam_mem_unitCircleSet t)
        have hre := hΦ_re_eq (Complex.unitCircleParam t)
        dsimp only [σ] at hre
        dsimp only [T, ζ₀, ζ₁, ζ₂, n, M, k] at h1 ⊢
        rwa [hre]
    have hpos_pt' : 0 < T (Complex.unitCircleParam t₀) * T ζ₀ *
        ((Φ (Complex.unitCircleParam t₀)).re - k) := by
      rw [ht₀_eq]
      have hre := hΦ_re_eq ζ₀
      dsimp only [σ] at hre
      dsimp only [T, ζ₀, ζ₁, ζ₂, n, M, k] at h_pos_pt hre ⊢
      rwa [hre]
    have hpos_int := intervalIntegral.integral_pos Real.two_pi_pos hf_cont.continuousOn
      (fun t _ ↦ hnn_param t) ⟨t₀, ⟨ht₀_mem.1, by linarith [ht₀_mem.2]⟩, hpos_pt'⟩
    exact mul_pos (by positivity) hpos_int
  have hInt_zero : ∫ ζ, T ζ * T ζ₀ * ((Φ ζ).re - k) ∂Complex.unitCircleMeasure = 0 := by
    have hz := rkc_hardy_chord_integral_zero hΦ_cont hΦ_hardy hΦ_deriv0 n c (T ζ₀)
    simpa only [hT_eq] using hz
  linarith

/-- Everywhere positivity of the complex Jacobian `Complex.complexJacobian (rkcPoisson θ) z` on
`Complex.openUnitDisk`. -/
theorem complexJacobian_rkcPoisson_pos {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi)
    (hθ_deriv : ∀ φ : ℝ, 0 < deriv θ φ) {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    0 < Complex.complexJacobian (rkcPoisson θ) z := by
  by_contra hle
  have hlt : Complex.complexJacobian (rkcPoisson θ) z < 0 :=
    lt_of_le_of_ne (not_lt.mp hle) (complexJacobian_rkcPoisson_ne_zero hθ_c3 hθ_per hθ_deriv hz)
  obtain ⟨_, r, hr_mem, hr_pos⟩ := rkc_hopf_inj_near_one hθ_c3 hθ_per hθ_deriv
  let J : ℂ → ℝ := fun w ↦ ‖rkcHolDeriv θ w‖ ^ 2 - ‖rkcAntiDeriv θ w‖ ^ 2
  have hc := continuousOn_rkcExt_closedBall hθ_c3 hθ_per
  have hJ_cont : ContinuousOn J (closedBall (0 : ℂ) 1) := by
    refine (ContinuousOn.pow ?_ 2).sub (ContinuousOn.pow ?_ 2)
    · exact continuous_norm.comp_continuousOn hc.2.2.2.1
    · exact continuous_norm.comp_continuousOn hc.2.2.2.2
  let γ : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * (r : ℂ) + (t : ℂ) * z
  have hγ_maps : MapsTo γ (Set.Icc 0 1) Complex.openUnitDisk := by
    intro t ht
    rw [Complex.mem_openUnitDisk_iff]
    have hz1 : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
    have hnorm : ‖γ t‖ ≤ (1 - t) * r + t * ‖z‖ := by
      calc ‖γ t‖ ≤ ‖((1 - t : ℝ) : ℂ) * (r : ℂ)‖ + ‖(t : ℂ) * z‖ := norm_add_le _ _
        _ = (1 - t) * r + t * ‖z‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg hr_mem.1.le,
              Real.norm_of_nonneg ht.1]
    have hlt1 : (1 - t) * r + t * ‖z‖ < 1 := by
      have h1 : 1 - ((1 - t) * r + t * ‖z‖) = (1 - t) * (1 - r) + t * (1 - ‖z‖) := by ring
      have h2 : 0 < (1 - t) * (1 - r) + t * (1 - ‖z‖) := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simp; linarith [hr_mem.2]
        · have : 0 < t * (1 - ‖z‖) := mul_pos ht0 (by linarith)
          have : 0 ≤ (1 - t) * (1 - r) := mul_nonneg (by linarith [ht.2]) (by linarith [hr_mem.2])
          linarith
      linarith
    exact hnorm.trans_lt hlt1
  have hγ_cont : Continuous γ := by fun_prop
  have h0_disk : (r : ℂ) ∈ Complex.openUnitDisk := by
    rw [Complex.mem_openUnitDisk_iff, Complex.norm_real, Real.norm_of_nonneg hr_mem.1.le]
    exact hr_mem.2
  have hJ0 : 0 < J (r : ℂ) := by
    dsimp only [J]
    rwa [← complexJacobian_rkcPoisson_eq hθ_c3 hθ_per h0_disk]
  have hJ1 : J z < 0 := by
    dsimp only [J]
    rwa [← complexJacobian_rkcPoisson_eq hθ_c3 hθ_per hz]
  have hmem : (0 : ℝ) ∈ Set.Icc (J (γ 1)) (J (γ 0)) := by
    have hg0 : γ 0 = (r : ℂ) := by simp [γ]
    have hg1 : γ 1 = z := by simp [γ]
    rw [hg0, hg1]
    exact ⟨hJ1.le, hJ0.le⟩
  obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
    (hJ_cont.comp hγ_cont.continuousOn (fun t ht ↦ ball_subset_closedBall (hγ_maps ht))) hmem
  have hne := complexJacobian_rkcPoisson_ne_zero hθ_c3 hθ_per hθ_deriv (hγ_maps ht₀)
  rw [complexJacobian_rkcPoisson_eq hθ_c3 hθ_per (hγ_maps ht₀)] at hne
  exact hne ht₀_eq

end Papers.arxiv_2401_10434
