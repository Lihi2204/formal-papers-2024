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

import PaperLib.Analysis.Complex.PositiveRealPart
import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2404_07666.KeyLemmas
import TauCeti.Analysis.Calculus.Deriv.InjOn

/-!
# Theorem 4: Sense-Preserving Bounded-Minimum-Stretch Landau Theorem

This module formalizes Theorem 4 from Sections 2 and 4.4 of M.-S. Liu and
H. Xu, *On the elliptic harmonic mappings and sense-preserving harmonic mappings*
(`main.tex`, lines 617–623 and 846–877): if `f = h + conj g` is
sense-preserving on `Metric.ball (0 : ℂ) 1` with `f 0 = 0`, `deriv h 0 = 1`, `deriv g 0 = 0`, and
`minDirectionalStretch f z ≤ lam` throughout `Metric.ball (0 : ℂ) 1`, then `1 ≤ lam`, `f` is
univalent on `Metric.ball 0 (sensePreservingStretchLandauRadius lam)`, and the image covers the
schlicht disk centered at `0` of radius `sensePreservingStretchLandauSchlichtRadius lam`.

## Main declarations

* `Papers.arxiv_2404_07666.sensePreservingStretchLandauRadius`,
  `Papers.arxiv_2404_07666.sensePreservingStretchLandauRadius_def`: univalence radius
  $r_4(\lambda) = \frac{1}{2(\sqrt{2}+1)\lambda}$.
* `Papers.arxiv_2404_07666.sensePreservingStretchLandauSchlichtRadius`,
  `Papers.arxiv_2404_07666.sensePreservingStretchLandauSchlichtRadius_def`: schlicht-disk
  radius $\sigma_4(\lambda)$.
* `Papers.arxiv_2404_07666.sensePreserving_stretch_landau`: Theorem 4 (`HLP-th6`).
* `Papers.arxiv_2404_07666.exists_sensePreserving_stretch_landau_witness`: joint
  non-vacuity witnesses (`id` at `lam = 1` and `z ↦ z + conj (z ^ 2 / 4)` at `lam = 2`).

## Source correspondence

Corresponds to `main.tex`, Sections 2 and 4.4, Theorem 4
(`\label{HLP-th6}`, lines 617–623 and 846–877): `sensePreservingStretchLandauRadius`,
`sensePreservingStretchLandauSchlichtRadius`, `sensePreserving_stretch_landau`.

## Formalization Notes

In `main.tex`, lines 860–876, the rescaled mapping
$P(z) = (\sqrt{2}+1) f(z/(\sqrt{2}+1))$ satisfies $\Lambda_P(z) \le (\sqrt{2}+1)\lambda$ on
$\mathbb{D}$ and is univalent on $\mathbb{D}_{r_4'}$ with $r_4' = 1/((\sqrt{2}+1)\lambda)$,
which implies univalence of $f$ on $\mathbb{D}_{r_4'/(\sqrt{2}+1)}$ rather than
$\mathbb{D}_{r_4'/2}$. Theorem 4 (`\label{HLP-th6}`, lines 617–623) itself remains true for all
$\lambda \ge 1$ and is proved directly via the Schwarz lemma on `deriv g / deriv h` and a
Cayley–Schwarz logarithmic Carathéodory estimate on `Metric.ball (0 : ℂ) (3 / 5)`.
-/

public section

namespace Papers.arxiv_2404_07666

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Radii for Theorem 4 -/

section Radii

/-- Univalence radius `1 / (2 * (√2 + 1) * lam)` for sense-preserving harmonic mappings with
minimal directional stretch bounded by `lam`. -/
@[expose] noncomputable def sensePreservingStretchLandauRadius (lam : ℝ) : ℝ :=
  1 / (2 * (Real.sqrt 2 + 1) * lam)

/-- Definitional formula for `sensePreservingStretchLandauRadius`. -/
lemma sensePreservingStretchLandauRadius_def (lam : ℝ) :
    sensePreservingStretchLandauRadius lam = 1 / (2 * (Real.sqrt 2 + 1) * lam) := rfl

/-- Schlicht-disk radius `σ₄(lam)` for sense-preserving harmonic mappings with minimal
directional stretch bounded by `lam`. -/
@[expose] noncomputable def sensePreservingStretchLandauSchlichtRadius (lam : ℝ) : ℝ :=
  ((Real.sqrt 2 + 1) * lam / 2) *
    (1 + (((Real.sqrt 2 + 1) * lam) ^ 2 - 1) * Real.log (1 - (Real.sqrt 2 - 1) ^ 2 / lam ^ 2))

/-- Definitional formula for `sensePreservingStretchLandauSchlichtRadius`. -/
lemma sensePreservingStretchLandauSchlichtRadius_def (lam : ℝ) :
    sensePreservingStretchLandauSchlichtRadius lam =
      ((Real.sqrt 2 + 1) * lam / 2) *
        (1 + (((Real.sqrt 2 + 1) * lam) ^ 2 - 1) *
          Real.log (1 - (Real.sqrt 2 - 1) ^ 2 / lam ^ 2)) := rfl

end Radii

/-! ### Cayley–Schwarz, elementary real, and logarithmic-primitive helpers -/

section Helpers

private lemma cayley_diff_norm_le {u : ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu : ‖u‖ ≤ r) : ‖1 - (1 + u) / (1 - u)‖ ≤ 2 * r / (1 - r) := by
  have hu1 : ‖u‖ < 1 := hu.trans_lt hr1
  have hden_ne : 1 - u ≠ 0 := (isUnit_one_sub_of_norm_lt_one hu1).ne_zero
  have heq : 1 - (1 + u) / (1 - u) = -(2 * u) / (1 - u) := by field_simp [hden_ne]; ring
  have hden_lb : 1 - r ≤ ‖1 - u‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) u; rw [norm_one] at htri; linarith
  rw [heq, norm_div, norm_neg, norm_mul, Complex.norm_ofNat]
  exact div_le_div₀ (by positivity) (by linarith) (sub_pos.mpr hr1) hden_lb

private lemma abs_im_cayley_diff_le {u : ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu : ‖u‖ ≤ r) : |(1 - (1 + u) / (1 - u)).im| ≤ 2 * r / (1 - r ^ 2) := by
  have hu1 : ‖u‖ < 1 := hu.trans_lt hr1
  have hden_ne : 1 - u ≠ 0 := (isUnit_one_sub_of_norm_lt_one hu1).ne_zero
  have hden_conj : starRingEnd ℂ (1 - u) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hden_ne
  have hns_eq : ((Complex.normSq (1 - u) : ℝ) : ℂ) = (1 - u) * starRingEnd ℂ (1 - u) :=
    (mul_conj (1 - u)).symm
  have heq : 1 - (1 + u) / (1 - u) = -(2 * u) * starRingEnd ℂ (1 - u) /
      ((Complex.normSq (1 - u) : ℝ) : ℂ) := by
    rw [hns_eq]; field_simp [hden_ne, hden_conj]; ring
  set x := u.re
  set y := u.im
  set t := ‖u‖
  have ht0 : 0 ≤ t := norm_nonneg u
  have ht_sq : t ^ 2 = x ^ 2 + y ^ 2 := by
    dsimp [t, x, y]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hns_eq_real : Complex.normSq (1 - u) = 1 + t ^ 2 - 2 * x := by
    rw [Complex.normSq_apply, sub_re, one_re, sub_im, one_im]; dsimp [x, y] at ht_sq ⊢; linarith
  have hns_pos : 0 < 1 + t ^ 2 - 2 * x := hns_eq_real ▸ Complex.normSq_pos.mpr hden_ne
  have him_eq : (1 - (1 + u) / (1 - u)).im = -(2 * y) / (1 + t ^ 2 - 2 * x) := by
    rw [heq, div_ofReal_im, hns_eq_real]; congr 1
    simp [y, mul_im, mul_re, conj_im, conj_re]; ring
  have hsq_le : ((1 - t ^ 2) * |y|) ^ 2 ≤ (t * (1 + t ^ 2 - 2 * x)) ^ 2 := by
    have hy_sq : y ^ 2 = t ^ 2 - x ^ 2 := by linarith
    have hsos : (t * (1 + t ^ 2 - 2 * x)) ^ 2 - (1 - t ^ 2) ^ 2 * y ^ 2 =
        ((1 + t ^ 2) * x - 2 * t ^ 2) ^ 2 := by rw [hy_sq]; ring
    rw [mul_pow, sq_abs]
    linarith [sq_nonneg ((1 + t ^ 2) * x - 2 * t ^ 2)]
  have ht1 : 0 < 1 - t ^ 2 := by nlinarith [hu1]
  have hlin : (1 - t ^ 2) * |y| ≤ t * (1 + t ^ 2 - 2 * x) :=
    (abs_le_of_sq_le_sq' hsq_le (mul_nonneg ht0 hns_pos.le)).2
  have hstep1 : 2 * |y| / (1 + t ^ 2 - 2 * x) ≤ 2 * t / (1 - t ^ 2) := by
    rw [div_le_div_iff₀ hns_pos ht1]; nlinarith
  have hstep2 : 2 * t / (1 - t ^ 2) ≤ 2 * r / (1 - r ^ 2) :=
    div_le_div₀ (by positivity) (by linarith) (by nlinarith) (by nlinarith)
  rw [him_eq, abs_div, abs_neg, abs_mul, abs_of_pos two_pos, abs_of_pos hns_pos]
  exact hstep1.trans hstep2

private lemma sqrt_two_bounds : (1.414213 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.414214 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  refine ⟨?_, ?_⟩ <;> nlinarith

private lemma exp_neg_le_quad {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let ψ : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt ψ (Real.exp (-t) - (1 - t)) t := fun t _ ↦ by
    have h1 := ((hasDerivAt_id t).const_sub 1).fun_add ((hasDerivAt_pow 2 t).div_const 2)
    exact (h1.fun_sub (hasDerivAt_neg t).exp).congr_deriv (by ring)
  have hmono : MonotoneOn ψ (Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hderiv t (interior_subset ht)).deriv]
        linarith [Real.add_one_le_exp (-t)]
  have h0 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only [ψ, neg_zero, Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_zero, add_zero, sub_self] at h0
  linarith

private lemma cubic_le_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt ψ ((1 - t + t ^ 2 / 2) - Real.exp (-t)) t := fun t _ ↦ by
    have h1 := ((hasDerivAt_id t).const_sub 1).fun_add ((hasDerivAt_pow 2 t).div_const 2)
    have h2 := h1.fun_sub ((hasDerivAt_pow 3 t).div_const 6)
    exact ((hasDerivAt_neg t).exp.fun_sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn ψ (Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hderiv t ht.le).deriv]
        exact sub_nonneg.mpr (exp_neg_le_quad ht.le)
  have h0 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only [ψ, neg_zero, Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_zero, add_zero, sub_self] at h0
  linarith

private lemma cubic_antitone :
    Antitone (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6) := by
  let p : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6
  have hderiv : ∀ t : ℝ, HasDerivAt p (-((t - 1) ^ 2 + 1) / 2) t := fun t ↦
    ((((hasDerivAt_id t).const_sub 1).fun_add ((hasDerivAt_pow 2 t).div_const 2)).fun_sub
      ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv (by ring)
  exact antitone_of_deriv_nonpos (fun t ↦ (hderiv t).differentiableAt) fun t ↦ by
    rw [(hderiv t).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) zero_le_two

private lemma log_one_sub_le_poly4 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -(x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4) := by
  let ψ : ℝ → ℝ := fun t ↦ Real.log (1 - t) + (t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) x, HasDerivAt ψ (-(t ^ 4) / (1 - t)) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := sub_pos.mpr (ht.2.trans_lt hx1)
    have hlog := (Real.hasDerivAt_log h1t.ne').scomp t ((hasDerivAt_id t).const_sub 1)
    have hp := (((hasDerivAt_id t).fun_add ((hasDerivAt_pow 2 t).div_const 2)).fun_add
      ((hasDerivAt_pow 3 t).div_const 3)).fun_add ((hasDerivAt_pow 4 t).div_const 4)
    refine (hlog.fun_add hp).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
    apply mul_right_cancel₀ h1t.ne'
    simp only [add_mul, div_mul_cancel₀ _ h1t.ne', one_mul, neg_mul, smul_eq_mul,
      inv_mul_cancel₀ h1t.ne']
    ring
  have hanti : AntitoneOn ψ (Icc (0 : ℝ) x) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht_Icc := interior_subset ht
        rw [(hderiv t ht_Icc).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg ht_Icc.1 4))
          (sub_pos.mpr (ht_Icc.2.trans_lt hx1)).le
  have hle := hanti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  simp only [ψ, sub_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero] at hle
  linarith

private lemma poly_product_integral_ge :
    (0.53764 : ℝ) ≤ ∫ t in (0 : ℝ)..1,
      (1 - 0.970 * t + 0.970 ^ 2 / 2 * t ^ 2 - 0.970 ^ 3 / 6 * t ^ 3) *
        (1 - 0.2072 * t - 0.721 ^ 2 / 2 * t ^ 2) := by
  let A : ℝ := 0.970
  let B : ℝ := 0.721
  let r : ℝ := 0.2072
  let c₀ : ℝ := 1
  let c₁ : ℝ := -(A + r)
  let c₂ : ℝ := A ^ 2 / 2 + A * r - B ^ 2 / 2
  let c₃ : ℝ := -(A ^ 3 / 6 + (A ^ 2 / 2) * r - A * (B ^ 2 / 2))
  let c₄ : ℝ := (A ^ 3 / 6) * r - (A ^ 2 / 2) * (B ^ 2 / 2)
  let c₅ : ℝ := (A ^ 3 / 6) * (B ^ 2 / 2)
  let P : ℝ → ℝ := fun t ↦
    c₀ * t + c₁ / 2 * t ^ 2 + c₂ / 3 * t ^ 3 + c₃ / 4 * t ^ 4 +
      c₄ / 5 * t ^ 5 + c₅ / 6 * t ^ 6
  let p : ℝ → ℝ := fun t ↦
    (1 - A * t + A ^ 2 / 2 * t ^ 2 - A ^ 3 / 6 * t ^ 3) * (1 - r * t - B ^ 2 / 2 * t ^ 2)
  have hP_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt P (p t) t := fun t _ ↦ by
    have d1 := (hasDerivAt_id t).const_mul c₀
    have d2 := (hasDerivAt_pow 2 t).const_mul (c₁ / 2)
    have d3 := (hasDerivAt_pow 3 t).const_mul (c₂ / 3)
    have d4 := (hasDerivAt_pow 4 t).const_mul (c₃ / 4)
    have d5 := (hasDerivAt_pow 5 t).const_mul (c₄ / 5)
    have d6 := (hasDerivAt_pow 6 t).const_mul (c₅ / 6)
    refine (((((d1.fun_add d2).fun_add d3).fun_add d4).fun_add d5).fun_add d6).congr_deriv ?_
    dsimp [p, c₀, c₁, c₂, c₃, c₄, c₅]; ring
  have hp_cont : Continuous p := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv
    hp_cont.continuousOn.intervalIntegrable
  change (0.53764 : ℝ) ≤ ∫ t in (0 : ℝ)..1, p t
  rw [hint]
  dsimp [P, c₀, c₁, c₂, c₃, c₄, c₅, A, B, r]
  norm_num

private lemma radius_and_schlicht_bounds {lam : ℝ} (hlam : 1 ≤ lam) :
    let r₄ := sensePreservingStretchLandauRadius lam
    let σ₄ := sensePreservingStretchLandauSchlichtRadius lam
    0 < r₄ ∧ r₄ ≤ 0.2072 / lam ∧ (5 / 3 : ℝ) * r₄ ≤ 0.3452 / lam ∧
      0 < σ₄ ∧ σ₄ ≤ r₄ * 0.53764 := by
  intro r₄ σ₄
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  obtain ⟨hs2_lo, _⟩ := sqrt_two_bounds
  have hs2p_pos : 0 < Real.sqrt 2 + 1 := by linarith
  have hs2p_lo : (2.414213 : ℝ) < Real.sqrt 2 + 1 := by linarith
  have hr₄_pos : 0 < r₄ := by dsimp [r₄]; rw [sensePreservingStretchLandauRadius_def]; positivity
  have hr₄_ub : r₄ ≤ 0.2072 / lam := by
    dsimp [r₄]; rw [sensePreservingStretchLandauRadius_def, div_le_div_iff₀ (by positivity) hlam0]
    nlinarith
  have hrw_ub : (5 / 3 : ℝ) * r₄ ≤ 0.3452 / lam := by
    dsimp [r₄]
    rw [sensePreservingStretchLandauRadius_def,
      show (5 / 3 : ℝ) * (1 / (2 * (Real.sqrt 2 + 1) * lam)) =
        5 / (6 * (Real.sqrt 2 + 1) * lam) by
          field_simp [hlam0.ne', hs2p_pos.ne']; ring,
      div_le_div_iff₀ (by positivity) hlam0]
    nlinarith
  let u := (Real.sqrt 2 + 1) * lam
  have hu_lo : (2.414213 : ℝ) < u := by dsimp [u]; nlinarith
  have hu0 : 0 < u := by linarith
  have hconj_s2 : (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    linarith [show (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = Real.sqrt 2 ^ 2 - 1 by ring]
  let x : ℝ := (Real.sqrt 2 - 1) ^ 2 / lam ^ 2
  have hx_eq : x = 1 / u ^ 2 := by
    dsimp [x, u]
    have h1 : (Real.sqrt 2 - 1) ^ 2 * (Real.sqrt 2 + 1) ^ 2 = 1 := by
      calc (Real.sqrt 2 - 1) ^ 2 * (Real.sqrt 2 + 1) ^ 2
          = ((Real.sqrt 2 + 1) * (Real.sqrt 2 - 1)) ^ 2 := by ring
        _ = 1 := by rw [hconj_s2, one_pow]
    field_simp [hlam0.ne', hs2p_pos.ne']; nlinarith
  have hx0 : 0 < x := by rw [hx_eq]; positivity
  have hx_ub : x ≤ 0.172 := by rw [hx_eq, div_le_iff₀ (sq_pos_of_pos hu0)]; nlinarith
  have hx1 : x < 1 := hx_ub.trans_lt (by norm_num)
  have hσ₄_pos : 0 < σ₄ := by
    dsimp [σ₄]; rw [sensePreservingStretchLandauSchlichtRadius_def]
    change 0 < (u / 2) * (1 + (u ^ 2 - 1) * Real.log (1 - x))
    have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
    have hlog := log_gt_half_sub_inv h1x_pos (sub_lt_self 1 hx0)
    have hu2_ne : u ^ 2 - 1 ≠ 0 := by nlinarith
    have halg : (u / 2) * (1 + (u ^ 2 - 1) * (((1 - x) - (1 - x)⁻¹) / 2)) = 1 / (4 * u) := by
      rw [hx_eq]; have hne : 1 - 1 / u ^ 2 ≠ 0 := hx_eq ▸ h1x_pos.ne'
      field_simp [hu0.ne', hne, hu2_ne]; ring
    have hgt : 1 / (4 * u) < (u / 2) * (1 + (u ^ 2 - 1) * Real.log (1 - x)) := by
      rw [← halg]
      have hpos1 : 0 < u / 2 := by positivity
      have hpos2 : 0 < u ^ 2 - 1 := by nlinarith
      gcongr
    exact (div_pos one_pos (by positivity)).trans hgt
  have hσ₄_ub : σ₄ ≤ r₄ * 0.53764 := by
    dsimp [r₄, σ₄]
    rw [sensePreservingStretchLandauSchlichtRadius_def, sensePreservingStretchLandauRadius_def,
      show 1 / (2 * (Real.sqrt 2 + 1) * lam) = 1 / (2 * u) by dsimp [u]; ring]
    change (u / 2) * (1 + (u ^ 2 - 1) * Real.log (1 - x)) ≤ (1 / (2 * u)) * 0.53764
    have hlog_ub := log_one_sub_le_poly4 hx0.le hx1
    have hu2_gt1 : 0 < u ^ 2 - 1 := by nlinarith
    have h1 : (u / 2) * (1 + (u ^ 2 - 1) * Real.log (1 - x)) ≤
        (u / 2) * (1 - (u ^ 2 - 1) * (x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4)) := by
      have hlog_mul := mul_le_mul_of_nonneg_left hlog_ub hu2_gt1.le
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (u / 2) * (1 - (u ^ 2 - 1) * (x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4)) =
        (1 / (2 * u)) * (1 / 2 + x / 6 + x ^ 2 / 12 + x ^ 3 / 4) := by
      rw [hx_eq]; field_simp [hu0.ne']; ring
    have h3 : 1 / 2 + x / 6 + x ^ 2 / 12 + x ^ 3 / 4 ≤ (0.53764 : ℝ) := by
      have hx2 : x ^ 2 ≤ 0.172 ^ 2 := by nlinarith
      have hx3 : x ^ 3 ≤ 0.172 ^ 3 := by nlinarith
      linarith [show (0.5 : ℝ) + 0.172 / 6 + 0.172 ^ 2 / 12 + 0.172 ^ 3 / 4 ≤ 0.53764 by
        norm_num]
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (by positivity))
  exact ⟨hr₄_pos, hr₄_ub, hrw_ub, hσ₄_pos, hσ₄_ub⟩

private lemma exists_log_deriv_prim {h : ℂ → ℂ} {lam : ℝ} (hlam1 : 1 ≤ lam)
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hh'0 : deriv h 0 = 1)
    (hh_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0)
    (hh_bound : ∀ z ∈ ball (0 : ℂ) (3 / 5), ‖deriv h z‖ < 5 * lam / 2) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 1) ∧ L 0 = 0 ∧
      (∀ w ∈ ball (0 : ℂ) 1, deriv h (((3 / 5 : ℝ) : ℂ) * w) = Complex.exp (L w)) ∧
      (∀ w ∈ ball (0 : ℂ) 1, (L w).re < Real.log (5 * lam / 2)) := by
  let s : ℂ := ((3 / 5 : ℝ) : ℂ)
  let H : ℂ → ℂ := fun w ↦ deriv h (s * w)
  have hs_map : ∀ w ∈ ball (0 : ℂ) 1, s * w ∈ ball (0 : ℂ) (3 / 5) := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5)]
    rw [mem_ball_zero_iff] at hw; linarith
  have hs_map1 : ∀ w ∈ ball (0 : ℂ) 1, s * w ∈ ball (0 : ℂ) 1 := fun w hw ↦
    ball_subset_ball (by norm_num) (hs_map w hw)
  have hdh_diff : DifferentiableOn ℂ (deriv h) (ball 0 1) := hh.differentiableOn.deriv isOpen_ball
  have hH_diff : DifferentiableOn ℂ H (ball 0 1) :=
    hdh_diff.comp (differentiableOn_id.const_mul s) hs_map1
  have hH_ne : ∀ w ∈ ball (0 : ℂ) 1, H w ≠ 0 := fun w hw ↦ hh_ne _ (hs_map1 w hw)
  have h_logderiv : DifferentiableOn ℂ (fun w ↦ deriv H w / H w) (ball 0 1) :=
    (hH_diff.deriv isOpen_ball).div hH_diff hH_ne
  obtain ⟨L, hL0, hL_deriv⟩ := h_logderiv.isExactOn_ball.with_val_at 0 0
  have hL_diff : DifferentiableOn ℂ L (ball 0 1) := fun w hw ↦
    (hL_deriv w hw).differentiableAt.differentiableWithinAt
  let Q : ℂ → ℂ := fun w ↦ H w * Complex.exp (-L w)
  have hQ_deriv : ∀ w ∈ ball (0 : ℂ) 1, deriv Q w = 0 := fun w hw ↦ by
    have hdH := (hH_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hdexp := (hL_deriv w hw).fun_neg.cexp
    rw [(hdH.fun_mul hdexp).deriv]
    field_simp [hH_ne w hw]; ring
  have hQ_diff : DifferentiableOn ℂ Q (ball 0 1) :=
    hH_diff.mul (Complex.differentiable_exp.comp_differentiableOn hL_diff.neg)
  have hH_exp : ∀ w ∈ ball (0 : ℂ) 1, H w = Complex.exp (L w) := fun w hw ↦ by
    have hq : H w * Complex.exp (-L w) = 1 :=
      (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        hQ_diff hQ_deriv hw (mem_ball_self one_pos)).trans (by simp [Q, H, hh'0, hL0])
    calc H w = (H w * Complex.exp (-L w)) * Complex.exp (L w) := by
          rw [mul_assoc, Complex.exp_neg, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
      _ = Complex.exp (L w) := by rw [hq, one_mul]
  have hC_re : ∀ w ∈ ball (0 : ℂ) 1, (L w).re < Real.log (5 * lam / 2) := fun w hw ↦ by
    have hexp_lt : Real.exp (L w).re < Real.exp (Real.log (5 * lam / 2)) := by
      rw [← Complex.norm_exp, ← hH_exp w hw, Real.exp_log (by linarith)]
      exact hh_bound _ (hs_map w hw)
    exact Real.exp_lt_exp.mp hexp_lt
  exact ⟨L, hL_diff, hL0, hH_exp, hC_re⟩

end Helpers

/-! ### Main theorem (Theorem 4, `HLP-th6`) and joint non-vacuity witnesses -/

section Theorem4

/-- Let `f = h + conj g` be sense-preserving on `Metric.ball (0 : ℂ) 1` with `h, g` analytic on
`Metric.ball 0 1`, `f 0 = 0`, `deriv h 0 = 1`, `deriv g 0 = 0`, and
`minDirectionalStretch f z ≤ lam` for all `z ∈ Metric.ball 0 1`. Then `1 ≤ lam`, `f` is univalent
on `Metric.ball 0 (sensePreservingStretchLandauRadius lam)`, and its image covers the schlicht
disk centered at `0` of radius `sensePreservingStretchLandauSchlichtRadius lam`. -/
theorem sensePreserving_stretch_landau {lam : ℝ} {f h g : ℂ → ℂ}
    (hf : IsSensePreservingOn f (ball 0 1)) (hf0 : f 0 = 0)
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hh'0 : deriv h 0 = 1) (hg'0 : deriv g 0 = 0)
    (hlam : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ lam) :
    1 ≤ lam ∧ let r₄ := sensePreservingStretchLandauRadius lam
      let σ₄ := sensePreservingStretchLandauSchlichtRadius lam
      0 < σ₄ ∧ Set.InjOn f (ball 0 r₄) ∧ ball (0 : ℂ) σ₄ ⊆ f '' ball 0 r₄ ∧
        IsSchlichtDisk f 0 σ₄ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hnorm_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖ := fun z hz ↦ by
    have hev : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) hfg
    have hsp := hf z hz
    rw [hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
      planarWirtingerDerivBar_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
      norm_conj] at hsp
    exact hsp
  have hmin_eq : ∀ z ∈ ball (0 : ℂ) 1,
      minDirectionalStretch f z = ‖deriv h z‖ - ‖deriv g z‖ := fun z hz ↦ by
    have hev : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) hfg
    rw [minDirectionalStretch_apply, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
      planarWirtingerDerivBar_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
      norm_conj, abs_of_pos (sub_pos.mpr (hnorm_lt z hz))]
  have hlam1 : 1 ≤ lam := by
    have h0' := hlam 0 h0
    rwa [hmin_eq 0 h0, hh'0, hg'0, norm_one, norm_zero, sub_zero] at h0'
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam1
  have hh_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0 := fun z hz h0' ↦ by
    have := hnorm_lt z hz; rw [h0', norm_zero] at this; linarith [norm_nonneg (deriv g z)]
  let ω : ℂ → ℂ := fun z ↦ deriv g z / deriv h z
  have hω_diff : DifferentiableOn ℂ ω (ball 0 1) :=
    (hg.differentiableOn.deriv isOpen_ball).div (hh.differentiableOn.deriv isOpen_ball) hh_ne
  have hω_maps : MapsTo ω (ball 0 1) (closedBall 0 1) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    simpa [ω, norm_div] using (div_le_one (norm_pos_iff.mpr (hh_ne z hz))).mpr (hnorm_lt z hz).le
  have hω_schwarz : ∀ z ∈ ball (0 : ℂ) 1, ‖ω z‖ ≤ ‖z‖ := fun z hz ↦
    norm_le_norm_of_mapsTo_ball hω_diff hω_maps (by simp [ω, hg'0]) (mem_ball_zero_iff.mp hz)
  have hh_bound : ∀ z ∈ ball (0 : ℂ) (3 / 5), ‖deriv h z‖ < 5 * lam / 2 := fun z hz ↦ by
    have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
    have hpos : 0 < ‖deriv h z‖ := norm_pos_iff.mpr (hh_ne z hz1)
    have hω_z : ‖deriv g z‖ ≤ ‖z‖ * ‖deriv h z‖ := by
      have h1 := hω_schwarz z hz1; rwa [norm_div, div_le_iff₀ hpos] at h1
    have hmin_z : ‖deriv h z‖ - ‖deriv g z‖ ≤ lam := hmin_eq z hz1 ▸ hlam z hz1
    have hz_lt : ‖z‖ < 3 / 5 := mem_ball_zero_iff.mp hz
    have hmul : (2 / 5 : ℝ) * ‖deriv h z‖ < (1 - ‖z‖) * ‖deriv h z‖ :=
      mul_lt_mul_of_pos_right (by linarith) hpos
    linarith
  obtain ⟨L, hL_diff, hL0, hH_exp, hL_re⟩ := exists_log_deriv_prim hlam1 hh hh'0 hh_ne hh_bound
  set C : ℝ := Real.log (5 * lam / 2)
  have hC_pos : 0 < C := Real.log_pos (by linarith)
  have hC_ub : C ≤ 0.9197 * lam := by
    have hpos_q : 0 < 5 * lam / (2 * Real.exp 1) := by positivity
    have hsplit : 5 * lam / 2 = Real.exp 1 * (5 * lam / (2 * Real.exp 1)) := by
      field_simp [(Real.exp_pos 1).ne']
    have hlog_eq : C = 1 + Real.log (5 * lam / (2 * Real.exp 1)) := by
      dsimp [C]; rw [hsplit, Real.log_mul (Real.exp_pos 1).ne' hpos_q.ne', Real.log_exp]
    have hle1 : C ≤ 5 * lam / (2 * Real.exp 1) := by
      linarith [Real.log_le_sub_one_of_pos hpos_q]
    have hle2 : 5 * lam / (2 * Real.exp 1) ≤ (5 / (2 * 2.7182818283)) * lam := by
      rw [show (5 / (2 * 2.7182818283)) * lam = 5 * lam / (2 * 2.7182818283) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by linarith [Real.exp_one_gt_d9])
    exact (hle1.trans hle2).trans (mul_le_mul_of_nonneg_right (by norm_num) hlam0.le)
  let F : ℂ → ℂ := fun w ↦ 1 - L w / (C : ℂ)
  have hF_norm : IsNormalizedCaratheodory F := by
    rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
    refine ⟨⟨(differentiableOn_const 1).sub (hL_diff.div_const (C : ℂ)), fun w hw ↦ ?_⟩, ?_⟩
    · simp only [F, sub_re, one_re, div_ofReal_re]
      rw [sub_nonneg, div_le_one hC_pos]; exact (hL_re w hw).le
    · simp [F, hL0]
  obtain ⟨_, _, hψ_norm, hF_eq⟩ := hF_norm.cayleySchwarzMap_spec
  let ψ := cayleySchwarzMap F
  set r₄ := sensePreservingStretchLandauRadius lam
  set σ₄ := sensePreservingStretchLandauSchlichtRadius lam
  obtain ⟨hr₄_pos, hr₄_ub, hrw_ub, hσ₄_pos, hσ₄_ub⟩ := radius_and_schlicht_bounds hlam1
  have hr₄_le_const : r₄ ≤ 0.2072 := hr₄_ub.trans (div_le_self (by norm_num) hlam1)
  have hrw_le_const : (5 / 3 : ℝ) * r₄ ≤ 0.3452 := hrw_ub.trans (div_le_self (by norm_num) hlam1)
  have hr₄_lt1 : r₄ < 1 := hr₄_le_const.trans_lt (by norm_num)
  have hL_bounds : ∀ z ∈ closedBall (0 : ℂ) r₄,
      let t := ‖z‖ / r₄
      let w := ((5 / 3 : ℝ) : ℂ) * z
      w ∈ ball (0 : ℂ) 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ ‖L w‖ ≤ 0.970 * t ∧ |(L w).im| ≤ 0.721 * t := by
    intro z hz t w
    have ht0 : 0 ≤ t := div_nonneg (norm_nonneg z) hr₄_pos.le
    have ht1 : t ≤ 1 := (div_le_one hr₄_pos).mpr (mem_closedBall_zero_iff.mp hz)
    have hw_norm : ‖w‖ = t * ((5 / 3 : ℝ) * r₄) := by
      dsimp [w, t]; rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 3)]
      have hr₄_ne : r₄ ≠ 0 := hr₄_pos.ne'
      field_simp [hr₄_ne]
    have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr
      (by rw [hw_norm]; nlinarith)
    have hL_eq : L w = (C : ℂ) * (1 - (1 + ψ w) / (1 - ψ w)) := by
      have hFw := hF_eq w hw_ball
      have hCc : (C : ℂ) ≠ 0 := ofReal_ne_zero.mpr hC_pos.ne'
      calc L w = (C : ℂ) * (1 - F w) := by dsimp [F]; field_simp [hCc]; ring
        _ = (C : ℂ) * (1 - (1 + ψ w) / (1 - ψ w)) := by rw [hFw]
    set r := t * ((5 / 3 : ℝ) * r₄)
    have hr0 : 0 ≤ r := by positivity
    have hr_le : r ≤ 0.3452 := by dsimp [r]; nlinarith
    have hr1 : r < 1 := hr_le.trans_lt (by norm_num)
    have hψ_le : ‖ψ w‖ ≤ r := (hψ_norm w hw_ball).trans hw_norm.le
    have hCr_ub : C * r ≤ (0.9197 * 0.3452) * t := by
      calc C * r = t * (C * ((5 / 3 : ℝ) * r₄)) := by dsimp [r]; ring
        _ ≤ t * ((0.9197 * lam) * (0.3452 / lam)) := by gcongr
        _ = (0.9197 * 0.3452) * t := by field_simp [hlam0.ne']
    have hL_norm_ub : ‖L w‖ ≤ 0.970 * t := by
      rw [hL_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC_pos.le]
      calc C * ‖1 - (1 + ψ w) / (1 - ψ w)‖ ≤ C * (2 * r / (1 - r)) :=
            mul_le_mul_of_nonneg_left (cayley_diff_norm_le hr0 hr1 hψ_le) hC_pos.le
        _ = 2 * (C * r) / (1 - r) := by ring
        _ ≤ 2 * ((0.9197 * 0.3452) * t) / (1 - 0.3452) :=
            div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
        _ ≤ 0.970 * t := by
            rw [show 2 * ((0.9197 * 0.3452) * t) / (1 - 0.3452) =
              (2 * (0.9197 * 0.3452) / (1 - 0.3452)) * t by ring]
            gcongr; norm_num
    have hL_im_ub : |(L w).im| ≤ 0.721 * t := by
      have him_mul : (L w).im = C * (1 - (1 + ψ w) / (1 - ψ w)).im := by
        rw [hL_eq, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      rw [him_mul, abs_mul, abs_of_pos hC_pos]
      calc C * |(1 - (1 + ψ w) / (1 - ψ w)).im| ≤ C * (2 * r / (1 - r ^ 2)) :=
            mul_le_mul_of_nonneg_left (abs_im_cayley_diff_le hr0 hr1 hψ_le) hC_pos.le
        _ = 2 * (C * r) / (1 - r ^ 2) := by ring
        _ ≤ 2 * ((0.9197 * 0.3452) * t) / (1 - 0.3452 ^ 2) :=
            div_le_div₀ (by positivity) (by linarith) (by norm_num) (by nlinarith)
        _ ≤ 0.721 * t := by
            rw [show 2 * ((0.9197 * 0.3452) * t) / (1 - 0.3452 ^ 2) =
              (2 * (0.9197 * 0.3452) / (1 - 0.3452 ^ 2)) * t by ring]
            gcongr; norm_num
    exact ⟨hw_ball, ht0, ht1, hL_norm_ub, hL_im_ub⟩
  let h₁ : ℂ → ℂ := fun z ↦ h z - h 0
  let g₁ : ℂ → ℂ := fun z ↦ g z - g 0
  have hh₁_an : AnalyticOnNhd ℂ h₁ (ball 0 1) := hh.sub analyticOnNhd_const
  have hg₁_an : AnalyticOnNhd ℂ g₁ (ball 0 1) := hg.sub analyticOnNhd_const
  have hh₁0 : h₁ 0 = 0 := sub_self _
  have hg₁0 : g₁ 0 = 0 := sub_self _
  have hfg₁ : ∀ z ∈ ball (0 : ℂ) 1, h₁ z + conj (g₁ z) = f z := fun z hz ↦ by
    have h0_sum : h 0 + conj (g 0) = 0 := by rw [← hfg 0 h0, hf0]
    dsimp [h₁, g₁]; rw [map_sub, hfg z hz]; linear_combination -h0_sum
  have h_hol : ∀ μ : ℂ, ‖μ‖ = 1 →
      Set.InjOn (fun z ↦ h₁ z + μ * g₁ z) (ball 0 r₄) ∧
        ball (0 : ℂ) σ₄ ⊆ (fun z ↦ h₁ z + μ * g₁ z) '' ball 0 r₄ := by
    intro μ hμ
    let Fμ : ℂ → ℂ := fun z ↦ h₁ z + μ * g₁ z
    have hFμ_diff : DifferentiableOn ℂ Fμ (ball 0 1) :=
      hh₁_an.differentiableOn.add (hg₁_an.differentiableOn.const_mul μ)
    have hFμ0 : Fμ 0 = 0 := by simp [Fμ, hh₁0, hg₁0]
    have hFμ_deriv : ∀ z ∈ ball (0 : ℂ) 1, deriv Fμ z = deriv h z + μ * deriv g z :=
      fun z hz ↦ by
        have hd1 := ((hh z hz).differentiableAt.hasDerivAt.sub_const (h 0))
        have hd2 := ((hg z hz).differentiableAt.hasDerivAt.sub_const (g 0)).const_mul μ
        exact (hd1.fun_add hd2).deriv
    have hre_lb : ∀ z ∈ closedBall (0 : ℂ) r₄,
        let t := ‖z‖ / r₄
        (1 - 0.970 * t + 0.970 ^ 2 / 2 * t ^ 2 - 0.970 ^ 3 / 6 * t ^ 3) *
          (1 - 0.2072 * t - 0.721 ^ 2 / 2 * t ^ 2) ≤ (deriv Fμ z).re := by
      intro z hz t
      have hz1 : z ∈ ball (0 : ℂ) 1 := (closedBall_subset_ball hr₄_lt1) hz
      obtain ⟨hw_ball, ht0, ht1, hL_norm_ub, hL_im_ub⟩ := hL_bounds z hz
      set w := ((5 / 3 : ℝ) : ℂ) * z
      have hdh_exp : deriv h z = Complex.exp (L w) := by
        rw [← show ((3 / 5 : ℝ) : ℂ) * w = z by dsimp [w]; push_cast; ring]
        exact hH_exp w hw_ball
      have hdg_exp : deriv g z = ω z * Complex.exp (L w) := by
        dsimp [ω]; rw [← hdh_exp, div_mul_cancel₀ _ (hh_ne z hz1)]
      have hFμ_exp : deriv Fμ z = Complex.exp (L w) + Complex.exp (L w) * (μ * ω z) := by
        rw [hFμ_deriv z hz1, hdh_exp, hdg_exp]; ring
      have hre_split : Real.exp (L w).re * (Real.cos (L w).im - ‖ω z‖) ≤ (deriv Fμ z).re := by
        rw [hFμ_exp, add_re, Complex.exp_re]
        have h1 := Complex.re_le_norm (-(Complex.exp (L w) * (μ * ω z)))
        rw [neg_re, norm_neg, norm_mul, norm_mul, Complex.norm_exp, hμ, one_mul] at h1
        linarith
      have hexp_lb : 1 - 0.970 * t + 0.970 ^ 2 / 2 * t ^ 2 - 0.970 ^ 3 / 6 * t ^ 3 ≤
          Real.exp (L w).re := by
        by_cases hre_neg : (L w).re ≤ 0
        · have hle : -(L w).re ≤ 0.970 * t := by
            have h1 := Complex.re_le_norm (-L w); rw [neg_re, norm_neg] at h1
            exact h1.trans hL_norm_ub
          have h1 := cubic_le_exp_neg (neg_nonneg.mpr hre_neg)
          rw [neg_neg] at h1
          have h2 := cubic_antitone hle
          dsimp only at h2
          linarith
        · have h1 : (1 : ℝ) ≤ Real.exp (L w).re := Real.one_le_exp (lt_of_not_ge hre_neg).le
          have h2 := cubic_antitone (show (0 : ℝ) ≤ 0.970 * t by positivity)
          dsimp only at h2
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
            sub_zero, add_zero] at h2
          linarith
      have hcos_lb : 1 - 0.2072 * t - 0.721 ^ 2 / 2 * t ^ 2 ≤ Real.cos (L w).im - ‖ω z‖ := by
        have hcos := Real.one_sub_sq_div_two_le_cos (x := (L w).im)
        have him_sq : (L w).im ^ 2 ≤ (0.721 * t) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (L w).im]) hL_im_ub
        have hω_ub : ‖ω z‖ ≤ 0.2072 * t := by
          have h1 := hω_schwarz z hz1
          have hzn : ‖z‖ = r₄ * t := by
            dsimp [t]; rw [mul_div_cancel₀ _ hr₄_pos.ne']
          rw [hzn] at h1
          exact h1.trans (by nlinarith)
        linarith
      have hcub_nn : 0 ≤ 1 - 0.970 * t + 0.970 ^ 2 / 2 * t ^ 2 - 0.970 ^ 3 / 6 * t ^ 3 := by
        have h1 := cubic_antitone (show 0.970 * t ≤ 0.970 by nlinarith)
        dsimp only at h1; norm_num at h1; linarith
      have hcos_nn : 0 ≤ 1 - 0.2072 * t - 0.721 ^ 2 / 2 * t ^ 2 := by nlinarith
      exact (mul_le_mul hexp_lb hcos_lb hcos_nn (Real.exp_pos _).le).trans hre_split
    have hre_pos : ∀ z ∈ ball (0 : ℂ) r₄, 0 < (deriv Fμ z).re := fun z hz ↦ by
      have hz_cb : z ∈ closedBall (0 : ℂ) r₄ := ball_subset_closedBall hz
      have hlb := hre_lb z hz_cb
      have ht0 : 0 ≤ ‖z‖ / r₄ := div_nonneg (norm_nonneg z) hr₄_pos.le
      have ht1 : ‖z‖ / r₄ ≤ 1 := (div_le_one hr₄_pos).mpr (mem_closedBall_zero_iff.mp hz_cb)
      have hcub_pos : 0 < 1 - 0.970 * (‖z‖ / r₄) + 0.970 ^ 2 / 2 * (‖z‖ / r₄) ^ 2 -
          0.970 ^ 3 / 6 * (‖z‖ / r₄) ^ 3 := by
        have h1 := cubic_antitone (show 0.970 * (‖z‖ / r₄) ≤ 0.970 by nlinarith)
        dsimp only at h1; norm_num at h1; linarith
      have hcos_pos : 0 < 1 - 0.2072 * (‖z‖ / r₄) - 0.721 ^ 2 / 2 * (‖z‖ / r₄) ^ 2 := by
        nlinarith
      exact (mul_pos hcub_pos hcos_pos).trans_le hlb
    have hinj_Fμ : Set.InjOn Fμ (ball 0 r₄) :=
      (convex_ball (0 : ℂ) r₄).injOn_of_re_mul_deriv_pos (1 : ℂ) fun z hz ↦ by
        simpa using hre_pos z hz
    have hsphere : ∀ z' ∈ sphere (0 : ℂ) r₄, σ₄ ≤ ‖Fμ z' - Fμ 0‖ := fun z' hz' ↦ by
      have hz'_norm : ‖z'‖ = r₄ := mem_sphere_zero_iff_norm.mp hz'
      have hz'_ne : z' ≠ 0 := norm_pos_iff.mp (hz'_norm.symm ▸ hr₄_pos)
      have h_seg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z' ∈ closedBall (0 : ℂ) r₄ := fun t ht ↦ by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1, hz'_norm]; nlinarith [ht.1, ht.2]
      let G : ℝ → ℝ := fun t ↦ r₄ * (z'⁻¹ * Fμ ((t : ℂ) * z')).re
      have hG_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt G (r₄ * (deriv Fμ ((t : ℂ) * z')).re) t := fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z') z' t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z'
        have h2 : HasDerivAt Fμ (deriv Fμ ((t : ℂ) * z')) ((t : ℂ) * z') :=
          (hFμ_diff.differentiableAt
            (isOpen_ball.mem_nhds (closedBall_subset_ball hr₄_lt1 (h_seg t ht)))).hasDerivAt
        have h3 : HasDerivAt (fun s : ℝ ↦ z'⁻¹ * Fμ ((s : ℂ) * z'))
            (deriv Fμ ((t : ℂ) * z')) t := by
          simpa [inv_mul_cancel_left₀ hz'_ne] using (h2.scomp t h1).const_mul z'⁻¹
        simpa [G] using (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h3).const_mul r₄
      have hG'_cont : ContinuousOn (fun t : ℝ ↦ r₄ * (deriv Fμ ((t : ℂ) * z')).re) (uIcc 0 1) :=
        continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
          ((hFμ_diff.deriv isOpen_ball).continuousOn.comp
            (Complex.continuous_ofReal.mul continuous_const).continuousOn fun t ht ↦ by
              rw [uIcc_of_le zero_le_one] at ht
              exact closedBall_subset_ball hr₄_lt1 (h_seg t ht)))
      have hG_int := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
        hG'_cont.intervalIntegrable
      have hp_int : IntervalIntegrable (fun t : ℝ ↦
          r₄ * ((1 - 0.970 * t + 0.970 ^ 2 / 2 * t ^ 2 - 0.970 ^ 3 / 6 * t ^ 3) *
            (1 - 0.2072 * t - 0.721 ^ 2 / 2 * t ^ 2))) volume 0 1 :=
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable
      have hmono_int := intervalIntegral.integral_mono_on zero_le_one hp_int
        hG'_cont.intervalIntegrable fun t ht ↦ by
          have ht_n : ‖(t : ℂ) * z'‖ / r₄ = t := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hz'_norm,
              mul_div_cancel_right₀ _ hr₄_pos.ne']
          have h1 := hre_lb ((t : ℂ) * z') (h_seg t ht)
          rw [ht_n] at h1
          exact mul_le_mul_of_nonneg_left h1 hr₄_pos.le
      have hG0 : G 0 = 0 := by simp [G, hFμ0]
      have hG1_le : G 1 ≤ ‖Fμ z'‖ := by
        dsimp [G]; rw [one_mul]
        exact (le_div_iff₀' hr₄_pos).mp (by
          simpa [norm_mul, norm_inv, hz'_norm, div_eq_inv_mul] using
            Complex.re_le_norm (z'⁻¹ * Fμ z'))
      have hpoly_lb : r₄ * 0.53764 ≤
          ∫ t in (0 : ℝ)..1, r₄ * ((1 - 0.970 * t + 0.970 ^ 2 / 2 * t ^ 2 -
            0.970 ^ 3 / 6 * t ^ 3) * (1 - 0.2072 * t - 0.721 ^ 2 / 2 * t ^ 2)) := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left poly_product_integral_ge hr₄_pos.le
      rw [hFμ0, sub_zero]; linarith
    refine ⟨hinj_Fμ, ?_⟩
    simpa [hFμ0] using ball_subset_image_ball_of_continuousOn_of_injOn hr₄_pos
      (hFμ_diff.continuousOn.mono (closedBall_subset_ball hr₄_lt1)) hinj_Fμ hsphere
  have h_harm := (injOn_and_ball_subset_image_add_conj_iff hr₄_pos hr₄_lt1.le hσ₄_pos
    hh₁_an.differentiableOn hg₁_an.differentiableOn hh₁0 hg₁0).mp h_hol 1 norm_one
  have heq_f : EqOn (fun z ↦ h₁ z + (1 : ℂ) * conj (g₁ z)) f (ball 0 1) := fun z hz ↦ by
    simp [hfg₁ z hz]
  have hinj_f : Set.InjOn f (ball 0 r₄) :=
    h_harm.1.congr (heq_f.mono (ball_subset_ball hr₄_lt1.le))
  have hcov_f : ball (0 : ℂ) σ₄ ⊆ f '' ball 0 r₄ := by
    rw [← image_congr (heq_f.mono (ball_subset_ball hr₄_lt1.le))]; exact h_harm.2
  have hharm_f : HarmonicOnNhd f (ball 0 1) := fun z hz ↦
    (harmonicAt_congr_nhds (eventually_of_mem (isOpen_ball.mem_nhds hz)
      fun w hw ↦ (hfg w hw).symm)).mp (harmonicOnNhd_add_conj_of_analyticOnNhd hh hg z hz)
  have hschlicht : IsSchlichtDisk f 0 σ₄ := by
    obtain ⟨hΩ_sub, hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩ :=
      exists_open_connected_preimage_ball_of_continuousOn_of_injOn isOpen_ball
        (hharm_f.continuousOn.mono (ball_subset_ball hr₄_lt1.le)) hinj_f hσ₄_pos hcov_f
    exact isSchlichtDisk_iff.mpr
      ⟨hσ₄_pos, _, hΩ_sub.trans (ball_subset_ball hr₄_lt1.le), hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩
  exact ⟨hlam1, hσ₄_pos, hinj_f, hcov_f, hschlicht⟩

/-- Joint non-vacuity witnesses for `sensePreserving_stretch_landau`: both the identity map
(with `lam = 1`, `h = id`, `g = 0`) and the non-identity harmonic map `z ↦ z + conj (z ^ 2 / 4)`
(with `lam = 2`, `h = id`, `g z = z ^ 2 / 4`) satisfy all hypotheses simultaneously. -/
theorem exists_sensePreserving_stretch_landau_witness :
    (let f₁ : ℂ → ℂ := id
     let h₁ : ℂ → ℂ := id
     let g₁ : ℂ → ℂ := fun _ ↦ 0
     IsSensePreservingOn f₁ (ball 0 1) ∧ f₁ 0 = 0 ∧
       AnalyticOnNhd ℂ h₁ (ball 0 1) ∧ AnalyticOnNhd ℂ g₁ (ball 0 1) ∧
       (∀ z ∈ ball (0 : ℂ) 1, f₁ z = h₁ z + conj (g₁ z)) ∧
       deriv h₁ 0 = 1 ∧ deriv g₁ 0 = 0 ∧
       ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f₁ z ≤ 1) ∧
    (let f₂ : ℂ → ℂ := fun z ↦ z + conj (z ^ 2 / 4)
     let h₂ : ℂ → ℂ := id
     let g₂ : ℂ → ℂ := fun z ↦ z ^ 2 / 4
     f₂ ≠ id ∧ IsSensePreservingOn f₂ (ball 0 1) ∧ f₂ 0 = 0 ∧
       AnalyticOnNhd ℂ h₂ (ball 0 1) ∧ AnalyticOnNhd ℂ g₂ (ball 0 1) ∧
       (∀ z ∈ ball (0 : ℂ) 1, f₂ z = h₂ z + conj (g₂ z)) ∧
       deriv h₂ 0 = 1 ∧ deriv g₂ 0 = 0 ∧
       ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f₂ z ≤ 2) := by
  refine ⟨⟨isSensePreservingOn_id _, rfl, analyticOnNhd_id, analyticOnNhd_const,
    fun z _ ↦ by simp, by simp, by simp, fun z _ ↦ by simp [minDirectionalStretch_apply]⟩, ?_⟩
  let f₂ : ℂ → ℂ := fun z ↦ z + conj (z ^ 2 / 4)
  let h₂ : ℂ → ℂ := id
  let g₂ : ℂ → ℂ := fun z ↦ z ^ 2 / 4
  have hg₂_an : AnalyticOnNhd ℂ g₂ (ball 0 1) := (analyticOnNhd_id.pow 2).div_const
  have hg₂_deriv : ∀ z : ℂ, deriv g₂ z = z / 2 := fun z ↦
    (((hasDerivAt_pow 2 z).div_const (4 : ℂ)).congr_deriv (by ring)).deriv
  have hf₂_ne : f₂ ≠ id := by
    intro heq
    have hval := congrFun heq ((1 / 2 : ℝ) : ℂ)
    dsimp [f₂] at hval; norm_num at hval
  have hdiff_h : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ h₂ z := fun _ _ ↦ differentiableAt_id
  have hdiff_g : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ g₂ z := fun z hz ↦
    (hg₂_an z hz).differentiableAt
  have hsp : IsSensePreservingOn f₂ (ball 0 1) := by
    rw [show f₂ = fun z ↦ h₂ z + conj (g₂ z) from rfl,
      isSensePreservingOn_add_conj_iff hdiff_h hdiff_g]
    intro z hz
    rw [deriv_id, hg₂_deriv z, norm_one, norm_div, Complex.norm_ofNat]
    linarith [mem_ball_zero_iff.mp hz]
  have hmin : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f₂ z ≤ 2 := fun z hz ↦ by
    rw [show f₂ = fun w ↦ h₂ w + conj (g₂ w) from rfl,
      minDirectionalStretch_add_conj (hdiff_h z hz) (hdiff_g z hz),
      deriv_id, hg₂_deriv z, norm_one, norm_div, Complex.norm_ofNat]
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [abs_of_nonneg (by linarith)]
    linarith
  exact ⟨hf₂_ne, hsp, by dsimp [f₂]; simp, analyticOnNhd_id, hg₂_an, fun _ _ ↦ rfl,
    by simp, by rw [hg₂_deriv 0, zero_div], hmin⟩

end Theorem4

end Papers.arxiv_2404_07666
