module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergő Nemes, "Asymptotic expansions for the
   generalised trigonometric integral and its zeros", arXiv:2412.19174,
   https://arxiv.org/abs/2412.19174, DOI: https://doi.org/10.1016/j.jmaa.2025.129463. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Contour.SemicircularResidue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Right Half-Plane D-Contour Stieltjes Representation and Asymptotic Remainder Bounds

This module formalizes the shared complex-analytic D-contour Stieltjes integral representation,
finite geometric-series truncation, sector remainder bounds, and positive-real enveloping bounds
used in Sections 3 and 4 (`paper.tex:416-469, 551-563`) of Gergő Nemes, *Asymptotic expansions
for the generalised trigonometric integral and its zeros*, `arXiv:2412.19174`.

## Main declarations

- `one_div_one_add_sq_eq_sum_add`: finite geometric-series expansion of `(1 + u ^ 2)⁻¹`.
- `sector_lower_pos`, `sector_lower_le_norm_one_add_sq`, `norm_one_add_div_sq_ge`: elementary
  lower bound on `‖1 + u ^ 2‖` in the open right half-plane `|arg u| < π / 2`.
- `rightHalfPlane_stieltjes_integral`: right half-plane Stieltjes integral representation derived
  via `TauCeti.Contour.leftSemicircular_contour_residue_theorem_div`.
- `rightHalfPlane_stieltjes_trunc`: `N`-term truncated asymptotic expansion with explicit remainder.
- `norm_stieltjes_remainder_le`: sector upper bound on the Stieltjes remainder when
  `s ↦ (H (i * s)).re` does not change sign on `(0, ∞)`.
- `stieltjes_remainder_ofReal`, `stieltjes_remainder_im_eq_zero`,
  `stieltjes_remainder_enveloping_pos`, `stieltjes_remainder_enveloping_neg`,
  `abs_stieltjes_remainder_re_lt_and_mul_pos`: reality and strict enveloping bounds for `x > 0`.

## Source correspondence

- `paper.tex:269`: `one_div_one_add_sq_eq_sum_add`.
- `paper.tex:416-440, 551-555`: `rightHalfPlane_stieltjes_integral`.
- `paper.tex:441-449, 555-563`: `rightHalfPlane_stieltjes_trunc`.
- `paper.tex:451-466`: `sector_lower_pos`, `sector_lower_le_norm_one_add_sq`,
  `norm_stieltjes_remainder_le`.
- `paper.tex:468`: `stieltjes_remainder_enveloping_pos`, `stieltjes_remainder_enveloping_neg`,
  `abs_stieltjes_remainder_re_lt_and_mul_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_19174

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators Interval Real

/-! ### 1. Finite geometric identity and right half-plane denominator lower bound -/

section SectorAndGeom

/-- Finite geometric-series expansion of `(1 + u ^ 2)⁻¹` with explicit remainder
(`paper.tex:269`). -/
theorem one_div_one_add_sq_eq_sum_add {u : ℂ} (hu : 1 + u ^ 2 ≠ 0) (N : ℕ) :
    (1 + u ^ 2)⁻¹ =
      (∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * u ^ (2 * n)) +
        (-1 : ℂ) ^ N * u ^ (2 * N) / (1 + u ^ 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    rw [show 2 * (N + 1) = 2 * N + 2 by ring, pow_add, pow_add]
    field_simp
    ring

/-- The sector lower-bound factor `1` for `|arg u| ≤ π / 4` and `|sin (2 * arg u)|` for
`π / 4 < |arg u| < π / 2` is strictly positive whenever `|arg u| < π / 2`. -/
theorem sector_lower_pos {u : ℂ} (harg : |u.arg| < Real.pi / 2) :
    0 < if |u.arg| ≤ Real.pi / 4 then (1 : ℝ) else |Real.sin (2 * u.arg)| := by
  split_ifs with hle
  · exact zero_lt_one
  · rw [abs_pos]
    have hgt : Real.pi / 4 < |u.arg| := lt_of_not_ge hle
    have hsin : 0 < Real.sin (2 * |u.arg|) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith)
    rcases le_or_gt 0 u.arg with h0 | h0
    · rw [abs_of_nonneg h0] at hsin; exact hsin.ne'
    · rw [abs_of_neg h0] at hsin
      rw [show 2 * u.arg = -(2 * -u.arg) by ring, Real.sin_neg]
      exact neg_ne_zero.mpr hsin.ne'

/-- Elementary complex denominator lower bound (`paper.tex:453`):
`(if |u.arg| ≤ π / 4 then 1 else |Real.sin (2 * u.arg)|) ≤ ‖1 + u ^ 2‖` for every `u : ℂ`. -/
theorem sector_lower_le_norm_one_add_sq (u : ℂ) :
    (if |u.arg| ≤ Real.pi / 4 then (1 : ℝ) else |Real.sin (2 * u.arg)|) ≤ ‖1 + u ^ 2‖ := by
  set r : ℝ := ‖u‖
  set θ : ℝ := u.arg
  have hu : u = (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
    simp [r, θ]
  have hsq :
      u ^ 2 = (r ^ 2 : ℝ) * ((Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I) := by
    rw [hu, mul_pow, ← Complex.ofReal_pow]
    have hcs : (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ 2 : ℂ) =
        (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I := by
      rw [Real.cos_two_mul', Real.sin_two_mul]
      apply Complex.ext
      · simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      · simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
    rw [hcs]
  have hnorm_sq : ‖1 + u ^ 2‖ ^ 2 = 1 + 2 * r ^ 2 * Real.cos (2 * θ) + r ^ 4 := by
    have hre : (1 + u ^ 2).re = 1 + r ^ 2 * Real.cos (2 * θ) := by
      rw [hsq]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him : (1 + u ^ 2).im = r ^ 2 * Real.sin (2 * θ) := by
      rw [hsq]
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have htrig := Real.cos_sq_add_sin_sq (2 * θ)
    calc
      (1 + r ^ 2 * Real.cos (2 * θ)) * (1 + r ^ 2 * Real.cos (2 * θ)) +
          r ^ 2 * Real.sin (2 * θ) * (r ^ 2 * Real.sin (2 * θ))
        = 1 + 2 * r ^ 2 * Real.cos (2 * θ) +
            r ^ 4 * (Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2) := by ring
      _ = 1 + 2 * r ^ 2 * Real.cos (2 * θ) + r ^ 4 := by rw [htrig, mul_one]
  split_ifs with hle
  · have hmem : 2 * θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      obtain ⟨h1, h2⟩ := abs_le.mp hle; exact ⟨by linarith, by linarith⟩
    have hcos : 0 ≤ Real.cos (2 * θ) := Real.cos_nonneg_of_mem_Icc hmem
    have hsq_le : (1 : ℝ) ^ 2 ≤ ‖1 + u ^ 2‖ ^ 2 := by
      rw [hnorm_sq, one_pow]; nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
    exact le_of_sq_le_sq hsq_le (norm_nonneg _)
  · have hsq_le : |Real.sin (2 * θ)| ^ 2 ≤ ‖1 + u ^ 2‖ ^ 2 := by
      rw [sq_abs, hnorm_sq]
      have htrig := Real.cos_sq_add_sin_sq (2 * θ)
      nlinarith [sq_nonneg (r ^ 2 + Real.cos (2 * θ))]
    exact le_of_sq_le_sq hsq_le (norm_nonneg _)

/-- In the open right half-plane `|arg u| < π / 2`, `1 + u ^ 2 ≠ 0`. -/
theorem one_add_sq_ne_zero_of_abs_arg_lt {u : ℂ} (harg : |u.arg| < Real.pi / 2) :
    1 + u ^ 2 ≠ 0 := by
  intro h0
  have hpos := sector_lower_pos harg
  have hle := sector_lower_le_norm_one_add_sq u
  rw [h0, norm_zero] at hle
  linarith

/-- Lower bound on `‖1 + (s / z) ^ 2‖` for `0 < z.re` and `0 ≤ s`. -/
theorem norm_one_add_div_sq_ge {z : ℂ} (hz : 0 < z.re) {s : ℝ} (hs : 0 ≤ s) :
    (if |z.arg| ≤ Real.pi / 4 then (1 : ℝ) else |Real.sin (2 * z.arg)|) ≤
      ‖1 + ((s : ℂ) / z) ^ 2‖ := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp only [Complex.ofReal_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, norm_one]
    split_ifs
    · exact le_rfl
    · exact Real.abs_sin_le_one _
  · have hz_arg : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
    have hlt_pi : z.arg ≠ Real.pi := by
      intro hpi; rw [hpi, abs_of_pos Real.pi_pos] at hz_arg; linarith [Real.pi_pos]
    have hu_arg : ((s : ℂ) / z).arg = -z.arg := by
      rw [div_eq_mul_inv, Complex.arg_real_mul _ hs_pos, Complex.arg_inv,
        ite_eq_right_iff.mpr fun h ↦ absurd h hlt_pi]
    have hle := sector_lower_le_norm_one_add_sq ((s : ℂ) / z)
    simpa [hu_arg, Real.sin_neg, abs_neg] using hle

/-- For `0 < z.re` and `0 ≤ s`, `1 + ((s : ℂ) / z) ^ 2 ≠ 0`. -/
theorem one_add_div_sq_ne_zero {z : ℂ} (hz : 0 < z.re) {s : ℝ} (hs : 0 ≤ s) :
    1 + ((s : ℂ) / z) ^ 2 ≠ 0 := by
  have hpos := sector_lower_pos (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hle := norm_one_add_div_sq_ge hz hs
  intro h0; rw [h0, norm_zero] at hle; linarith

end SectorAndGeom

/-! ### 2. D-contour Stieltjes integral representation on the right half-plane -/

section StieltjesIntegral

private lemma norm_one_add_div_sq_ge_all {z : ℂ} (hz : 0 < z.re) (s : ℝ) :
    (if |z.arg| ≤ Real.pi / 4 then (1 : ℝ) else |Real.sin (2 * z.arg)|) ≤
      ‖1 + ((s : ℂ) / z) ^ 2‖ := by
  rcases le_total 0 s with hs | hs
  · exact norm_one_add_div_sq_ge hz hs
  · have heq : ((s : ℂ) / z) ^ 2 = (((-s : ℝ) : ℂ) / z) ^ 2 := by push_cast; ring
    rw [heq]
    exact norm_one_add_div_sq_ge hz (neg_nonneg.mpr hs)

private lemma integrableOn_re_div_one_add_sq {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioi (0 : ℝ))) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun s : ℝ ↦ ((f s : ℂ) / (1 + ((s : ℂ) / z) ^ 2))) (Set.Ioi (0 : ℝ)) := by
  set c : ℝ := if |z.arg| ≤ Real.pi / 4 then 1 else |Real.sin (2 * z.arg)|
  have hc_pos : 0 < c := sector_lower_pos (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hne_all : ∀ s : ℝ, 1 + ((s : ℂ) / z) ^ 2 ≠ 0 := fun s h0 ↦ by
    have hge := norm_one_add_div_sq_ge_all hz s; rw [h0, norm_zero] at hge; linarith
  have hcont_den : Continuous (fun s : ℝ ↦ (1 + ((s : ℂ) / z) ^ 2)⁻¹) :=
    Continuous.inv₀ (by fun_prop) hne_all
  have hbdd : Integrable (fun s : ℝ ↦ (f s : ℂ) * (1 + ((s : ℂ) / z) ^ 2)⁻¹)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine hf_int.ofReal.mul_bdd (c := c⁻¹) hcont_den.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    rw [norm_inv]
    exact inv_anti₀ hc_pos (norm_one_add_div_sq_ge_all hz s)
  simpa [IntegrableOn, div_eq_mul_inv] using hbdd

private lemma arcPt_re_nonpos {ε R θ : ℝ} (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2)) :
    (((-ε : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re ≤ 0 := by
  have hcos := Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  nlinarith

private lemma arcPt_add_sub_norm_ge {ε R θ : ℝ} (hε : 0 ≤ ε) (hR : 0 ≤ R) {z : ℂ} :
    R - (ε + ‖z‖) ≤
        ‖((-ε : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + z‖ ∧
      R - (ε + ‖z‖) ≤
        ‖((-ε : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z‖ := by
  have harc : ‖(R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = R := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm_ε : ‖((ε : ℝ) : ℂ)‖ = ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg hε]
  constructor
  · have htri := norm_sub_norm_le ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ((ε : ℂ) - z)
    have heq : (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ((ε : ℂ) - z) =
        ((-ε : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + z := by
      push_cast; ring
    have hle : ‖(ε : ℂ) - z‖ ≤ ε + ‖z‖ := (norm_sub_le _ _).trans (by rw [hnorm_ε])
    rw [harc, heq] at htri; linarith
  · have htri := norm_sub_norm_le ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ((ε : ℂ) + z)
    have heq : (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ((ε : ℂ) + z) =
        ((-ε : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z := by
      push_cast; ring
    have hle : ‖(ε : ℂ) + z‖ ≤ ε + ‖z‖ := (norm_add_le _ _).trans (by rw [hnorm_ε])
    rw [harc, heq] at htri; linarith

private lemma continuousOn_seg_add_sub {G : ℂ → ℂ}
    (hG_cont : ContinuousOn G {w : ℂ | w.re ≤ 0}) {z : ℂ} (hz : 0 < z.re)
    {ε R : ℝ} (hε : 0 ≤ ε) (hε_lt : ε < z.re) :
    ContinuousOn
        (fun t : ℝ ↦ G (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I + z) * Complex.I)
        (Set.uIcc (-R) R) ∧
      ContinuousOn
        (fun t : ℝ ↦ G (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I - z) * Complex.I)
        (Set.uIcc (-R) R) := by
  have hre : ∀ t : ℝ, (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I).re ≤ 0 := fun t ↦ by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Left.neg_nonpos_iff]
    exact hε
  have hcG : Continuous (fun t : ℝ ↦ G (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
    hG_cont.comp_continuous (by fun_prop) hre
  have hadd : ∀ t : ℝ, ((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I + z ≠ 0 := fun t h0 ↦ by
    have h1 := congrArg Complex.re h0; simp at h1; linarith
  have hsub : ∀ t : ℝ, ((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I - z ≠ 0 := fun t h0 ↦ by
    have h1 := congrArg Complex.re (sub_eq_zero.mp h0); simp at h1; linarith
  exact ⟨(hcG.div (by fun_prop) hadd |>.mul continuous_const).continuousOn,
    (hcG.div (by fun_prop) hsub |>.mul continuous_const).continuousOn⟩

private lemma continuousOn_arc_add_sub {G : ℂ → ℂ}
    (hG_cont : ContinuousOn G {w : ℂ | w.re ≤ 0}) {z : ℂ}
    {ε R : ℝ} (hε : 0 ≤ ε) (hR : 0 ≤ R) (hR_gt : ε + ‖z‖ < R) :
    ContinuousOn
        (fun θ : ℝ ↦ G (((-ε : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          (((-ε : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + z) *
          ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)))
        (Set.uIcc (Real.pi / 2) (3 * Real.pi / 2)) ∧
      ContinuousOn
        (fun θ : ℝ ↦ G (((-ε : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          (((-ε : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z) *
          ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)))
        (Set.uIcc (Real.pi / 2) (3 * Real.pi / 2)) := by
  rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
  have hcG : ContinuousOn
      (fun θ : ℝ ↦ G (((-ε : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (Set.Icc (Real.pi / 2) (3 * Real.pi / 2)) :=
    hG_cont.comp (by fun_prop : Continuous fun θ : ℝ ↦
      ((-ε : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).continuousOn
      fun θ hθ ↦ arcPt_re_nonpos hε hR hθ
  have hadd : ∀ θ : ℝ, ((-ε : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + z ≠ 0 :=
    fun θ h0 ↦ by
      have hge := (arcPt_add_sub_norm_ge (θ := θ) (z := z) hε hR).1
      rw [h0, norm_zero] at hge; linarith
  have hsub : ∀ θ : ℝ, ((-ε : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z ≠ 0 :=
    fun θ h0 ↦ by
      have hge := (arcPt_add_sub_norm_ge (θ := θ) (z := z) hε hR).2
      rw [h0, norm_zero] at hge; linarith
  exact ⟨(hcG.div (by fun_prop) (fun θ _ ↦ hadd θ)).mul (by fun_prop),
    (hcG.div (by fun_prop) (fun θ _ ↦ hsub θ)).mul (by fun_prop)⟩

private lemma stieltjes_contour_eps {G : ℂ → ℂ}
    (hG_holo : DifferentiableOn ℂ G {w : ℂ | w.re < 0})
    (hG_cont : ContinuousOn G {w : ℂ | w.re ≤ 0})
    {z : ℂ} (hz : 0 < z.re) {ε R : ℝ} (hε : 0 < ε) (hε_lt : ε < z.re)
    (hR_gt : ‖z‖ + ε < R) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (TauCeti.Contour.verticalSegmentIntegral (-ε) R
            (fun w ↦ G w * ((w + z)⁻¹ - (w - z)⁻¹)) +
          TauCeti.Contour.leftSemicircleIntegral (-ε) R
            (fun w ↦ G w * ((w + z)⁻¹ - (w - z)⁻¹))) =
      G (-z) := by
  have hR_pos : 0 < R := by linarith [norm_nonneg z]
  have hU_open : IsOpen {w : ℂ | w.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  have hsub : TauCeti.Contour.closedLeftHalfDisc (-ε) R ⊆ {w : ℂ | w.re < 0} := fun w hw ↦ by
    rw [TauCeti.Contour.mem_closedLeftHalfDisc] at hw
    exact lt_of_le_of_lt hw.1 (neg_lt_zero.mpr hε)
  have hmem_negz : -z ∈ TauCeti.Contour.openLeftHalfDisc (-ε) R := by
    rw [TauCeti.Contour.mem_openLeftHalfDisc]
    refine ⟨by simp; linarith, ?_⟩
    calc
      ‖-z - ((-ε : ℝ) : ℂ)‖ = ‖-z + (ε : ℂ)‖ := by congr 1; push_cast; ring
      _ ≤ ‖-z‖ + ‖(ε : ℂ)‖ := norm_add_le _ _
      _ = ‖z‖ + ε := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hε.le]
      _ < R := hR_gt
  have hdiff_plus :
      DifferentiableOn ℂ (fun w ↦ G w / (w + z)) ({w : ℂ | w.re < 0} \ ({-z} : Finset ℂ)) :=
    fun w hw ↦ ((hG_holo w hw.1).mono Set.sdiff_subset).fun_div
      (differentiableWithinAt_id.add (differentiableWithinAt_const z))
      fun h0 ↦ hw.2 (by simp [eq_neg_of_add_eq_zero_left h0])
  have hG_an : AnalyticAt ℂ G (-z) :=
    hG_holo.analyticAt (hU_open.mem_nhds (by simpa using hz))
  have hmero : ∀ s ∈ ({-z} : Finset ℂ), MeromorphicAt (fun w ↦ G w / (w + z)) s := by
    intro s hs; rw [Finset.mem_singleton.mp hs]
    have heq : (fun w : ℂ ↦ G w / (w + z)) = fun w : ℂ ↦ G w / (w - -z) :=
      funext fun w ↦ by rw [sub_neg_eq_add]
    rw [heq]
    exact hG_an.meromorphicAt.fun_div ((analyticAt_id.fun_sub analyticAt_const).meromorphicAt)
  have hres : TauCeti.Contour.residue (fun w ↦ G w / (w + z)) (-z) = G (-z) := by
    have heq : (fun w : ℂ ↦ G w / (w + z)) = fun w : ℂ ↦ G w / (w - (-z)) ^ (0 + 1) :=
      funext fun w ↦ by rw [sub_neg_eq_add, zero_add, pow_one]
    rw [heq, TauCeti.Contour.residue_div_sub_pow_of_analyticAt hG_an 0]
    simp
  have hth_plus := TauCeti.Contour.leftSemicircular_contour_residue_theorem_div hR_pos hU_open hsub
    (S := {-z}) (fun s hs ↦ by rw [Finset.mem_singleton.mp hs]; exact hmem_negz)
    hdiff_plus hmero
  rw [Finset.sum_singleton, hres] at hth_plus
  have hdiff_minus : DifferentiableOn ℂ (fun w ↦ G w / (w - z)) {w : ℂ | w.re < 0} :=
    fun w hw ↦ (hG_holo w hw).fun_div
      (differentiableWithinAt_id.sub (differentiableWithinAt_const z))
      fun h0 ↦ by have hre : w.re < 0 := hw; rw [sub_eq_zero.mp h0] at hre; linarith
  have hth_minus :=
    TauCeti.Contour.leftSemicircular_contour_integral_eq_zero hR_pos hU_open hsub hdiff_minus
  obtain ⟨hc_sp, hc_sm⟩ := continuousOn_seg_add_sub hG_cont hz hε.le hε_lt
  obtain ⟨hc_ap, hc_am⟩ := continuousOn_arc_add_sub hG_cont hε.le hR_pos.le (by linarith)
  have hsub_seg : TauCeti.Contour.verticalSegmentIntegral (-ε) R
      (fun w ↦ G w * ((w + z)⁻¹ - (w - z)⁻¹)) =
      TauCeti.Contour.verticalSegmentIntegral (-ε) R (fun w ↦ G w / (w + z)) -
        TauCeti.Contour.verticalSegmentIntegral (-ε) R (fun w ↦ G w / (w - z)) := by
    rw [TauCeti.Contour.verticalSegmentIntegral_apply,
      TauCeti.Contour.verticalSegmentIntegral_apply,
      TauCeti.Contour.verticalSegmentIntegral_apply,
      ← intervalIntegral.integral_sub hc_sp.intervalIntegrable hc_sm.intervalIntegrable]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hsub_arc : TauCeti.Contour.leftSemicircleIntegral (-ε) R
      (fun w ↦ G w * ((w + z)⁻¹ - (w - z)⁻¹)) =
      TauCeti.Contour.leftSemicircleIntegral (-ε) R (fun w ↦ G w / (w + z)) -
        TauCeti.Contour.leftSemicircleIntegral (-ε) R (fun w ↦ G w / (w - z)) := by
    rw [TauCeti.Contour.leftSemicircleIntegral_apply,
      TauCeti.Contour.leftSemicircleIntegral_apply,
      TauCeti.Contour.leftSemicircleIntegral_apply,
      ← intervalIntegral.integral_sub hc_ap.intervalIntegrable hc_am.intervalIntegrable]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [hsub_seg, hsub_arc]
  have hcomb :
      (TauCeti.Contour.verticalSegmentIntegral (-ε) R (fun w ↦ G w / (w + z)) -
          TauCeti.Contour.verticalSegmentIntegral (-ε) R (fun w ↦ G w / (w - z))) +
        (TauCeti.Contour.leftSemicircleIntegral (-ε) R (fun w ↦ G w / (w + z)) -
          TauCeti.Contour.leftSemicircleIntegral (-ε) R (fun w ↦ G w / (w - z))) =
      TauCeti.Contour.verticalSegmentIntegral (-ε) R (fun w ↦ G w / (w + z)) +
        TauCeti.Contour.leftSemicircleIntegral (-ε) R (fun w ↦ G w / (w + z)) := by
    linear_combination -hth_minus
  rw [hcomb, hth_plus]

private lemma stieltjes_contour_zero_eps {G : ℂ → ℂ}
    (hG_holo : DifferentiableOn ℂ G {w : ℂ | w.re < 0})
    (hG_cont : ContinuousOn G {w : ℂ | w.re ≤ 0})
    {z : ℂ} (hz : 0 < z.re) {R : ℝ} (hR : ‖z‖ + 1 ≤ R) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (TauCeti.Contour.verticalSegmentIntegral 0 R
            (fun w ↦ G w * ((w + z)⁻¹ - (w - z)⁻¹)) +
          TauCeti.Contour.leftSemicircleIntegral 0 R
            (fun w ↦ G w * ((w + z)⁻¹ - (w - z)⁻¹))) =
      G (-z) := by
  set ε₀ : ℝ := min (z.re / 2) (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hz) (by norm_num)
  let ε : ℕ → ℝ := fun n ↦ ε₀ / ((n : ℝ) + 2)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ div_pos hε₀_pos (by positivity)
  have hε_le_half : ∀ n : ℕ, ε n ≤ 1 / 2 := fun n ↦
    (div_le_div_of_nonneg_left hε₀_pos.le zero_lt_one
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 2)).trans
      (by rw [div_one]; exact min_le_right (z.re / 2) (1 / 2))
  have hε_le_re : ∀ n : ℕ, ε n ≤ z.re / 2 := fun n ↦
    (div_le_div_of_nonneg_left hε₀_pos.le zero_lt_one
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 2)).trans
      (by rw [div_one]; exact min_le_left (z.re / 2) (1 / 2))
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hR_pos : 0 < R := by linarith [norm_nonneg z]
  have hK : IsCompact ({w : ℂ | w.re ≤ 0} ∩ closedBall (0 : ℂ) (R + 1)) :=
    (isCompact_closedBall (0 : ℂ) (R + 1)).inter_left
      (isClosed_le Complex.continuous_re continuous_const)
  obtain ⟨M, hM⟩ := hK.bddAbove_image (hG_cont.mono inter_subset_left).norm
  have hM_nonneg : 0 ≤ max M 0 := le_max_right _ _
  have hG_bound : ∀ w : ℂ, w.re ≤ 0 → ‖w‖ ≤ R + 1 → ‖G w‖ ≤ max M 0 := fun w hwre hwnorm ↦
    (hM ⟨w, ⟨hwre, by simpa [mem_closedBall, dist_zero_right] using hwnorm⟩, rfl⟩).trans
      (le_max_left M 0)
  have hseg_lim : Tendsto
      (fun n : ℕ ↦ TauCeti.Contour.verticalSegmentIntegral (-ε n) R
        (fun w ↦ G w * ((w + z)⁻¹ - (w - z)⁻¹)))
      atTop
      (𝓝 (TauCeti.Contour.verticalSegmentIntegral 0 R
        (fun w ↦ G w * ((w + z)⁻¹ - (w - z)⁻¹)))) := by
    simp_rw [TauCeti.Contour.verticalSegmentIntegral_apply]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ max M 0 * ((z.re / 2)⁻¹ + (z.re / 2)⁻¹)) ?_ ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n ↦ ?_
      obtain ⟨hc_p, hc_m⟩ :=
        continuousOn_seg_add_sub hG_cont hz (hε_pos n).le (by linarith [hε_le_re n])
      exact (((hc_p.sub hc_m).congr fun t _ ↦ by dsimp only [Pi.sub_apply]; ring).mono
        Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun t ht ↦ ?_
      have htu : t ∈ Set.Icc (-R) R := by
        have := Set.uIoc_subset_uIcc ht; rwa [Set.uIcc_of_le (by linarith)] at this
      set w : ℂ := ((-ε n : ℝ) : ℂ) + (t : ℂ) * Complex.I
      have hw_re : w.re ≤ 0 := by
        simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Left.neg_nonpos_iff]
        exact (hε_pos n).le
      have hw_norm : ‖w‖ ≤ R + 1 := by
        calc
          ‖w‖ ≤ ‖((-ε n : ℝ) : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = ε n + |t| := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (hε_pos n), norm_mul,
              Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 / 2 + R := add_le_add (hε_le_half n) (abs_le.mpr htu)
          _ ≤ R + 1 := by linarith
      have hp_norm : z.re / 2 ≤ ‖w + z‖ :=
        (show z.re / 2 ≤ (w + z).re by simp [w]; linarith [hε_le_re n]).trans
          ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      have hm_norm : z.re / 2 ≤ ‖w - z‖ :=
        (show z.re / 2 ≤ -(w - z).re by simp [w]; linarith [hε_pos n]).trans
          ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one]
      exact mul_le_mul (hG_bound w hw_re hw_norm)
        ((norm_sub_le _ _).trans (by
          simp only [norm_inv]
          exact add_le_add (inv_anti₀ (half_pos hz) hp_norm) (inv_anti₀ (half_pos hz) hm_norm)))
        (norm_nonneg _) hM_nonneg
    · refine Eventually.of_forall fun t _ ↦ ?_
      have hlim_w : Tendsto (fun n : ℕ ↦ ((-ε n : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          atTop (𝓝 ((0 : ℂ) + (t : ℂ) * Complex.I)) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((-ε n : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp (by simpa using hε_tendsto.neg)
        simpa using h1.add tendsto_const_nhds
      have hG_lim : Tendsto (fun n : ℕ ↦ G (((-ε n : ℝ) : ℂ) + (t : ℂ) * Complex.I))
          atTop (𝓝 (G ((0 : ℂ) + (t : ℂ) * Complex.I))) :=
        (hG_cont _ (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
          ⟨hlim_w, Eventually.of_forall fun n ↦ by
            simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
              Left.neg_nonpos_iff]
            exact (hε_pos n).le⟩)
      have hadd0 : (0 : ℂ) + (t : ℂ) * Complex.I + z ≠ 0 := fun h0 ↦ by
        have h1 := congrArg Complex.re h0; simp at h1; linarith
      have hsub0 : (0 : ℂ) + (t : ℂ) * Complex.I - z ≠ 0 := fun h0 ↦ by
        have h1 := congrArg Complex.re (sub_eq_zero.mp h0); simp at h1; linarith
      exact (hG_lim.mul ((hlim_w.add tendsto_const_nhds).inv₀ hadd0 |>.sub
        ((hlim_w.sub tendsto_const_nhds).inv₀ hsub0))).mul
        (tendsto_const_nhds (x := Complex.I))
  have harc_lim : Tendsto
      (fun n : ℕ ↦ TauCeti.Contour.leftSemicircleIntegral (-ε n) R
        (fun w ↦ G w * ((w + z)⁻¹ - (w - z)⁻¹)))
      atTop
      (𝓝 (TauCeti.Contour.leftSemicircleIntegral 0 R
        (fun w ↦ G w * ((w + z)⁻¹ - (w - z)⁻¹)))) := by
    simp_rw [TauCeti.Contour.leftSemicircleIntegral_apply]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ max M 0 * (2 + 2) * R) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n ↦ ?_
      obtain ⟨hc_p, hc_m⟩ :=
        continuousOn_arc_add_sub hG_cont (hε_pos n).le hR_pos.le (by linarith [hε_le_half n])
      exact (((hc_p.sub hc_m).congr fun θ _ ↦ by dsimp only [Pi.sub_apply]; ring).mono
        Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun θ hθ ↦ ?_
      have hθu : θ ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2) := by
        have := Set.uIoc_subset_uIcc hθ; rwa [Set.uIcc_of_le (by linarith [Real.pi_pos])] at this
      set v : ℂ := ((-ε n : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hv_re : v.re ≤ 0 := arcPt_re_nonpos (hε_pos n).le hR_pos.le hθu
      have hv_norm : ‖v‖ ≤ R + 1 := by
        calc
          ‖v‖ ≤ ‖((-ε n : ℝ) : ℂ)‖ + ‖(R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ :=
            norm_add_le _ _
          _ = ε n + R := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (hε_pos n), norm_mul,
              Complex.norm_real, Real.norm_of_nonneg hR_pos.le, Complex.norm_exp_ofReal_mul_I,
              mul_one]
          _ ≤ R + 1 := by linarith [hε_le_half n]
      have hge := arcPt_add_sub_norm_ge (θ := θ) (z := z) (hε_pos n).le hR_pos.le
      have hp_norm : (1 / 2 : ℝ) ≤ ‖v + z‖ := by linarith [hge.1, hε_le_half n]
      have hm_norm : (1 / 2 : ℝ) ≤ ‖v - z‖ := by linarith [hge.2, hε_le_half n]
      have hderiv_norm : ‖(R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)‖ = R := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, Complex.norm_I,
          mul_one, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hinv : ‖(v + z)⁻¹ - (v - z)⁻¹‖ ≤ 2 + 2 := (norm_sub_le _ _).trans (by
        simp only [norm_inv]
        have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hp_norm
        have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hm_norm
        linarith [show ((1 / 2 : ℝ)⁻¹ = 2) by norm_num])
      rw [norm_mul, norm_mul, hderiv_norm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hG_bound v hv_re hv_norm) hinv (norm_nonneg _) hM_nonneg) hR_pos.le
    · refine Eventually.of_forall fun θ hθ ↦ ?_
      have hθu : θ ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2) := by
        have := Set.uIoc_subset_uIcc hθ; rwa [Set.uIcc_of_le (by linarith [Real.pi_pos])] at this
      have hlim_v : Tendsto
          (fun n : ℕ ↦ ((-ε n : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          atTop (𝓝 (((0 : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((-ε n : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp (by simpa using hε_tendsto.neg)
        exact h1.add tendsto_const_nhds
      have hG_lim : Tendsto
          (fun n : ℕ ↦ G (((-ε n : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          atTop (𝓝 (G (((0 : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := by
        have hre0 : (((0 : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re ≤ 0 := by
          simpa using arcPt_re_nonpos le_rfl hR_pos.le hθu
        refine (hG_cont _ hre0).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim_v, ?_⟩)
        exact Eventually.of_forall fun n ↦ arcPt_re_nonpos (hε_pos n).le hR_pos.le hθu
      have hge0 := arcPt_add_sub_norm_ge (θ := θ) (z := z) (ε := 0) le_rfl hR_pos.le
      have hadd0 : ((0 : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + z ≠ 0 := by
        intro h0
        have htri : R - (0 + ‖z‖) ≤
            ‖((0 : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + z‖ := by
          simpa using hge0.1
        rw [h0, norm_zero] at htri; linarith
      have hsub0 : ((0 : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z ≠ 0 := by
        intro h0
        have htri : R - (0 + ‖z‖) ≤
            ‖((0 : ℝ) : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z‖ := by
          simpa using hge0.2
        rw [h0, norm_zero] at htri; linarith
      simpa using (hG_lim.mul ((hlim_v.add tendsto_const_nhds).inv₀ hadd0 |>.sub
        ((hlim_v.sub tendsto_const_nhds).inv₀ hsub0))).mul
        (tendsto_const_nhds (x := (R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)))
  have hlim_all := tendsto_const_nhds (x := (2 * (Real.pi : ℂ) * Complex.I)⁻¹).mul
    (hseg_lim.add harc_lim)
  have hconst_lim : Tendsto (fun _ : ℕ ↦ G (-z)) atTop (𝓝 (G (-z))) := tendsto_const_nhds
  refine tendsto_nhds_unique hlim_all (hconst_lim.congr' (Eventually.of_forall fun n ↦ ?_))
  exact (stieltjes_contour_eps hG_holo hG_cont hz (hε_pos n) (by linarith [hε_le_re n])
    (by linarith [hε_le_half n])).symm

private lemma verticalSegmentIntegral_zero_eq_stieltjes {H : ℂ → ℂ}
    (hcont : ContinuousOn H {z : ℂ | 0 ≤ z.re})
    (hconj : ∀ z : ℂ, 0 ≤ z.re → H (starRingEnd ℂ z) = starRingEnd ℂ (H z))
    {z : ℂ} (hz : 0 < z.re) {R : ℝ} :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        TauCeti.Contour.verticalSegmentIntegral 0 R
          (fun w ↦ H (-w) * ((w + z)⁻¹ - (w - z)⁻¹)) =
      (1 / z) * (2 / (Real.pi : ℂ)) *
        ∫ s in (0 : ℝ)..R,
          ((H (Complex.I * (s : ℂ))).re : ℂ) / (1 + ((s : ℂ) / z) ^ 2) := by
  rw [TauCeti.Contour.verticalSegmentIntegral_apply]
  let φ : ℝ → ℂ := fun t ↦
    H (-((0 : ℂ) + (t : ℂ) * Complex.I)) *
      ((((0 : ℂ) + (t : ℂ) * Complex.I + z)⁻¹ - ((0 : ℂ) + (t : ℂ) * Complex.I - z)⁻¹)) *
      Complex.I
  have hφ_cont : Continuous φ := by
    have hadd : ∀ t : ℝ, (0 : ℂ) + (t : ℂ) * Complex.I + z ≠ 0 := fun t h0 ↦ by
      have h1 := congrArg Complex.re h0; simp at h1; linarith
    have hsub : ∀ t : ℝ, (0 : ℂ) + (t : ℂ) * Complex.I - z ≠ 0 := fun t h0 ↦ by
      have h1 := congrArg Complex.re (sub_eq_zero.mp h0); simp at h1; linarith
    exact ((hcont.comp_continuous (by fun_prop) fun t ↦ by simp).mul
      ((Continuous.inv₀ (by fun_prop) hadd).sub (Continuous.inv₀ (by fun_prop) hsub))).mul
      continuous_const
  have hφ_int : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b ↦
    hφ_cont.intervalIntegrable a b
  have hφ_neg_int : IntervalIntegrable (fun s ↦ φ (-s)) volume 0 R :=
    (hφ_cont.comp continuous_neg).intervalIntegrable 0 R
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t in (-R)..R, φ t = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hφ_int (-R) 0) (hφ_int 0 R)]
  have hneg_piece : (∫ t in (-R)..0, φ t) = ∫ s in (0 : ℝ)..R, φ (-s) := by simp
  rw [hneg_piece, ← intervalIntegral.integral_add hφ_neg_int (hφ_int 0 R),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hs_add : (s : ℂ) * Complex.I + z ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Complex.re h0; simp at h1; linarith
  have hs_sub : (s : ℂ) * Complex.I - z ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Complex.re (sub_eq_zero.mp h0); simp at h1; linarith
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0] at hz; simp at hz
  have hz2_add : z ^ 2 + (s : ℂ) ^ 2 ≠ 0 := by
    have hfac : z ^ 2 + (s : ℂ) ^ 2 = ((s : ℂ) * Complex.I + z) * (z - (s : ℂ) * Complex.I) := by
      calc z ^ 2 + (s : ℂ) ^ 2 = z ^ 2 - ((s : ℂ) * Complex.I) ^ 2 := by
            rw [mul_pow, Complex.I_sq]; ring
        _ = ((s : ℂ) * Complex.I + z) * (z - (s : ℂ) * Complex.I) := by ring
    rw [hfac]
    exact mul_ne_zero hs_add (neg_ne_zero.mp (by rw [neg_sub]; exact hs_sub))
  have h1_add : 1 + ((s : ℂ) / z) ^ 2 ≠ 0 := fun h0 ↦ hz2_add (by
    calc z ^ 2 + (s : ℂ) ^ 2 = z ^ 2 * (1 + ((s : ℂ) / z) ^ 2) := by field_simp
      _ = 0 := by rw [h0, mul_zero])
  have hconj_s : H (-(Complex.I * (s : ℂ))) = starRingEnd ℂ (H (Complex.I * (s : ℂ))) := by
    have harg : -(Complex.I * (s : ℂ)) = starRingEnd ℂ (Complex.I * (s : ℂ)) := by simp
    rw [harg]
    exact hconj (Complex.I * (s : ℂ)) (by simp [Complex.mul_re])
  have hsum_H : H (Complex.I * (s : ℂ)) + H (-(Complex.I * (s : ℂ))) =
      ((2 * (H (Complex.I * (s : ℂ))).re : ℝ) : ℂ) := by
    rw [hconj_s, Complex.add_conj]
  have hker :
      ((-(s : ℂ) * Complex.I + z)⁻¹ - (-(s : ℂ) * Complex.I - z)⁻¹) =
        ((s : ℂ) * Complex.I + z)⁻¹ - ((s : ℂ) * Complex.I - z)⁻¹ := by
    rw [show -(s : ℂ) * Complex.I + z = -((s : ℂ) * Complex.I - z) by ring,
      show -(s : ℂ) * Complex.I - z = -((s : ℂ) * Complex.I + z) by ring,
      inv_neg, inv_neg]
    ring
  have hker_val :
      (((s : ℂ) * Complex.I + z)⁻¹ - ((s : ℂ) * Complex.I - z)⁻¹) * Complex.I =
        (2 * z * Complex.I) / (z ^ 2 + (s : ℂ) ^ 2) := by
    field_simp
    rw [show z ^ 2 + (s : ℂ) ^ 2 = z ^ 2 - (s : ℂ) ^ 2 * Complex.I ^ 2 by
      rw [Complex.I_sq]; ring]
    ring
  have hfrac : (2 * z * Complex.I) / (z ^ 2 + (s : ℂ) ^ 2) =
      (2 * Complex.I / z) / (1 + ((s : ℂ) / z) ^ 2) := by
    field_simp
  have hφ_neg : φ (-s) = H (Complex.I * (s : ℂ)) *
      (((s : ℂ) * Complex.I + z)⁻¹ - ((s : ℂ) * Complex.I - z)⁻¹) * Complex.I := by
    simp only [φ]
    rw [show -((0 : ℂ) + ((-s : ℝ) : ℂ) * Complex.I) = Complex.I * (s : ℂ) by push_cast; ring,
      show (0 : ℂ) + ((-s : ℝ) : ℂ) * Complex.I + z = -(s : ℂ) * Complex.I + z by push_cast; ring,
      show (0 : ℂ) + ((-s : ℝ) : ℂ) * Complex.I - z = -(s : ℂ) * Complex.I - z by push_cast; ring,
      hker]
  have hφ_pos : φ s = H (-(Complex.I * (s : ℂ))) *
      (((s : ℂ) * Complex.I + z)⁻¹ - ((s : ℂ) * Complex.I - z)⁻¹) * Complex.I := by
    simp only [φ]
    rw [show -((0 : ℂ) + (s : ℂ) * Complex.I) = -(Complex.I * (s : ℂ)) by ring, zero_add]
  rw [hφ_neg, hφ_pos]
  calc
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (H (Complex.I * (s : ℂ)) *
            (((s : ℂ) * Complex.I + z)⁻¹ - ((s : ℂ) * Complex.I - z)⁻¹) * Complex.I +
          H (-(Complex.I * (s : ℂ))) *
            (((s : ℂ) * Complex.I + z)⁻¹ - ((s : ℂ) * Complex.I - z)⁻¹) * Complex.I)
      = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((H (Complex.I * (s : ℂ)) + H (-(Complex.I * (s : ℂ)))) *
            ((((s : ℂ) * Complex.I + z)⁻¹ - ((s : ℂ) * Complex.I - z)⁻¹) * Complex.I)) := by ring
    _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (((2 * (H (Complex.I * (s : ℂ))).re : ℝ) : ℂ) *
            ((2 * Complex.I / z) / (1 + ((s : ℂ) / z) ^ 2))) := by
          rw [hsum_H, hker_val, hfrac]
    _ = (1 / z) * (2 / (Real.pi : ℂ)) *
          (((H (Complex.I * (s : ℂ))).re : ℂ) / (1 + ((s : ℂ) / z) ^ 2)) := by
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          push_cast; field_simp

/-- **Right half-plane D-contour Stieltjes integral representation** (`paper.tex:416-440, 551-555`).
If `H` is holomorphic on `{z : ℂ | 0 < z.re}`, continuous on `{z : ℂ | 0 ≤ z.re}`, satisfies
Schwarz reflection `H (starRingEnd ℂ z) = starRingEnd ℂ (H z)`, decays as `O(‖z‖⁻¹)` on
`{z : ℂ | 0 ≤ z.re}`, and `s ↦ (H (i * s)).re` is integrable on `(0, ∞)`, then for every `z` with
`0 < z.re`,
`H z = (1 / z) * (2 / π) * ∫ s in Set.Ioi 0, ((H (i * s)).re : ℂ) / (1 + (s / z) ^ 2)`. -/
theorem rightHalfPlane_stieltjes_integral
    {H : ℂ → ℂ}
    (hholo : DifferentiableOn ℂ H {z : ℂ | 0 < z.re})
    (hcont : ContinuousOn H {z : ℂ | 0 ≤ z.re})
    (hconj : ∀ z : ℂ, 0 ≤ z.re → H (starRingEnd ℂ z) = starRingEnd ℂ (H z))
    (hdecay : ∃ C > 0, ∃ R₀ > 0, ∀ z : ℂ, 0 ≤ z.re → R₀ ≤ ‖z‖ → ‖H z‖ ≤ C / ‖z‖)
    (him_int : IntegrableOn (fun s : ℝ ↦ (H (Complex.I * (s : ℂ))).re) (Set.Ioi (0 : ℝ)))
    {z : ℂ} (hz : 0 < z.re) :
    H z =
      (1 / z) * (2 / Real.pi) *
        ∫ s in Set.Ioi (0 : ℝ),
          ((H (Complex.I * (s : ℂ))).re : ℂ) / (1 + ((s : ℂ) / z) ^ 2) := by
  let G : ℂ → ℂ := fun w ↦ H (-w)
  have hG_holo : DifferentiableOn ℂ G {w : ℂ | w.re < 0} :=
    hholo.comp differentiable_neg.differentiableOn fun w hw ↦ by simpa using hw
  have hG_cont : ContinuousOn G {w : ℂ | w.re ≤ 0} :=
    hcont.comp continuous_neg.continuousOn fun w hw ↦ by simpa using hw
  obtain ⟨C, hC_pos, R₀, hR₀_pos, hC_bd⟩ := hdecay
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) + max (2 * ‖z‖ + 1) R₀
  have hR_ge_2z : ∀ n : ℕ, 2 * ‖z‖ + 1 ≤ R n := fun n ↦
    le_trans (le_max_left _ _) (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hR_ge_R₀ : ∀ n : ℕ, R₀ ≤ R n := fun n ↦
    le_trans (le_max_right _ _) (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hR_pos : ∀ n : ℕ, 0 < R n := fun n ↦ by linarith [hR₀_pos, hR_ge_R₀ n]
  have hR_tendsto : Tendsto R atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h_eq_const : ∀ n : ℕ,
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          TauCeti.Contour.verticalSegmentIntegral 0 (R n)
            (fun w ↦ G w * ((w + z)⁻¹ - (w - z)⁻¹)) +
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          TauCeti.Contour.leftSemicircleIntegral 0 (R n)
            (fun w ↦ G w * ((w + z)⁻¹ - (w - z)⁻¹)) =
      H z := fun n ↦ by
    rw [← mul_add, stieltjes_contour_zero_eps hG_holo hG_cont hz
      (by linarith [hR_ge_2z n, norm_nonneg z])]
    simp [G]
  have harc_norm : ∀ n : ℕ,
      ‖TauCeti.Contour.leftSemicircleIntegral 0 (R n)
        (fun w ↦ G w * ((w + z)⁻¹ - (w - z)⁻¹))‖ ≤
        (8 * C * ‖z‖ / (R n) ^ 2) * Real.pi := fun n ↦ by
    rw [TauCeti.Contour.leftSemicircleIntegral_apply]
    have hbd : ∀ θ ∈ Set.uIcc (Real.pi / 2) (3 * Real.pi / 2),
        ‖G ((0 : ℂ) + (R n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (((0 : ℂ) + (R n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + z)⁻¹ -
              ((0 : ℂ) + (R n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z)⁻¹) *
            ((R n : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
          8 * C * ‖z‖ / (R n) ^ 2 := by
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      set v : ℂ := (0 : ℂ) + (R n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hv_norm : ‖v‖ = R n := by
        simp only [v, zero_add, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hR_pos n).le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hG_bd : ‖G v‖ ≤ C / R n := by
        have hre : 0 ≤ (-v).re := by
          have := arcPt_re_nonpos (ε := 0) le_rfl (hR_pos n).le hθ
          simpa [v] using this
        have hbd_v := hC_bd (-v) hre (by rw [norm_neg, hv_norm]; exact hR_ge_R₀ n)
        simpa [G, norm_neg, hv_norm] using hbd_v
      have hp_norm : R n / 2 ≤ ‖v + z‖ := by
        have htri := norm_sub_norm_le v (-z)
        rw [sub_neg_eq_add, norm_neg, hv_norm] at htri; linarith [hR_ge_2z n]
      have hm_norm : R n / 2 ≤ ‖v - z‖ := by
        have htri := norm_sub_norm_le v z
        rw [hv_norm] at htri; linarith [hR_ge_2z n]
      have hp_ne : v + z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hp_norm; linarith [hR_pos n]
      have hm_ne : v - z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hm_norm; linarith [hR_pos n]
      have hdiff_bd : ‖(v + z)⁻¹ - (v - z)⁻¹‖ ≤ 8 * ‖z‖ / (R n) ^ 2 := by
        rw [show (v + z)⁻¹ - (v - z)⁻¹ = (-2 * z) / ((v + z) * (v - z)) by field_simp; ring,
          norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat]
        calc
          2 * ‖z‖ / (‖v + z‖ * ‖v - z‖)
            ≤ 2 * ‖z‖ / ((R n / 2) * (R n / 2)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul hp_norm hm_norm (by linarith [hR_pos n]) (norm_nonneg _))
          _ = 8 * ‖z‖ / (R n) ^ 2 := by have hRn_ne := (hR_pos n).ne'; field_simp; ring
      have hderiv_norm :
          ‖(R n : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)‖ = R n := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR_pos n).le,
          Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [norm_mul, norm_mul, hderiv_norm]
      calc
        ‖G v‖ * ‖(v + z)⁻¹ - (v - z)⁻¹‖ * R n
          ≤ (C / R n) * (8 * ‖z‖ / (R n) ^ 2) * R n :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hG_bd hdiff_bd (norm_nonneg _) (by positivity)) (hR_pos n).le
        _ = 8 * C * ‖z‖ / (R n) ^ 2 := by have hRn_ne := (hR_pos n).ne'; field_simp
    have hlen : |3 * Real.pi / 2 - Real.pi / 2| = Real.pi := by
      rw [show 3 * Real.pi / 2 - Real.pi / 2 = Real.pi by ring, abs_of_pos Real.pi_pos]
    simpa [hlen] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        fun θ hθ ↦ hbd θ (Set.uIoc_subset_uIcc hθ)
  have harc_lim : Tendsto
      (fun n : ℕ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        TauCeti.Contour.leftSemicircleIntegral 0 (R n)
          (fun w ↦ G w * ((w + z)⁻¹ - (w - z)⁻¹)))
      atTop (𝓝 0) := by
    have harc_zero : Tendsto
        (fun n : ℕ ↦ TauCeti.Contour.leftSemicircleIntegral 0 (R n)
          (fun w ↦ G w * ((w + z)⁻¹ - (w - z)⁻¹)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun n : ℕ ↦ 8 * C * ‖z‖ / (R n) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hR_tendsto)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) harc_norm
        (by simpa using h1.mul tendsto_const_nhds)
    simpa using (tendsto_const_nhds (x := (2 * (Real.pi : ℂ) * Complex.I)⁻¹)).mul harc_zero
  have hint_full := integrableOn_re_div_one_add_sq him_int hz
  have hseg_lim : Tendsto
      (fun n : ℕ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        TauCeti.Contour.verticalSegmentIntegral 0 (R n)
          (fun w ↦ G w * ((w + z)⁻¹ - (w - z)⁻¹)))
      atTop
      (𝓝 ((1 / z) * (2 / (Real.pi : ℂ)) *
        ∫ s in Set.Ioi (0 : ℝ),
          ((H (Complex.I * (s : ℂ))).re : ℂ) / (1 + ((s : ℂ) / z) ^ 2))) := by
    have heq_fn :
        (fun n : ℕ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          TauCeti.Contour.verticalSegmentIntegral 0 (R n)
            (fun w ↦ G w * ((w + z)⁻¹ - (w - z)⁻¹))) =
        fun n : ℕ ↦ (1 / z) * (2 / (Real.pi : ℂ)) *
          ∫ s in (0 : ℝ)..(R n),
            ((H (Complex.I * (s : ℂ))).re : ℂ) / (1 + ((s : ℂ) / z) ^ 2) :=
      funext fun n ↦ verticalSegmentIntegral_zero_eq_stieltjes hcont hconj hz
    rw [heq_fn]
    exact tendsto_const_nhds.mul
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_full hR_tendsto)
  have hsum_lim := hseg_lim.add harc_lim
  simp only [add_zero] at hsum_lim
  have hconst_lim : Tendsto (fun _ : ℕ ↦ H z) atTop (𝓝 (H z)) := tendsto_const_nhds
  exact tendsto_nhds_unique
    (hconst_lim.congr' (Eventually.of_forall fun n ↦ (h_eq_const n).symm)) hsum_lim

end StieltjesIntegral

/-! ### 3. Truncated asymptotic expansion, sector bounds, and real enveloping -/

section TruncAndBounds

/-- **Truncated right half-plane Stieltjes asymptotic expansion** (`paper.tex:441-449, 555-563`). -/
theorem rightHalfPlane_stieltjes_trunc
    {H : ℂ → ℂ} {N : ℕ}
    (hholo : DifferentiableOn ℂ H {z : ℂ | 0 < z.re})
    (hcont : ContinuousOn H {z : ℂ | 0 ≤ z.re})
    (hconj : ∀ z : ℂ, 0 ≤ z.re → H (starRingEnd ℂ z) = starRingEnd ℂ (H z))
    (hdecay : ∃ C > 0, ∃ R₀ > 0, ∀ z : ℂ, 0 ≤ z.re → R₀ ≤ ‖z‖ → ‖H z‖ ≤ C / ‖z‖)
    (hpow : ∀ n ≤ N,
      IntegrableOn (fun s : ℝ ↦ s ^ (2 * n) * (H (Complex.I * (s : ℂ))).re)
        (Set.Ioi (0 : ℝ)))
    {z : ℂ} (hz : 0 < z.re) :
    H z =
      (∑ n ∈ Finset.range N, (-1 : ℂ) ^ n *
        (((2 / Real.pi) *
          ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * n) * (H (Complex.I * (s : ℂ))).re : ℝ) : ℂ) /
          z ^ (2 * n + 1)) +
      (-1 : ℂ) ^ N / z ^ (2 * N + 1) * (2 / Real.pi) *
        ∫ s in Set.Ioi (0 : ℝ),
          ((s ^ (2 * N) * (H (Complex.I * (s : ℂ))).re : ℝ) : ℂ) /
            (1 + ((s : ℂ) / z) ^ 2) := by
  let f : ℝ → ℝ := fun s ↦ (H (Complex.I * (s : ℂ))).re
  have hf_def : f = fun s : ℝ ↦ (H (Complex.I * (s : ℂ))).re := rfl
  have hf₀ : IntegrableOn f (Set.Ioi (0 : ℝ)) := by simpa [f] using hpow 0 (Nat.zero_le N)
  have hrep := rightHalfPlane_stieltjes_integral hholo hcont hconj hdecay hf₀ hz
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0] at hz; simp at hz
  have hterm_int : ∀ n ∈ Finset.range N,
      IntegrableOn (fun s : ℝ ↦ (-1 : ℂ) ^ n / z ^ (2 * n) * ((s ^ (2 * n) * f s : ℝ) : ℂ))
        (Set.Ioi (0 : ℝ)) := fun n hn ↦
    (hpow n (Finset.mem_range.mp hn).le).ofReal.const_mul _
  have hrem_int :
      IntegrableOn
        (fun s : ℝ ↦ (-1 : ℂ) ^ N / z ^ (2 * N) *
          ((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / z) ^ 2))
        (Set.Ioi (0 : ℝ)) := by
    have heq :
        (fun s : ℝ ↦ (-1 : ℂ) ^ N / z ^ (2 * N) *
          ((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / z) ^ 2)) =
        fun s : ℝ ↦ (-1 : ℂ) ^ N / z ^ (2 * N) *
          (((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / z) ^ 2)) := funext fun s ↦ by ring
    rw [heq]
    exact (integrableOn_re_div_one_add_sq (hpow N le_rfl) hz).const_mul _
  have hsplit_eq :
      ∫ s in Set.Ioi (0 : ℝ), ((f s : ℂ) / (1 + ((s : ℂ) / z) ^ 2)) =
        (∑ n ∈ Finset.range N,
          ∫ s in Set.Ioi (0 : ℝ),
            (-1 : ℂ) ^ n / z ^ (2 * n) * ((s ^ (2 * n) * f s : ℝ) : ℂ)) +
        ∫ s in Set.Ioi (0 : ℝ),
          (-1 : ℂ) ^ N / z ^ (2 * N) *
            ((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / z) ^ 2) := by
    have hcongr :
        ∫ s in Set.Ioi (0 : ℝ), ((f s : ℂ) / (1 + ((s : ℂ) / z) ^ 2)) =
        ∫ s in Set.Ioi (0 : ℝ),
          ((∑ n ∈ Finset.range N,
              (-1 : ℂ) ^ n / z ^ (2 * n) * ((s ^ (2 * n) * f s : ℝ) : ℂ)) +
            (-1 : ℂ) ^ N / z ^ (2 * N) *
              ((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / z) ^ 2)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hu := one_div_one_add_sq_eq_sum_add (one_add_div_sq_ne_zero hz hs.le) N
      calc
        ((f s : ℂ) / (1 + ((s : ℂ) / z) ^ 2)) = (f s : ℂ) * (1 + ((s : ℂ) / z) ^ 2)⁻¹ :=
          div_eq_mul_inv _ _
        _ = (f s : ℂ) *
              ((∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * ((s : ℂ) / z) ^ (2 * n)) +
                (-1 : ℂ) ^ N * ((s : ℂ) / z) ^ (2 * N) / (1 + ((s : ℂ) / z) ^ 2)) := by rw [hu]
        _ = (∑ n ∈ Finset.range N, (f s : ℂ) * ((-1 : ℂ) ^ n * ((s : ℂ) / z) ^ (2 * n))) +
              (f s : ℂ) * ((-1 : ℂ) ^ N * ((s : ℂ) / z) ^ (2 * N) / (1 + ((s : ℂ) / z) ^ 2)) := by
            rw [mul_add, Finset.mul_sum]
        _ = (∑ n ∈ Finset.range N,
              (-1 : ℂ) ^ n / z ^ (2 * n) * ((s ^ (2 * n) * f s : ℝ) : ℂ)) +
            (-1 : ℂ) ^ N / z ^ (2 * N) *
              ((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / z) ^ 2) := by
            congr 1
            · refine Finset.sum_congr rfl fun n _ ↦ ?_; push_cast; rw [div_pow]; ring
            · push_cast; rw [div_pow]; ring
    rw [hcongr, MeasureTheory.integral_add (MeasureTheory.integrable_finsetSum _ hterm_int)
      hrem_int, MeasureTheory.integral_finsetSum _ hterm_int]
  rw [hrep]
  change (1 / z) * (2 / Real.pi) *
      ∫ s in Set.Ioi (0 : ℝ), ((f s : ℂ) / (1 + ((s : ℂ) / z) ^ 2)) = _
  rw [hsplit_eq, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, _root_.integral_complex_ofReal,
      show z ^ (2 * n + 1) = z * z ^ (2 * n) by rw [pow_succ'], hf_def]
    push_cast; ring
  · have hpull :
        ∫ s in Set.Ioi (0 : ℝ),
          (-1 : ℂ) ^ N / z ^ (2 * N) *
            ((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / z) ^ 2) =
        (-1 : ℂ) ^ N / z ^ (2 * N) *
          ∫ s in Set.Ioi (0 : ℝ),
            ((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / z) ^ 2) := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
    rw [hpull, show z ^ (2 * N + 1) = z * z ^ (2 * N) by rw [pow_succ'], hf_def]
    field_simp

/-- **Sector upper bound on the Stieltjes remainder** (`paper.tex:198, 239, 451-466`). -/
theorem norm_stieltjes_remainder_le
    {f : ℝ → ℝ} {N : ℕ}
    (hf_int : IntegrableOn (fun s : ℝ ↦ s ^ (2 * N) * f s) (Set.Ioi (0 : ℝ)))
    (hsign : (∀ s : ℝ, 0 < s → 0 ≤ f s) ∨ (∀ s : ℝ, 0 < s → f s ≤ 0))
    {z : ℂ} (hz : 0 < z.re) :
    ‖(-1 : ℂ) ^ N / z ^ (2 * N + 1) * (2 / Real.pi) *
      ∫ s in Set.Ioi (0 : ℝ),
        ((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / z) ^ 2)‖ ≤
      |(2 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s| /
        ‖z‖ ^ (2 * N + 1) *
        (if |z.arg| ≤ Real.pi / 4 then (1 : ℝ) else |Real.sin (2 * z.arg)|⁻¹) := by
  set c : ℝ := if |z.arg| ≤ Real.pi / 4 then 1 else |Real.sin (2 * z.arg)|
  have hc_pos : 0 < c := sector_lower_pos (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hc_inv : c⁻¹ = if |z.arg| ≤ Real.pi / 4 then (1 : ℝ) else |Real.sin (2 * z.arg)|⁻¹ := by
    simp only [c, apply_ite Inv.inv, inv_one]
  have hint_c := integrableOn_re_div_one_add_sq hf_int hz
  have hint_le :
      ‖∫ s in Set.Ioi (0 : ℝ),
          ((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / z) ^ 2)‖ ≤
        c⁻¹ * |∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s| := by
    have hmono :
        ∫ s in Set.Ioi (0 : ℝ),
            ‖((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / z) ^ 2)‖ ≤
          ∫ s in Set.Ioi (0 : ℝ), c⁻¹ * |s ^ (2 * N) * f s| := by
      refine MeasureTheory.setIntegral_mono_on hint_c.norm (hf_int.norm.const_mul c⁻¹)
        measurableSet_Ioi fun s hs ↦ ?_
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, mul_comm c⁻¹ _]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ hc_pos (norm_one_add_div_sq_ge hz hs.le)) (abs_nonneg _)
    have habs_int :
        ∫ s in Set.Ioi (0 : ℝ), |s ^ (2 * N) * f s| =
          |∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s| := by
      rcases hsign with hpos | hneg
      · have hnn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ s ^ (2 * N) * f s := fun s hs ↦
          mul_nonneg (pow_nonneg hs.le _) (hpos s hs)
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
              fun s hs ↦ abs_of_nonneg (hnn s hs),
          abs_of_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Ioi hnn)]
      · have hnp : ∀ s ∈ Set.Ioi (0 : ℝ), s ^ (2 * N) * f s ≤ 0 := fun s hs ↦
          mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs.le _) (hneg s hs)
        have h1 : ∫ s in Set.Ioi (0 : ℝ), |s ^ (2 * N) * f s| =
            -∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s := by
          rw [← MeasureTheory.integral_neg]
          exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs ↦
            abs_of_nonpos (hnp s hs)
        rw [h1, abs_of_nonpos (MeasureTheory.setIntegral_nonpos measurableSet_Ioi hnp)]
    rw [MeasureTheory.integral_const_mul, habs_int] at hmono
    exact (MeasureTheory.norm_integral_le_integral_norm _).trans hmono
  have hpre :
      ‖(-1 : ℂ) ^ N / z ^ (2 * N + 1) * (2 / (Real.pi : ℂ))‖ =
        (2 / Real.pi) / ‖z‖ ^ (2 * N + 1) := by
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow,
      show (2 : ℂ) / (Real.pi : ℂ) = ((2 / Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg zero_le_two Real.pi_pos.le)]
    ring
  rw [norm_mul, hpre]
  calc
    (2 / Real.pi) / ‖z‖ ^ (2 * N + 1) *
        ‖∫ s in Set.Ioi (0 : ℝ),
          ((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / z) ^ 2)‖
      ≤ (2 / Real.pi) / ‖z‖ ^ (2 * N + 1) *
          (c⁻¹ * |∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s|) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = |(2 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s| /
          ‖z‖ ^ (2 * N + 1) * c⁻¹ := by
        rw [abs_mul, abs_of_pos (div_pos zero_lt_two Real.pi_pos)]; ring
    _ = _ := by rw [hc_inv]

/-- On the positive real axis `x : ℝ`, the Stieltjes remainder equals the real cast of the real
remainder integral. -/
theorem stieltjes_remainder_ofReal (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    (-1 : ℂ) ^ N / (x : ℂ) ^ (2 * N + 1) * (2 / Real.pi) *
        ∫ s in Set.Ioi (0 : ℝ),
          ((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / (x : ℂ)) ^ 2) =
      (((-1 : ℝ) ^ N / x ^ (2 * N + 1) * (2 / Real.pi) *
        ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s / (1 + (s / x) ^ 2) : ℝ) : ℂ) := by
  have heq :
      (fun s : ℝ ↦ ((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / (x : ℂ)) ^ 2)) =
      fun s : ℝ ↦ ((s ^ (2 * N) * f s / (1 + (s / x) ^ 2) : ℝ) : ℂ) :=
    funext fun s ↦ by push_cast; rfl
  rw [heq, _root_.integral_complex_ofReal]
  push_cast
  rfl

/-- On the positive real axis `x : ℝ`, the Stieltjes remainder has zero imaginary part. -/
theorem stieltjes_remainder_im_eq_zero (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    ((-1 : ℂ) ^ N / (x : ℂ) ^ (2 * N + 1) * (2 / Real.pi) *
      ∫ s in Set.Ioi (0 : ℝ),
        ((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / (x : ℂ)) ^ 2)).im = 0 := by
  rw [stieltjes_remainder_ofReal, Complex.ofReal_im]

private lemma integral_div_one_add_sq_pos_and_lt {f : ℝ → ℝ} {N : ℕ}
    (hf_int : IntegrableOn (fun s : ℝ ↦ s ^ (2 * N) * f s) (Set.Ioi (0 : ℝ)))
    (hf_pos : ∀ s : ℝ, 0 < s → 0 < f s) {x : ℝ} (hx : 0 < x) :
    0 < ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s / (1 + (s / x) ^ 2) ∧
      ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s / (1 + (s / x) ^ 2) <
        ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s := by
  have hdiv_int : IntegrableOn (fun s : ℝ ↦ s ^ (2 * N) * f s / (1 + (s / x) ^ 2))
      (Set.Ioi (0 : ℝ)) := by
    have hcont_inv : Continuous (fun s : ℝ ↦ (1 + (s / x) ^ 2)⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun s ↦ by positivity
    simpa [IntegrableOn, div_eq_mul_inv] using hf_int.mul_bdd hcont_inv.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
        exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))
  have hpos_val : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < s ^ (2 * N) * f s / (1 + (s / x) ^ 2) := fun s hs ↦
    div_pos (mul_pos (pow_pos hs _) (hf_pos s hs)) (by positivity)
  have hvol : 0 < volume (Set.Ioi (0 : ℝ)) := by simp
  have h_pos : 0 < ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s / (1 + (s / x) ^ 2) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ (hpos_val s hs).le) hdiv_int]
    exact lt_of_lt_of_le hvol (measure_mono fun s hs ↦ ⟨(hpos_val s hs).ne', hs⟩)
  have hdiff_pos : ∀ s ∈ Set.Ioi (0 : ℝ),
      0 < s ^ (2 * N) * f s - s ^ (2 * N) * f s / (1 + (s / x) ^ 2) := fun s hs ↦
    sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (lt_mul_of_one_lt_right
      (mul_pos (pow_pos hs _) (hf_pos s hs))
      (lt_add_of_pos_right 1 (sq_pos_of_pos (div_pos hs hx)))))
  have h_diff : 0 < ∫ s in Set.Ioi (0 : ℝ),
      (s ^ (2 * N) * f s - s ^ (2 * N) * f s / (1 + (s / x) ^ 2)) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ (hdiff_pos s hs).le)
      (hf_int.sub hdiv_int)]
    exact lt_of_lt_of_le hvol (measure_mono fun s hs ↦ ⟨(hdiff_pos s hs).ne', hs⟩)
  rw [MeasureTheory.integral_sub hf_int hdiv_int] at h_diff
  exact ⟨h_pos, sub_pos.mp h_diff⟩

/-- **Real enveloping bound for positive boundary weight** (`paper.tex:241, 468`): for `x > 0`
and `f > 0` on `(0, ∞)`, `(-1) ^ N * R_N(x).re` lies strictly between `0` and the unsigned
first omitted coefficient over `x ^ (2N + 1)`. -/
theorem stieltjes_remainder_enveloping_pos
    {f : ℝ → ℝ} {N : ℕ}
    (hf_int : IntegrableOn (fun s : ℝ ↦ s ^ (2 * N) * f s) (Set.Ioi (0 : ℝ)))
    (hf_pos : ∀ s : ℝ, 0 < s → 0 < f s)
    {x : ℝ} (hx : 0 < x) :
    0 < (-1 : ℝ) ^ N *
        ((-1 : ℂ) ^ N / (x : ℂ) ^ (2 * N + 1) * (2 / Real.pi) *
          ∫ s in Set.Ioi (0 : ℝ),
            ((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / (x : ℂ)) ^ 2)).re ∧
      (-1 : ℝ) ^ N *
        ((-1 : ℂ) ^ N / (x : ℂ) ^ (2 * N + 1) * (2 / Real.pi) *
          ∫ s in Set.Ioi (0 : ℝ),
            ((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / (x : ℂ)) ^ 2)).re <
        ((2 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s) / x ^ (2 * N + 1) := by
  rw [stieltjes_remainder_ofReal, Complex.ofReal_re]
  obtain ⟨h1, h2⟩ := integral_div_one_add_sq_pos_and_lt hf_int hf_pos hx
  have hsq : (-1 : ℝ) ^ N * (-1 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
  have hsimp :
      (-1 : ℝ) ^ N *
        ((-1 : ℝ) ^ N / x ^ (2 * N + 1) * (2 / Real.pi) *
          ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s / (1 + (s / x) ^ 2)) =
      ((2 / Real.pi) *
        ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s / (1 + (s / x) ^ 2)) / x ^ (2 * N + 1) := by
    calc
      (-1 : ℝ) ^ N *
          ((-1 : ℝ) ^ N / x ^ (2 * N + 1) * (2 / Real.pi) *
            ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s / (1 + (s / x) ^ 2))
        = ((-1 : ℝ) ^ N * (-1 : ℝ) ^ N) * ((2 / Real.pi) *
            ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s / (1 + (s / x) ^ 2)) / x ^ (2 * N + 1) := by
          ring
      _ = _ := by rw [hsq, one_mul]
  rw [hsimp]
  have hc : 0 < (2 / Real.pi) := div_pos zero_lt_two Real.pi_pos
  have hxpow : 0 < x ^ (2 * N + 1) := pow_pos hx _
  exact ⟨div_pos (mul_pos hc h1) hxpow,
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h2 hc) hxpow⟩

/-- **Real enveloping bound for negative boundary weight** (`paper.tex:200, 468`): for `x > 0`
and `f < 0` on `(0, ∞)`, `(-1) ^ N * R_N(x).re` lies strictly between the negative first omitted
coefficient over `x ^ (2N + 1)` and `0`. -/
theorem stieltjes_remainder_enveloping_neg
    {f : ℝ → ℝ} {N : ℕ}
    (hf_int : IntegrableOn (fun s : ℝ ↦ s ^ (2 * N) * f s) (Set.Ioi (0 : ℝ)))
    (hf_neg : ∀ s : ℝ, 0 < s → f s < 0)
    {x : ℝ} (hx : 0 < x) :
    ((2 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s) / x ^ (2 * N + 1) <
        (-1 : ℝ) ^ N *
          ((-1 : ℂ) ^ N / (x : ℂ) ^ (2 * N + 1) * (2 / Real.pi) *
            ∫ s in Set.Ioi (0 : ℝ),
              ((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / (x : ℂ)) ^ 2)).re ∧
      (-1 : ℝ) ^ N *
        ((-1 : ℂ) ^ N / (x : ℂ) ^ (2 * N + 1) * (2 / Real.pi) *
          ∫ s in Set.Ioi (0 : ℝ),
            ((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / (x : ℂ)) ^ 2)).re < 0 := by
  have hneg_int : IntegrableOn (fun s : ℝ ↦ s ^ (2 * N) * (-f s)) (Set.Ioi (0 : ℝ)) := by
    rw [show (fun s : ℝ ↦ s ^ (2 * N) * (-f s)) = fun s : ℝ ↦ -(s ^ (2 * N) * f s) by
      funext s; ring]
    exact hf_int.neg
  obtain ⟨h1, h2⟩ :=
    stieltjes_remainder_enveloping_pos hneg_int (fun s hs ↦ neg_pos.mpr (hf_neg s hs)) hx
  have hrem_neg :
      ((-1 : ℂ) ^ N / (x : ℂ) ^ (2 * N + 1) * (2 / Real.pi) *
          ∫ s in Set.Ioi (0 : ℝ),
            ((s ^ (2 * N) * (-f s) : ℝ) : ℂ) / (1 + ((s : ℂ) / (x : ℂ)) ^ 2)).re =
        -((-1 : ℂ) ^ N / (x : ℂ) ^ (2 * N + 1) * (2 / Real.pi) *
          ∫ s in Set.Ioi (0 : ℝ),
            ((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / (x : ℂ)) ^ 2)).re := by
    rw [show (fun s : ℝ ↦ ((s ^ (2 * N) * (-f s) : ℝ) : ℂ) / (1 + ((s : ℂ) / (x : ℂ)) ^ 2)) =
        fun s : ℝ ↦ -(((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / (x : ℂ)) ^ 2)) by
      funext s; push_cast; ring, MeasureTheory.integral_neg, mul_neg, Complex.neg_re]
  have hint_neg :
      ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * (-f s) =
        -∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s := by
    rw [show (fun s : ℝ ↦ s ^ (2 * N) * (-f s)) = fun s : ℝ ↦ -(s ^ (2 * N) * f s) by
      funext s; ring, MeasureTheory.integral_neg]
  rw [hrem_neg] at h1 h2
  rw [hint_neg] at h2
  simp only [mul_neg, neg_div] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- **Unified real enveloping property** (`paper.tex:200, 241, 468`): when `x > 0` and `f` has
strict constant sign on `(0, ∞)`, the Stieltjes remainder is real, strictly smaller in magnitude
than the first omitted term, and has the same strict sign as the first omitted term. -/
theorem abs_stieltjes_remainder_re_lt_and_mul_pos
    {f : ℝ → ℝ} {N : ℕ}
    (hf_int : IntegrableOn (fun s : ℝ ↦ s ^ (2 * N) * f s) (Set.Ioi (0 : ℝ)))
    (hsign : (∀ s : ℝ, 0 < s → 0 < f s) ∨ (∀ s : ℝ, 0 < s → f s < 0))
    {x : ℝ} (hx : 0 < x) :
    let R := (-1 : ℂ) ^ N / (x : ℂ) ^ (2 * N + 1) * (2 / Real.pi) *
      ∫ s in Set.Ioi (0 : ℝ),
        ((s ^ (2 * N) * f s : ℝ) : ℂ) / (1 + ((s : ℂ) / (x : ℂ)) ^ 2)
    let T := (-1 : ℝ) ^ N *
      ((2 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s) / x ^ (2 * N + 1)
    R.im = 0 ∧ |R.re| < |T| ∧ 0 < R.re * T := by
  intro R T
  have him : R.im = 0 := stieltjes_remainder_im_eq_zero f N x
  have hsq : (-1 : ℝ) ^ N * (-1 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
  have hT_eq : (-1 : ℝ) ^ N * T =
      ((2 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s) / x ^ (2 * N + 1) := by
    dsimp [T]
    calc
      (-1 : ℝ) ^ N *
          ((-1 : ℝ) ^ N * ((2 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s) /
            x ^ (2 * N + 1))
        = ((-1 : ℝ) ^ N * (-1 : ℝ) ^ N) *
            ((2 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * N) * f s) / x ^ (2 * N + 1) := by
          ring
      _ = _ := by rw [hsq, one_mul]
  have hmul_eq : R.re * T = ((-1 : ℝ) ^ N * R.re) * ((-1 : ℝ) ^ N * T) := by
    calc
      R.re * T = ((-1 : ℝ) ^ N * (-1 : ℝ) ^ N) * (R.re * T) := by rw [hsq, one_mul]
      _ = ((-1 : ℝ) ^ N * R.re) * ((-1 : ℝ) ^ N * T) := by ring
  have habs_R : |R.re| = |(-1 : ℝ) ^ N * R.re| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have habs_T : |T| = |(-1 : ℝ) ^ N * T| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rcases hsign with hf_pos | hf_neg
  · obtain ⟨h1, h2⟩ := stieltjes_remainder_enveloping_pos hf_int hf_pos hx
    rw [← hT_eq] at h2
    refine ⟨him, ?_, ?_⟩
    · rw [habs_R, habs_T, abs_of_pos h1, abs_of_pos (h1.trans h2)]; exact h2
    · rw [hmul_eq]; exact mul_pos h1 (h1.trans h2)
  · obtain ⟨h1, h2⟩ := stieltjes_remainder_enveloping_neg hf_int hf_neg hx
    rw [← hT_eq] at h1
    refine ⟨him, ?_, ?_⟩
    · rw [habs_R, habs_T, abs_of_neg h2, abs_of_neg (h1.trans h2)]; linarith
    · rw [hmul_eq]; exact mul_pos_of_neg_of_neg h2 (h1.trans h2)

end TruncAndBounds

end Papers.arxiv_2412_19174
