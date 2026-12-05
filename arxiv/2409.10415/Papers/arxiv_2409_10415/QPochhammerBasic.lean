module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bufetov, Kailun Chen, "Local central
   limit theorem for Mallows measure", arXiv:2409.10415 (v1), https://arxiv.org/abs/2409.10415.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin
public import PaperLib.NumberTheory.MultipleZeta.Dilogarithm
public import PaperLib.NumberTheory.QSeries.EtaAsymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Positivity, Modular Inversion, and Euler–Maclaurin Bounds for $q$-Pochhammer Symbols

Foundational results for Section 4.1 of Alexey Bufetov and Kailun Chen,
*Local central limit theorem for Mallows measure* (`arXiv:2409.10415v1`): positivity and
logarithmic series for `TauCeti.qPochhammerInf`, real Dedekind-eta modular inversion and
Proposition 4.1, the improper integral
$\int_A^\infty \log(1 - e^{-z})\,dz = -\mathrm{Li}_2(e^{-A})$ with a uniform first-order
Euler–Maclaurin bound, and elementary logarithm and Taylor remainder estimates.

## Main declarations

* Calculus & Taylor helpers: `neg_log_one_sub_bounds`, `neg_log_one_sub_corollaries`,
  `abs_taylor2_remainder_le`, `hasDerivAt_polylog_two_exp_neg`.
* Positivity & series: `qPochhammerInf_pos_of_lt_one`, `qPochhammerInf_pos_of_Ico`,
  `qPochhammerInf_exp_neg_pos`, `hasSum_log_qPochhammerInf_of_Ico`,
  `hasSum_log_qPochhammerInf_exp_neg`.
* Modular inversion & Prop 4.1: `log_qPochhammerInf_exp_neg_self`,
  `abs_log_qPochhammerInf_exp_neg_self_sub_le`, `abs_log_qPochhammerInf_self_sub_le`,
  `log_qPochhammerInf_self_asymptotics`.
* Euler–Maclaurin: `tendsto_integral_log_one_sub_exp_neg`, `abs_log_qPochhammerInf_exp_neg_sub_le`.

## Source correspondence

Corresponds to Section 4.1 of
`main.tex` (`arXiv:2409.10415v1`).

## Formalization Notes

None in this module (see `QPochhammerAsymptotics` for Proposition 4.2 `\label{eq:lnqsqrtNq}`).
-/

@[expose] public section

namespace Papers.arxiv_2409_10415

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-! ### Elementary Calculus and Taylor Remainder Helpers -/

section Helpers

private lemma one_sub_exp_neg_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-t) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))

/-- Quadratic and cubic bounds for $-\log(1 - t)$ on $[0, 1/2]$. -/
theorem neg_log_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    t + t ^ 2 / 2 ≤ -Real.log (1 - t) ∧
      -Real.log (1 - t) ≤ t + t ^ 2 / 2 + 2 / 3 * t ^ 3 := by
  let f₁ : ℝ → ℝ := fun u ↦ -Real.log (1 - u) - (u + u ^ 2 / 2)
  let f₂ : ℝ → ℝ := fun u ↦ (u + u ^ 2 / 2 + 2 / 3 * u ^ 3) - (-Real.log (1 - u))
  have hd_log : ∀ u ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) (1 - u)⁻¹ u := fun u hu ↦ by
    simpa [neg_div] using (((hasDerivAt_id' u).const_sub 1).log (by linarith [hu.2])).fun_neg
  have hd_f₁ : ∀ u ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt f₁ ((1 - u)⁻¹ - (1 + u)) u :=
    fun u hu ↦ by
      convert (hd_log u hu).fun_sub
        ((hasDerivAt_id' u).fun_add ((hasDerivAt_pow 2 u).div_const 2)) using 1; ring
  have hd_f₂ : ∀ u ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivAt f₂ (1 + u + 2 * u ^ 2 - (1 - u)⁻¹) u := fun u hu ↦ by
    convert (((hasDerivAt_id' u).fun_add ((hasDerivAt_pow 2 u).div_const 2)).fun_add
      ((hasDerivAt_pow 3 u).const_mul (2 / 3 : ℝ))).fun_sub (hd_log u hu) using 1; ring
  have hf₁ : MonotoneOn f₁ (Icc 0 (1 / 2)) := monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    (fun u hu ↦ (hd_f₁ u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hd_f₁ u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    fun u hu ↦ by
      have hu' := interior_subset hu; have h1u : 0 < 1 - u := by linarith [hu'.2]
      rw [(hd_f₁ u hu').deriv, show (1 - u)⁻¹ - (1 + u) = u ^ 2 / (1 - u) by
        field_simp [h1u.ne']; ring]
      positivity
  have hf₂ : MonotoneOn f₂ (Icc 0 (1 / 2)) := monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    (fun u hu ↦ (hd_f₂ u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hd_f₂ u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    fun u hu ↦ by
      have hu' := interior_subset hu
      have h1u : 0 < 1 - u := by linarith [hu'.2]
      have h2u : 0 ≤ 1 - 2 * u := by linarith [hu'.2]
      rw [(hd_f₂ u hu').deriv, show 1 + u + 2 * u ^ 2 - (1 - u)⁻¹ =
        u ^ 2 * (1 - 2 * u) / (1 - u) by field_simp [h1u.ne']; ring]
      positivity
  have h1 := hf₁ ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  have h2 := hf₂ ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  simp only [f₁, f₂, sub_zero, Real.log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero, mul_zero] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Reciprocal and linear approximation bounds for $-\log(1 - t)$ on $(0, 1/2]$. -/
theorem neg_log_one_sub_corollaries {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    t ≤ -Real.log (1 - t) ∧ -Real.log (1 - t) ≤ 2 * t ∧ 0 ≤ -Real.log (1 - t) - t ∧
      -Real.log (1 - t) - t ≤ t ^ 2 ∧ |(-Real.log (1 - t))⁻¹ - (t⁻¹ - 1 / 2)| ≤ t := by
  have hb := neg_log_one_sub_bounds ht0.le ht1
  set κ := -Real.log (1 - t)
  have ht2 : t ^ 2 ≤ (1 / 2) * t := by nlinarith
  have ht3 : t ^ 3 ≤ (1 / 4) * t := by nlinarith [sq_nonneg t]
  have hκ_ge : t ≤ κ := by nlinarith [sq_nonneg t]
  have hκ_pos : 0 < κ := lt_of_lt_of_le ht0 hκ_ge
  let r : ℝ := κ - (t + t ^ 2 / 2)
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith [hb.1]
  have hr1 : r ≤ 2 / 3 * t ^ 3 := by dsimp only [r]; linarith [hb.2]
  have hnum : (t⁻¹ - 1 / 2) * κ - 1 = -t ^ 2 / 4 + (t⁻¹ - 1 / 2) * r := by
    rw [show κ = t + t ^ 2 / 2 + r by dsimp only [r]; ring]; field_simp [ht0.ne']; ring
  have htinv_nn : 0 ≤ t⁻¹ - 1 / 2 := by
    have : (2 : ℝ) ≤ t⁻¹ := by rw [le_inv_comm₀ (by positivity) ht0]; linarith
    linarith
  have hr_term : |(t⁻¹ - 1 / 2) * r| ≤ 2 / 3 * t ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg htinv_nn hr0)]
    have hinv_le : t⁻¹ - 1 / 2 ≤ t⁻¹ := by linarith
    exact (mul_le_mul hinv_le hr1 hr0 (by positivity)).trans_eq (by field_simp [ht0.ne'])
  have hnum_abs : |1 - (t⁻¹ - 1 / 2) * κ| ≤ t ^ 2 := by
    rw [abs_sub_comm, hnum]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg t), abs_of_nonneg (by positivity)]
    linarith [sq_nonneg t]
  have hinv_abs : |κ⁻¹ - (t⁻¹ - 1 / 2)| ≤ t := by
    rw [show κ⁻¹ - (t⁻¹ - 1 / 2) = (1 - (t⁻¹ - 1 / 2) * κ) / κ by
        field_simp [hκ_pos.ne', ht0.ne'], abs_div, abs_of_pos hκ_pos]
    exact (div_le_div₀ (sq_nonneg t) hnum_abs ht0 hκ_ge).trans_eq (by field_simp [ht0.ne'])
  exact ⟨hκ_ge, by linarith, by linarith, by nlinarith [sq_nonneg t], hinv_abs⟩

private lemma abs_log_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    |Real.log (1 - x)| ≤ 2 * x := by
  have h1x : 0 < 1 - x := by linarith
  have hinv : (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
    have hfrac : (1 - x)⁻¹ ≤ 1 + 2 * x := by rw [inv_le_iff_one_le_mul₀ h1x]; nlinarith
    exact hfrac.trans (by linarith [Real.add_one_le_exp (2 * x)])
  have hlog_inv : -Real.log (1 - x) ≤ 2 * x := by
    rw [← Real.log_inv]
    exact (Real.log_le_log (inv_pos.mpr h1x) hinv).trans_eq (Real.log_exp (2 * x))
  rw [abs_of_nonpos (Real.log_nonpos h1x.le (by linarith))]
  exact hlog_inv

private lemma abs_le_of_abs_hasDerivAt_le_pow {φ φ' : ℝ → ℝ} {d c : ℝ} {k : ℕ} (hd : 0 ≤ d)
    (h0 : φ 0 = 0) (hderiv : ∀ u ∈ Icc (0 : ℝ) d, HasDerivAt φ (φ' u) u)
    (hbound : ∀ u ∈ Icc (0 : ℝ) d, |φ' u| ≤ c * u ^ k) :
    ∀ u ∈ Icc (0 : ℝ) d, |φ u| ≤ c / (k + 1 : ℝ) * u ^ (k + 1) := by
  let g₁ : ℝ → ℝ := fun u ↦ c / (k + 1 : ℝ) * u ^ (k + 1) - φ u
  let g₂ : ℝ → ℝ := fun u ↦ c / (k + 1 : ℝ) * u ^ (k + 1) + φ u
  have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hd_pow : ∀ u : ℝ,
      HasDerivAt (fun x : ℝ ↦ c / (k + 1 : ℝ) * x ^ (k + 1)) (c * u ^ k) u := fun u ↦ by
    refine ((hasDerivAt_pow (k + 1) u).const_mul (c / (k + 1 : ℝ))).congr_deriv ?_
    push_cast; field_simp [hkpos.ne']
  have hd_g₁ : ∀ u ∈ Icc (0 : ℝ) d, HasDerivAt g₁ (c * u ^ k - φ' u) u := fun u hu ↦
    (hd_pow u).fun_sub (hderiv u hu)
  have hd_g₂ : ∀ u ∈ Icc (0 : ℝ) d, HasDerivAt g₂ (c * u ^ k + φ' u) u := fun u hu ↦
    (hd_pow u).fun_add (hderiv u hu)
  have hg₁_mono : MonotoneOn g₁ (Icc 0 d) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 d)
      (fun u hu ↦ (hd_g₁ u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd_g₁ u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        have hu' := interior_subset hu
        rw [(hd_g₁ u hu').deriv]; linarith [(abs_le.mp (hbound u hu')).2]
  have hg₂_mono : MonotoneOn g₂ (Icc 0 d) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 d)
      (fun u hu ↦ (hd_g₂ u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd_g₂ u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        have hu' := interior_subset hu
        rw [(hd_g₂ u hu').deriv]; linarith [(abs_le.mp (hbound u hu')).1]
  intro u hu
  have h1 := hg₁_mono ⟨le_rfl, hd⟩ hu hu.1
  have h2 := hg₂_mono ⟨le_rfl, hd⟩ hu hu.1
  simp only [g₁, g₂, h0, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, mul_zero, sub_zero, add_zero] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_taylor2_zero_le {g₀ g₁ g₂ g₃ : ℝ → ℝ} {d M : ℝ} (hd : 0 ≤ d)
    (hg0 : g₀ 0 = 0) (hg1 : g₁ 0 = 0) (hg2 : g₂ 0 = 0)
    (hd0 : ∀ u ∈ Icc (0 : ℝ) d, HasDerivAt g₀ (g₁ u) u)
    (hd1 : ∀ u ∈ Icc (0 : ℝ) d, HasDerivAt g₁ (g₂ u) u)
    (hd2 : ∀ u ∈ Icc (0 : ℝ) d, HasDerivAt g₂ (g₃ u) u)
    (hb3 : ∀ u ∈ Icc (0 : ℝ) d, |g₃ u| ≤ M) :
    |g₀ d| ≤ M / 6 * d ^ 3 := by
  have hb2 : ∀ u ∈ Icc (0 : ℝ) d, |g₂ u| ≤ M * u ^ 1 := fun u hu ↦ by
    simpa only [Nat.cast_zero, zero_add, div_one] using abs_le_of_abs_hasDerivAt_le_pow (k := 0)
      hd hg2 hd2 (fun v hv ↦ by simpa only [pow_zero, mul_one] using hb3 v hv) u hu
  have hb1 : ∀ u ∈ Icc (0 : ℝ) d, |g₁ u| ≤ M / 2 * u ^ 2 := fun u hu ↦ by
    simpa only [Nat.cast_one, one_add_one_eq_two] using
      abs_le_of_abs_hasDerivAt_le_pow (k := 1) hd hg1 hd1 hb2 u hu
  refine (abs_le_of_abs_hasDerivAt_le_pow (k := 2) hd hg0 hd0 hb1 d ⟨hd, le_rfl⟩).trans_eq ?_
  push_cast; ring

/-- Second-order Taylor remainder bound on $[a, \infty)$ under a uniform third-derivative bound. -/
theorem abs_taylor2_remainder_le {f₀ f₁ f₂ f₃ : ℝ → ℝ} {a x₀ x M : ℝ}
    (hx₀ : x₀ ∈ Ici a) (hx : x ∈ Ici a)
    (hd0 : ∀ t ∈ Ici a, HasDerivAt f₀ (f₁ t) t) (hd1 : ∀ t ∈ Ici a, HasDerivAt f₁ (f₂ t) t)
    (hd2 : ∀ t ∈ Ici a, HasDerivAt f₂ (f₃ t) t) (hb3 : ∀ t ∈ Ici a, |f₃ t| ≤ M) :
    |f₀ x - f₀ x₀ - f₁ x₀ * (x - x₀) - (1 / 2) * f₂ x₀ * (x - x₀) ^ 2| ≤
      M / 6 * |x - x₀| ^ 3 := by
  have ha_x₀ : a ≤ x₀ := mem_Ici.mp hx₀; have ha_x : a ≤ x := mem_Ici.mp hx
  let H : ℝ → ℝ := fun t ↦ f₀ t - f₀ x₀ - f₁ x₀ * (t - x₀) - (1 / 2) * f₂ x₀ * (t - x₀) ^ 2
  let H₁ : ℝ → ℝ := fun t ↦ f₁ t - f₁ x₀ - f₂ x₀ * (t - x₀)
  let H₂ : ℝ → ℝ := fun t ↦ f₂ t - f₂ x₀
  have hdH0 : ∀ t ∈ Ici a, HasDerivAt H (H₁ t) t := fun t ht ↦ by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - x₀) 1 t := (hasDerivAt_id t).sub_const x₀
    refine ((((hd0 t ht).sub_const (f₀ x₀)).fun_sub (hsub.const_mul (f₁ x₀))).fun_sub
      ((hsub.pow 2).const_mul ((1 / 2 : ℝ) * f₂ x₀))).congr_deriv ?_
    dsimp only [H₁]; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring
  have hdH1 : ∀ t ∈ Ici a, HasDerivAt H₁ (H₂ t) t := fun t ht ↦ by
    refine (((hd1 t ht).sub_const (f₁ x₀)).fun_sub
      (((hasDerivAt_id t).sub_const x₀).const_mul (f₂ x₀))).congr_deriv ?_
    dsimp only [H₂]; ring
  have hdH2 : ∀ t ∈ Ici a, HasDerivAt H₂ (f₃ t) t := fun t ht ↦ (hd2 t ht).sub_const (f₂ x₀)
  rcases le_total x₀ x with hle | hle
  · let d := x - x₀; have hd : 0 ≤ d := sub_nonneg.mpr hle
    have hmem : ∀ u ∈ Icc 0 d, x₀ + u ∈ Ici a := fun u hu ↦ by rw [mem_Ici]; linarith [hu.1]
    have hmain := abs_taylor2_zero_le (g₀ := fun u ↦ H (x₀ + u)) (g₁ := fun u ↦ H₁ (x₀ + u))
      (g₂ := fun u ↦ H₂ (x₀ + u)) (g₃ := fun u ↦ f₃ (x₀ + u)) hd (by simp [H]) (by simp [H₁])
      (by simp [H₂]) (fun u hu ↦ by simpa [Function.comp_def] using
        (hdH0 (x₀ + u) (hmem u hu)).comp u ((hasDerivAt_id u).const_add x₀))
      (fun u hu ↦ by simpa [Function.comp_def] using
        (hdH1 (x₀ + u) (hmem u hu)).comp u ((hasDerivAt_id u).const_add x₀))
      (fun u hu ↦ by simpa [Function.comp_def] using
        (hdH2 (x₀ + u) (hmem u hu)).comp u ((hasDerivAt_id u).const_add x₀))
      (fun u hu ↦ hb3 (x₀ + u) (hmem u hu))
    rw [show x₀ + d = x by dsimp only [d]; ring] at hmain
    dsimp only [H] at hmain; rwa [abs_of_nonneg hd]
  · let d := x₀ - x; have hd : 0 ≤ d := sub_nonneg.mpr hle
    have hmem : ∀ u ∈ Icc 0 d, x₀ - u ∈ Ici a := fun u hu ↦ by
      rw [mem_Ici]; dsimp only [d] at hu; linarith [hu.2]
    have hsub_d : ∀ u : ℝ, HasDerivAt (fun y : ℝ ↦ x₀ - y) (-1) u := fun u ↦
      (hasDerivAt_id u).const_sub x₀
    have hmain := abs_taylor2_zero_le (g₀ := fun u ↦ H (x₀ - u)) (g₁ := fun u ↦ -H₁ (x₀ - u))
      (g₂ := fun u ↦ H₂ (x₀ - u)) (g₃ := fun u ↦ -f₃ (x₀ - u)) hd (by simp [H]) (by simp [H₁])
      (by simp [H₂]) (fun u hu ↦ by simpa [Function.comp_def, mul_neg, mul_one] using
        (hdH0 (x₀ - u) (hmem u hu)).comp u (hsub_d u))
      (fun u hu ↦ by simpa [Function.comp_def, mul_neg, mul_one, neg_neg] using
        ((hdH1 (x₀ - u) (hmem u hu)).comp u (hsub_d u)).fun_neg)
      (fun u hu ↦ by simpa [Function.comp_def, mul_neg, mul_one] using
        (hdH2 (x₀ - u) (hmem u hu)).comp u (hsub_d u))
      (fun u hu ↦ by rw [abs_neg]; exact hb3 (x₀ - u) (hmem u hu))
    rw [show x₀ - d = x by dsimp only [d]; ring] at hmain
    dsimp only [H] at hmain; rwa [abs_sub_comm x x₀, abs_of_nonneg hd]

/-- First-order Taylor remainder bound for $w \mapsto -\log(1 - e^{-w})$ around $w = 1$ on
$[1, \infty)$. -/
theorem abs_neg_log_one_sub_exp_taylor1_le {z : ℝ} (hz : 1 ≤ z) :
    |(-Real.log (1 - Real.exp (-z)) - (-Real.log (1 - Real.exp (-1)))) -
      (-Real.exp (-1) / (1 - Real.exp (-1))) * (z - 1)| ≤
      (1 - Real.exp (-1))⁻¹ ^ 2 * (z - 1) ^ 2 := by
  set d₀ : ℝ := 1 - Real.exp (-1)
  have hd₀ : 0 < d₀ := one_sub_exp_neg_pos one_pos
  let H : ℝ → ℝ := fun w ↦ -Real.log (1 - Real.exp (-w)) + Real.log d₀ +
    (Real.exp (-1) / d₀) * (w - 1)
  let H₁ : ℝ → ℝ := fun w ↦ -Real.exp (-w) / (1 - Real.exp (-w)) + Real.exp (-1) / d₀
  have h1w_ge : ∀ w ∈ Ici (1 : ℝ), d₀ ≤ 1 - Real.exp (-w) := fun w hw ↦ by
    have hexp : Real.exp (-w) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (neg_le_neg hw)
    dsimp only [d₀]
    linarith
  have hdH : ∀ w ∈ Ici (1 : ℝ), HasDerivAt H (H₁ w) w := fun w hw ↦ by
    have h1w : 0 < 1 - Real.exp (-w) := lt_of_lt_of_le hd₀ (h1w_ge w hw)
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-w)) w := by
      refine (((hasDerivAt_neg w).exp).const_sub 1).congr_deriv ?_
      ring
    have hlog : HasDerivAt (fun u : ℝ ↦ -Real.log (1 - Real.exp (-u)))
        (-Real.exp (-w) / (1 - Real.exp (-w))) w := by
      simpa [neg_div] using (h1.log h1w.ne').fun_neg
    have hlin : HasDerivAt (fun u : ℝ ↦ (Real.exp (-1) / d₀) * (u - 1))
        (Real.exp (-1) / d₀) w := by
      simpa using (((hasDerivAt_id w).sub_const 1).const_mul (Real.exp (-1) / d₀))
    exact (hlog.add_const (Real.log d₀)).fun_add hlin
  have hdH₁ : ∀ w ∈ Ici (1 : ℝ),
      HasDerivAt H₁ (Real.exp (-w) / (1 - Real.exp (-w)) ^ 2) w := fun w hw ↦ by
    have h1w : 0 < 1 - Real.exp (-w) := lt_of_lt_of_le hd₀ (h1w_ge w hw)
    have hnum : HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-w)) w := by
      refine ((hasDerivAt_neg w).exp.fun_neg).congr_deriv ?_
      ring
    have hden : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-w)) w := by
      refine (((hasDerivAt_neg w).exp).const_sub 1).congr_deriv ?_
      ring
    refine ((hnum.fun_div hden h1w.ne').add_const (Real.exp (-1) / d₀)).congr_deriv ?_
    ring
  have hbH₁ : ∀ w ∈ Icc (1 : ℝ) z, |H₁ w| ≤ d₀⁻¹ ^ 2 * (z - 1) := fun w hw ↦ by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := H₁) (f' := fun u ↦ Real.exp (-u) / (1 - Real.exp (-u)) ^ 2) (s := Ici (1 : ℝ))
      (fun u hu ↦ (hdH₁ u hu).hasDerivWithinAt)
      (fun u hu ↦ by
        have hge := h1w_ge u hu
        have h1u : 0 < 1 - Real.exp (-u) := lt_of_lt_of_le hd₀ hge
        have hexp_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp hu])
        rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (sq_pos_of_pos h1u))]
        calc
          Real.exp (-u) / (1 - Real.exp (-u)) ^ 2 ≤ 1 / d₀ ^ 2 :=
            div_le_div₀ zero_le_one hexp_le (sq_pos_of_pos hd₀) (pow_le_pow_left₀ hd₀.le hge 2)
          _ = d₀⁻¹ ^ 2 := by rw [one_div, inv_pow])
      (convex_Ici 1) (le_rfl : (1 : ℝ) ∈ Ici 1) hw.1
    have hH₁1 : H₁ 1 = 0 := by
      dsimp only [H₁, d₀]
      ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hH₁1, sub_zero,
      abs_of_nonneg (sub_nonneg.mpr hw.1)] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hw.2 1) (by positivity))
  have hmvH := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := H) (f' := H₁) (s := Icc (1 : ℝ) z)
    (fun w hw ↦ (hdH w hw.1).hasDerivWithinAt)
    (fun w hw ↦ by simpa only [Real.norm_eq_abs] using hbH₁ w hw)
    (convex_Icc 1 z) ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩
  have hH1 : H 1 = 0 := by
    dsimp only [H, d₀]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hH1, sub_zero,
    abs_of_nonneg (sub_nonneg.mpr hz)] at hmvH
  refine le_trans ?_ (hmvH.trans_eq (by ring))
  refine le_of_eq (congrArg abs ?_)
  dsimp only [H, d₀]
  ring

private lemma sum_range_add_three_halves (K : ℕ) :
    (∑ j ∈ Finset.range K, ((j : ℝ) + 3 / 2)) = (K : ℝ) ^ 2 / 2 + (K : ℝ) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Finite-sum linear approximation of $\sum_{j=0}^{M-1} (-\log(1 - q^{N + 1 + j}))$ at
$N = M^4$ and $q = 1 - 1 / N$ for $M \ge 2$. -/
theorem sum_neg_log_q_pow_approx {M : ℕ} (hM : 2 ≤ M) :
    let N : ℕ := M ^ 4
    let q : ℝ := 1 - 1 / (N : ℝ)
    let d₀ : ℝ := 1 - Real.exp (-1)
    let g₁ : ℝ := Real.exp (-1) / d₀
    |(∑ j ∈ Finset.range M, (-Real.log (1 - q ^ (N + 1 + j)))) -
      (-(M : ℝ) * Real.log d₀ + (-g₁) * ((M : ℝ) ^ 2 / (2 * N) + (M : ℝ) / N))| ≤
      (2 * |g₁| + 16 * d₀⁻¹ ^ 2) * (M : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
  intro N q d₀ g₁
  have hN16 : 16 ≤ N := Nat.pow_le_pow_left hM 4
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hNge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hM_ge2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have ht_le : (1 : ℝ) / N ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hNpos two_pos]
    have h2N : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
    linarith
  have h1t_pos : 0 < q := by
    dsimp only [q]
    linarith [ht_le]
  have hκ_bnd := neg_log_one_sub_bounds (by positivity : (0 : ℝ) ≤ 1 / N) ht_le
  set κ : ℝ := -Real.log q
  set r_κ : ℝ := κ - (1 / (N : ℝ) + (1 / (N : ℝ)) ^ 2 / 2)
  have hr_κ0 : 0 ≤ r_κ := by
    dsimp only [r_κ, κ, q]
    linarith [hκ_bnd.1]
  have hr_κ1 : r_κ ≤ 2 / 3 * (1 / (N : ℝ)) ^ 3 := by
    dsimp only [r_κ, κ, q]
    linarith [hκ_bnd.2]
  let z : ℕ → ℝ := fun j ↦ ((N + 1 + j : ℕ) : ℝ) * κ
  have hterm : ∀ j ∈ Finset.range M,
      |(-Real.log (1 - q ^ (N + 1 + j)) - (-Real.log d₀)) -
        (-g₁) * (((j : ℝ) + 3 / 2) / N)| ≤
        (2 * |g₁| + 16 * d₀⁻¹ ^ 2) * (M : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
    intro j hj
    have hj_lt : j < M := Finset.mem_range.mp hj
    have hj_le : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj_lt
    have hpow_exp : q ^ (N + 1 + j) = Real.exp (-z j) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1t_pos]
      congr 1
      dsimp only [z, κ]
      ring
    rw [hpow_exp]
    set rem_z : ℝ := ((j : ℝ) + 1) / (2 * (N : ℝ) ^ 2) + ((N + 1 + j : ℕ) : ℝ) * r_κ
    have hz_sub : z j - 1 = ((j : ℝ) + 3 / 2) / N + rem_z := by
      have hκ_eq : κ = 1 / (N : ℝ) + (1 / (N : ℝ)) ^ 2 / 2 + r_κ := by
        dsimp only [r_κ]
        ring
      dsimp only [z, rem_z]
      rw [hκ_eq]
      push_cast
      field_simp [hNpos.ne']
      ring
    have hrem_nn : 0 ≤ rem_z := by
      dsimp only [rem_z]
      positivity
    have hz_ge1 : 1 ≤ z j := by linarith [show 0 ≤ ((j : ℝ) + 3 / 2) / N by positivity]
    have hrem_le : rem_z ≤ 2 * (M : ℝ) / (N : ℝ) ^ 2 := by
      have hNj : ((N + 1 + j : ℕ) : ℝ) ≤ 2 * N := by
        have hMN_le : M ≤ N := Nat.le_self_pow (by norm_num) M
        have hjN : j + 1 ≤ N := le_trans hj_lt hMN_le
        exact_mod_cast (show N + 1 + j ≤ 2 * N by omega)
      have hr_mul : ((N + 1 + j : ℕ) : ℝ) * r_κ ≤ 4 / (3 * (N : ℝ) ^ 2) := by
        calc
          ((N + 1 + j : ℕ) : ℝ) * r_κ ≤ (2 * N) * (2 / 3 * (1 / (N : ℝ)) ^ 3) :=
            mul_le_mul hNj hr_κ1 hr_κ0 (by positivity)
          _ = 4 / (3 * (N : ℝ) ^ 2) := by
            field_simp [hNpos.ne']
            ring
      have h1 : ((j : ℝ) + 1) / (2 * (N : ℝ) ^ 2) ≤ (M : ℝ) / (2 * (N : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hj_le (by positivity)
      have h2 : 4 / (3 * (N : ℝ) ^ 2) ≤ 3 * (M : ℝ) / (2 * (N : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      dsimp only [rem_z]
      linarith [show (M : ℝ) / (2 * (N : ℝ) ^ 2) + 3 * (M : ℝ) / (2 * (N : ℝ) ^ 2) =
        2 * (M : ℝ) / (N : ℝ) ^ 2 by ring]
    have hz_le : z j - 1 ≤ 4 * (M : ℝ) / N := by
      have h1 : ((j : ℝ) + 3 / 2) / N ≤ 2 * (M : ℝ) / N :=
        div_le_div_of_nonneg_right (by linarith) hNpos.le
      have h2 : 2 * (M : ℝ) / (N : ℝ) ^ 2 ≤ 2 * (M : ℝ) / N :=
        div_le_div_of_nonneg_left (by positivity) hNpos (by nlinarith)
      linarith [show 2 * (M : ℝ) / N + 2 * (M : ℝ) / N = 4 * (M : ℝ) / N by ring]
    have htay := abs_neg_log_one_sub_exp_taylor1_le hz_ge1
    have hsplit : (-Real.log (1 - Real.exp (-z j)) - (-Real.log d₀)) -
        (-g₁) * (((j : ℝ) + 3 / 2) / N) =
      ((-Real.log (1 - Real.exp (-z j)) - (-Real.log d₀)) - (-g₁) * (z j - 1)) +
        (-g₁) * rem_z := by
      rw [hz_sub]
      ring
    rw [hsplit]
    have hb1 : |((-Real.log (1 - Real.exp (-z j)) - (-Real.log d₀)) - (-g₁) * (z j - 1))| ≤
        16 * d₀⁻¹ ^ 2 * (M : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
      have hsq : (z j - 1) ^ 2 ≤ (4 * (M : ℝ) / N) ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr hz_ge1) hz_le 2
      have htay' : |(-Real.log (1 - Real.exp (-z j)) - (-Real.log d₀)) - (-g₁) * (z j - 1)| ≤
          d₀⁻¹ ^ 2 * (z j - 1) ^ 2 := by
        refine le_trans ?_ htay
        refine le_of_eq (congrArg abs ?_)
        dsimp only [d₀, g₁]
        ring
      exact (htay'.trans (mul_le_mul_of_nonneg_left hsq (by positivity))).trans_eq (by ring)
    have hb2 : |(-g₁) * rem_z| ≤ 2 * |g₁| * (M : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_nonneg hrem_nn]
      have hM_sq : 2 * (M : ℝ) / (N : ℝ) ^ 2 ≤ 2 * (M : ℝ) ^ 2 / (N : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left (hrem_le.trans hM_sq) (abs_nonneg g₁)).trans_eq (by ring)
    exact (abs_add_le _ _).trans (by linarith [show 16 * d₀⁻¹ ^ 2 * (M : ℝ) ^ 2 / (N : ℝ) ^ 2 +
      2 * |g₁| * (M : ℝ) ^ 2 / (N : ℝ) ^ 2 =
      (2 * |g₁| + 16 * d₀⁻¹ ^ 2) * (M : ℝ) ^ 2 / (N : ℝ) ^ 2 by ring])
  have hsum_main :
      (∑ j ∈ Finset.range M, (-Real.log d₀ + (-g₁) * (((j : ℝ) + 3 / 2) / N))) =
        -(M : ℝ) * Real.log d₀ + (-g₁) * ((M : ℝ) ^ 2 / (2 * N) + (M : ℝ) / N) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_div, sum_range_add_three_halves]
    ring
  rw [← hsum_main, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ j ∈ Finset.range M, |-Real.log (1 - q ^ (N + 1 + j)) -
        (-Real.log d₀ + (-g₁) * (((j : ℝ) + 3 / 2) / N))|
        ≤ ∑ _j ∈ Finset.range M, (2 * |g₁| + 16 * d₀⁻¹ ^ 2) * (M : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      refine le_trans ?_ (hterm j hj)
      exact le_of_eq (congrArg abs (by ring))
    _ = (2 * |g₁| + 16 * d₀⁻¹ ^ 2) * (M : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end Helpers

/-! ### Section 1: Positivity and Logarithmic Series of `qPochhammerInf` -/

section PositivityAndSeries

/-- For real $a < 1$ and $q \in [0, 1)$, the infinite $q$-Pochhammer symbol
`(a; q)_∞` (`TauCeti.qPochhammerInf a q`) is strictly positive. -/
theorem qPochhammerInf_pos_of_lt_one {a q : ℝ} (ha : a < 1) (hq : q ∈ Ico 0 1) :
    0 < TauCeti.qPochhammerInf a q := by
  have hq_norm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq.1]; exact hq.2
  have hle : 0 ≤ TauCeti.qPochhammerInf a q :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer (𝕜 := ℝ) hq_norm a)
      (Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos ha hq.1 hq.2.le m).le)
  have hne : TauCeti.qPochhammerInf a q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq_norm fun k _ ↦ by
      rcases le_or_gt 0 a with ha0 | ha0
      · linarith [(mul_le_of_le_one_right ha0 (pow_le_one₀ hq.1 hq.2.le (n := k))).trans_lt ha]
      · linarith [mul_nonpos_of_nonpos_of_nonneg ha0.le (pow_nonneg hq.1 k)]
  exact lt_of_le_of_ne' hle hne

/-- For $a, q \in [0, 1)$, the infinite $q$-Pochhammer symbol
`TauCeti.qPochhammerInf a q` is strictly positive. -/
theorem qPochhammerInf_pos_of_Ico {a q : ℝ} (ha : a ∈ Ico 0 1) (hq : q ∈ Ico 0 1) :
    0 < TauCeti.qPochhammerInf a q :=
  qPochhammerInf_pos_of_lt_one ha.2 hq

/-- For $A > 0$ and $\kappa > 0$, $(e^{-A}; e^{-\kappa})_\infty > 0$. -/
theorem qPochhammerInf_exp_neg_pos {A κ : ℝ} (hA : 0 < A) (hκ : 0 < κ) :
    0 < TauCeti.qPochhammerInf (Real.exp (-A)) (Real.exp (-κ)) :=
  qPochhammerInf_pos_of_Ico
    ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hA)⟩
    ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ)⟩

/-- Convergent logarithmic series
$\sum_{n=0}^\infty \log(1 - a q^n) = \log (a; q)_\infty$ for $a, q \in [0, 1)$. -/
theorem hasSum_log_qPochhammerInf_of_Ico {a q : ℝ} (ha : a ∈ Ico 0 1) (hq : q ∈ Ico 0 1) :
    HasSum (fun n : ℕ ↦ Real.log (1 - a * q ^ n)) (Real.log (TauCeti.qPochhammerInf a q)) := by
  have hq_norm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq.1]; exact hq.2
  have hterm_pos : ∀ k : ℕ, 0 < 1 - a * q ^ k := fun k ↦
    sub_pos.mpr ((mul_le_of_le_one_right ha.1 (pow_le_one₀ hq.1 hq.2.le)).trans_lt ha.2)
  have hnonneg : ∀ k : ℕ, 0 ≤ -Real.log (1 - a * q ^ k) := fun k ↦
    neg_nonneg.mpr (Real.log_nonpos (hterm_pos k).le
      (by linarith [mul_nonneg ha.1 (pow_nonneg hq.1 k)]))
  have hsum_eq : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, -Real.log (1 - a * q ^ k) = -Real.log (TauCeti.qPochhammer a q m) :=
    fun m ↦ by rw [Finset.sum_neg_distrib, ← Real.log_prod (fun k _ ↦ (hterm_pos k).ne'),
      TauCeti.qPochhammer_def]
  have htend := (Real.continuousAt_log (qPochhammerInf_pos_of_Ico ha hq).ne').tendsto.neg.comp
    (TauCeti.tendsto_qPochhammer hq_norm a)
  have hneg :=
    (hasSum_iff_tendsto_nat_of_nonneg hnonneg (-Real.log (TauCeti.qPochhammerInf a q))).mpr
      (htend.congr fun m ↦ (hsum_eq m).symm)
  simpa only [neg_neg] using hneg.neg

/-- Convergent logarithmic series
$\sum_{n=0}^\infty \log(1 - e^{-(A + n \kappa)}) = \log (e^{-A}; e^{-\kappa})_\infty$ for
$A, \kappa > 0$. -/
theorem hasSum_log_qPochhammerInf_exp_neg {A κ : ℝ} (hA : 0 < A) (hκ : 0 < κ) :
    HasSum (fun n : ℕ ↦ Real.log (1 - Real.exp (-(A + n * κ))))
      (Real.log (TauCeti.qPochhammerInf (Real.exp (-A)) (Real.exp (-κ)))) := by
  have ha : Real.exp (-A) ∈ Ico (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hA)⟩
  have hq : Real.exp (-κ) ∈ Ico (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ)⟩
  refine (hasSum_log_qPochhammerInf_of_Ico ha hq).congr_fun fun n ↦ ?_
  congr 2; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

end PositivityAndSeries

/-! ### Section 2: Real Modular Inversion and Proposition 4.1 -/

section SelfAsymptotics

/-- Real logarithmic modular inversion identity for $(e^{-y}; e^{-y})_\infty$ ($y > 0$). -/
theorem log_qPochhammerInf_exp_neg_self {y : ℝ} (hy : 0 < y) :
    Real.log (TauCeti.qPochhammerInf (Real.exp (-y)) (Real.exp (-y))) =
      -(Real.pi ^ 2 / (6 * y)) + y / 24 - (1 / 2) * Real.log (y / (2 * Real.pi)) +
        Real.log (TauCeti.qPochhammerInf (Real.exp (-4 * Real.pi ^ 2 / y))
          (Real.exp (-4 * Real.pi ^ 2 / y))) := by
  have hC := QSeries.inv_qPochhammerInf_cexp_neg_eq (z := (y : ℂ)) (by simpa using hy)
  let q₁ : ℝ := Real.exp (-y); let q₂ : ℝ := Real.exp (-4 * Real.pi ^ 2 / y)
  have hq₂_pos : 0 < TauCeti.qPochhammerInf q₂ q₂ := by
    have h4pi : 0 < 4 * Real.pi ^ 2 / y := div_pos (by positivity) hy
    rw [show q₂ = Real.exp (-(4 * Real.pi ^ 2 / y)) by dsimp only [q₂]; congr 1; ring]
    exact qPochhammerInf_exp_neg_pos h4pi h4pi
  have hq₁_abs : |q₁| < 1 := by rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
  have hq₂_abs : |q₂| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hy
  have hsqrt : ((y : ℂ) / (2 * Real.pi)) ^ ((1 : ℂ) / 2) =
      (Real.sqrt (y / (2 * Real.pi)) : ℂ) := by
    rw [show (y : ℂ) / (2 * Real.pi) = ((y / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
      show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity)]
    norm_num [Real.sqrt_eq_rpow]
  have hrealC : (((TauCeti.qPochhammerInf q₁ q₁)⁻¹ : ℝ) : ℂ) =
      ((Real.sqrt (y / (2 * Real.pi)) * Real.exp (Real.pi ^ 2 / (6 * y) - y / 24) *
        (TauCeti.qPochhammerInf q₂ q₂)⁻¹ : ℝ) : ℂ) := by
    calc
      (((TauCeti.qPochhammerInf q₁ q₁)⁻¹ : ℝ) : ℂ)
          = (TauCeti.qPochhammerInf (Complex.exp (-(y : ℂ))) (Complex.exp (-(y : ℂ))))⁻¹ := by
            rw [Complex.ofReal_inv, QSeries.qPochhammerInf_ofReal _ hq₁_abs, Complex.ofReal_exp,
              Complex.ofReal_neg]
      _ = ((y : ℂ) / (2 * Real.pi)) ^ ((1 : ℂ) / 2) *
            Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (y : ℂ)) - (y : ℂ) / 24) *
            (TauCeti.qPochhammerInf (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / (y : ℂ)))
              (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / (y : ℂ))))⁻¹ := hC
      _ = _ := by
            rw [hsqrt, show -4 * (Real.pi : ℂ) ^ 2 / (y : ℂ) =
                ((-4 * Real.pi ^ 2 / y : ℝ) : ℂ) by push_cast; rfl,
              ← Complex.ofReal_exp, ← QSeries.qPochhammerInf_ofReal _ hq₂_abs, ← Complex.ofReal_inv]
            push_cast; rfl
  have hinv := congrArg Inv.inv (Complex.ofReal_injective hrealC)
  rw [inv_inv, mul_inv, mul_inv, inv_inv] at hinv
  have hsqrt_pos : 0 < Real.sqrt (y / (2 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
  have hexp_pos : 0 < Real.exp (Real.pi ^ 2 / (6 * y) - y / 24) := Real.exp_pos _
  rw [hinv, Real.log_mul (mul_pos (inv_pos.mpr hsqrt_pos) (inv_pos.mpr hexp_pos)).ne' hq₂_pos.ne',
    Real.log_mul (inv_pos.mpr hsqrt_pos).ne' (inv_pos.mpr hexp_pos).ne',
    Real.log_inv, Real.log_inv, Real.log_exp, Real.log_sqrt (by positivity)]
  dsimp only [q₁, q₂]; ring

private lemma abs_log_qPochhammerInf_self_le_of_le_half {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    |Real.log (TauCeti.qPochhammerInf q q)| ≤ 4 * q := by
  have hq_mem : q ∈ Ico (0 : ℝ) 1 := ⟨hq0, by linarith⟩
  have hsum := hasSum_log_qPochhammerInf_of_Ico hq_mem hq_mem
  have hgeom : HasSum (fun n : ℕ ↦ -2 * (q * q ^ n)) (-2 * q / (1 - q)) := by
    convert (hasSum_geometric_of_lt_one hq0 hq_mem.2).mul_left (-2 * q) using 1
    · funext n; ring
    · ring
  have hterm_nonpos : ∀ n : ℕ, Real.log (1 - q * q ^ n) ≤ 0 := fun n ↦
    Real.log_nonpos (by nlinarith [pow_le_one₀ hq0 hq_mem.2.le (n := n)])
      (by nlinarith [pow_nonneg hq0 n])
  have hterm_ge : ∀ n : ℕ, -2 * (q * q ^ n) ≤ Real.log (1 - q * q ^ n) := fun n ↦ by
    have hle := abs_log_one_sub_le_two_mul (mul_nonneg hq0 (pow_nonneg hq0 n))
      ((mul_le_of_le_one_right hq0 (pow_le_one₀ hq0 hq_mem.2.le)).trans hq1)
    rw [abs_of_nonpos (hterm_nonpos n)] at hle; linarith
  have hlog_ge : -2 * q / (1 - q) ≤ Real.log (TauCeti.qPochhammerInf q q) := by
    rw [← hsum.tsum_eq, ← hgeom.tsum_eq]; exact hgeom.summable.tsum_le_tsum hterm_ge hsum.summable
  have hdiv : 2 * q / (1 - q) ≤ 4 * q :=
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * q) (by linarith)
      (by linarith : 1 / 2 ≤ 1 - q)).trans_eq (by ring)
  rw [abs_of_nonpos (by rw [← hsum.tsum_eq]; exact tsum_nonpos hterm_nonpos)]
  linarith [show -2 * q / (1 - q) = -(2 * q / (1 - q)) by ring]

/-- Uniform non-asymptotic remainder bound on
`Real.log (TauCeti.qPochhammerInf (exp (-y)) (exp (-y)))` for $0 < y \le 1$. -/
theorem abs_log_qPochhammerInf_exp_neg_self_sub_le {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    |Real.log (TauCeti.qPochhammerInf (Real.exp (-y)) (Real.exp (-y))) -
      (-(Real.pi ^ 2 / (6 * y)) + y / 24 - (1 / 2) * Real.log (y / (2 * Real.pi)))| ≤
      y / Real.pi ^ 2 := by
  rw [log_qPochhammerInf_exp_neg_self hy0,
    show -(Real.pi ^ 2 / (6 * y)) + y / 24 - (1 / 2) * Real.log (y / (2 * Real.pi)) +
        Real.log (TauCeti.qPochhammerInf (Real.exp (-4 * Real.pi ^ 2 / y))
          (Real.exp (-4 * Real.pi ^ 2 / y))) -
        (-(Real.pi ^ 2 / (6 * y)) + y / 24 - (1 / 2) * Real.log (y / (2 * Real.pi))) =
      Real.log (TauCeti.qPochhammerInf (Real.exp (-4 * Real.pi ^ 2 / y))
        (Real.exp (-4 * Real.pi ^ 2 / y))) by ring]
  set u : ℝ := 4 * Real.pi ^ 2 / y
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hu_ge : 36 ≤ u := (by nlinarith : (36 : ℝ) ≤ 4 * Real.pi ^ 2).trans
    (le_div_self (by positivity) hy0 hy1)
  have hexp_ge : 2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hq2_le : Real.exp (-u) ≤ 1 / 2 := by
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  rw [show -4 * Real.pi ^ 2 / y = -u by dsimp only [u]; ring]
  have h4 := abs_log_qPochhammerInf_self_le_of_le_half (Real.exp_pos _).le hq2_le
  have hexp_le_inv : Real.exp (-u) ≤ u⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
  exact (by linarith : |Real.log (TauCeti.qPochhammerInf (Real.exp (-u)) (Real.exp (-u)))| ≤
    4 * u⁻¹).trans_eq (by dsimp only [u]; field_simp [Real.pi_ne_zero, hy0.ne'])

/-- Non-asymptotic $O(N^{-1})$ remainder bound for $\log (1 - \beta / N; 1 - \beta / N)_\infty$
when $\beta > 0$ and $2 \beta \le N$. -/
theorem abs_log_qPochhammerInf_self_sub_le {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → 2 * β ≤ (N : ℝ) →
      |Real.log (TauCeti.qPochhammerInf (1 - β / N) (1 - β / N)) -
        (-(Real.pi ^ 2 / (6 * β)) * N + Real.pi ^ 2 / 12 -
          (1 / 2) * Real.log (β / (2 * Real.pi * N)))| ≤ C * (N : ℝ)⁻¹ := by
  refine ⟨(Real.pi ^ 2 / 6 + 1 / 12 + 1 / 2 + 2 / Real.pi ^ 2) * β, by positivity,
    fun N hN hβN ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set t : ℝ := β / (N : ℝ); set y : ℝ := -Real.log (1 - t)
  have ht0 : 0 < t := div_pos hβ hNpos
  have ht1 : t ≤ 1 / 2 := by rw [div_le_div_iff₀ hNpos two_pos]; linarith
  have hy_cor := neg_log_one_sub_corollaries ht0 ht1
  have hy0 : 0 < y := lt_of_lt_of_le ht0 hy_cor.1
  have hy1 : y ≤ 1 := hy_cor.2.1.trans (by linarith)
  rw [← show Real.exp (-y) = 1 - β / (N : ℝ) by
    dsimp only [y, t]; rw [neg_neg, Real.exp_log (by linarith)]]
  have hbase := abs_log_qPochhammerInf_exp_neg_self_sub_le hy0 hy1
  have hdiff_split :
      Real.log (TauCeti.qPochhammerInf (Real.exp (-y)) (Real.exp (-y))) -
        (-(Real.pi ^ 2 / (6 * β)) * N + Real.pi ^ 2 / 12 -
          (1 / 2) * Real.log (β / (2 * Real.pi * N))) =
        (Real.log (TauCeti.qPochhammerInf (Real.exp (-y)) (Real.exp (-y))) -
          (-(Real.pi ^ 2 / (6 * y)) + y / 24 - (1 / 2) * Real.log (y / (2 * Real.pi)))) +
        (-(Real.pi ^ 2 / 6) * (y⁻¹ - (t⁻¹ - 1 / 2)) + y / 24 -
          (1 / 2) * (Real.log (y / (2 * Real.pi)) - Real.log (β / (2 * Real.pi * N)))) := by
    have ht_inv : (N : ℝ) / β = t⁻¹ := by dsimp only [t]; rw [inv_div]
    have h1 : -(Real.pi ^ 2 / (6 * β)) * N + Real.pi ^ 2 / 12 =
        -(Real.pi ^ 2 / 6) * (t⁻¹ - 1 / 2) := by rw [← ht_inv]; ring
    linarith [h1, show -(Real.pi ^ 2 / (6 * y)) = -(Real.pi ^ 2 / 6) * y⁻¹ by ring]
  have hlog_ratio : |Real.log (y / (2 * Real.pi)) - Real.log (β / (2 * Real.pi * N))| ≤ t := by
    have harg : (y / (2 * Real.pi)) / (β / (2 * Real.pi * N)) = y / t := by
      dsimp only [t]; field_simp [Real.pi_ne_zero, hβ.ne', hNpos.ne']
    rw [← Real.log_div (by positivity) (by positivity), harg,
      abs_of_nonneg (Real.log_nonneg ((one_le_div ht0).mpr hy_cor.1))]
    have hyt_le : y / t ≤ 1 + t := by rw [div_le_iff₀ ht0]; linarith [hy_cor.2.2.2.1]
    linarith [Real.log_le_sub_one_of_pos (div_pos hy0 ht0)]
  have hterm1 : |-(Real.pi ^ 2 / 6) * (y⁻¹ - (t⁻¹ - 1 / 2))| ≤ Real.pi ^ 2 / 6 * t := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hy_cor.2.2.2.2 (by positivity)
  have hterm2 : |y / 24| ≤ 1 / 12 * t := by
    rw [abs_of_nonneg (by positivity)]; linarith [hy_cor.2.1]
  have hterm3 : |(1 / 2) * (Real.log (y / (2 * Real.pi)) - Real.log (β / (2 * Real.pi * N)))| ≤
      1 / 2 * t := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hlog_ratio (by positivity)
  have hy_div : y / Real.pi ^ 2 ≤ 2 / Real.pi ^ 2 * t := by
    have := div_le_div_of_nonneg_right hy_cor.2.1 (sq_nonneg Real.pi)
    linarith [show 2 * t / Real.pi ^ 2 = 2 / Real.pi ^ 2 * t by ring]
  rw [hdiff_split]
  have htri : ∀ a b c d : ℝ, |a + (b + c - d)| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦
    (abs_add_le _ _).trans (by linarith [abs_add_le b c, abs_sub (b + c) d])
  have hbound1 := htri
    (Real.log (TauCeti.qPochhammerInf (Real.exp (-y)) (Real.exp (-y))) -
      (-(Real.pi ^ 2 / (6 * y)) + y / 24 - (1 / 2) * Real.log (y / (2 * Real.pi))))
    (-(Real.pi ^ 2 / 6) * (y⁻¹ - (t⁻¹ - 1 / 2))) (y / 24)
    ((1 / 2) * (Real.log (y / (2 * Real.pi)) - Real.log (β / (2 * Real.pi * N))))
  have hring : (Real.pi ^ 2 / 6 + 1 / 12 + 1 / 2 + 2 / Real.pi ^ 2) * β * (N : ℝ)⁻¹ =
      2 / Real.pi ^ 2 * (β / N) + Real.pi ^ 2 / 6 * (β / N) + 1 / 12 * (β / N) +
        1 / 2 * (β / N) := by ring
  dsimp only [t] at hbound1 hy_div hterm1 hterm2 hterm3 ⊢
  linarith [hbase, hbound1, hterm1, hterm2, hterm3, hy_div, hring]

/-- For fixed $\beta > 0$ and $q = 1 - \beta / N$,
$\log (q; q)_\infty = -\frac{\pi^2}{6\beta} N + \frac{\pi^2}{12} -
\frac{1}{2}\log\frac{\beta}{2\pi N} + O(N^{-1})$ as $N \to \infty$. -/
theorem log_qPochhammerInf_self_asymptotics {β : ℝ} (hβ : 0 < β) :
    let q : ℕ → ℝ := fun N ↦ 1 - β / N
    (fun N : ℕ ↦ Real.log (TauCeti.qPochhammerInf (q N) (q N)) -
      (-(Real.pi ^ 2 / (6 * β)) * N + Real.pi ^ 2 / 12 -
        (1 / 2) * Real.log (β / (2 * Real.pi * N)))) =O[atTop] (fun N : ℕ ↦ (N : ℝ)⁻¹) := by
  intro q
  obtain ⟨C, _, hbound⟩ := abs_log_qPochhammerInf_self_sub_le hβ
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β)))] with N hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hβN : 2 * β ≤ (N : ℝ) :=
    (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
  have hinv : |(N : ℝ)⁻¹| = (N : ℝ)⁻¹ := abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
  simpa only [q, Real.norm_eq_abs, hinv] using hbound N hN1 hβN

end SelfAsymptotics

/-! ### Section 3: Euler–Maclaurin Bounds for $\log (e^{-A}; e^{-\kappa})_\infty$ -/

section EulerMaclaurinLog

/-- Derivative of $w \mapsto \mathrm{Li}_2(e^{-w})$ on $(0, \infty)$. -/
theorem hasDerivAt_polylog_two_exp_neg {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun w : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-w)))
      (Real.log (1 - Real.exp (-z))) z := by
  have hexp_ne : Real.exp (-z) ≠ 0 := Real.exp_ne_zero _
  have hexp_abs : |Real.exp (-z)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
  refine ((MultipleZeta.hasDerivAt_polylog_two hexp_ne hexp_abs).comp z
    (hasDerivAt_neg z).exp).congr_deriv ?_
  field_simp [hexp_ne]

/-- Improper integral evaluation
$\int_A^\infty \log(1 - e^{-z})\,dz = -\mathrm{Li}_2(e^{-A})$ for $A > 0$. -/
theorem tendsto_integral_log_one_sub_exp_neg {A : ℝ} (hA : 0 < A) :
    Tendsto (fun R : ℝ ↦ ∫ z in A..R, Real.log (1 - Real.exp (-z))) atTop
      (𝓝 (-MultipleZeta.polylog 2 (Real.exp (-A)))) := by
  have hev : ∀ᶠ R : ℝ in atTop, ∫ z in A..R, Real.log (1 - Real.exp (-z)) =
      MultipleZeta.polylog 2 (Real.exp (-R)) - MultipleZeta.polylog 2 (Real.exp (-A)) := by
    filter_upwards [eventually_ge_atTop A] with R hR
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun w : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-w))) ?_ ?_
    · intro z hz; rw [uIcc_of_le hR] at hz
      exact hasDerivAt_polylog_two_exp_neg (lt_of_lt_of_le hA hz.1)
    · have hcont : ContinuousOn (fun z : ℝ ↦ Real.log (1 - Real.exp (-z))) (Icc A R) :=
        ContinuousOn.log (continuous_const.sub (continuous_neg.rexp)).continuousOn
          fun z hz ↦ (one_sub_exp_neg_pos (lt_of_lt_of_le hA hz.1)).ne'
      exact hcont.intervalIntegrable_of_Icc hR
  have hpoly0 : ContinuousAt (MultipleZeta.polylog 2) 0 :=
    (MultipleZeta.continuousOn_polylog_of_two_le le_rfl).continuousAt
      (Icc_mem_nhds (by norm_num) (by norm_num))
  have hlim0 : Tendsto (fun R : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-R))) atTop (𝓝 0) := by
    have h0 := hpoly0.tendsto; rw [MultipleZeta.polylog_two_zero] at h0
    exact h0.comp (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have hsub := hlim0.sub_const (MultipleZeta.polylog 2 (Real.exp (-A)))
  rw [zero_sub] at hsub
  exact hsub.congr' (hev.mono fun _ h ↦ h.symm)

private lemma intervalIntegrable_periodicBernoulli_one_mul_unit {g : ℝ → ℝ} (k : ℤ)
    (hg : ContinuousOn g (Icc (k : ℝ) (k + 1))) :
    IntervalIntegrable (fun x ↦ periodicBernoulli 1 x * g x) volume (k : ℝ) (k + 1) := by
  have hk : (k : ℝ) ≤ k + 1 := by linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ (x - k - 1 / 2) * g x) (Icc (k : ℝ) (k + 1)) :=
    (((continuous_id.sub continuous_const).sub continuous_const).continuousOn).mul hg
  refine (hcont.intervalIntegrable_of_Icc hk).congr_ae ?_
  rw [uIoc_of_le hk, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
  have hfr : Int.fract x = x - k :=
    Int.fract_eq_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2], k, by ring⟩
  rw [periodicBernoulli_one_eq, hfr]

/-- **Uniform non-asymptotic Euler–Maclaurin bound** for $\log(e^{-A}; e^{-\kappa})_\infty$
($A, \kappa > 0$):
$$\left|\log(e^{-A}; e^{-\kappa})_\infty - \left(-\frac{\mathrm{Li}_2(e^{-A})}{\kappa} +
\frac{1}{2}\log(1 - e^{-A})\right)\right| \le \frac{\kappa e^{-A}}{2(1 - e^{-A})}.$$ -/
theorem abs_log_qPochhammerInf_exp_neg_sub_le {A κ : ℝ} (hA : 0 < A) (hκ : 0 < κ) :
    |Real.log (TauCeti.qPochhammerInf (Real.exp (-A)) (Real.exp (-κ))) -
      (-(MultipleZeta.polylog 2 (Real.exp (-A))) / κ +
        (1 / 2) * Real.log (1 - Real.exp (-A)))| ≤
      κ * Real.exp (-A) / (2 * (1 - Real.exp (-A))) := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 - Real.exp (-(A + x * κ)))
  let f' : ℝ → ℝ := fun x ↦ κ * Real.exp (-(A + x * κ)) / (1 - Real.exp (-(A + x * κ)))
  have h1e_pos : ∀ x ∈ Ici (0 : ℝ), 0 < 1 - Real.exp (-(A + x * κ)) := fun x hx ↦
    one_sub_exp_neg_pos (by linarith [mul_nonneg hx hκ.le])
  have hf_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt f (f' x) x := fun x hx ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ -(A + y * κ)) (-κ) x := by
      simpa using (((hasDerivAt_id x).mul_const κ).const_add A).fun_neg
    have h1sub : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-(A + y * κ)))
        (κ * Real.exp (-(A + x * κ))) x := by
      refine ((hlin.exp).const_sub 1).congr_deriv ?_; ring
    exact h1sub.log (h1e_pos x hx).ne'
  have hf'_cont : ContinuousOn f' (Ici (0 : ℝ)) :=
    (continuousOn_const.mul
      ((continuous_const.add (continuous_id.mul continuous_const)).neg.rexp).continuousOn).div
      (continuous_const.sub
        (continuous_const.add (continuous_id.mul continuous_const)).neg.rexp).continuousOn
      fun x hx ↦ (h1e_pos x hx).ne'
  have hf'_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ f' x := fun x hx ↦
    div_nonneg (mul_nonneg hκ.le (Real.exp_pos _).le) (h1e_pos x hx).le
  have hf'_anti : AntitoneOn f' (Ici (0 : ℝ)) := fun x hx y hy hxy ↦ by
    have hux := h1e_pos x hx
    have huy := h1e_pos y hy
    have hexp : Real.exp (-(A + y * κ)) ≤ Real.exp (-(A + x * κ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    dsimp only [f']
    rw [div_le_div_iff₀ huy hux]; nlinarith
  have hf_int : ∀ M : ℕ, ∫ x in (0 : ℝ)..(M : ℝ), f x =
      κ⁻¹ * MultipleZeta.polylog 2 (Real.exp (-(A + M * κ))) -
        κ⁻¹ * MultipleZeta.polylog 2 (Real.exp (-A)) := fun M ↦ by
    have hanti : ∀ x ∈ uIcc (0 : ℝ) (M : ℝ),
        HasDerivAt (fun w : ℝ ↦ κ⁻¹ * MultipleZeta.polylog 2 (Real.exp (-(A + w * κ))))
          (f x) x := fun x hx ↦ by
      rw [uIcc_of_le (Nat.cast_nonneg M)] at hx
      have harg : 0 < A + x * κ := by linarith [mul_nonneg hx.1 hκ.le]
      have hlin : HasDerivAt (fun w : ℝ ↦ A + w * κ) κ x := by
        simpa using ((hasDerivAt_id x).mul_const κ).const_add A
      refine (((hasDerivAt_polylog_two_exp_neg harg).comp x hlin).const_mul κ⁻¹).congr_deriv ?_
      dsimp only [f]; field_simp [hκ.ne']
    have hcont_f : ContinuousOn f (Icc (0 : ℝ) M) := fun x hx ↦
      (hf_deriv x hx.1).continuousAt.continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
      (hcont_f.intervalIntegrable_of_Icc (Nat.cast_nonneg M))]
    simp only [zero_mul, add_zero]
  have hunit_bound : ∀ k : ℕ,
      |∫ x in (k : ℝ)..(k + 1), periodicBernoulli 1 x * f' x| ≤
        (1 / 2) * (f' k - f' (k + 1)) := fun k ↦ by
    have hk_le : (k : ℝ) ≤ k + 1 := by linarith
    have hk_sub : Icc (k : ℝ) (k + 1) ⊆ Ici 0 := fun x hx ↦ (Nat.cast_nonneg k).trans hx.1
    have hint1 : IntervalIntegrable (fun x ↦ periodicBernoulli 1 x * f' x) volume
        (k : ℝ) (k + 1) :=
      intervalIntegrable_periodicBernoulli_one_mul_unit (k : ℤ) (hf'_cont.mono hk_sub)
    have hint0 : IntervalIntegrable (fun x ↦ periodicBernoulli 1 x * f' k) volume
        (k : ℝ) (k + 1) :=
      intervalIntegrable_periodicBernoulli_one_mul_unit (k : ℤ) continuousOn_const
    have hzero : ∫ x in (k : ℝ)..(k + 1), periodicBernoulli 1 x * f' k = 0 := by
      rw [intervalIntegral.integral_mul_const]
      have hi := integral_periodicBernoulli_intCast_succ (n := 1) le_rfl (k : ℤ)
      norm_cast at hi ⊢; rw [hi, zero_mul]
    rw [show ∫ x in (k : ℝ)..(k + 1), periodicBernoulli 1 x * f' x =
        ∫ x in (k : ℝ)..(k + 1), periodicBernoulli 1 x * (f' x - f' k) by
      rw [← sub_zero (∫ x in (k : ℝ)..(k + 1), periodicBernoulli 1 x * f' x), ← hzero,
        ← intervalIntegral.integral_sub hint1 hint0]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring]
    have hint_diff : IntervalIntegrable (fun x ↦ periodicBernoulli 1 x * (f' x - f' k)) volume
        (k : ℝ) (k + 1) := by simpa only [mul_sub] using hint1.sub hint0
    refine (intervalIntegral.abs_integral_le_integral_abs hk_le).trans ?_
    have hmono := intervalIntegral.integral_mono_on hk_le hint_diff.norm intervalIntegrable_const
      fun x hx ↦ by
        have hfx := hf'_anti (Nat.cast_nonneg k) (hk_sub hx) hx.1
        have hfk1 := hf'_anti (hk_sub hx) (show 0 ≤ (k : ℝ) + 1 by positivity) hx.2
        have hdiff_abs : |f' x - f' k| ≤ f' k - f' (k + 1) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hfx)]; linarith
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_periodicBernoulli_one_le x) hdiff_abs (abs_nonneg _) (by norm_num)
    simpa only [Real.norm_eq_abs, intervalIntegral.integral_const, add_sub_cancel_left,
      smul_eq_mul, one_mul] using hmono
  have hrem_bound : ∀ M : ℕ,
      |∫ x in (0 : ℝ)..(M : ℝ), periodicBernoulli 1 x * f' x| ≤ (1 / 2) * f' 0 := fun M ↦ by
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals (n := M)
      (a := fun k : ℕ ↦ (k : ℝ)) (f := fun x ↦ periodicBernoulli 1 x * f' x) fun k _ ↦ by
        simpa using intervalIntegrable_periodicBernoulli_one_mul_unit (k : ℤ)
          (hf'_cont.mono fun x hx ↦ (Nat.cast_nonneg k).trans (by simpa using hx.1))
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at hsplit
    have htel := Finset.sum_range_sub' (fun k : ℕ ↦ f' (k : ℝ)) M; push_cast at htel
    rw [← hsplit]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hunit_bound k).trans
      (by rw [← Finset.mul_sum, htel]; linarith [hf'_nonneg (M : ℝ) (Nat.cast_nonneg M)]))
  have hEM_step : ∀ M : ℕ,
      |(∑ n ∈ Finset.range (M + 1), f n - (1 / 2) * f 0) -
        ((∫ x in (0 : ℝ)..(M : ℝ), f x) + f M / 2)| ≤ (1 / 2) * f' 0 := fun M ↦ by
    have hEM := trapezoidal_euler_maclaurin_first_order_derivChain (a := (0 : ℤ)) (b := (M : ℤ))
      (Int.natCast_nonneg M) (fun x hx ↦ hf_deriv x (by simpa using hx.1))
      (hf'_cont.mono fun x hx ↦ by simpa using hx.1)
    have hsum_Ioc : ∑ k ∈ Finset.range M, f ((k + 1 : ℕ) : ℝ) =
        ∑ n ∈ Finset.Ioc (0 : ℤ) (M : ℤ), f (n : ℝ) :=
      Finset.sum_nbij (fun k : ℕ ↦ (k + 1 : ℤ))
        (fun k hk ↦ by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ioc]; omega)
        (fun _ _ _ _ heq ↦ Int.ofNat.inj (add_right_cancel (by dsimp only at heq; exact heq)))
        (fun n hn ↦ by
          simp only [Finset.mem_coe, Finset.mem_Ioc] at hn
          have hto : ((n - 1).toNat : ℤ) = n - 1 := Int.toNat_of_nonneg (by omega)
          exact ⟨(n - 1).toNat, by simp only [Finset.mem_coe, Finset.mem_range]; omega,
            by dsimp only; rw [hto]; ring⟩)
        (fun k _ ↦ by push_cast; rfl)
    have hrange : ∑ n ∈ Finset.range (M + 1), f n =
        f 0 + ∑ k ∈ Finset.range M, f (k + 1 : ℕ) := by
      rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]; ring
    simp only [Int.cast_zero, Int.cast_natCast] at hEM
    rw [hrange, hsum_Ioc, show (f 0 + ∑ n ∈ Finset.Ioc (0 : ℤ) (M : ℤ), f (n : ℝ) -
        (1 / 2) * f 0) - ((∫ x in (0 : ℝ)..(M : ℝ), f x) + f M / 2) =
      ∫ x in (0 : ℝ)..(M : ℝ), periodicBernoulli 1 x * f' x by linarith]
    exact hrem_bound M
  have hsum_log := hasSum_log_qPochhammerInf_exp_neg hA hκ
  have htend_sum : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (M + 1), f n) atTop
      (𝓝 (Real.log (TauCeti.qPochhammerInf (Real.exp (-A)) (Real.exp (-κ))))) := by
    have hneg_nn : ∀ n : ℕ, 0 ≤ -f n := fun n ↦ neg_nonneg.mpr
      (Real.log_nonpos (h1e_pos (n : ℝ) (Nat.cast_nonneg n)).le
        (by linarith [Real.exp_pos (-(A + n * κ))]))
    have ht_neg := (hasSum_iff_tendsto_nat_of_nonneg hneg_nn
      (-Real.log (TauCeti.qPochhammerInf (Real.exp (-A)) (Real.exp (-κ))))).mp hsum_log.neg
    exact (by simpa only [Finset.sum_neg_distrib, neg_neg] using ht_neg.neg :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n) atTop _).comp (tendsto_add_atTop_nat 1)
  have htend_expM : Tendsto (fun M : ℕ ↦ Real.exp (-(A + M * κ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hκ)))
  have htend_fM : Tendsto (fun M : ℕ ↦ f M) atTop (𝓝 0) := by
    have h1e : Tendsto (fun M : ℕ ↦ 1 - Real.exp (-(A + M * κ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub htend_expM
    simpa only [f, Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1e
  have hpoly0 : ContinuousAt (MultipleZeta.polylog 2) 0 :=
    (MultipleZeta.continuousOn_polylog_of_two_le le_rfl).continuousAt
      (Icc_mem_nhds (by norm_num) (by norm_num))
  have htend_polyM : Tendsto (fun M : ℕ ↦ MultipleZeta.polylog 2 (Real.exp (-(A + M * κ))))
      atTop (𝓝 0) := by
    have h0 := hpoly0.tendsto; rw [MultipleZeta.polylog_two_zero] at h0; exact h0.comp htend_expM
  have htend_int : Tendsto (fun M : ℕ ↦ ∫ x in (0 : ℝ)..(M : ℝ), f x) atTop
      (𝓝 (-(MultipleZeta.polylog 2 (Real.exp (-A))) / κ)) := by
    simp_rw [hf_int]
    have h := (htend_polyM.const_mul κ⁻¹).sub_const (κ⁻¹ * MultipleZeta.polylog 2 (Real.exp (-A)))
    rw [mul_zero, zero_sub] at h
    exact (show -(κ⁻¹ * MultipleZeta.polylog 2 (Real.exp (-A))) =
      -(MultipleZeta.polylog 2 (Real.exp (-A))) / κ by
      rw [div_eq_mul_inv, neg_mul_eq_mul_neg, mul_comm κ⁻¹]) ▸ h
  have htend_diff : Tendsto (fun M : ℕ ↦
      |(∑ n ∈ Finset.range (M + 1), f n - (1 / 2) * f 0) -
        ((∫ x in (0 : ℝ)..(M : ℝ), f x) + f M / 2)|) atTop
      (𝓝 |Real.log (TauCeti.qPochhammerInf (Real.exp (-A)) (Real.exp (-κ))) -
        (-(MultipleZeta.polylog 2 (Real.exp (-A))) / κ +
          (1 / 2) * Real.log (1 - Real.exp (-A)))|) := by
    have hlim := ((htend_sum.sub_const ((1 / 2) * f 0)).sub
      (htend_int.add (htend_fM.div_const 2))).abs
    rwa [show |Real.log (TauCeti.qPochhammerInf (Real.exp (-A)) (Real.exp (-κ))) -
          (1 / 2) * f 0 - (-MultipleZeta.polylog 2 (Real.exp (-A)) / κ + 0 / 2)| =
        |Real.log (TauCeti.qPochhammerInf (Real.exp (-A)) (Real.exp (-κ))) -
          (-(MultipleZeta.polylog 2 (Real.exp (-A))) / κ +
            (1 / 2) * Real.log (1 - Real.exp (-A)))| by
      congr 1; dsimp only [f]; simp only [zero_mul, add_zero, zero_div]; ring] at hlim
  refine (le_of_tendsto htend_diff (Eventually.of_forall hEM_step)).trans_eq ?_
  dsimp only [f']; simp only [zero_mul, add_zero]; field_simp [(one_sub_exp_neg_pos hA).ne']

/-- For $q \in [0, 1)$, $m \mapsto (q^{m + 1}; q)_\infty$ is monotone increasing. -/
theorem monotone_qPochhammerInf_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Monotone (fun m : ℕ ↦ TauCeti.qPochhammerInf (q ^ (m + 1)) q) := by
  intro m n hmn
  have hq_norm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq0]
    exact hq1
  refine le_of_tendsto_of_tendsto'
    (TauCeti.tendsto_qPochhammer (𝕜 := ℝ) hq_norm (q ^ (m + 1)))
    (TauCeti.tendsto_qPochhammer (𝕜 := ℝ) hq_norm (q ^ (n + 1))) fun K ↦ ?_
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
  refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) fun k _ ↦ ?_
  · exact sub_nonneg.mpr ((mul_le_mul (pow_le_one₀ hq0 hq1.le) (pow_le_one₀ hq0 hq1.le)
      (pow_nonneg hq0 k) zero_le_one).trans_eq (one_mul 1))
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hq0 hq1.le (Nat.add_le_add_right hmn 1)) (pow_nonneg hq0 k)) 1

/-- Logarithmic telescoping identity
$\log(q^{N + M + 1}; q)_\infty - \log(q^{N + 1}; q)_\infty =
\sum_{j=0}^{M-1} (-\log(1 - q^{N + 1 + j}))$ for $0 \le q < 1$. -/
theorem log_qPochhammerInf_pow_add_sub_eq_sum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N M : ℕ) :
    Real.log (TauCeti.qPochhammerInf (q ^ (N + M + 1)) q) -
        Real.log (TauCeti.qPochhammerInf (q ^ (N + 1)) q) =
      ∑ j ∈ Finset.range M, (-Real.log (1 - q ^ (N + 1 + j))) := by
  have hq_norm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq0]
    exact hq1
  have hmul_poch := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq_norm (q ^ (N + 1)) M
  rw [← pow_add, show N + 1 + M = N + M + 1 by omega] at hmul_poch
  have hpoch_pos : 0 < TauCeti.qPochhammer (q ^ (N + 1)) q M :=
    TauCeti.qPochhammer_pos (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero N)) hq0 hq1.le M
  have hinf_pos : 0 < TauCeti.qPochhammerInf (q ^ (N + M + 1)) q :=
    qPochhammerInf_pos_of_Ico ⟨pow_nonneg hq0 _, pow_lt_one₀ hq0 hq1 (by omega)⟩ ⟨hq0, hq1⟩
  have hlog_poch : Real.log (TauCeti.qPochhammer (q ^ (N + 1)) q M) =
      ∑ j ∈ Finset.range M, Real.log (1 - q ^ (N + 1 + j)) := by
    rw [TauCeti.qPochhammer_def, Real.log_prod fun j _ ↦ ?_]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← pow_add]
    · exact (sub_pos.mpr (by
        rw [← pow_add]
        exact pow_lt_one₀ hq0 hq1 (by omega))).ne'
  rw [hmul_poch, Real.log_mul hpoch_pos.ne' hinf_pos.ne', hlog_poch, Finset.sum_neg_distrib]
  ring

/-- First-order logarithmic limit
$\lim_{N \to \infty} \frac{1}{N} \log (1 - \beta / N; 1 - \beta / N)_\infty =
-\frac{\pi^2}{6 \beta}$ for $\beta > 0$. -/
theorem tendsto_one_div_mul_log_qPochhammerInf_self {β : ℝ} (hβ : 0 < β) :
    let q : ℕ → ℝ := fun N ↦ 1 - β / N
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (TauCeti.qPochhammerInf (q N) (q N))) atTop
      (𝓝 (-Real.pi ^ 2 / (6 * β))) := by
  intro q
  obtain ⟨C, _, hbound⟩ := abs_log_qPochhammerInf_self_sub_le hβ
  have hinv_nat : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  rw [← tendsto_sub_nhds_zero_iff]
  have hdom : Tendsto (fun N : ℕ ↦
      C * (N : ℝ)⁻¹ ^ 2 + (Real.pi ^ 2 / 12 + (1 / 2) * |Real.log (β / (2 * Real.pi * N))|) *
        (N : ℝ)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ C * (N : ℝ)⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa using (hinv_nat.pow 2).const_mul C
    have hlog_div : Tendsto (fun N : ℕ ↦ Real.log (β / (2 * Real.pi * N)) / N) atTop (𝓝 0) := by
      have hlog_N : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / N) atTop (𝓝 0) := by
        refine ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
          tendsto_natCast_atTop_atTop).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N _
        simp
      have hconst_N : Tendsto (fun N : ℕ ↦ Real.log (β / (2 * Real.pi)) / N) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hinv_nat.const_mul (Real.log (β / (2 * Real.pi)))
      simpa only [sub_zero] using (hconst_N.sub hlog_N).congr' (by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        rw [show β / (2 * Real.pi * N) = (β / (2 * Real.pi)) / N by ring,
          Real.log_div (by positivity) hNpos.ne', sub_div])
    have h2 : Tendsto (fun N : ℕ ↦ (Real.pi ^ 2 / 12 +
        (1 / 2) * |Real.log (β / (2 * Real.pi * N))|) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
      have ha : Tendsto (fun N : ℕ ↦ (Real.pi ^ 2 / 12) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using hinv_nat.const_mul (Real.pi ^ 2 / 12)
      have hb : Tendsto (fun N : ℕ ↦ (1 / 2) * |Real.log (β / (2 * Real.pi * N)) / N|) atTop
          (𝓝 0) := by
        simpa using hlog_div.abs.const_mul (1 / 2 : ℝ)
      simpa only [add_zero] using (ha.add hb).congr' (by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        rw [abs_div, abs_of_pos hNpos, div_eq_mul_inv]
        ring)
    simpa only [add_zero] using h1.add h2
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β)))] with N hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hβN : 2 * β ≤ (N : ℝ) :=
    (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hb := hbound N hN1 hβN
  rw [Real.norm_eq_abs]
  rw [show (N : ℝ)⁻¹ * Real.log (TauCeti.qPochhammerInf (q N) (q N)) - -Real.pi ^ 2 / (6 * β) =
      (N : ℝ)⁻¹ * (Real.log (TauCeti.qPochhammerInf (q N) (q N)) -
        (-(Real.pi ^ 2 / (6 * β)) * N + Real.pi ^ 2 / 12 -
          (1 / 2) * Real.log (β / (2 * Real.pi * N)))) +
      (Real.pi ^ 2 / 12 - (1 / 2) * Real.log (β / (2 * Real.pi * N))) * (N : ℝ)⁻¹ by
      dsimp only [q]
      field_simp [hNpos.ne', hβ.ne']
      ring]
  refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hNpos.le)).trans_eq (by ring)
  · rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hNpos.le)
    exact (abs_sub _ _).trans (by
      rw [abs_of_pos (by positivity : 0 < Real.pi ^ 2 / 12),
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)])

/-- Derivative chain and uniform bounds on $[a_0, \infty)$ ($a_0 > 0$) for
$F(z) = -\mathrm{Li}_2(e^{-z})$ and $g(z) = \log(1 - e^{-z})$. -/
theorem exp_derivChain_bounds {a₀ : ℝ} (ha₀ : 0 < a₀) :
    let d₀ : ℝ := 1 - Real.exp (-a₀)
    let F : ℝ → ℝ := fun z ↦ -MultipleZeta.polylog 2 (Real.exp (-z))
    let g : ℝ → ℝ := fun z ↦ Real.log (1 - Real.exp (-z))
    let g₁ : ℝ → ℝ := fun z ↦ Real.exp (-z) / (1 - Real.exp (-z))
    let g₂ : ℝ → ℝ := fun z ↦ -Real.exp (-z) / (1 - Real.exp (-z)) ^ 2
    0 < d₀ ∧ (∀ z ∈ Ici a₀, d₀ ≤ 1 - Real.exp (-z)) ∧
      (∀ z ∈ Ici a₀, HasDerivAt F (-g z) z) ∧ (∀ z ∈ Ici a₀, HasDerivAt g (g₁ z) z) ∧
      (∀ z ∈ Ici a₀, HasDerivAt (fun w ↦ -g w) (-g₁ z) z) ∧
      (∀ z ∈ Ici a₀, HasDerivAt (fun w ↦ -g₁ w) (-g₂ z) z) ∧
      (∀ z ∈ Ici a₀, |g₁ z| ≤ d₀⁻¹) ∧ (∀ z ∈ Ici a₀, |-g₂ z| ≤ d₀⁻¹ ^ 2) := by
  intro d₀ F g g₁ g₂
  have hd₀ : 0 < d₀ := one_sub_exp_neg_pos ha₀
  have hd₀_le : ∀ z ∈ Ici a₀, d₀ ≤ 1 - Real.exp (-z) := fun z hz ↦ by
    have hexp : Real.exp (-z) ≤ Real.exp (-a₀) := Real.exp_le_exp.mpr (neg_le_neg hz)
    dsimp only [d₀]
    linarith
  have hd_F : ∀ z ∈ Ici a₀, HasDerivAt F (-g z) z := fun z hz ↦
    (hasDerivAt_polylog_two_exp_neg (lt_of_lt_of_le ha₀ hz)).neg
  have hd_g : ∀ z ∈ Ici a₀, HasDerivAt g (g₁ z) z := fun z hz ↦
    (by simpa using ((hasDerivAt_neg z).exp).const_sub 1 :
      HasDerivAt (fun w : ℝ ↦ 1 - Real.exp (-w)) (Real.exp (-z)) z).log
      (one_sub_exp_neg_pos (lt_of_lt_of_le ha₀ hz)).ne'
  have hd_neg_g₁ : ∀ z ∈ Ici a₀, HasDerivAt (fun w ↦ -g₁ w) (-g₂ z) z := fun z hz ↦ by
    have h1e := one_sub_exp_neg_pos (lt_of_lt_of_le ha₀ hz)
    have hnum : HasDerivAt (fun w : ℝ ↦ Real.exp (-w)) (-Real.exp (-z)) z := by
      simpa using (hasDerivAt_neg z).exp
    have hden : HasDerivAt (fun w : ℝ ↦ 1 - Real.exp (-w)) (Real.exp (-z)) z := by
      simpa using ((hasDerivAt_neg z).exp).const_sub 1
    refine ((hnum.fun_div hden h1e.ne').fun_neg).congr_deriv ?_
    dsimp only [g₂]
    field_simp [h1e.ne']
    ring
  have hg₁_bound : ∀ z ∈ Ici a₀, |g₁ z| ≤ d₀⁻¹ := fun z hz ↦ by
    have h1e := one_sub_exp_neg_pos (lt_of_lt_of_le ha₀ hz)
    have hexp_le : Real.exp (-z) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [lt_of_lt_of_le ha₀ hz])
    dsimp only [g₁]
    rw [abs_of_nonneg (div_nonneg (Real.exp_pos _).le h1e.le), div_eq_mul_inv]
    exact (mul_le_of_le_one_left (inv_nonneg.mpr h1e.le) hexp_le).trans
      (inv_anti₀ hd₀ (hd₀_le z hz))
  have hg₂_bound : ∀ z ∈ Ici a₀, |-g₂ z| ≤ d₀⁻¹ ^ 2 := fun z hz ↦ by
    have h1e := one_sub_exp_neg_pos (lt_of_lt_of_le ha₀ hz)
    have hexp_le : Real.exp (-z) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [lt_of_lt_of_le ha₀ hz])
    dsimp only [g₂]
    rw [neg_div, neg_neg, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _)),
      div_eq_mul_inv, ← inv_pow]
    exact (mul_le_of_le_one_left (by positivity) hexp_le).trans
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ hd₀ (hd₀_le z hz)) 2)
  exact ⟨hd₀, hd₀_le, hd_F, hd_g, fun z hz ↦ (hd_g z hz).fun_neg, hd_neg_g₁, hg₁_bound, hg₂_bound⟩

/-- Eight-term remainder combination bound for the uniform $q$-Pochhammer Euler–Maclaurin
expansion. -/
theorem abs_EM_split_bound
    {β δ Npos η κ d₀ C_Δ C₁ C_B Fz₀ gz₀ g₁z₀ Δ R_F E_κ E_Δ B_Δ gDiff : ℝ}
    (hβ : 0 < β) (hNpos : 0 < Npos) (hNge1 : 1 ≤ Npos) (hκ_pos : 0 < κ) (hd₀ : 0 < d₀)
    (hC_Δ : 0 ≤ C_Δ) (hC₁ : 0 ≤ C₁) (hC_B : 0 ≤ C_B)
    (hκ_inv_le : κ⁻¹ ≤ Npos / β) (hη_le : |η| ≤ (δ / 2) * Npos)
    (hΔ_bound : |Δ| ≤ C₁ * ((|η| + 1) / Npos)) (hRF_bound : |R_F| ≤ d₀⁻¹ ^ 2 / 6 * |Δ| ^ 3)
    (hE_κ_bound : |E_κ| ≤ β * Npos⁻¹) (hE_κ_half : |-1 / 2 + E_κ| ≤ 1)
    (hE_Δ_bound : |E_Δ| ≤ C_Δ * ((|η| + 1) / Npos ^ 2))
    (hB_Δ_bound : |B_Δ| ≤ C_B * Npos⁻¹) (hg_diff : gDiff ≤ d₀⁻¹ * |Δ|) :
    |R_F * κ⁻¹| + |Fz₀ * E_κ| + |gz₀ * E_Δ * (Npos / β)| + |gz₀ * Δ * (-1 / 2 + E_κ)| +
        |g₁z₀ * η * B_Δ| + |(1 / 2) * g₁z₀ * B_Δ ^ 2 * (Npos / β)| +
        |(1 / 2) * g₁z₀ * Δ ^ 2 * (-1 / 2 + E_κ)| + (1 / 2) * gDiff ≤
      (|Fz₀| * β + |gz₀| * C_Δ / β + |gz₀| * C₁ + |g₁z₀| * C_B +
        (1 / 2) * |g₁z₀| * C_B ^ 2 / β + (1 / 2) * |g₁z₀| * C₁ ^ 2 * (δ / 2 + 1) +
        (1 / 2) * d₀⁻¹ * C₁ + (d₀⁻¹ ^ 2 / 6) * (4 * C₁ ^ 3 / β)) *
        (Npos⁻¹ + |η| / Npos + |η| ^ 3 / Npos ^ 2) := by
  set Err : ℝ := Npos⁻¹ + |η| / Npos + |η| ^ 3 / Npos ^ 2
  have hηN_nn : 0 ≤ |η| / Npos := div_nonneg (abs_nonneg η) hNpos.le
  have hη3_nn : 0 ≤ |η| ^ 3 / Npos ^ 2 := by positivity
  have hNinv_le : Npos⁻¹ ≤ Err := by
    dsimp only [Err]
    linarith
  have hηN_le : |η| / Npos ≤ Err := by
    dsimp only [Err]
    linarith [inv_nonneg.mpr hNpos.le]
  have hη1_Err : (|η| + 1) / Npos ≤ Err := by
    rw [add_div, one_div]
    dsimp only [Err]
    linarith
  have hη1_divN : (|η| + 1) / Npos ≤ δ / 2 + 1 := by
    rw [div_le_iff₀ hNpos]
    nlinarith only [hη_le, hNge1]
  have hδ2_nn : 0 ≤ δ / 2 + 1 := (by positivity : 0 ≤ (|η| + 1) / Npos).trans hη1_divN
  have hRF_term : |R_F * κ⁻¹| ≤ (d₀⁻¹ ^ 2 / 6) * (4 * C₁ ^ 3 / β) * Err := by
    have hcube : (|η| + 1) ^ 3 ≤ 4 * (|η| ^ 3 + 1) := by
      linarith only [(by positivity : 0 ≤ (|η| - 1) ^ 2 * (|η| + 1))]
    have hN2_le : (Npos ^ 2)⁻¹ ≤ Npos⁻¹ := inv_anti₀ hNpos (by nlinarith only [hNge1])
    have hErr_cube : (|η| + 1) ^ 3 / Npos ^ 2 ≤ 4 * Err := by
      calc
        (|η| + 1) ^ 3 / Npos ^ 2 ≤ (4 * (|η| ^ 3 + 1)) / Npos ^ 2 :=
          div_le_div_of_nonneg_right hcube (sq_nonneg _)
        _ = 4 * (|η| ^ 3 / Npos ^ 2 + (Npos ^ 2)⁻¹) := by ring
        _ ≤ 4 * Err := by
          dsimp only [Err]
          linarith only [hN2_le, hηN_nn]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hκ_pos)]
    calc
      |R_F| * κ⁻¹ ≤ (d₀⁻¹ ^ 2 / 6 * (C₁ * ((|η| + 1) / Npos)) ^ 3) * (Npos / β) :=
        mul_le_mul (hRF_bound.trans (by gcongr)) hκ_inv_le (inv_pos.mpr hκ_pos).le (by positivity)
      _ = (d₀⁻¹ ^ 2 / 6) * (C₁ ^ 3 / β) * ((|η| + 1) ^ 3 / Npos ^ 2) := by
          field_simp [hNpos.ne', hβ.ne']
      _ ≤ (d₀⁻¹ ^ 2 / 6) * (C₁ ^ 3 / β) * (4 * Err) := by gcongr
      _ = (d₀⁻¹ ^ 2 / 6) * (4 * C₁ ^ 3 / β) * Err := by ring
  have ht2 : |Fz₀ * E_κ| ≤ |Fz₀| * β * Err := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hE_κ_bound (abs_nonneg _)).trans
      (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hNinv_le (by positivity))
  have ht3 : |gz₀ * E_Δ * (Npos / β)| ≤ |gz₀| * C_Δ / β * Err := by
    rw [abs_mul, abs_mul, abs_of_pos (div_pos hNpos hβ)]
    have h1 : |gz₀| * |E_Δ| * (Npos / β) ≤
        |gz₀| * (C_Δ * ((|η| + 1) / Npos ^ 2)) * (Npos / β) := by gcongr
    rw [show |gz₀| * (C_Δ * ((|η| + 1) / Npos ^ 2)) * (Npos / β) =
      |gz₀| * C_Δ / β * ((|η| + 1) / Npos) by field_simp [hNpos.ne', hβ.ne']] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hη1_Err (by positivity))
  have ht4 : |gz₀ * Δ * (-1 / 2 + E_κ)| ≤ |gz₀| * C₁ * Err := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hΔ_bound (abs_nonneg _)) hE_κ_half
      (abs_nonneg _) (by positivity)).trans (by
        rw [mul_one, mul_assoc]
        gcongr)
  have ht5 : |g₁z₀ * η * B_Δ| ≤ |g₁z₀| * C_B * Err := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left hB_Δ_bound (by positivity)).trans
      ((by ring : |g₁z₀| * |η| * (C_B * Npos⁻¹) = |g₁z₀| * C_B * (|η| / Npos)).trans_le
        (mul_le_mul_of_nonneg_left hηN_le (by positivity)))
  have ht6 : |(1 / 2) * g₁z₀ * B_Δ ^ 2 * (Npos / β)| ≤ (1 / 2) * |g₁z₀| * C_B ^ 2 / β * Err := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      abs_pow, abs_of_pos (div_pos hNpos hβ)]
    have h1 : (1 / 2) * |g₁z₀| * |B_Δ| ^ 2 * (Npos / β) ≤
        (1 / 2) * |g₁z₀| * (C_B * Npos⁻¹) ^ 2 * (Npos / β) := by gcongr
    rw [show (1 / 2 : ℝ) * |g₁z₀| * (C_B * Npos⁻¹) ^ 2 * (Npos / β) =
      (1 / 2) * |g₁z₀| * C_B ^ 2 / β * Npos⁻¹ by field_simp [hNpos.ne', hβ.ne']] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hNinv_le (by positivity))
  have ht7 : |(1 / 2) * g₁z₀ * Δ ^ 2 * (-1 / 2 + E_κ)| ≤
      (1 / 2) * |g₁z₀| * C₁ ^ 2 * (δ / 2 + 1) * Err := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_pow]
    have hΔ2 : |Δ| ^ 2 ≤ C₁ ^ 2 * (δ / 2 + 1) * ((|η| + 1) / Npos) := by
      have hsq : |Δ| ^ 2 ≤ C₁ ^ 2 * ((|η| + 1) / Npos) * ((|η| + 1) / Npos) :=
        (pow_le_pow_left₀ (abs_nonneg _) hΔ_bound 2).trans_eq (by ring)
      calc
        |Δ| ^ 2 ≤ C₁ ^ 2 * ((|η| + 1) / Npos) * ((|η| + 1) / Npos) := hsq
        _ ≤ C₁ ^ 2 * (δ / 2 + 1) * ((|η| + 1) / Npos) := by gcongr
    have h1 : (1 / 2) * |g₁z₀| * |Δ| ^ 2 * |-1 / 2 + E_κ| ≤
        (1 / 2) * |g₁z₀| * C₁ ^ 2 * (δ / 2 + 1) * ((|η| + 1) / Npos) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hΔ2 (by positivity)) hE_κ_half
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact h1.trans (by gcongr)
  have ht8 : (1 / 2) * gDiff ≤ (1 / 2) * d₀⁻¹ * C₁ * Err := by
    have h1 : (1 / 2) * gDiff ≤ (1 / 2) * d₀⁻¹ * C₁ * ((|η| + 1) / Npos) :=
      (mul_le_mul_of_nonneg_left (hg_diff.trans (mul_le_mul_of_nonneg_left hΔ_bound
        (by positivity))) (by positivity : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)
    exact h1.trans (by gcongr)
  linarith only [hRF_term, ht2, ht3, ht4, ht5, ht6, ht7, ht8]

/-- Cubic lower and quadratic upper bounds for $e^{-u}$ on $[0, \infty)$. -/
theorem exp_neg_sub_bounds {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) ∧ Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ (1 - t + t ^ 2 / 2) - Real.exp (-t)
  have hdf : ∀ t : ℝ, HasDerivAt f (-1 + t + Real.exp (-t)) t := fun t ↦ by
    have hpoly : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + t) t := by
      refine (((hasDerivAt_id t).const_sub 1).fun_add
        ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_
      ring
    refine (hpoly.fun_sub ((hasDerivAt_neg t).exp)).congr_deriv ?_
    ring
  have hf_mono : MonotoneOn f (Icc 0 u) := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    (fun t _ ↦ (hdf t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hdf t).differentiableAt.differentiableWithinAt)
    fun t _ ↦ by
      rw [(hdf t).deriv]
      linarith [Real.add_one_le_exp (-t)]
  have hf0 : 0 ≤ f u := by
    have h0 := hf_mono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    have hf_zero : f 0 = 0 := by
      dsimp only [f]
      norm_num
    linarith
  have hupper : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
    dsimp only [f] at hf0
    linarith
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hdg : ∀ t : ℝ, HasDerivAt g ((1 - t + t ^ 2 / 2) - Real.exp (-t)) t := fun t ↦ by
    have hpoly : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6)
        (-1 + t - t ^ 2 / 2) t := by
      refine ((((hasDerivAt_id t).const_sub 1).fun_add
        ((hasDerivAt_pow 2 t).div_const 2)).fun_sub
        ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv ?_
      ring
    refine (((hasDerivAt_neg t).exp).fun_sub hpoly).congr_deriv ?_
    ring
  have hg_mono : MonotoneOn g (Icc 0 u) := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    (fun t _ ↦ (hdg t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hdg t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have ht' := interior_subset ht
      rw [(hdg t).deriv]
      have hft := hf_mono ⟨le_rfl, hu⟩ ht' ht'.1
      have hf_zero : f 0 = 0 := by
        dsimp only [f]
        norm_num
      dsimp only [f] at hft hf_zero
      linarith
  have hg0 : 0 ≤ g u := by
    have h0 := hg_mono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    have hg_zero : g 0 = 0 := by
      dsimp only [g]
      norm_num
    linarith
  have hlower : 1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
    dsimp only [g] at hg0
    linarith
  exact ⟨hlower, hupper⟩

/-- Continuity of $x \mapsto \ln((1 - e^{-\beta x}) / (\beta x))$ on $[0, 1]$ for $\beta > 0$
(taking value $0 = \ln 1$ at $x = 0$). -/
theorem continuousOn_log_one_sub_exp_div {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (fun x : ℝ ↦ Real.log ((1 - Real.exp (-β * x)) / (β * x))) (Icc 0 1) := by
  let q : ℝ → ℝ := fun x ↦ if x = 0 then 1 else (1 - Real.exp (-β * x)) / (β * x)
  have hq_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      Real.log (q x) = Real.log ((1 - Real.exp (-β * x)) / (β * x)) := by
    intro x _
    dsimp only [q]
    split_ifs with hx0
    · subst hx0
      simp
    · rfl
  refine (ContinuousOn.log ?_ ?_).congr fun x hx ↦ (hq_eq x hx).symm
  · intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε / β, div_pos hε hβ, fun y hy hy_dist ↦ ?_⟩
      dsimp only [q]
      simp only [↓reduceIte]
      split_ifs with hy0
      · simpa using hε
      · have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
        set u : ℝ := β * y
        have hu_pos : 0 < u := mul_pos hβ hy_pos
        have hu_lt : u < ε := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos] at hy_dist
          exact (lt_div_iff₀' hβ).mp hy_dist
        have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
        have h2 : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := (exp_neg_sub_bounds hu_pos.le).2
        have hneg_u : -β * y = -u := by
          dsimp only [u]
          ring
        have hq_le1 : (1 - Real.exp (-β * y)) / (β * y) ≤ 1 := by
          rw [hneg_u, show β * y = u by rfl, div_le_one hu_pos]
          linarith
        have hq_ge : 1 - u / 2 ≤ (1 - Real.exp (-β * y)) / (β * y) := by
          rw [hneg_u, show β * y = u by rfl, le_div_iff₀ hu_pos]
          nlinarith
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
    · have hcont_at : ContinuousAt (fun y : ℝ ↦ (1 - Real.exp (-β * y)) / (β * y)) x :=
        ((continuous_const.sub ((continuous_const.mul continuous_id).rexp)).continuousAt).div
          (continuous_const.mul continuous_id).continuousAt (mul_pos hβ hx_pos).ne'
      have hev : q =ᶠ[𝓝 x] (fun y : ℝ ↦ (1 - Real.exp (-β * y)) / (β * y)) := by
        filter_upwards [eventually_ne_nhds hx_pos.ne'] with y hy
        simp [q, hy]
      exact (hcont_at.congr hev.symm).continuousWithinAt
  · intro x hx
    dsimp only [q]
    split_ifs with hx0
    · exact one_ne_zero
    · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hnum : 0 < 1 - Real.exp (-β * x) := by
        rw [sub_pos, Real.exp_lt_one_iff]
        nlinarith
      exact (div_pos hnum (mul_pos hβ hx_pos)).ne'

/-- Exact evaluation of the $q$-Stirling integral in Remark 4.10 (`main.tex`, line 608):
$$\int_0^1 \ln\!\left(\frac{1 - e^{-\beta x}}{\beta x}\right) dx =
-\frac{\pi^2}{6 \beta} + \frac{\mathrm{Li}_2(e^{-\beta})}{\beta} - \ln \beta + 1$$
for every $\beta > 0$. -/
theorem integral_log_one_sub_exp_div {β : ℝ} (hβ : 0 < β) :
    (∫ x in (0 : ℝ)..1, Real.log ((1 - Real.exp (-β * x)) / (β * x))) =
      -Real.pi ^ 2 / (6 * β) + MultipleZeta.polylog 2 (Real.exp (-β)) / β - Real.log β + 1 := by
  let G : ℝ → ℝ := fun x ↦
    (1 / β) * MultipleZeta.polylog 2 (Real.exp (-β * x)) -
      (1 / β) * ((β * x) * Real.log (β * x)) + x
  have hG_cont : ContinuousOn G (Icc 0 1) := by
    have hexp_maps : MapsTo (fun x : ℝ ↦ Real.exp (-β * x)) (Icc 0 1) (Icc (-1) 1) := fun x hx ↦
      ⟨by linarith [Real.exp_pos (-β * x)], Real.exp_le_one_iff.mpr (by nlinarith [hx.1])⟩
    have hpoly : ContinuousOn (fun x : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-β * x)))
        (Icc 0 1) :=
      (MultipleZeta.continuousOn_polylog_of_two_le le_rfl).comp
        ((continuous_const.mul continuous_id).rexp).continuousOn hexp_maps
    have hmlog : ContinuousOn (fun x : ℝ ↦ (β * x) * Real.log (β * x)) (Icc 0 1) :=
      (Real.continuous_mul_log.comp (continuous_const.mul continuous_id')).continuousOn
    exact (((continuousOn_const.mul hpoly).sub (continuousOn_const.mul hmlog)).add continuousOn_id)
  have hG_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt G (Real.log ((1 - Real.exp (-β * x)) / (β * x))) x := by
    intro x hx
    have hβx : 0 < β * x := mul_pos hβ hx.1
    have h1e : 0 < 1 - Real.exp (-β * x) := by
      rw [sub_pos, Real.exp_lt_one_iff]
      linarith
    have hlin : HasDerivAt (fun y : ℝ ↦ β * y) β x := by
      simpa using (hasDerivAt_id x).const_mul β
    have hd1 : HasDerivAt (fun y : ℝ ↦ (1 / β) * MultipleZeta.polylog 2 (Real.exp (-β * y)))
        (Real.log (1 - Real.exp (-β * x))) x := by
      have hcomp := ((hasDerivAt_polylog_two_exp_neg hβx).comp x hlin).const_mul (1 / β)
      have hrew : (fun y : ℝ ↦ (1 / β) * MultipleZeta.polylog 2 (Real.exp (-β * y))) =
          (fun y : ℝ ↦ (1 / β) * MultipleZeta.polylog 2 (Real.exp (-(β * y)))) := by
        funext y
        ring_nf
      rw [hrew]
      refine hcomp.congr_deriv ?_
      rw [neg_mul]
      field_simp [hβ.ne']
    have hd2 : HasDerivAt (fun y : ℝ ↦ (1 / β) * ((β * y) * Real.log (β * y)))
        (Real.log (β * x) + 1) x := by
      have hcomp := (Real.hasDerivAt_mul_log hβx.ne').comp x hlin
      refine (hcomp.const_mul (1 / β)).congr_deriv ?_
      field_simp [hβ.ne']
    refine ((hd1.fun_sub hd2).fun_add (hasDerivAt_id x)).congr_deriv ?_
    rw [Real.log_div h1e.ne' hβx.ne']
    ring
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ Real.log ((1 - Real.exp (-β * x)) / (β * x))) volume 0 1 :=
    (continuousOn_log_one_sub_exp_div hβ).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hG_cont hG_deriv hint]
  dsimp only [G]
  simp only [mul_one, mul_zero, zero_mul, sub_zero, add_zero, Real.exp_zero,
    MultipleZeta.polylog_two_one]
  field_simp [hβ.ne']
  ring

/-- Mean-value bound $|e^u - 1| \le e \cdot |u|$ for $|u| \le 1$. -/
theorem abs_exp_sub_one_le_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) :
    |Real.exp u - 1| ≤ Real.exp 1 * |u| := by
  have hu_mem : u ∈ Icc (-1 : ℝ) 1 := abs_le.mp hu
  have h0_mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.exp) (f' := Real.exp) (s := Icc (-1 : ℝ) 1)
    (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
      exact Real.exp_le_exp.mpr ht.2)
    (convex_Icc (-1) 1) h0_mem hu_mem
  simpa only [Real.norm_eq_abs, Real.exp_zero, sub_zero] using hmv

/-- Limit $c / N^p \to 0$ as $N \to \infty$ for $p > 0$. -/
theorem tendsto_const_div_rpow_atTop (c : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun N : ℕ ↦ c / (N : ℝ) ^ p) atTop (𝓝 0) := by
  have hr : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-p)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop
  have hm := hr.const_mul c
  rw [mul_zero] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  rw [Real.rpow_neg (Nat.cast_nonneg N), ← div_eq_mul_inv]

/-- Limit $c / \sqrt{N} \to 0$ as $N \to \infty$. -/
theorem tendsto_const_div_sqrt_atTop (c : ℝ) :
    Tendsto (fun N : ℕ ↦ c / Real.sqrt N) atTop (𝓝 0) := by
  refine (tendsto_const_div_rpow_atTop c (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  rw [Real.sqrt_eq_rpow]

/-- If $A_N / N^{1/6} \to 0$, then $A_N^3 / \sqrt{N} \to 0$. -/
theorem tendsto_cube_div_sqrt_of_tendsto_rpow_one_sixth {A : ℕ → ℝ}
    (hA_lim : Tendsto (fun N : ℕ ↦ A N / (N : ℝ) ^ ((1 : ℝ) / 6)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ A N ^ 3 / Real.sqrt N) atTop (𝓝 0) := by
  have hpow := hA_lim.pow 3
  rw [zero_pow (by norm_num : 3 ≠ 0)] at hpow
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 6)) 3, ← Real.rpow_mul hN_nn,
    show ((1 : ℝ) / 6) * (3 : ℕ) = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow]

end EulerMaclaurinLog

end Papers.arxiv_2409_10415
