module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Minimization of Dirichlet
   energy of j−degree mappings between annuli", arXiv:2405.08902,
   https://arxiv.org/abs/2405.08902v1, DOI: https://doi.org/10.1016/j.na.2024.113671. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_08902.StationaryHarmonicMap

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Stationary Energy Constant, Inverse Profile, and Squeezing-Harmonic Minimizer

This module formalizes the stationary energy constant $c_1$, the first-order squared and
square-root radial ODEs, the inverse radial profile
$F = G^{-1}$, the
critical squeezing-harmonic mapping $g^\diamond$, its global $C^1$ regularity
and vanishing Jacobian on the squeezing annulus, and the Figure 1 numerical benchmarks from David
Kalaj, *Minimization of Dirichlet energy of $j$-degree mappings between annuli*
(`arXiv:2405.08902v1`, Section 2 and Section 4.1).

## Main declarations

* `Papers.arxiv_2405_08902.stationaryConst`,
  `Papers.arxiv_2405_08902.deriv_stationaryRadialProfile_sq`,
  `Papers.arxiv_2405_08902.deriv_stationaryRadialProfile_eq_sqrt`,
  `Papers.arxiv_2405_08902.hilbertSchmidt_stationaryHarmonicMap`,
  `Papers.arxiv_2405_08902.stationaryConst_eq_zero_iff`,
  `Papers.arxiv_2405_08902.stationaryConst_pos_iff`,
  `Papers.arxiv_2405_08902.neg_sq_le_stationaryConst`,
  `Papers.arxiv_2405_08902.stationaryConst_eq_neg_sq_iff`: the stationary constant $c_1$,
  first-order radial ODEs, Hilbert--Schmidt norm density
  $\|Dg^\circ(z)(1)\|^2 + \|Dg^\circ(z)(i)\|^2 = (2j^2 G(\|z\|)^2 + c_1)/\|z\|^2$, and sign
  classifications for conformal ($c_1 = 0$), elastic ($c_1 > 0$), and critical ($c_1 = -j^2$)
  regimes.
* `Papers.arxiv_2405_08902.stationaryInverseProfile`,
  `Papers.arxiv_2405_08902.bijOn_stationaryInverseProfile`,
  `Papers.arxiv_2405_08902.strictMonoOn_stationaryInverseProfile`,
  `Papers.arxiv_2405_08902.deriv_stationaryInverseProfile_div`,
  `Papers.arxiv_2405_08902.integral_inv_sqrt_stationaryConst_eq_log`,
  `Papers.arxiv_2405_08902.integral_sq_mul_deriv_stationaryInverseProfile_div`,
  `Papers.arxiv_2405_08902.stationaryInverseProfile_eq_exp_integral`,
  `Papers.arxiv_2405_08902.stationaryInverseProfile_ne_paper_kina`: inverse radial profile
  $F = G^{-1}$ on $[1, R]$, logarithmic derivative identity
  $F'(s) / F(s) = (j^2 s^2 + c_1)^{-1/2}$, log-radius integral `\label{okey}`, change-of-variables
  identity `\label{previous}`, repaired `\label{kina}` integral formula, and disproof of the
  literal `\label{kina}` display.
* `Papers.arxiv_2405_08902.squeezingHarmonicMap`,
  `Papers.arxiv_2405_08902.unitSqueezingHarmonicMap`,
  `Papers.arxiv_2405_08902.norm_squeezingHarmonicMap_of_norm_lt_one`,
  `Papers.arxiv_2405_08902.det_fderiv_squeezingHarmonicMap_eq_zero`,
  `Papers.arxiv_2405_08902.harmonicOnNhd_squeezingHarmonicMap`,
  `Papers.arxiv_2405_08902.contDiffOn_squeezingHarmonicMap`,
  `Papers.arxiv_2405_08902.criticalNitscheRadius_two_seventeen_eighths`,
  `Papers.arxiv_2405_08902.criticalNitscheRadius_two_seventeen_eighths_div_four`: the critical
  squeezing-harmonic map $g^\diamond$, rescaled map on $\mathbb{A}(1, r)$, constant unit modulus
  and zero Jacobian determinant on the squeezing annulus, harmonicity on $\mathbb{A}(1, r_\circ)$,
  global $C^1$ regularity across the interface $|z| = 1$, and Figure 1 benchmarks
  ($j = 2, r = 4, R = 17/8 \implies r_\circ = 2, \rho = 1/2$).

## Source correspondence

Corresponds to `arXiv:2405.08902v1` (`DegreeJEnergy.tex`), Sections 2 and 4.1:

* `\label{pm}`,
  `\label{kina}`: `Papers.arxiv_2405_08902.stationaryConst`,
  `Papers.arxiv_2405_08902.deriv_stationaryRadialProfile_sq`,
  `Papers.arxiv_2405_08902.deriv_stationaryRadialProfile_eq_sqrt`,
  `Papers.arxiv_2405_08902.stationaryInverseProfile`,
  `Papers.arxiv_2405_08902.deriv_stationaryInverseProfile_div`,
  `Papers.arxiv_2405_08902.integral_inv_sqrt_stationaryConst_eq_log`,
  `Papers.arxiv_2405_08902.integral_sq_mul_deriv_stationaryInverseProfile_div`,
  `Papers.arxiv_2405_08902.stationaryInverseProfile_eq_exp_integral`.
* `\label{hcirc}`, Figure 1: `Papers.arxiv_2405_08902.squeezingHarmonicMap`,
  `Papers.arxiv_2405_08902.unitSqueezingHarmonicMap`,
  `Papers.arxiv_2405_08902.norm_squeezingHarmonicMap_of_norm_lt_one`,
  `Papers.arxiv_2405_08902.det_fderiv_squeezingHarmonicMap_eq_zero`,
  `Papers.arxiv_2405_08902.harmonicOnNhd_squeezingHarmonicMap`,
  `Papers.arxiv_2405_08902.contDiffOn_squeezingHarmonicMap`,
  `Papers.arxiv_2405_08902.criticalNitscheRadius_two_seventeen_eighths`,
  `Papers.arxiv_2405_08902.criticalNitscheRadius_two_seventeen_eighths_div_four`.

## Formalization Notes

* Section 4.1, `\label{kina}` (`arXiv:2405.08902v1`, line 442): writes
  $F(\tau) = r \exp(\int_1^\tau (s^2 + c_1)^{-1/2}\,ds)$, both omitting the factor $j^2$
  multiplying $s^2$ inside the square root and inserting an extraneous leading factor $r$ (since
  $F(1) = 1$, whereas the RHS evaluates to $r > 1$ at $\tau = 1$). Disproved at
  $(j, r, R, \tau) = (2, 2, 17/8, 1)$ in
  `Papers.arxiv_2405_08902.stationaryInverseProfile_ne_paper_kina` and proved in corrected form
  $F(\tau) = \exp(\int_1^\tau (j^2 s^2 + c_1)^{-1/2}\,ds)$ in
  `Papers.arxiv_2405_08902.stationaryInverseProfile_eq_exp_integral`.
-/

@[expose] public section

namespace Papers.arxiv_2405_08902

open Complex Filter Function InnerProductSpace MeasureTheory Metric Real Set
open scoped ComplexConjugate Topology

/-! ### 1. Stationary Energy Constant $c_1$ and Inverse Profile $F = G^{-1}$ -/

section StationaryInverseAndConst

/-- The stationary energy constant
$c_1 = \frac{4 j^2 (1 + R^2 - R (r^j + r^{-j}))}{(r^j - r^{-j})^2}$. -/
noncomputable def stationaryConst (j : ℕ) (r R : ℝ) : ℝ :=
  4 * (j : ℝ) ^ 2 * (1 + R ^ 2 - R * (r ^ (j : ℤ) + r ^ (-(j : ℤ)))) /
    (r ^ (j : ℤ) - r ^ (-(j : ℤ))) ^ 2

/-- Definitional equation for `Papers.arxiv_2405_08902.stationaryConst`. -/
theorem stationaryConst_def (j : ℕ) (r R : ℝ) :
    stationaryConst j r R =
      4 * (j : ℝ) ^ 2 * (1 + R ^ 2 - R * (r ^ (j : ℤ) + r ^ (-(j : ℤ)))) /
        (r ^ (j : ℤ) - r ^ (-(j : ℤ))) ^ 2 := rfl

private lemma stationaryConst_denom_ne_zero {j : ℕ} {r : ℝ} (hj : 0 < j) (hr : 1 < r) :
    r ^ (j : ℤ) - r ^ (-(j : ℤ)) ≠ 0 := by
  have hrj_gt : 1 < r ^ j := one_lt_pow₀ hr hj.ne'
  rw [zpow_natCast, zpow_neg, zpow_natCast]
  have : (r ^ j)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hrj_gt
  linarith

/-- First-order squared ODE `\label{dgs}` for `stationaryRadialProfile`:
$(G'(t))^2 = (j^2 G(t)^2 + c_1) / t^2$ for $0 < j$, $1 < r$, $0 < t$. -/
theorem deriv_stationaryRadialProfile_sq {j : ℕ} {r R t : ℝ}
    (hj : 0 < j) (hr : 1 < r) (ht : 0 < t) :
    deriv (stationaryRadialProfile j r R) t ^ 2 =
      ((j : ℝ) ^ 2 * stationaryRadialProfile j r R t ^ 2 + stationaryConst j r R) / t ^ 2 := by
  have hrj_ne : r ^ j ≠ 0 := (pow_pos (zero_lt_one.trans hr) j).ne'
  have hr_diff : r ^ (j : ℤ) - r ^ (-(j : ℤ)) ≠ 0 := stationaryConst_denom_ne_zero hj hr
  have h1r : 1 - r ^ (2 * j) ≠ 0 := by
    have : 1 < r ^ (2 * j) := one_lt_pow₀ hr (by omega)
    linarith
  obtain ⟨hder_rel, hprof_rel⟩ := stationary_coeff_deriv_rel (R := R) hj hr ht
  set A : ℝ := (r ^ j * R - r ^ (2 * j)) / (1 - r ^ (2 * j))
  set B : ℝ := (1 - r ^ j * R) / (1 - r ^ (2 * j))
  have hmul_ab : 4 * (j : ℝ) ^ 2 * (A * B) = -stationaryConst j r R := by
    dsimp [A, B]; rw [stationaryConst_def]
    have hr2 : r ^ (2 * j) = r ^ j * r ^ j := by rw [← pow_add, two_mul]
    have hrz : r ^ (-(j : ℤ)) = (r ^ j)⁻¹ := by rw [zpow_neg, zpow_natCast]
    have hrz_p : r ^ (j : ℤ) = r ^ j := zpow_natCast r j
    rw [hrz_p, hrz] at hr_diff ⊢
    rw [hr2]
    have h1s : 1 - r ^ j * r ^ j ≠ 0 := hr2 ▸ h1r
    generalize r ^ j = s at hrj_ne hr_diff h1s ⊢
    field_simp [hrj_ne, hr_diff, h1s]
    ring
  have hpow_p1 : t ^ (j - 1) * t = t ^ j := by
    cases j with
    | zero => omega
    | succ n => simp [pow_succ]
  have hpow_n1 : t ^ (-(j : ℤ) - 1) * t = t ^ (-(j : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ ht.ne', zpow_neg_one, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
  have hprod_t : t ^ (j - 1) * t ^ (-(j : ℤ) - 1) * t ^ 2 = 1 := by
    calc
      t ^ (j - 1) * t ^ (-(j : ℤ) - 1) * t ^ 2
          = (t ^ (j - 1) * t) * (t ^ (-(j : ℤ) - 1) * t) := by ring
      _ = t ^ j * t ^ (-(j : ℤ)) := by rw [hpow_p1, hpow_n1]
      _ = 1 := by rw [← zpow_natCast, ← zpow_add₀ ht.ne', add_neg_cancel, zpow_zero]
  have hprod_div : t ^ (j - 1) * t ^ (-(j : ℤ) - 1) = (t ^ 2)⁻¹ :=
    eq_inv_of_mul_eq_one_left hprod_t
  rw [hder_rel]
  have hdiff_sq : (B * t ^ (j - 1) - A * t ^ (-(j : ℤ) - 1)) ^ 2 =
      (B * t ^ (j - 1) + A * t ^ (-(j : ℤ) - 1)) ^ 2 -
        4 * (A * B) * (t ^ 2)⁻¹ := by
    linear_combination -4 * (A * B) * hprod_div
  have hprof' : stationaryRadialProfile j r R t =
      (B * t ^ (j - 1) + A * t ^ (-(j : ℤ) - 1)) * t :=
    (div_eq_iff ht.ne').mp hprof_rel
  rw [mul_pow, hdiff_sq, hprof']
  have h_eq : (j : ℝ) ^ 2 * ((B * t ^ (j - 1) + A * t ^ (-(j : ℤ) - 1)) ^ 2 -
        4 * (A * B) * (t ^ 2)⁻¹) =
      ((j : ℝ) ^ 2 * ((B * t ^ (j - 1) + A * t ^ (-(j : ℤ) - 1)) * t) ^ 2 +
        stationaryConst j r R) / t ^ 2 := by
    field_simp [ht.ne']
    linear_combination -hmul_ab
  exact h_eq

/-- Positive square-root first-order ODE `\label{pm}` for `stationaryRadialProfile`: under
$0 < j$, $1 < r$, $1 < R$, `generalNitscheBound j r R`, and $1 \le t$,
$G'(t) = \sqrt{j^2 G(t)^2 + c_1} / t$. -/
theorem deriv_stationaryRadialProfile_eq_sqrt {j : ℕ} {r R t : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R) (ht : 1 ≤ t) :
    deriv (stationaryRadialProfile j r R) t =
      √((j : ℝ) ^ 2 * stationaryRadialProfile j r R t ^ 2 + stationaryConst j r R) / t := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hd_val := (hasDerivAt_stationaryRadialProfile (j := j) (r := r) (R := R) ht0).deriv
  have hd_nn : 0 ≤ deriv (stationaryRadialProfile j r R) t := by
    rw [hd_val]; exact hasDerivAt_stationaryRadialProfile_nonneg hj hr hR hnb ht
  have hsq := deriv_stationaryRadialProfile_sq (R := R) hj hr ht0
  have hmul : (deriv (stationaryRadialProfile j r R) t * t) ^ 2 =
      (j : ℝ) ^ 2 * stationaryRadialProfile j r R t ^ 2 + stationaryConst j r R := by
    rw [mul_pow, hsq]; field_simp [ht0.ne']
  have hpos_prod : 0 ≤ deriv (stationaryRadialProfile j r R) t * t := mul_nonneg hd_nn ht0.le
  rw [eq_div_iff ht0.ne', ← Real.sqrt_sq hpos_prod, hmul]

/-- Hilbert--Schmidt norm formula for the real differential of `stationaryHarmonicMap`:
$\|Dg^\circ(z)(1)\|^2 + \|Dg^\circ(z)(i)\|^2 = (2 j^2 G(\|z\|)^2 + c_1) / \|z\|^2$ for $0 < j$,
$1 < r$, $z \ne 0$. -/
theorem hilbertSchmidt_stationaryHarmonicMap {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) {z : ℂ} (hz : z ≠ 0) :
    ‖fderiv ℝ (stationaryHarmonicMap j r R) z 1‖ ^ 2 +
        ‖fderiv ℝ (stationaryHarmonicMap j r R) z I‖ ^ 2 =
      (2 * (j : ℝ) ^ 2 * stationaryRadialProfile j r R ‖z‖ ^ 2 + stationaryConst j r R) /
        ‖z‖ ^ 2 := by
  set A : ℝ := (r ^ j * R - r ^ (2 * j)) / (1 - r ^ (2 * j))
  set B : ℝ := (1 - r ^ j * R) / (1 - r ^ (2 * j))
  obtain ⟨hp_w, hp_b⟩ := planarWirtinger_stationaryHarmonicMap (j := j) (r := r) (R := R) hz
  have hhs : ‖fderiv ℝ (stationaryHarmonicMap j r R) z 1‖ ^ 2 +
        ‖fderiv ℝ (stationaryHarmonicMap j r R) z I‖ ^ 2 =
      2 * (‖planarWirtingerDeriv (stationaryHarmonicMap j r R) z‖ ^ 2 +
        ‖planarWirtingerDerivBar (stationaryHarmonicMap j r R) z‖ ^ 2) := by
    rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar _ z 1,
      fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar _ z I]
    set p := planarWirtingerDeriv (stationaryHarmonicMap j r R) z
    set q := planarWirtingerDerivBar (stationaryHarmonicMap j r R) z
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [map_one, mul_one, conj_I, mul_neg, add_re, add_im, mul_re, mul_im,
      neg_re, neg_im, I_re, I_im, mul_zero, add_zero]
    ring
  rw [hhs, hp_w, hp_b]
  have hn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hn_w : ‖(B : ℂ) * (j : ℂ) * z ^ (j - 1)‖ = |B| * (j : ℝ) * ‖z‖ ^ (j - 1) := by
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_natCast, norm_pow]
  have hn_b : ‖(A : ℂ) * (-(j : ℂ)) * (conj z) ^ (-(j : ℤ) - 1)‖ =
      |A| * (j : ℝ) * ‖z‖ ^ (-(j : ℤ) - 1) := by
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_natCast,
      norm_zpow, norm_conj]
  rw [hn_w, hn_b, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]
  have hsq := deriv_stationaryRadialProfile_sq (R := R) hj hr hn_pos
  obtain ⟨hderiv_rel, hprof_rel⟩ := stationary_coeff_deriv_rel (R := R) hj hr hn_pos
  have hid : 2 * (B ^ 2 * (j : ℝ) ^ 2 * (‖z‖ ^ (j - 1)) ^ 2 +
      A ^ 2 * (j : ℝ) ^ 2 * (‖z‖ ^ (-(j : ℤ) - 1)) ^ 2) =
      (j : ℝ) ^ 2 * (stationaryRadialProfile j r R ‖z‖ / ‖z‖) ^ 2 +
        deriv (stationaryRadialProfile j r R) ‖z‖ ^ 2 := by
    rw [hprof_rel, hderiv_rel]; ring
  rw [hid, hsq]; field_simp [hn_pos.ne']; ring

/-- `stationaryConst j r R = 0` iff $R = r^j$ or $R = r^{-j}$ (for $0 < j$, $1 < r$). -/
theorem stationaryConst_eq_zero_iff {j : ℕ} {r R : ℝ} (hj : 0 < j) (hr : 1 < r) :
    stationaryConst j r R = 0 ↔ R = r ^ j ∨ R = r ^ (-(j : ℤ)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr_diff : r ^ (j : ℤ) - r ^ (-(j : ℤ)) ≠ 0 := stationaryConst_denom_ne_zero hj hr
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  rw [stationaryConst_def, div_eq_zero_iff, mul_eq_zero, mul_eq_zero]
  simp only [OfNat.ofNat_ne_zero, pow_eq_zero_iff two_ne_zero, hj_ne, or_self, false_or,
    hr_diff, or_false]
  have hfac : 1 + R ^ 2 - R * (r ^ (j : ℤ) + r ^ (-(j : ℤ))) =
      (R - r ^ (j : ℤ)) * (R - r ^ (-(j : ℤ))) := by
    have hinv : r ^ (j : ℤ) * r ^ (-(j : ℤ)) = 1 := by
      rw [← zpow_add₀ hr0.ne', add_neg_cancel, zpow_zero]
    linarith
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero, zpow_natCast]

/-- `0 < stationaryConst j r R` iff $r^j < R$ (for $0 < j$, $1 < r$, $1 < R$). -/
theorem stationaryConst_pos_iff {j : ℕ} {r R : ℝ} (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) :
    0 < stationaryConst j r R ↔ r ^ j < R := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrj_gt : 1 < r ^ j := one_lt_pow₀ hr hj.ne'
  have hden_pos : 0 < (r ^ (j : ℤ) - r ^ (-(j : ℤ))) ^ 2 :=
    sq_pos_of_ne_zero (stationaryConst_denom_ne_zero hj hr)
  have hpref_pos : 0 < 4 * (j : ℝ) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos (Nat.cast_pos.mpr hj))
  have hfac : 1 + R ^ 2 - R * (r ^ (j : ℤ) + r ^ (-(j : ℤ))) =
      (R - r ^ j) * (R - r ^ (-(j : ℤ))) := by
    have hinv : r ^ (j : ℤ) * r ^ (-(j : ℤ)) = 1 := by
      rw [← zpow_add₀ hr0.ne', add_neg_cancel, zpow_zero]
    rw [zpow_natCast] at hinv ⊢; linarith
  have hinv_lt : r ^ (-(j : ℤ)) < 1 := by
    rw [zpow_neg, zpow_natCast]; exact inv_lt_one_of_one_lt₀ hrj_gt
  have hfac2 : 0 < R - r ^ (-(j : ℤ)) := by linarith
  rw [stationaryConst_def, div_pos_iff_of_pos_right hden_pos, mul_pos_iff_of_pos_left hpref_pos,
    hfac, mul_pos_iff_of_pos_right hfac2, sub_pos]

/-- For $0 < j$ and $1 < r$, $-(j : ℝ)^2 \le c_1$ holds unconditionally. -/
theorem neg_sq_le_stationaryConst {j : ℕ} {r R : ℝ} (hj : 0 < j) (hr : 1 < r) :
    -(j : ℝ) ^ 2 ≤ stationaryConst j r R := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hden_pos : 0 < (r ^ (j : ℤ) - r ^ (-(j : ℤ))) ^ 2 :=
    sq_pos_of_ne_zero (stationaryConst_denom_ne_zero hj hr)
  rw [stationaryConst_def, le_div_iff₀ hden_pos]
  have hinv : r ^ (j : ℤ) * r ^ (-(j : ℤ)) = 1 := by
    rw [← zpow_add₀ hr0.ne', add_neg_cancel, zpow_zero]
  have hsq : (r ^ (j : ℤ) - r ^ (-(j : ℤ))) ^ 2 =
      (r ^ (j : ℤ) + r ^ (-(j : ℤ))) ^ 2 - 4 := by
    linear_combination -4 * hinv
  have hrew : (j : ℝ) ^ 2 * (4 * (1 + R ^ 2 - R * (r ^ (j : ℤ) + r ^ (-(j : ℤ)))) +
      (r ^ (j : ℤ) - r ^ (-(j : ℤ))) ^ 2) =
      (j : ℝ) ^ 2 * (2 * R - (r ^ (j : ℤ) + r ^ (-(j : ℤ)))) ^ 2 := by
    rw [hsq]; ring
  have hnonneg : 0 ≤ (j : ℝ) ^ 2 * (2 * R - (r ^ (j : ℤ) + r ^ (-(j : ℤ)))) ^ 2 := by positivity
  linarith

/-- $c_1 = -j^2$ iff $r = r_\circ(j, R)$ (for $0 < j$, $1 < r$, $1 < R$). -/
theorem stationaryConst_eq_neg_sq_iff {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) :
    stationaryConst j r R = -(j : ℝ) ^ 2 ↔ r = criticalNitscheRadius j R := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrj_gt : 1 < r ^ j := one_lt_pow₀ hr hj.ne'
  have hden_pos : 0 < (r ^ (j : ℤ) - r ^ (-(j : ℤ))) ^ 2 :=
    sq_pos_of_ne_zero (stationaryConst_denom_ne_zero hj hr)
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  rw [stationaryConst_def, div_eq_iff hden_pos.ne']
  have hinv : r ^ (j : ℤ) * r ^ (-(j : ℤ)) = 1 := by
    rw [← zpow_add₀ hr0.ne', add_neg_cancel, zpow_zero]
  have hsq : (r ^ (j : ℤ) - r ^ (-(j : ℤ))) ^ 2 =
      (r ^ (j : ℤ) + r ^ (-(j : ℤ))) ^ 2 - 4 := by
    linear_combination -4 * hinv
  have hrew : 4 * (j : ℝ) ^ 2 * (1 + R ^ 2 - R * (r ^ (j : ℤ) + r ^ (-(j : ℤ)))) -
      -(j : ℝ) ^ 2 * (r ^ (j : ℤ) - r ^ (-(j : ℤ))) ^ 2 =
      (j : ℝ) ^ 2 * (2 * R - (r ^ (j : ℤ) + r ^ (-(j : ℤ)))) ^ 2 := by
    rw [hsq]; ring
  have hiff : 4 * (j : ℝ) ^ 2 * (1 + R ^ 2 - R * (r ^ (j : ℤ) + r ^ (-(j : ℤ)))) =
      -(j : ℝ) ^ 2 * (r ^ (j : ℤ) - r ^ (-(j : ℤ))) ^ 2 ↔
      (1 / 2 : ℝ) * r ^ (-(j : ℤ)) * (1 + r ^ (2 * j)) = R := by
    rw [← sub_eq_zero, hrew, mul_eq_zero, pow_eq_zero_iff two_ne_zero,
      pow_eq_zero_iff two_ne_zero]
    simp only [hj_ne, false_or, sub_eq_zero]
    have hsum : r ^ (j : ℤ) + r ^ (-(j : ℤ)) = r ^ (-(j : ℤ)) * (1 + r ^ (2 * j)) := by
      rw [zpow_natCast, zpow_neg, zpow_natCast, mul_comm 2 j, pow_mul]
      field_simp [(zero_lt_one.trans hrj_gt).ne']; ring
    rw [hsum]; constructor <;> intro h <;> linarith
  rw [hiff]
  constructor
  · intro heq
    have hle : r ≤ criticalNitscheRadius j R :=
      (generalNitscheBound_iff_le_criticalNitscheRadius hj hr hR).mp heq.le
    have hge : criticalNitscheRadius j R ≤ r := by
      have hspec := criticalNitscheRadius_spec hj hR.le
      have hcr : 1 < criticalNitscheRadius j R := one_lt_criticalNitscheRadius hj hR
      have hcr_pos : 0 < criticalNitscheRadius j R := zero_lt_one.trans hcr
      have hcrj : 1 < (criticalNitscheRadius j R) ^ j := one_lt_pow₀ hcr hj.ne'
      have h1 : (1 / 2 : ℝ) * (r ^ j + (r ^ j)⁻¹) = R := by
        rw [← heq, zpow_neg, zpow_natCast, mul_comm 2 j, pow_mul]
        field_simp [(zero_lt_one.trans hrj_gt).ne']; ring
      have h2 : (1 / 2 : ℝ) *
          ((criticalNitscheRadius j R) ^ j + ((criticalNitscheRadius j R) ^ j)⁻¹) = R := by
        have hspec' : (1 / 2 : ℝ) * (criticalNitscheRadius j R) ^ (-(j : ℤ)) *
            (1 + (criticalNitscheRadius j R) ^ (2 * j)) = R := hspec
        rw [zpow_neg, zpow_natCast, mul_comm 2 j, pow_mul] at hspec'
        field_simp [(zero_lt_one.trans hcrj).ne'] at hspec' ⊢
        linarith
      have hx_eq : r ^ j + (r ^ j)⁻¹ =
          (criticalNitscheRadius j R) ^ j + ((criticalNitscheRadius j R) ^ j)⁻¹ := by linarith
      have hpow_le : (criticalNitscheRadius j R) ^ j ≤ r ^ j := by
        by_contra hlt; push Not at hlt
        have h1' : 1 < r ^ j * (criticalNitscheRadius j R) ^ j := by nlinarith
        have hr_ne : r ^ j ≠ 0 := (zero_lt_one.trans hrj_gt).ne'
        have hcr_ne : (criticalNitscheRadius j R) ^ j ≠ 0 := (zero_lt_one.trans hcrj).ne'
        have hdiff : (r ^ j - (criticalNitscheRadius j R) ^ j) *
            (r ^ j * (criticalNitscheRadius j R) ^ j - 1) = 0 := by
          field_simp [hr_ne, hcr_ne] at hx_eq; linarith
        nlinarith
      exact (pow_le_pow_iff_left₀ hcr_pos.le hr0.le hj.ne').mp hpow_le
    exact le_antisymm hle hge
  · rintro rfl; exact criticalNitscheRadius_spec hj hR.le

/-- The inverse radial profile $F = G^{-1}$ on $[1, R]$ for `stationaryRadialProfile j r R`. -/
noncomputable def stationaryInverseProfile (j : ℕ) (r R : ℝ) : ℝ → ℝ :=
  Function.invFunOn (stationaryRadialProfile j r R) (Icc 1 r)

/-- Definitional equation for `Papers.arxiv_2405_08902.stationaryInverseProfile`. -/
theorem stationaryInverseProfile_def (j : ℕ) (r R : ℝ) :
    stationaryInverseProfile j r R =
      Function.invFunOn (stationaryRadialProfile j r R) (Icc 1 r) := rfl

/-- Bijectivity of `stationaryInverseProfile j r R` from `[1, R]` onto `[1, r]` under
`generalNitscheBound j r R` ($0 < j$, $1 < r$, $1 < R$). -/
theorem bijOn_stationaryInverseProfile {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R) :
    BijOn (stationaryInverseProfile j r R) (Icc 1 R) (Icc 1 r) := by
  have hbij := stationaryRadialProfile_bijOn_Icc hj hr hR hnb
  exact hbij.invOn_invFunOn.symm.bijOn hbij.surjOn.mapsTo_invFunOn hbij.mapsTo

/-- Left-inverse identity `stationaryInverseProfile j r R (stationaryRadialProfile j r R t) = t`
on `[1, r]`. -/
theorem stationaryInverseProfile_stationaryRadialProfile {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R)
    {t : ℝ} (ht : t ∈ Icc 1 r) :
    stationaryInverseProfile j r R (stationaryRadialProfile j r R t) = t :=
  (stationaryRadialProfile_bijOn_Icc hj hr hR hnb).invOn_invFunOn.1 ht

/-- Right-inverse identity `stationaryRadialProfile j r R (stationaryInverseProfile j r R s) = s`
on `[1, R]`. -/
theorem stationaryRadialProfile_stationaryInverseProfile {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R)
    {s : ℝ} (hs : s ∈ Icc 1 R) :
    stationaryRadialProfile j r R (stationaryInverseProfile j r R s) = s :=
  (stationaryRadialProfile_bijOn_Icc hj hr hR hnb).invOn_invFunOn.2 hs

/-- `stationaryInverseProfile j r R 1 = 1` under `generalNitscheBound j r R`. -/
@[grind =]
theorem stationaryInverseProfile_one {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R) :
    stationaryInverseProfile j r R 1 = 1 := by
  have h := stationaryInverseProfile_stationaryRadialProfile hj hr hR hnb (left_mem_Icc.mpr hr.le)
  rwa [stationaryRadialProfile_one hj hr] at h

/-- `stationaryInverseProfile j r R R = r` under `generalNitscheBound j r R`. -/
@[grind =]
theorem stationaryInverseProfile_outer {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R) :
    stationaryInverseProfile j r R R = r := by
  have h := stationaryInverseProfile_stationaryRadialProfile hj hr hR hnb (right_mem_Icc.mpr hr.le)
  rwa [stationaryRadialProfile_self hj hr] at h

/-- Strict monotonicity of `stationaryInverseProfile j r R` on `[1, R]` under
`generalNitscheBound j r R`. -/
theorem strictMonoOn_stationaryInverseProfile {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R) :
    StrictMonoOn (stationaryInverseProfile j r R) (Icc 1 R) := by
  have hsm : StrictMonoOn (stationaryRadialProfile j r R) (Icc 1 r) :=
    (strictMonoOn_stationaryRadialProfile_iff_generalNitscheBound hj hr hR).mpr hnb
  intro s₁ hs₁ s₂ hs₂ hlt
  have ht₁ := (bijOn_stationaryInverseProfile hj hr hR hnb).mapsTo hs₁
  have ht₂ := (bijOn_stationaryInverseProfile hj hr hR hnb).mapsTo hs₂
  by_contra hle; push Not at hle
  have hge := hsm.monotoneOn ht₂ ht₁ hle
  rw [stationaryRadialProfile_stationaryInverseProfile hj hr hR hnb hs₁,
    stationaryRadialProfile_stationaryInverseProfile hj hr hR hnb hs₂] at hge
  linarith

private lemma continuousOn_stationaryInverseProfile {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R) :
    ContinuousOn (stationaryInverseProfile j r R) (Icc 1 R) := by
  have hsm := strictMonoOn_stationaryInverseProfile hj hr hR hnb
  have hbij := bijOn_stationaryInverseProfile hj hr hR hnb
  rw [continuousOn_iff_continuous_domRestrict]
  let f : Icc 1 R → Icc 1 r := fun s ↦ ⟨stationaryInverseProfile j r R s, hbij.mapsTo s.2⟩
  have hf_cont : Continuous f := by
    have hf_mono : Monotone f := fun s₁ s₂ hle ↦ by
      change stationaryInverseProfile j r R s₁ ≤ stationaryInverseProfile j r R s₂
      exact hsm.monotoneOn s₁.2 s₂.2 hle
    have hf_surj : Surjective f := fun t ↦ by
      refine ⟨⟨stationaryRadialProfile j r R t,
        (stationaryRadialProfile_bijOn_Icc hj hr hR hnb).mapsTo t.2⟩, ?_⟩
      ext; exact stationaryInverseProfile_stationaryRadialProfile hj hr hR hnb t.2
    exact hf_mono.continuous_of_surjective hf_surj
  exact continuous_subtype_val.comp hf_cont

private lemma hasDerivAt_stationaryInverseProfile {j : ℕ} {r R s : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R)
    (hs : s ∈ Ioo 1 R) :
    HasDerivAt (stationaryInverseProfile j r R)
      (stationaryInverseProfile j r R s / √((j : ℝ) ^ 2 * s ^ 2 + stationaryConst j r R)) s := by
  have hcont := continuousOn_stationaryInverseProfile hj hr hR hnb
  have hF_ca : ContinuousAt (stationaryInverseProfile j r R) s :=
    hcont.continuousAt (Icc_mem_nhds hs.1 hs.2)
  set t : ℝ := stationaryInverseProfile j r R s
  have ht_ioo : t ∈ Ioo 1 r := by
    have hsm := strictMonoOn_stationaryInverseProfile hj hr hR hnb
    have h1 := hsm (left_mem_Icc.mpr hR.le) (Ioo_subset_Icc_self hs) hs.1
    have h2 := hsm (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr hR.le) hs.2
    rw [stationaryInverseProfile_one hj hr hR hnb] at h1
    rw [stationaryInverseProfile_outer hj hr hR hnb] at h2
    exact ⟨h1, h2⟩
  have ht0 : 0 < t := zero_lt_one.trans ht_ioo.1
  have hG_t : stationaryRadialProfile j r R t = s :=
    stationaryRadialProfile_stationaryInverseProfile hj hr hR hnb (Ioo_subset_Icc_self hs)
  have hGd : HasDerivAt (stationaryRadialProfile j r R)
      (deriv (stationaryRadialProfile j r R) t) t :=
    (hasDerivAt_stationaryRadialProfile ht0).differentiableAt.hasDerivAt
  have hGd_pos : 0 < deriv (stationaryRadialProfile j r R) t := by
    rw [(hasDerivAt_stationaryRadialProfile ht0).deriv]
    exact hasDerivAt_stationaryRadialProfile_pos_of_gt_one hj hr hR hnb ht_ioo.1
  have hGd_sqrt : deriv (stationaryRadialProfile j r R) t =
      √((j : ℝ) ^ 2 * s ^ 2 + stationaryConst j r R) / t := by
    rw [deriv_stationaryRadialProfile_eq_sqrt hj hr hR hnb ht_ioo.1.le, hG_t]
  have hcomp : ∀ᶠ y in 𝓝 s,
      stationaryRadialProfile j r R (stationaryInverseProfile j r R y) = y := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
    exact stationaryRadialProfile_stationaryInverseProfile hj hr hR hnb (Ioo_subset_Icc_self hy)
  have hderiv_inv := hGd.of_local_left_inverse hF_ca hGd_pos.ne' hcomp
  refine hderiv_inv.congr_deriv ?_
  rw [hGd_sqrt, inv_div]

/-- Logarithmic derivative `\label{fprims}` of the inverse profile $F = G^{-1}$ on $(1, R)$:
$F'(s) / F(s) = (j^2 s^2 + c_1)^{-1/2}$ for $s \in (1, R)$. -/
theorem deriv_stationaryInverseProfile_div {j : ℕ} {r R s : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R)
    (hs : s ∈ Ioo 1 R) :
    deriv (stationaryInverseProfile j r R) s / stationaryInverseProfile j r R s =
      1 / √((j : ℝ) ^ 2 * s ^ 2 + stationaryConst j r R) := by
  have hd := (hasDerivAt_stationaryInverseProfile hj hr hR hnb hs).deriv
  have hsm := strictMonoOn_stationaryInverseProfile hj hr hR hnb
  have h1 := hsm (left_mem_Icc.mpr hR.le) (Ioo_subset_Icc_self hs) hs.1
  rw [stationaryInverseProfile_one hj hr hR hnb] at h1
  have hF_pos : 0 < stationaryInverseProfile j r R s := zero_lt_one.trans h1
  rw [hd]; field_simp [hF_pos.ne']

/-- Log-radius integral `\label{okey}`: for $t \in [1, r]$ under `generalNitscheBound j r R`,
$\int_1^{G(t)} (j^2 s^2 + c_1)^{-1/2}\,ds = \log t$. -/
theorem integral_inv_sqrt_stationaryConst_eq_log {j : ℕ} {r R t : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R)
    (ht : t ∈ Icc 1 r) :
    (∫ s in (1 : ℝ)..(stationaryRadialProfile j r R t),
        1 / √((j : ℝ) ^ 2 * s ^ 2 + stationaryConst j r R)) =
      Real.log t := by
  have hG_mem : stationaryRadialProfile j r R t ∈ Icc 1 R :=
    (stationaryRadialProfile_bijOn_Icc hj hr hR hnb).mapsTo ht
  let L : ℝ → ℝ := fun s ↦ Real.log (stationaryInverseProfile j r R s)
  have hL_cont : ContinuousOn L (Icc 1 (stationaryRadialProfile j r R t)) := by
    have hF_cont := (continuousOn_stationaryInverseProfile hj hr hR hnb).mono
      (Icc_subset_Icc_right hG_mem.2)
    refine ContinuousOn.log hF_cont fun s hs ↦ ?_
    have h1 := (strictMonoOn_stationaryInverseProfile hj hr hR hnb).monotoneOn
      (left_mem_Icc.mpr hR.le) ⟨hs.1, hs.2.trans hG_mem.2⟩ hs.1
    rw [stationaryInverseProfile_one hj hr hR hnb] at h1
    exact (zero_lt_one.trans_le h1).ne'
  have hL_deriv : ∀ s ∈ Ioo 1 (stationaryRadialProfile j r R t),
      HasDerivAt L (1 / √((j : ℝ) ^ 2 * s ^ 2 + stationaryConst j r R)) s := by
    intro s hs
    have hs_ioo : s ∈ Ioo 1 R := ⟨hs.1, hs.2.trans_le hG_mem.2⟩
    have hFd := hasDerivAt_stationaryInverseProfile hj hr hR hnb hs_ioo
    have hF_pos : 0 < stationaryInverseProfile j r R s := by
      have h1 := (strictMonoOn_stationaryInverseProfile hj hr hR hnb)
        (left_mem_Icc.mpr hR.le) (Ioo_subset_Icc_self hs_ioo) hs_ioo.1
      rw [stationaryInverseProfile_one hj hr hR hnb] at h1
      exact zero_lt_one.trans h1
    have hcomp := (Real.hasDerivAt_log hF_pos.ne').comp s hFd
    refine hcomp.congr_deriv ?_
    field_simp [hF_pos.ne']
  have hint_pos : ∀ s ∈ Ioo 1 (stationaryRadialProfile j r R t),
      0 ≤ 1 / √((j : ℝ) ^ 2 * s ^ 2 + stationaryConst j r R) := fun _ _ ↦ by positivity
  have h_int := intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (by rw [uIcc_of_le hG_mem.1]; exact hL_cont)
    (by rw [min_eq_left hG_mem.1, max_eq_right hG_mem.1]; exact hL_deriv)
    (by rw [min_eq_left hG_mem.1, max_eq_right hG_mem.1]; exact hint_pos)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hG_mem.1 hL_cont hL_deriv h_int
  rw [hftc]
  simp only [L, stationaryInverseProfile_stationaryRadialProfile hj hr hR hnb ht,
    stationaryInverseProfile_one hj hr hR hnb, Real.log_one, sub_zero]

/-- Change-of-variables identity `\label{previous}`:
$\int_1^R s^2 (F'(s) / F(s))\,ds = \int_1^r (G(t)^2 / t)\,dt$ under `generalNitscheBound j r R`. -/
theorem integral_sq_mul_deriv_stationaryInverseProfile_div {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R) :
    (∫ s in (1 : ℝ)..R,
        s ^ 2 * (deriv (stationaryInverseProfile j r R) s / stationaryInverseProfile j r R s)) =
      ∫ t in (1 : ℝ)..r, stationaryRadialProfile j r R t ^ 2 / t := by
  have hG_cont : ContinuousOn (stationaryRadialProfile j r R) (Icc 1 r) :=
    continuousOn_stationaryRadialProfile.mono fun t ht ↦ zero_lt_one.trans_le ht.1
  have hG_deriv : ∀ t ∈ Ioo 1 r,
      HasDerivAt (stationaryRadialProfile j r R) (deriv (stationaryRadialProfile j r R) t) t :=
    fun t ht ↦
      (hasDerivAt_stationaryRadialProfile (zero_lt_one.trans ht.1)).differentiableAt.hasDerivAt
  have hG_nn : ∀ t ∈ Ioo 1 r, 0 ≤ deriv (stationaryRadialProfile j r R) t := fun t ht ↦ by
    rw [(hasDerivAt_stationaryRadialProfile (zero_lt_one.trans ht.1)).deriv]
    exact hasDerivAt_stationaryRadialProfile_nonneg hj hr hR hnb ht.1.le
  let g : ℝ → ℝ := fun s ↦ s ^ 2 / √((j : ℝ) ^ 2 * s ^ 2 + stationaryConst j r R)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := stationaryRadialProfile j r R) (f' := deriv (stationaryRadialProfile j r R)) (g := g)
    (by rw [uIcc_of_le hr.le]; exact hG_cont)
    (by rw [min_eq_left hr.le, max_eq_right hr.le]; exact hG_deriv)
    (by rw [min_eq_left hr.le, max_eq_right hr.le]; exact hG_nn)
  rw [stationaryRadialProfile_one hj hr, stationaryRadialProfile_self hj hr] at hsub
  have hlhs_int : (∫ s in (1 : ℝ)..R,
        s ^ 2 * (deriv (stationaryInverseProfile j r R) s / stationaryInverseProfile j r R s)) =
      ∫ s in (1 : ℝ)..R, g s := by
    have h_ae : ∀ᵐ s ∂volume, s ∈ Ioc 1 R →
        s ^ 2 * (deriv (stationaryInverseProfile j r R) s / stationaryInverseProfile j r R s) =
          g s := by
      have hne : ∀ᵐ s ∂volume, s ≠ R := by
        change volume {s : ℝ | ¬ s ≠ R} = 0
        simp only [not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
      filter_upwards [hne] with s hs_ne hs_mem
      have hs_ioo : s ∈ Ioo 1 R := ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs_ne⟩
      rw [deriv_stationaryInverseProfile_div hj hr hR hnb hs_ioo]
      dsimp [g]; ring
    exact intervalIntegral.integral_congr_ae (by rw [uIoc_of_le hR.le]; exact h_ae)
  have hrhs_int : (∫ t in (1 : ℝ)..r, (g ∘ stationaryRadialProfile j r R) t *
        deriv (stationaryRadialProfile j r R) t) =
      ∫ t in (1 : ℝ)..r, stationaryRadialProfile j r R t ^ 2 / t := by
    have h_ae : ∀ᵐ t ∂volume, t ∈ Ioc 1 r →
        (g ∘ stationaryRadialProfile j r R) t * deriv (stationaryRadialProfile j r R) t =
          stationaryRadialProfile j r R t ^ 2 / t := by
      have hne : ∀ᵐ t ∂volume, t ≠ r := by
        change volume {t : ℝ | ¬ t ≠ r} = 0
        simp only [not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
      filter_upwards [hne] with t ht_ne ht_mem
      have ht_ioo : t ∈ Ioo 1 r := ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht_ne⟩
      have hrad_pos : 0 < (j : ℝ) ^ 2 * stationaryRadialProfile j r R t ^ 2 +
          stationaryConst j r R := by
        have ht0 : 0 < t := zero_lt_one.trans ht_ioo.1
        have hd_pos : 0 < deriv (stationaryRadialProfile j r R) t := by
          rw [(hasDerivAt_stationaryRadialProfile ht0).deriv]
          exact hasDerivAt_stationaryRadialProfile_pos_of_gt_one hj hr hR hnb ht_ioo.1
        have hsq := deriv_stationaryRadialProfile_sq (R := R) hj hr ht0
        have h_eq : ((j : ℝ) ^ 2 * stationaryRadialProfile j r R t ^ 2 + stationaryConst j r R) =
            (deriv (stationaryRadialProfile j r R) t * t) ^ 2 := by
          rw [mul_pow, hsq]; field_simp [ht0.ne']
        rw [h_eq]; exact sq_pos_of_pos (mul_pos hd_pos ht0)
      have hsqrt_ne : √((j : ℝ) ^ 2 * stationaryRadialProfile j r R t ^ 2 +
          stationaryConst j r R) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
      dsimp only [g, Function.comp_apply]
      rw [deriv_stationaryRadialProfile_eq_sqrt hj hr hR hnb ht_ioo.1.le,
        div_mul_div_comm, mul_comm _ t, mul_div_mul_right _ _ hsqrt_ne]
    exact intervalIntegral.integral_congr_ae (by rw [uIoc_of_le hr.le]; exact h_ae)
  rw [hlhs_int, ← hsub, hrhs_int]

/-- Repaired inverse-profile integral formula `\label{kina}`: for $\tau \in [1, R]$ under
$0 < j$, $1 < r$, $1 < R$, `generalNitscheBound j r R`,
`stationaryInverseProfile j r R τ = Real.exp (∫ s in (1..τ), (j^2 s^2 + c₁)^(-1/2))`. -/
theorem stationaryInverseProfile_eq_exp_integral {j : ℕ} {r R τ : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R)
    (hτ : τ ∈ Icc 1 R) :
    stationaryInverseProfile j r R τ =
      Real.exp (∫ s in (1 : ℝ)..τ, 1 / √((j : ℝ) ^ 2 * s ^ 2 + stationaryConst j r R)) := by
  obtain ⟨t, ht, hGt⟩ := (stationaryRadialProfile_bijOn_Icc hj hr hR hnb).surjOn hτ
  have hlog := integral_inv_sqrt_stationaryConst_eq_log hj hr hR hnb ht
  rw [hGt] at hlog
  rw [hlog, Real.exp_log (zero_lt_one.trans_le ht.1), ← hGt,
    stationaryInverseProfile_stationaryRadialProfile hj hr hR hnb ht]

/-- Disproof of the literal `\label{kina}` display from Section 4.1 of `arXiv:2405.08902v1`
($F(\tau) = r \exp(\int_1^\tau (s^2 + c_1)^{-1/2}\,ds)$): at $j = 2, r = 2, R = 17 / 8, \tau = 1$,
the RHS evaluates to $2$ while `stationaryInverseProfile 2 2 (17 / 8) 1 = 1`. -/
theorem stationaryInverseProfile_ne_paper_kina :
    stationaryInverseProfile 2 2 (17 / 8) 1 ≠
      2 * Real.exp (∫ s in (1 : ℝ)..1, 1 / √(s ^ 2 + stationaryConst 2 2 (17 / 8))) := by
  have hnb : generalNitscheBound 2 2 (17 / 8) := by rw [generalNitscheBound_iff]; norm_num
  rw [stationaryInverseProfile_one (by decide) (by norm_num) (by norm_num) hnb,
    intervalIntegral.integral_same, Real.exp_zero, mul_one]
  norm_num

end StationaryInverseAndConst

/-! ### 2. Squeezing-Harmonic Mapping $g^\diamond$ and Figure 1 Benchmark -/

section SqueezingHarmonicMap

/-- The critical squeezing-harmonic mapping $g^\diamond : \mathbb{C} \to \mathbb{C}$ associated
with target outer radius $R$ and degree $j$: equal to $g^\circ$ on $1 \le |z|$ and the unit-circle
squeezing map $(z / |z|)^j$ on $0 < |z| < 1$. -/
noncomputable def squeezingHarmonicMap (j : ℕ) (R : ℝ) (z : ℂ) : ℂ :=
  if 1 ≤ ‖z‖ then stationaryHarmonicMap j (criticalNitscheRadius j R) R z
  else (z / (‖z‖ : ℂ)) ^ j

/-- Definitional equation for `Papers.arxiv_2405_08902.squeezingHarmonicMap`. -/
theorem squeezingHarmonicMap_def (j : ℕ) (R : ℝ) :
    squeezingHarmonicMap j R = fun z ↦
      if 1 ≤ ‖z‖ then stationaryHarmonicMap j (criticalNitscheRadius j R) R z
      else (z / (‖z‖ : ℂ)) ^ j := rfl

/-- Rescaled squeezing-harmonic mapping on the annulus $\mathbb{A}(1, r)$, pulled back by
$z \mapsto (r_\circ(j, R) / r) z$. -/
noncomputable def unitSqueezingHarmonicMap (j : ℕ) (r R : ℝ) (z : ℂ) : ℂ :=
  squeezingHarmonicMap j R (((criticalNitscheRadius j R / r : ℝ) : ℂ) * z)

/-- Definitional equation for `Papers.arxiv_2405_08902.unitSqueezingHarmonicMap`. -/
theorem unitSqueezingHarmonicMap_def (j : ℕ) (r R : ℝ) :
    unitSqueezingHarmonicMap j r R = fun z ↦
      squeezingHarmonicMap j R (((criticalNitscheRadius j R / r : ℝ) : ℂ) * z) := rfl

/-- On $\{z : 0 < \|z\| < 1\}$, `squeezingHarmonicMap j R` has constant modulus $1$. -/
theorem norm_squeezingHarmonicMap_of_norm_lt_one (j : ℕ) (R : ℝ) {z : ℂ}
    (hz0 : 0 < ‖z‖) (hz1 : ‖z‖ < 1) :
    ‖squeezingHarmonicMap j R z‖ = 1 := by
  rw [squeezingHarmonicMap, ite_eq_right hz1.not_ge, norm_pow, norm_div, norm_real,
    Real.norm_of_nonneg hz0.le, div_self hz0.ne', one_pow]

/-- On $\{z : 0 < \|z\| < 1\}$, the real Jacobian determinant of `squeezingHarmonicMap j R`
vanishes identically. -/
theorem det_fderiv_squeezingHarmonicMap_eq_zero (j : ℕ) (R : ℝ) {z : ℂ}
    (hz0 : 0 < ‖z‖) (hz1 : ‖z‖ < 1) :
    (fderiv ℝ (squeezingHarmonicMap j R) z).det = 0 := by
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz0.ne'
  have hev : squeezingHarmonicMap j R =ᶠ[𝓝 z] fun w ↦ (w / (‖w‖ : ℂ)) ^ j := by
    have hopen : IsOpen {w : ℂ | ‖w‖ < 1} := isOpen_lt continuous_norm continuous_const
    filter_upwards [hopen.mem_nhds hz1] with w hw
    exact ite_eq_right hw.not_ge
  rw [hev.fderiv_eq]
  have hray : (fun t : ℝ ↦ ((1 + t : ℝ) • z / (‖(1 + t : ℝ) • z‖ : ℂ)) ^ j) =ᶠ[𝓝 (0 : ℝ)]
      fun _ ↦ (z / (‖z‖ : ℂ)) ^ j := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t (ht : (-1 : ℝ) < t)
    have ht1 : 0 < 1 + t := by linarith
    rw [norm_smul, Real.norm_of_nonneg ht1.le, Complex.real_smul, ofReal_mul]
    congr 1
    have h1t_c : ((1 + t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht1.ne'
    field_simp [h1t_c, ofReal_ne_zero.mpr hz0.ne']
  have hnorm_cd : ContDiffAt ℝ 1 (fun w : ℂ ↦ (‖w‖ : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z ((contDiffAt_norm ℝ hz_ne).of_le one_le_two)
  have hdiv_d : DifferentiableAt ℝ (fun w : ℂ ↦ w / (‖w‖ : ℂ)) z := by
    have hinv : DifferentiableAt ℝ (fun w : ℂ ↦ (‖w‖ : ℂ)⁻¹) z :=
      (hnorm_cd.differentiableAt one_ne_zero).inv (ofReal_ne_zero.mpr hz0.ne')
    have heq : (fun w : ℂ ↦ w / (‖w‖ : ℂ)) = fun w : ℂ ↦ w * (‖w‖ : ℂ)⁻¹ :=
      funext fun w ↦ div_eq_mul_inv w (‖w‖ : ℂ)
    rw [heq]
    exact (differentiableAt_id (𝕜 := ℝ)).mul hinv
  have hpow_d : DifferentiableAt ℝ (fun w : ℂ ↦ (w / (‖w‖ : ℂ)) ^ j) z := hdiv_d.pow j
  have hline : HasDerivAt ((fun w : ℂ ↦ (w / (‖w‖ : ℂ)) ^ j) ∘ fun t : ℝ ↦ (1 + t : ℝ) • z)
      (fderiv ℝ (fun w ↦ (w / (‖w‖ : ℂ)) ^ j) z z) 0 := by
    have hγ : HasDerivAt (fun t : ℝ ↦ (1 + t : ℝ) • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).smul_const z
    have hfz : HasFDerivAt (fun w : ℂ ↦ (w / (‖w‖ : ℂ)) ^ j)
        (fderiv ℝ (fun w : ℂ ↦ (w / (‖w‖ : ℂ)) ^ j) z) ((1 + (0 : ℝ)) • z) := by
      simpa only [add_zero, one_smul] using hpow_d.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt 0 hfz hγ
  have hzero_vec : fderiv ℝ (fun w ↦ (w / (‖w‖ : ℂ)) ^ j) z z = 0 :=
    hline.unique ((hasDerivAt_const 0 ((z / (‖z‖ : ℂ)) ^ j)).congr_of_eventuallyEq hray)
  have hker : LinearMap.ker (fderiv ℝ (fun w ↦ (w / (‖w‖ : ℂ)) ^ j) z).toLinearMap ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨z, hzero_vec, hz_ne⟩
  exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker

/-- On `openAnnulus 1 (criticalNitscheRadius j R)`, `squeezingHarmonicMap j R` is harmonic. -/
theorem harmonicOnNhd_squeezingHarmonicMap (j : ℕ) (R : ℝ) :
    HarmonicOnNhd (squeezingHarmonicMap j R) (openAnnulus 1 (criticalNitscheRadius j R)) := by
  intro z hz
  have hz1 : 1 < ‖z‖ := (mem_openAnnulus.mp hz).1
  have hopen : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hev : squeezingHarmonicMap j R =ᶠ[𝓝 z]
      stationaryHarmonicMap j (criticalNitscheRadius j R) R := by
    filter_upwards [hopen.mem_nhds hz1] with w hw; exact ite_eq_left hw.le
  exact (harmonicAt_congr_nhds hev).2
    (harmonicOnNhd_stationaryHarmonicMap j (criticalNitscheRadius j R) R z
      (norm_ne_zero_iff.mp (by linarith)))

private lemma hasFDerivAt_unitCircleDiv {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    HasFDerivAt (fun z : ℂ ↦ z / (‖z‖ : ℂ))
      (fderiv ℝ (fun z : ℂ ↦ z / (‖z‖ : ℂ)) w) w ∧
    planarWirtingerDeriv (fun z : ℂ ↦ z / (‖z‖ : ℂ)) w = 1 / 2 ∧
    planarWirtingerDerivBar (fun z : ℂ ↦ z / (‖z‖ : ℂ)) w = -(w ^ 2 / 2) := by
  rw [mem_sphere_zero_iff_norm] at hw
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  have hfderiv_n : HasFDerivAt (fun z : ℂ ↦ (‖z‖ : ℂ))
      ((2 * (‖w‖ : ℂ))⁻¹ • (Complex.ofRealCLM.comp (2 • innerSL ℝ w))) w := by
    have hsq : HasFDerivAt (fun z : ℂ ↦ (‖z‖ ^ 2 : ℝ)) (2 • innerSL ℝ w) w :=
      (hasStrictFDerivAt_norm_sq w).hasFDerivAt
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖w‖ ^ 2))) (‖w‖ ^ 2) :=
      Real.hasDerivAt_sqrt (pow_pos (norm_pos_iff.mpr hw_ne) 2).ne'
    have hcomp := Complex.ofRealCLM.hasFDerivAt.comp w (hsqrt.comp_hasFDerivAt w hsq)
    refine (hcomp.congr_of_eventuallyEq (.of_forall fun y ↦ by
      simp [Real.sqrt_sq (norm_nonneg y)])).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      Complex.ofRealCLM_apply, Real.sqrt_sq (norm_nonneg w), smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, one_div]
  have hnorm_w : planarWirtingerDeriv (fun z : ℂ ↦ (‖z‖ : ℂ)) w = conj w / 2 := by
    rw [planarWirtingerDeriv_eq_fderiv, hfderiv_n.fderiv]
    simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply, Pi.smul_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, Complex.inner, smul_eq_mul, hw, ofReal_one]
    apply Complex.ext <;> simp <;> ring
  have hnorm_b : planarWirtingerDerivBar (fun z : ℂ ↦ (‖z‖ : ℂ)) w = w / 2 := by
    rw [planarWirtingerDerivBar_eq_fderiv, hfderiv_n.fderiv]
    simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply, Pi.smul_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, Complex.inner, smul_eq_mul, hw, ofReal_one]
    apply Complex.ext <;> simp <;> ring
  have hg₀_d : DifferentiableAt ℝ (fun z : ℂ ↦ z / (‖z‖ : ℂ)) w := by
    have hinv : DifferentiableAt ℝ (fun z : ℂ ↦ (‖z‖ : ℂ)⁻¹) w :=
      hfderiv_n.differentiableAt.inv
        (by change (‖w‖ : ℂ) ≠ 0; rw [hw, ofReal_one]; exact one_ne_zero)
    have heq : (fun z : ℂ ↦ z / (‖z‖ : ℂ)) = fun z : ℂ ↦ z * (‖z‖ : ℂ)⁻¹ :=
      funext fun z ↦ div_eq_mul_inv z (‖z‖ : ℂ)
    rw [heq]
    exact (differentiableAt_id (𝕜 := ℝ)).mul hinv
  have hmul_fd : fderiv ℝ (fun z : ℂ ↦ (‖z‖ : ℂ) * (z / (‖z‖ : ℂ))) w =
      fderiv ℝ (fun z : ℂ ↦ z) w := by
    have hmul : (fun z : ℂ ↦ (‖z‖ : ℂ) * (z / (‖z‖ : ℂ))) =ᶠ[𝓝 w] fun z ↦ z := by
      filter_upwards [isOpen_ne.mem_nhds hw_ne] with z hz
      rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
    exact hmul.fderiv_eq
  have hfd_prod := (hfderiv_n.differentiableAt.hasFDerivAt.mul hg₀_d.hasFDerivAt).fderiv
  have hfd_id : (‖w‖ : ℂ) • fderiv ℝ (fun z : ℂ ↦ z / (‖z‖ : ℂ)) w +
      (w / (‖w‖ : ℂ)) • fderiv ℝ (fun z : ℂ ↦ (‖z‖ : ℂ)) w = fderiv ℝ (fun z : ℂ ↦ z) w := by
    change (fderiv ℝ ((fun z ↦ (‖z‖ : ℂ)) * fun z ↦ z / (‖z‖ : ℂ)) w) = _ at hmul_fd
    rw [← hfd_prod, hmul_fd]
  have hmul_c : w * conj w = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hw, one_pow, ofReal_one]
  refine ⟨hg₀_d.hasFDerivAt, ?_, ?_⟩
  · have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ (2 : ℂ)⁻¹ * (L 1 - I * L I)) hfd_id
    simp only [add_apply, smul_apply, smul_eq_mul, hw, ofReal_one, div_one, one_mul,
      fderiv_fun_id, ContinuousLinearMap.id_apply] at h1
    have hnw : (2 : ℂ)⁻¹ * (fderiv ℝ (fun z : ℂ ↦ (‖z‖ : ℂ)) w 1 -
        I * fderiv ℝ (fun z : ℂ ↦ (‖z‖ : ℂ)) w I) = conj w / 2 := by
      rw [← planarWirtingerDeriv_eq_fderiv]; exact hnorm_w
    have hid : (2 : ℂ)⁻¹ * ((1 : ℂ) - I * I) = 1 := by simp; norm_num
    rw [hid] at h1
    rw [planarWirtingerDeriv_eq_fderiv]
    linear_combination h1 - w * hnw - 2⁻¹ * hmul_c
  · have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ (2 : ℂ)⁻¹ * (L 1 + I * L I)) hfd_id
    simp only [add_apply, smul_apply, smul_eq_mul, hw, ofReal_one, div_one, one_mul,
      fderiv_fun_id, ContinuousLinearMap.id_apply] at h1
    have hnb : (2 : ℂ)⁻¹ * (fderiv ℝ (fun z : ℂ ↦ (‖z‖ : ℂ)) w 1 +
        I * fderiv ℝ (fun z : ℂ ↦ (‖z‖ : ℂ)) w I) = w / 2 := by
      rw [← planarWirtingerDerivBar_eq_fderiv]; exact hnorm_b
    have hid : (2 : ℂ)⁻¹ * ((1 : ℂ) + I * I) = 0 := by simp
    rw [hid] at h1
    rw [planarWirtingerDerivBar_eq_fderiv]
    linear_combination h1 - w * hnb

/-- Global $C^1$ regularity of `squeezingHarmonicMap j R` on $\{0\}^c$ for $0 < j$, $1 < R$. -/
theorem contDiffOn_squeezingHarmonicMap {j : ℕ} {R : ℝ} (hj : 0 < j) (hR : 1 < R) :
    ContDiffOn ℝ 1 (squeezingHarmonicMap j R) ({0}ᶜ : Set ℂ) := by
  set r₀ := criticalNitscheRadius j R
  have hr₀ : 1 < r₀ := one_lt_criticalNitscheRadius hj hR
  have hspec := criticalNitscheRadius_spec hj hR.le
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀
  have hr₀j_ne : r₀ ^ j ≠ 0 := pow_ne_zero j hr₀_pos.ne'
  have h1r : 1 - r₀ ^ (2 * j) ≠ 0 := by
    have : 1 < r₀ ^ (2 * j) := one_lt_pow₀ hr₀ (by omega); linarith
  have hR_eq : r₀ ^ j * R = (1 / 2 : ℝ) * (1 + r₀ ^ (2 * j)) := by
    have hz : r₀ ^ (-(j : ℤ)) = (r₀ ^ j)⁻¹ := by rw [zpow_neg, zpow_natCast]
    rw [hz] at hspec; field_simp [hr₀j_ne] at hspec ⊢; linarith
  have hc1 : (r₀ ^ j * R - r₀ ^ (2 * j)) / (1 - r₀ ^ (2 * j)) = (2 : ℝ)⁻¹ := by
    rw [hR_eq]; field_simp [h1r]; ring
  have hc2 : (1 - r₀ ^ j * R) / (1 - r₀ ^ (2 * j)) = (2 : ℝ)⁻¹ := by
    rw [hR_eq]; field_simp [h1r]; ring
  let g₁ : ℂ → ℂ := stationaryHarmonicMap j r₀ R
  let g₀ : ℂ → ℂ := fun w ↦ (w / (‖w‖ : ℂ)) ^ j
  have hg₁_cd : ContDiffOn ℝ 1 g₁ ({0}ᶜ : Set ℂ) := by
    intro w hw
    have hw' : w ≠ 0 := hw
    have hc_hol : ContDiffAt ℝ 1 (fun z : ℂ ↦ (((1 - r₀ ^ j * R) / (1 - r₀ ^ (2 * j)) : ℝ) : ℂ) *
        z ^ j) w := (contDiffAt_const (𝕜 := ℝ)).mul ((contDiffAt_id (𝕜 := ℝ)).pow j)
    have hc_anti : ContDiffAt ℝ 1 (fun z : ℂ ↦ (((r₀ ^ j * R - r₀ ^ (2 * j)) /
        (1 - r₀ ^ (2 * j)) : ℝ) : ℂ) * (conj z) ^ (-(j : ℤ))) w := by
      have hcz : ContDiffAt ℝ 1 (fun z : ℂ ↦ (conj z) ^ (-(j : ℤ))) w := by
        simp only [zpow_neg, zpow_natCast]
        have hpow : ContDiffAt ℝ 1 (fun z : ℂ ↦ (conj z) ^ j) w :=
          (Complex.conjCLE.contDiff.contDiffAt.pow j)
        exact hpow.inv (pow_ne_zero j ((map_ne_zero_iff (starRingEnd ℂ)
          (RingHom.injective _)).mpr hw'))
      exact contDiffAt_const.mul hcz
    exact (hc_anti.add hc_hol).contDiffWithinAt
  have hg₀_cd : ContDiffOn ℝ 1 g₀ ({0}ᶜ : Set ℂ) := by
    intro w hw
    have hw' : w ≠ 0 := hw
    have hn_cd : ContDiffAt ℝ 1 (fun z : ℂ ↦ (‖z‖ : ℂ)) w :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp w ((contDiffAt_norm ℝ hw').of_le one_le_two)
    have hdiv_cd : ContDiffAt ℝ 1 (fun z : ℂ ↦ z / (‖z‖ : ℂ)) w := by
      have hinv : ContDiffAt ℝ 1 (fun z : ℂ ↦ (‖z‖ : ℂ)⁻¹) w :=
        hn_cd.inv (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw'))
      have heq : (fun z : ℂ ↦ z / (‖z‖ : ℂ)) = fun z : ℂ ↦ z * (‖z‖ : ℂ)⁻¹ :=
        funext fun z ↦ div_eq_mul_inv z (‖z‖ : ℂ)
      rw [heq]
      exact (contDiffAt_id (𝕜 := ℝ)).mul hinv
    exact (hdiv_cd.pow j).contDiffWithinAt
  have h_eq_sphere : ∀ w ∈ sphere (0 : ℂ) 1, g₁ w = g₀ w := fun w hw ↦ by
    rw [mem_sphere_zero_iff_norm] at hw
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
    have hconj : conj w = w⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [mul_conj, normSq_eq_norm_sq, hw, one_pow, ofReal_one])
    have hg₁_crit := stationaryHarmonicMap_critical hj hR w
    dsimp [g₁, g₀]
    change stationaryHarmonicMap j (criticalNitscheRadius j R) R w = _
    rw [hg₁_crit, hw, ofReal_one, div_one, hconj, inv_zpow, ← zpow_neg, neg_neg, zpow_natCast]
    ring
  have h_fderiv_sphere : ∀ w ∈ sphere (0 : ℂ) 1, fderiv ℝ g₁ w = fderiv ℝ g₀ w := by
    intro w hw
    obtain ⟨hfd_div, hdiv_w, hdiv_b⟩ := hasFDerivAt_unitCircleDiv hw
    rw [mem_sphere_zero_iff_norm] at hw
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
    have hconj : conj w = w⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [mul_conj, normSq_eq_norm_sq, hw, one_pow, ofReal_one])
    obtain ⟨hg₁_w0, hg₁_b0⟩ :=
      planarWirtinger_stationaryHarmonicMap (j := j) (r := r₀) (R := R) hw_ne
    have hg₁_w : planarWirtingerDeriv g₁ w = ((j : ℂ) / 2) * w ^ (j - 1) := by
      dsimp [g₁]; rw [hg₁_w0, hc2]; push_cast; ring
    have hg₁_b : planarWirtingerDerivBar g₁ w = -((j : ℂ) / 2) * (conj w) ^ (-(j : ℤ) - 1) := by
      dsimp [g₁]; rw [hg₁_b0, hc1]; push_cast; ring
    have hg₀_w : planarWirtingerDeriv g₀ w = ((j : ℂ) / 2) * w ^ (j - 1) := by
      have hcomp : g₀ = (fun z : ℂ ↦ z ^ j) ∘ (fun z : ℂ ↦ z / (‖z‖ : ℂ)) := rfl
      rw [hcomp, planarWirtingerDeriv_comp_of_differentiableAt_left (by fun_prop)
        hfd_div.differentiableAt, (hasDerivAt_pow j _).deriv, hw, ofReal_one, div_one, hdiv_w]
      ring
    have hg₀_b : planarWirtingerDerivBar g₀ w =
        -((j : ℂ) / 2) * (conj w) ^ (-(j : ℤ) - 1) := by
      have hcomp : g₀ = (fun z : ℂ ↦ z ^ j) ∘ (fun z : ℂ ↦ z / (‖z‖ : ℂ)) := rfl
      rw [hcomp, planarWirtingerDerivBar_comp_of_differentiableAt_left (by fun_prop)
        hfd_div.differentiableAt, (hasDerivAt_pow j _).deriv, hw, ofReal_one, div_one, hdiv_b]
      have hconj_pow : (conj w) ^ (-(j : ℤ) - 1) = w ^ (j + 1) := by
        rw [hconj, sub_eq_add_neg, zpow_add₀ (inv_ne_zero hw_ne), zpow_neg, zpow_natCast,
          inv_pow, inv_inv, zpow_neg_one, inv_inv, ← pow_succ]
      rw [hconj_pow]
      cases j with
      | zero => omega
      | succ n => simp only [Nat.add_sub_cancel]; rw [pow_add, pow_succ]; ring
    ext v
    rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar g₁ w v,
      fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar g₀ w v,
      hg₁_w, hg₁_b, hg₀_w, hg₀_b]
  let f' : ℂ → ℂ →L[ℝ] ℂ := fun z ↦ if 1 ≤ ‖z‖ then fderiv ℝ g₁ z else fderiv ℝ g₀ z
  have hf_fderiv : ∀ z ∈ ({0}ᶜ : Set ℂ), HasFDerivAt (squeezingHarmonicMap j R) (f' z) z := by
    intro z hz
    rcases lt_trichotomy ‖z‖ 1 with hz_lt | hz_eq | hz_gt
    · have hev : squeezingHarmonicMap j R =ᶠ[𝓝 z] g₀ := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz_lt] with w hw
        exact ite_eq_right hw.not_ge
      have hgd := ((hg₀_cd z hz).differentiableWithinAt one_ne_zero).differentiableAt
        (isOpen_compl_singleton.mem_nhds hz)
      rw [show f' z = fderiv ℝ g₀ z from ite_eq_right hz_lt.not_ge]
      exact hgd.hasFDerivAt.congr_of_eventuallyEq hev
    · have hs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hz_eq
      rw [show f' z = fderiv ℝ g₁ z from ite_eq_left hz_eq.ge]
      have hgd1 := ((hg₁_cd z hz).differentiableWithinAt one_ne_zero).differentiableAt
        (isOpen_compl_singleton.mem_nhds hz)
      have hgd0 := ((hg₀_cd z hz).differentiableWithinAt one_ne_zero).differentiableAt
        (isOpen_compl_singleton.mem_nhds hz)
      have hfd1 := hgd1.hasFDerivAt
      have hfd0 := h_fderiv_sphere z hs ▸ hgd0.hasFDerivAt
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hfd1 hfd0 ⊢
      intro c hc
      filter_upwards [hfd1 hc, hfd0 hc] with h h1 h0
      have hfz : squeezingHarmonicMap j R z = g₁ z := ite_eq_left hz_eq.ge
      have hfz0 : squeezingHarmonicMap j R z = g₀ z := by rw [hfz, h_eq_sphere z hs]
      by_cases hnorm : 1 ≤ ‖z + h‖
      · rwa [squeezingHarmonicMap, ite_eq_left hnorm, hfz]
      · rwa [squeezingHarmonicMap, ite_eq_right hnorm, hfz0]
    · have hev : squeezingHarmonicMap j R =ᶠ[𝓝 z] g₁ := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz_gt] with w hw
        exact ite_eq_left hw.le
      have hgd := ((hg₁_cd z hz).differentiableWithinAt one_ne_zero).differentiableAt
        (isOpen_compl_singleton.mem_nhds hz)
      rw [show f' z = fderiv ℝ g₁ z from ite_eq_left hz_gt.le]
      exact hgd.hasFDerivAt.congr_of_eventuallyEq hev
  have hf'_cont : ContinuousOn f' ({0}ᶜ : Set ℂ) := by
    have hfd1_cont : ContinuousOn (fderiv ℝ g₁) ({0}ᶜ : Set ℂ) :=
      hg₁_cd.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl
    have hfd0_cont : ContinuousOn (fderiv ℝ g₀) ({0}ᶜ : Set ℂ) :=
      hg₀_cd.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl
    have heq_f' : f' = ({z : ℂ | 1 ≤ ‖z‖}).piecewise (fderiv ℝ g₁) (fderiv ℝ g₀) := by
      ext z v; simp [f', Set.piecewise]
    rw [heq_f']
    refine ContinuousOn.piecewise ?_ (hfd1_cont.mono inter_subset_left)
      (hfd0_cont.mono inter_subset_left)
    intro z hz
    have hfr : z ∈ frontier {z : ℂ | 1 ≤ ‖z‖} := hz.2
    have hnorm1 : ‖z‖ = 1 := by
      have hle1 : 1 ≤ ‖z‖ := (isClosed_le continuous_const continuous_norm).closure_subset
        (frontier_subset_closure hfr)
      have hlt_or : ‖z‖ ≤ 1 := by
        by_contra hgt; push Not at hgt
        have h_in : z ∈ interior {w : ℂ | 1 ≤ ‖w‖} :=
          interior_maximal (s := {w : ℂ | 1 ≤ ‖w‖}) (t := {w : ℂ | 1 < ‖w‖})
            (fun _ (hw : 1 < ‖_‖) ↦ show 1 ≤ ‖_‖ from hw.le)
            (isOpen_lt continuous_const continuous_norm) hgt
        exact hfr.2 h_in
      exact le_antisymm hlt_or hle1
    exact h_fderiv_sphere z (mem_sphere_zero_iff_norm.mpr hnorm1)
  have h1_coe : (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 := rfl
  rw [h1_coe, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_compl_singleton]
  refine ⟨fun z hz ↦ (hf_fderiv z hz).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by simp), ?_⟩
  have h_zero : ContDiffOn ℝ 0 (fderiv ℝ (squeezingHarmonicMap j R)) ({0}ᶜ : Set ℂ) :=
    contDiffOn_zero.mpr (hf'_cont.congr fun z hz ↦ (hf_fderiv z hz).fderiv)
  exact h_zero.of_le (by simp)

/-- Figure 1 benchmark: `criticalNitscheRadius 2 (17 / 8) = 2`. -/
theorem criticalNitscheRadius_two_seventeen_eighths :
    criticalNitscheRadius 2 (17 / 8) = 2 := by
  rw [criticalNitscheRadius_def]
  have hsq : √((17 / 8 : ℝ) ^ 2 - 1) = 15 / 8 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  rw [hsq]
  norm_num [Real.sqrt_eq_rpow]

/-- Figure 1 benchmark: `criticalNitscheRadius 2 (17 / 8) / 4 = 1 / 2`. -/
theorem criticalNitscheRadius_two_seventeen_eighths_div_four :
    criticalNitscheRadius 2 (17 / 8) / 4 = 1 / 2 := by
  rw [criticalNitscheRadius_two_seventeen_eighths]
  norm_num

end SqueezingHarmonicMap

end Papers.arxiv_2405_08902
