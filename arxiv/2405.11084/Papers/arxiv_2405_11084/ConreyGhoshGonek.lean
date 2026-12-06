module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Shifting the ordinates
   of zeros of the Riemann zeta function", arXiv:2405.11084, https://arxiv.org/abs/2405.11084,
   DOI: https://doi.org/10.1515/forum-2024-0095. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DivisorMeanValue
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_11084.ChiFactorAsymptotics
public import Papers.arxiv_2405_11084.DirichletCoeffs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2405_11084.StationaryPhaseIntegral
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Conrey–Ghosh–Gonek Twisted `χ`-Integral Estimate

This module formalizes Lemma 2.9 (`\label{lem:CGG-get schwifty}`, `\eqref{eq:prunes}`) of
`arXiv:2405.11084v2`, a variant of Conrey, Ghosh, and Gonek (1998, Lemma 1):
for `j ∈ {0, ±1}`, `2 T₁ > T₂ > T₁ ≥ 10(|y| + 1)`, `c ∈ [1/2, 10]`, and `v > 0`,
`(2π i)⁻¹ ∫_{c - i T₂}^{c - i T₁} PaperLib.RiemannZeta.chiFactor (1 - s + i y) f_j(s) v^{-s} ds`
equals `v^{-i y} CircleMethod.stdExp v * g_j(v) · 1_{(T'₁, T'₂]}(2π v) + O_y(E)`, where
`T'_k = T_k + y`.

## Main declarations

- `Papers.arxiv_2405_11084.cggFactor`: the auxiliary factor `f_j(s)` (`1`, `ψ(s / 2)`, or
  `ψ((1 - s) / 2)`).
- `Papers.arxiv_2405_11084.cggMainFactor`: the main-term factor `g_j(v)` (`1`,
  `log(π v) - π i / 2`, or `log(π v) + π i / 2`).
- `Papers.arxiv_2405_11084.conrey_ghosh_gonek_chi_integral`:
  the uniform Conrey–Ghosh–Gonek oscillatory `χ`-integral estimate (`\eqref{eq:prunes}`).

## Source correspondence

All references are to `arXiv:2405.11084v2`:

- `\label{lem:CGG-get schwifty}` and `\eqref{eq:prunes}`:
  `cggFactor`, `cggMainFactor`, `conrey_ghosh_gonek_chi_integral`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Real Filter Set Topology MeasureTheory intervalIntegral
open scoped Real

namespace Papers.arxiv_2405_11084

/-- Auxiliary factor `f_j(s)` in Lemma 2.9:
`1` for `j = 0`, `ψ(s / 2)` for `j = 1`, and `ψ((1 - s) / 2)` for `j = -1`. -/
noncomputable def cggFactor (j : ℤ) (s : ℂ) : ℂ :=
  if j = 0 then 1
  else if j = 1 then Complex.digamma (s / 2)
  else if j = -1 then Complex.digamma ((1 - s) / 2)
  else 0

/-- Main-term logarithmic factor `g_j(v)` in Lemma 2.9:
`1` for `j = 0`, `log(π v) - π i / 2` for `j = 1`, and `log(π v) + π i / 2` for `j = -1`. -/
noncomputable def cggMainFactor (j : ℤ) (v : ℝ) : ℂ :=
  if j = 0 then 1
  else if j = 1 then Complex.log ((Real.pi * v : ℝ) : ℂ) - (Real.pi : ℂ) * Complex.I / 2
  else if j = -1 then Complex.log ((Real.pi * v : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I / 2
  else 0

private lemma norm_ofReal_add_mul_I {a b : ℝ} (hb : 0 < b) :
    ‖(a : ℂ) + (b : ℂ) * I‖ = b * Real.sqrt (1 + (a / b) ^ 2) := by
  set s : ℂ := (a : ℂ) + (b : ℂ) * I
  have hsq : ‖s‖ ^ 2 = (b * Real.sqrt (1 + (a / b) ^ 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by positivity),
      show s.re = a by simp [s], show s.im = b by simp [s]]
    field_simp [hb.ne']; ring
  exact (sq_eq_sq₀ (norm_nonneg s) (by positivity)).mp hsq

private lemma arg_ofReal_add_mul_I {a b : ℝ} (hb : 0 < b) :
    ((a : ℂ) + (b : ℂ) * I).arg = Real.pi / 2 - Real.arctan (a / b) := by
  set s : ℂ := (a : ℂ) + (b : ℂ) * I
  set θ : ℝ := Real.pi / 2 - Real.arctan (a / b)
  have hs0 : s ≠ 0 := fun h ↦ hb.ne' (by simpa [s] using congrArg Complex.im h)
  have hnorm_eq : ‖s‖ = b * Real.sqrt (1 + (a / b) ^ 2) := norm_ofReal_add_mul_I hb
  have hsqrt_pos : 0 < Real.sqrt (1 + (a / b) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcos : Real.cos θ = s.re / ‖s‖ := by
    dsimp [θ]; rw [Real.cos_pi_div_two_sub, Real.sin_arctan, hnorm_eq, show s.re = a by simp [s]]
    field_simp [hb.ne', hsqrt_pos.ne']
  have hsin : Real.sin θ = s.im / ‖s‖ := by
    dsimp [θ]; rw [Real.sin_pi_div_two_sub, Real.cos_arctan, hnorm_eq, show s.im = b by simp [s]]
    field_simp [hb.ne', hsqrt_pos.ne']
  have hpolar : (‖s‖ : ℂ) * (Complex.cos θ + Complex.sin θ * I) = s := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [hcos, hsin, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hs0)]
  conv_lhs => rw [← hpolar]
  have hθ_mem : θ ∈ Ioc (-Real.pi) Real.pi := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlo : -(Real.pi / 2) < Real.arctan (a / b) := Real.neg_pi_div_two_lt_arctan (a / b)
    have hhi : Real.arctan (a / b) < Real.pi / 2 := Real.arctan_lt_pi_div_two (a / b)
    dsimp [θ]; exact ⟨by linarith, by linarith⟩
  exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr hs0) hθ_mem

private lemma arg_ofReal_sub_mul_I' {a b : ℝ} (hb : 0 < b) :
    ((a : ℂ) - (b : ℂ) * I).arg = -(Real.pi / 2) + Real.arctan (a / b) := by
  have heq : (a : ℂ) - (b : ℂ) * I = starRingEnd ℂ ((a : ℂ) + (b : ℂ) * I) := by
    apply Complex.ext <;> simp
  rw [heq, Complex.arg_conj]
  have hne : ((a : ℂ) + (b : ℂ) * I).arg ≠ Real.pi := by
    rw [arg_ofReal_add_mul_I hb]
    have hlo : -(Real.pi / 2) < Real.arctan (a / b) := Real.neg_pi_div_two_lt_arctan (a / b)
    linarith [Real.pi_pos]
  rw [ite_eq_right hne, arg_ofReal_add_mul_I hb]; ring

private lemma abs_arctan_le_abs_self (x : ℝ) : |Real.arctan x| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (Real.arctan_zero ▸ Real.arctan_mono hx), abs_of_nonneg hx]
    exact Real.arctan_le_self hx
  · rw [abs_of_nonpos (Real.arctan_zero ▸ Real.arctan_mono hx), abs_of_nonpos hx]
    have hneg := Real.arctan_le_self (neg_nonneg.mpr hx)
    rw [Real.arctan_neg] at hneg; linarith

private lemma digamma_vertical_asymptotic (y : ℝ) :
    ∃ C > 0, ∀ (c t' : ℝ), 1 / 2 ≤ c → c ≤ 10 → 10 * (|y| + 1) ≤ t' - y →
      ‖Complex.digamma (((c : ℂ) - ((t' - y : ℝ) : ℂ) * I) / 2) -
          (((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) -
            (Real.pi : ℂ) * I / 2)‖ ≤ C * t'⁻¹ ∧
      ‖Complex.digamma ((1 - ((c : ℂ) - ((t' - y : ℝ) : ℂ) * I)) / 2) -
          (((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) +
            (Real.pi : ℂ) * I / 2)‖ ≤ C * t'⁻¹ := by
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  have hδπ : (1 / 2 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  have hcos_pos : 0 < 1 - Real.cos (1 / 2) := by
    have hcos_eq : 1 - Real.cos (1 / 2) = 2 * Real.sin (1 / 4) ^ 2 := by
      have h := Real.sin_sq_eq_half_sub (1 / 4)
      ring_nf at h ⊢; linarith
    rw [hcos_eq]
    have hsin : 0 < Real.sin (1 / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.two_le_pi])
    positivity
  set C_dig : ℝ := 1 + 4 / (1 - Real.cos (1 / 2)) ^ 2
  have hC_dig_pos : 0 < C_dig := by positivity
  refine ⟨4 * C_dig + 40 * (|y| + 1) + 100, by positivity, fun c t' hc1 hc2 hty ↦ ?_⟩
  have hty_ge : 10 ≤ t' - y := by linarith [abs_nonneg y]
  have ht'_lo : (10 / 11) * t' ≤ t' - y := by
    have hy_le : |y| ≤ (t' - y) / 10 := by linarith
    have : y ≤ |y| := le_abs_self y
    linarith
  have ht'_hi : t' - y ≤ (10 / 9) * t' := by
    have hy_le : |y| ≤ (t' - y) / 10 := by linarith
    have : -|y| ≤ y := neg_abs_le y
    linarith
  have ht'_pos : 0 < t' := by linarith
  have hlog_ratio : |Real.log ((t' - y) / t')| ≤ 2 * |y| * t'⁻¹ := by
    have hr_pos : 0 < (t' - y) / t' := div_pos (by linarith) ht'_pos
    have hup := Real.log_le_sub_one_of_pos hr_pos
    have hlo := Real.one_sub_inv_le_log_of_pos hr_pos
    have heq1 : (t' - y) / t' - 1 = -y * t'⁻¹ := by field_simp [ht'_pos.ne']; ring
    have heq2 : 1 - ((t' - y) / t')⁻¹ = -y / (t' - y) := by
      field_simp [ht'_pos.ne', (show t' - y ≠ 0 by linarith)]; ring
    rw [abs_le]; constructor
    · have h1 : |y| / (t' - y) ≤ 2 * |y| * t'⁻¹ := by
        rw [div_le_iff₀ (by linarith)]
        have h2 : 1 ≤ 2 * t'⁻¹ * (t' - y) := by
          calc (1 : ℝ) = t'⁻¹ * t' := (inv_mul_cancel₀ ht'_pos.ne').symm
            _ ≤ t'⁻¹ * (2 * (t' - y)) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht'_pos.le)
            _ = 2 * t'⁻¹ * (t' - y) := by ring
        calc |y| = |y| * 1 := (mul_one _).symm
          _ ≤ |y| * (2 * t'⁻¹ * (t' - y)) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          _ = 2 * |y| * t'⁻¹ * (t' - y) := by ring
      have hy_div : -(|y| / (t' - y)) ≤ -y / (t' - y) := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (neg_le_neg (le_abs_self y)) (by linarith)
      linarith
    · have h1 : -y * t'⁻¹ ≤ 2 * |y| * t'⁻¹ := by
        have hny : -y ≤ 2 * |y| := by linarith [neg_abs_le y, abs_nonneg y]
        exact mul_le_mul_of_nonneg_right hny (inv_nonneg.mpr ht'_pos.le)
      linarith
  have hlog_split : Real.log ((t' - y) / 2) =
      Real.log (t' / (2 * Real.pi)) + Real.log Real.pi + Real.log ((t' - y) / t') := by
    have h1 : Real.log ((t' - y) / 2) = Real.log (t' / 2) + Real.log ((t' - y) / t') := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp [ht'_pos.ne']
    have h2 : Real.log (t' / 2) = Real.log (t' / (2 * Real.pi)) + Real.log Real.pi := by
      rw [← Real.log_mul (by positivity) Real.pi_ne_zero]; congr 1; field_simp [Real.pi_ne_zero]
    linarith
  have haux : ∀ (a : ℝ), |a| ≤ 5 →
      ‖Complex.log ((a : ℂ) + (((t' - y) / 2 : ℝ) : ℂ) * I) -
          (((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) +
            (Real.pi : ℂ) * I / 2)‖ ≤
        (2 * |y| + 36) * t'⁻¹ ∧
      ‖Complex.log ((a : ℂ) - (((t' - y) / 2 : ℝ) : ℂ) * I) -
          (((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) -
            (Real.pi : ℂ) * I / 2)‖ ≤
        (2 * |y| + 36) * t'⁻¹ ∧
      |((a : ℂ) + (((t' - y) / 2 : ℝ) : ℂ) * I).arg| ≤ Real.pi - 1 / 2 ∧
      |((a : ℂ) - (((t' - y) / 2 : ℝ) : ℂ) * I).arg| ≤ Real.pi - 1 / 2 ∧
      (5 / 11) * t' ≤ ‖(a : ℂ) + (((t' - y) / 2 : ℝ) : ℂ) * I‖ ∧
      (5 / 11) * t' ≤ ‖(a : ℂ) - (((t' - y) / 2 : ℝ) : ℂ) * I‖ := by
    intro a ha
    set b : ℝ := (t' - y) / 2
    have hb : 5 ≤ b := by dsimp [b]; linarith
    have hb0 : 0 < b := by linarith
    have hab : |a / b| ≤ 1 := by
      rw [abs_div, abs_of_pos hb0, div_le_one hb0]; linarith
    have hnorm1 : ‖(a : ℂ) + (b : ℂ) * I‖ = b * Real.sqrt (1 + (a / b) ^ 2) :=
      norm_ofReal_add_mul_I hb0
    have hnorm2 : ‖(a : ℂ) - (b : ℂ) * I‖ = b * Real.sqrt (1 + (a / b) ^ 2) := by
      have heq : (a : ℂ) - (b : ℂ) * I = starRingEnd ℂ ((a : ℂ) + (b : ℂ) * I) := by
        apply Complex.ext <;> simp
      rw [heq, RCLike.norm_conj, hnorm1]
    have hnorm_lo : (5 / 11) * t' ≤ b * Real.sqrt (1 + (a / b) ^ 2) := by
      have h1 : 1 ≤ Real.sqrt (1 + (a / b) ^ 2) :=
        Real.one_le_sqrt.mpr (by linarith [sq_nonneg (a / b)])
      have h2 : (5 / 11) * t' ≤ b := by dsimp [b]; linarith
      nlinarith
    have hlog_norm : |Real.log (b * Real.sqrt (1 + (a / b) ^ 2)) -
        (Real.log (t' / (2 * Real.pi)) + Real.log Real.pi)| ≤ (2 * |y| + 25) * t'⁻¹ := by
      rw [Real.log_mul hb0.ne' (Real.sqrt_ne_zero'.mpr (by positivity)),
        Real.log_sqrt (by positivity), show b = (t' - y) / 2 by rfl, hlog_split]
      have hlog_nn : 0 ≤ Real.log (1 + (a / b) ^ 2) :=
        Real.log_nonneg (by linarith [sq_nonneg (a / b)])
      have hsq_le : 0 ≤ (1 / 2) * Real.log (1 + (a / b) ^ 2) ∧
          (1 / 2) * Real.log (1 + (a / b) ^ 2) ≤ 25 * t'⁻¹ := by
        refine ⟨mul_nonneg (by positivity) hlog_nn, ?_⟩
        have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (a / b) ^ 2)
        have ha2 : a ^ 2 ≤ 25 := by nlinarith [abs_le.mp ha]
        have hb_lo : (5 / 11) * t' ≤ b := by dsimp [b]; linarith
        have hb2 : (25 / 11) * t' ≤ b ^ 2 := by
          have : 5 * ((5 / 11) * t') ≤ b * b :=
            mul_le_mul hb hb_lo (by positivity) (by positivity)
          linarith
        have hdiv : (a / b) ^ 2 ≤ 50 * t'⁻¹ := by
          rw [div_pow, div_le_iff₀ (sq_pos_of_pos hb0)]
          calc a ^ 2 ≤ 25 := ha2
            _ ≤ 1250 / 11 := by norm_num
            _ = 50 * t'⁻¹ * ((25 / 11) * t') := by field_simp [ht'_pos.ne']; ring
            _ ≤ 50 * t'⁻¹ * b ^ 2 := mul_le_mul_of_nonneg_left hb2 (by positivity)
        linarith
      have htri := abs_add_le (Real.log ((t' - y) / t')) ((1 / 2) * Real.log (1 + (a / b) ^ 2))
      have hsub : Real.log (t' / (2 * Real.pi)) + Real.log Real.pi +
          Real.log ((t' - y) / t') + Real.log (1 + (a / ((t' - y) / 2)) ^ 2) / 2 -
          (Real.log (t' / (2 * Real.pi)) + Real.log Real.pi) =
          Real.log ((t' - y) / t') + (1 / 2) * Real.log (1 + (a / b) ^ 2) := by
        dsimp [b]; ring
      rw [hsub]; linarith [abs_of_nonneg hsq_le.1]
    have harc : |Real.arctan (a / b)| ≤ 11 * t'⁻¹ := by
      have h1 := abs_arctan_le_abs_self (a / b)
      rw [abs_div, abs_of_pos hb0] at h1
      have hb_lo : (5 / 11) * t' ≤ b := by dsimp [b]; linarith
      have h2 : |a| / b ≤ 11 * t'⁻¹ := by
        rw [div_le_iff₀ hb0]
        calc |a| ≤ 5 := ha
          _ = 11 * t'⁻¹ * ((5 / 11) * t') := by field_simp [ht'_pos.ne']
          _ ≤ 11 * t'⁻¹ * b := mul_le_mul_of_nonneg_left hb_lo (by positivity)
      linarith
    have harc_pi4 : |Real.arctan (a / b)| ≤ Real.pi / 4 := by
      have h1 : Real.arctan (-1) ≤ Real.arctan (a / b) := Real.arctan_mono (abs_le.mp hab).1
      have h2 : Real.arctan (a / b) ≤ Real.arctan 1 := Real.arctan_mono (abs_le.mp hab).2
      rw [Real.arctan_neg, Real.arctan_one] at h1
      rw [Real.arctan_one] at h2
      rw [abs_le]; constructor <;> linarith
    have harg1 : |((a : ℂ) + (b : ℂ) * I).arg| ≤ Real.pi - 1 / 2 := by
      rw [arg_ofReal_add_mul_I hb0, abs_le]
      have := abs_le.mp harc_pi4
      constructor <;> linarith [Real.two_le_pi]
    have harg2 : |((a : ℂ) - (b : ℂ) * I).arg| ≤ Real.pi - 1 / 2 := by
      rw [arg_ofReal_sub_mul_I' hb0, abs_le]
      have := abs_le.mp harc_pi4
      constructor <;> linarith [Real.two_le_pi]
    have hl1 : ‖Complex.log ((a : ℂ) + (b : ℂ) * I) -
        (((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) +
          (Real.pi : ℂ) * I / 2)‖ ≤ (2 * |y| + 36) * t'⁻¹ := by
      rw [← Complex.re_add_im (Complex.log ((a : ℂ) + (b : ℂ) * I)), Complex.log_re,
        Complex.log_im, hnorm1, arg_ofReal_add_mul_I hb0]
      have hdiff : ((Real.log (b * Real.sqrt (1 + (a / b) ^ 2)) : ℝ) : ℂ) +
          ((Real.pi / 2 - Real.arctan (a / b) : ℝ) : ℂ) * I -
          (((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) +
            (Real.pi : ℂ) * I / 2) =
          ((Real.log (b * Real.sqrt (1 + (a / b) ^ 2)) -
            (Real.log (t' / (2 * Real.pi)) + Real.log Real.pi) : ℝ) : ℂ) +
            ((-Real.arctan (a / b) : ℝ) : ℂ) * I := by push_cast; ring
      rw [hdiff]
      have htri := norm_add_le
        ((Real.log (b * Real.sqrt (1 + (a / b) ^ 2)) -
          (Real.log (t' / (2 * Real.pi)) + Real.log Real.pi) : ℝ) : ℂ)
        (((-Real.arctan (a / b) : ℝ) : ℂ) * I)
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_neg, Complex.norm_I, mul_one] at htri
      linarith
    have hl2 : ‖Complex.log ((a : ℂ) - (b : ℂ) * I) -
        (((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) -
          (Real.pi : ℂ) * I / 2)‖ ≤ (2 * |y| + 36) * t'⁻¹ := by
      rw [← Complex.re_add_im (Complex.log ((a : ℂ) - (b : ℂ) * I)), Complex.log_re,
        Complex.log_im, hnorm2, arg_ofReal_sub_mul_I' hb0]
      have hdiff : ((Real.log (b * Real.sqrt (1 + (a / b) ^ 2)) : ℝ) : ℂ) +
          ((-(Real.pi / 2) + Real.arctan (a / b) : ℝ) : ℂ) * I -
          (((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) -
            (Real.pi : ℂ) * I / 2) =
          ((Real.log (b * Real.sqrt (1 + (a / b) ^ 2)) -
            (Real.log (t' / (2 * Real.pi)) + Real.log Real.pi) : ℝ) : ℂ) +
            ((Real.arctan (a / b) : ℝ) : ℂ) * I := by push_cast; ring
      rw [hdiff]
      have htri := norm_add_le
        ((Real.log (b * Real.sqrt (1 + (a / b) ^ 2)) -
          (Real.log (t' / (2 * Real.pi)) + Real.log Real.pi) : ℝ) : ℂ)
        (((Real.arctan (a / b) : ℝ) : ℂ) * I)
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one] at htri
      linarith
    exact ⟨hl1, hl2, harg1, harg2, hnorm1 ▸ hnorm_lo, hnorm2 ▸ hnorm_lo⟩
  refine ⟨?_, ?_⟩
  · have ha1 : |c / 2| ≤ 5 := by rw [abs_le]; constructor <;> linarith
    obtain ⟨_, hl2, _, harg2, _, hnorm2⟩ := haux (c / 2) ha1
    have hw1 : ((c : ℂ) - ((t' - y : ℝ) : ℂ) * I) / 2 =
        ((c / 2 : ℝ) : ℂ) - (((t' - y) / 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [hw1]
    have hd1 : ‖Complex.digamma (((c / 2 : ℝ) : ℂ) - (((t' - y) / 2 : ℝ) : ℂ) * I) -
        Complex.log (((c / 2 : ℝ) : ℂ) - (((t' - y) / 2 : ℝ) : ℂ) * I)‖ ≤
        C_dig / ‖((c / 2 : ℝ) : ℂ) - (((t' - y) / 2 : ℝ) : ℂ) * I‖ :=
      Complex.norm_digamma_sub_log_le_of_abs_arg_le hδ hδπ harg2
    have hdiv1 : C_dig / ‖((c / 2 : ℝ) : ℂ) - (((t' - y) / 2 : ℝ) : ℂ) * I‖ ≤
        3 * C_dig * t'⁻¹ := by
      calc C_dig / ‖((c / 2 : ℝ) : ℂ) - (((t' - y) / 2 : ℝ) : ℂ) * I‖
          ≤ C_dig / ((5 / 11) * t') :=
            div_le_div_of_nonneg_left hC_dig_pos.le (by positivity) hnorm2
        _ = (11 / 5) * C_dig * t'⁻¹ := by ring
        _ ≤ 3 * C_dig * t'⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr ht'_pos.le)
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (Complex.digamma (((c / 2 : ℝ) : ℂ) - (((t' - y) / 2 : ℝ) : ℂ) * I))
      (Complex.log (((c / 2 : ℝ) : ℂ) - (((t' - y) / 2 : ℝ) : ℂ) * I))
      (((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) - (Real.pi : ℂ) * I / 2)
    calc ‖Complex.digamma (((c / 2 : ℝ) : ℂ) - (((t' - y) / 2 : ℝ) : ℂ) * I) -
            (((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) -
              (Real.pi : ℂ) * I / 2)‖
        ≤ 3 * C_dig * t'⁻¹ + (2 * |y| + 36) * t'⁻¹ := by
          linarith [htri, hd1.trans hdiv1, hl2]
      _ = (3 * C_dig + 2 * |y| + 36) * t'⁻¹ := by ring
      _ ≤ (4 * C_dig + 40 * (|y| + 1) + 100) * t'⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr ht'_pos.le)
          linarith [abs_nonneg y]
  · have ha2 : |(1 - c) / 2| ≤ 5 := by rw [abs_le]; constructor <;> linarith
    obtain ⟨hl1, _, harg1, _, hnorm1, _⟩ := haux ((1 - c) / 2) ha2
    have hw2 : (1 - ((c : ℂ) - ((t' - y : ℝ) : ℂ) * I)) / 2 =
        (((1 - c) / 2 : ℝ) : ℂ) + (((t' - y) / 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [hw2]
    have hd2 : ‖Complex.digamma ((((1 - c) / 2 : ℝ) : ℂ) + (((t' - y) / 2 : ℝ) : ℂ) * I) -
        Complex.log ((((1 - c) / 2 : ℝ) : ℂ) + (((t' - y) / 2 : ℝ) : ℂ) * I)‖ ≤
        C_dig / ‖(((1 - c) / 2 : ℝ) : ℂ) + (((t' - y) / 2 : ℝ) : ℂ) * I‖ :=
      Complex.norm_digamma_sub_log_le_of_abs_arg_le hδ hδπ harg1
    have hdiv2 : C_dig / ‖(((1 - c) / 2 : ℝ) : ℂ) + (((t' - y) / 2 : ℝ) : ℂ) * I‖ ≤
        3 * C_dig * t'⁻¹ := by
      calc C_dig / ‖(((1 - c) / 2 : ℝ) : ℂ) + (((t' - y) / 2 : ℝ) : ℂ) * I‖
          ≤ C_dig / ((5 / 11) * t') :=
            div_le_div_of_nonneg_left hC_dig_pos.le (by positivity) hnorm1
        _ = (11 / 5) * C_dig * t'⁻¹ := by ring
        _ ≤ 3 * C_dig * t'⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr ht'_pos.le)
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (Complex.digamma ((((1 - c) / 2 : ℝ) : ℂ) + (((t' - y) / 2 : ℝ) : ℂ) * I))
      (Complex.log ((((1 - c) / 2 : ℝ) : ℂ) + (((t' - y) / 2 : ℝ) : ℂ) * I))
      (((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) + (Real.pi : ℂ) * I / 2)
    calc ‖Complex.digamma ((((1 - c) / 2 : ℝ) : ℂ) + (((t' - y) / 2 : ℝ) : ℂ) * I) -
            (((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) +
              (Real.pi : ℂ) * I / 2)‖
        ≤ 3 * C_dig * t'⁻¹ + (2 * |y| + 36) * t'⁻¹ := by
          linarith [htri, hd2.trans hdiv2, hl1]
      _ = (3 * C_dig + 2 * |y| + 36) * t'⁻¹ := by ring
      _ ≤ (4 * C_dig + 40 * (|y| + 1) + 100) * t'⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr ht'_pos.le)
          linarith [abs_nonneg y]

private noncomputable def cggAsymp (j : ℤ) (t' : ℝ) : ℂ :=
  if j = 0 then 1
  else if j = 1 then
    ((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) - (Real.pi : ℂ) * I / 2
  else if j = -1 then
    ((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) + (Real.pi : ℂ) * I / 2
  else 0

private lemma cggMainFactor_one_eq {v : ℝ} (hv : 0 < v) :
    cggMainFactor 1 v =
      ((Real.log v : ℝ) : ℂ) + (((Real.log Real.pi : ℝ) : ℂ) - (Real.pi : ℂ) * I / 2) := by
  have hlog_piv : Complex.log ((Real.pi * v : ℝ) : ℂ) =
      ((Real.log Real.pi : ℝ) : ℂ) + ((Real.log v : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log (by positivity), Real.log_mul Real.pi_ne_zero hv.ne',
      Complex.ofReal_add]
  simp only [cggMainFactor, one_ne_zero, ↓reduceIte, hlog_piv]
  ring

private lemma cggMainFactor_neg_one_eq {v : ℝ} (hv : 0 < v) :
    cggMainFactor (-1) v =
      ((Real.log v : ℝ) : ℂ) + (((Real.log Real.pi : ℝ) : ℂ) + (Real.pi : ℂ) * I / 2) := by
  have hlog_piv : Complex.log ((Real.pi * v : ℝ) : ℂ) =
      ((Real.log Real.pi : ℝ) : ℂ) + ((Real.log v : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log (by positivity), Real.log_mul Real.pi_ne_zero hv.ne',
      Complex.ofReal_add]
  simp only [cggMainFactor, show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega,
    ↓reduceIte, hlog_piv]
  ring

private noncomputable def cggBaseKer (c v t' : ℝ) : ℂ :=
  Complex.exp (-(t' : ℂ) * I * Complex.log ((t' / (2 * Real.pi * v * Real.exp 1) : ℝ) : ℂ)) *
    ((t' / (2 * Real.pi) : ℝ) : ℂ) ^ ((c - 1 / 2 : ℝ) : ℂ)

private noncomputable def cggFullKer (y c v : ℝ) (j : ℤ) (t' : ℝ) : ℂ :=
  PaperLib.RiemannZeta.chiFactor ((1 - c : ℝ) + (t' : ℂ) * I) *
    cggFactor j ((c : ℂ) - ((t' - y : ℝ) : ℂ) * I) *
    (v : ℂ) ^ (-((c : ℂ) - ((t' - y : ℝ) : ℂ) * I))

private noncomputable def cggApproxKer (y c v : ℝ) (j : ℤ) (t' : ℝ) : ℂ :=
  (v : ℂ) ^ (-(c : ℂ) - (y : ℂ) * I) *
    Complex.exp ((Real.pi : ℂ) * I / 4) * (cggBaseKer c v t' * cggAsymp j t')

private noncomputable def cggErrBound (y T₁ T₂ c v : ℝ) (j : ℤ) : ℝ :=
  (Real.log (T₁ + y)) ^ j.natAbs / v ^ c *
    ((T₁ + y) ^ (c - 1 / 2) +
      (T₁ + y) ^ (c + 1 / 2) / (|(T₁ + y) - 2 * Real.pi * v| + (T₁ + y) ^ (1 / 2 : ℝ)) +
      (T₂ + y) ^ (c + 1 / 2) / (|(T₂ + y) - 2 * Real.pi * v| + (T₂ + y) ^ (1 / 2 : ℝ)))

private noncomputable def cggMainTerm (y T₁ T₂ v : ℝ) (j : ℤ) : ℂ :=
  if T₁ + y < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T₂ + y then
    (v : ℂ) ^ (-(y : ℂ) * I) * CircleMethod.stdExp v * cggMainFactor j v
  else 0

private lemma cggBaseKer_continuousOn {T'₁ T'₂ c v : ℝ} (hT'₁ : 10 ≤ T'₁) (hv : 0 < v) :
    ContinuousOn (cggBaseKer c v) (Icc T'₁ T'₂) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hlog_c : ContinuousOn
      (fun t' : ℝ ↦ Complex.log ((t' / (2 * Real.pi * v * Real.exp 1) : ℝ) : ℂ))
      (Icc T'₁ T'₂) := by
    refine ContinuousOn.clog ?_ (fun t' ht' ↦ Complex.ofReal_mem_slitPlane.mpr ?_)
    · exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.div_const _)
    · exact div_pos (by linarith [ht'.1]) (by positivity)
  have hpow_c : ContinuousOn
      (fun t' : ℝ ↦ ((t' / (2 * Real.pi) : ℝ) : ℂ) ^ ((c - 1 / 2 : ℝ) : ℂ))
      (Icc T'₁ T'₂) := by
    refine ContinuousOn.cpow ?_ continuousOn_const
      (fun t' ht' ↦ Complex.ofReal_mem_slitPlane.mpr ?_)
    · exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.div_const _)
    · exact div_pos (by linarith [ht'.1]) h2pi_pos
  exact (Complex.continuous_exp.comp_continuousOn
    (((Complex.continuous_ofReal.comp_continuousOn continuousOn_id).neg.mul
      continuousOn_const).mul hlog_c)).mul hpow_c

private lemma cggErrBound_pos {y T₁ T₂ c v : ℝ} (hT₁ : 10 * (|y| + 1) ≤ T₁) (hT12 : T₁ < T₂)
    (hv : 0 < v) (j : ℤ) : 0 < cggErrBound y T₁ T₂ c v j := by
  have hT'₁_ge : 10 ≤ T₁ + y := by linarith [abs_nonneg y, neg_abs_le y]
  have hlogT'₁_gt1 : 1 < Real.log (T₁ + y) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h1 : 0 < (T₁ + y) ^ (c - 1 / 2) := Real.rpow_pos_of_pos (by linarith) _
  have h2 : 0 < (Real.log (T₁ + y)) ^ j.natAbs / v ^ c := by positivity
  have h3 : 0 ≤ (T₁ + y) ^ (c + 1 / 2) /
      (|(T₁ + y) - 2 * Real.pi * v| + (T₁ + y) ^ (1 / 2 : ℝ)) :=
    div_nonneg (Real.rpow_nonneg (by linarith) _)
      (add_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _))
  have h4 : 0 ≤ (T₂ + y) ^ (c + 1 / 2) /
      (|(T₂ + y) - 2 * Real.pi * v| + (T₂ + y) ^ (1 / 2 : ℝ)) :=
    div_nonneg (Real.rpow_nonneg (by linarith) _)
      (add_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _))
  exact mul_pos h2 (by linarith)

private lemma cgg_err_integral_bound (y C_χ C_dig : ℝ) (hC_χ : 0 < C_χ) (hC_dig : 0 < C_dig)
    (hχ : ∀ σ t : ℝ, 1 / 2 ≤ σ → σ ≤ 10 → 1 ≤ t →
      ‖PaperLib.RiemannZeta.chiFactor ((1 - σ : ℝ) + (t : ℂ) * I) -
          Complex.exp ((Real.pi : ℂ) * I / 4) *
            Complex.exp (-(t : ℂ) * I *
              Complex.log (((|t| : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * ((Real.exp 1 : ℝ) : ℂ)))) *
            ((|t| / (2 * Real.pi) : ℝ) : ℂ) ^ ((σ - 1 / 2 : ℝ) : ℂ)‖ ≤
        C_χ * (|t| / (2 * Real.pi)) ^ (σ - 1 / 2) * t⁻¹)
    (hdig : ∀ c t' : ℝ, 1 / 2 ≤ c → c ≤ 10 → 10 * (|y| + 1) ≤ t' - y →
      ‖Complex.digamma (((c : ℂ) - ((t' - y : ℝ) : ℂ) * I) / 2) -
          (((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) -
            (Real.pi : ℂ) * I / 2)‖ ≤ C_dig * t'⁻¹ ∧
      ‖Complex.digamma ((1 - ((c : ℂ) - ((t' - y : ℝ) : ℂ) * I)) / 2) -
          (((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) +
            (Real.pi : ℂ) * I / 2)‖ ≤ C_dig * t'⁻¹)
    {T₁ T₂ c v : ℝ} {j : ℤ} (hT₁ : 10 * (|y| + 1) ≤ T₁) (hT12 : T₁ < T₂) (hT2 : T₂ < 2 * T₁)
    (hc1 : 1 / 2 ≤ c) (hc2 : c ≤ 10) (hv : 0 < v) (hj : j = 0 ∨ j = 1 ∨ j = -1) :
    IntervalIntegrable (cggFullKer y c v j) volume (T₁ + y) (T₂ + y) ∧
    IntervalIntegrable (cggApproxKer y c v j) volume (T₁ + y) (T₂ + y) ∧
    ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t' in (T₁ + y)..(T₂ + y), (cggFullKer y c v j t' - cggApproxKer y c v j t')‖ ≤
      10 ^ 12 * (C_dig + C_χ * (3 + Real.log Real.pi + Real.pi / 2) + C_χ * C_dig) *
        cggErrBound y T₁ T₂ c v j := by
  have hlog_pi_nn : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.two_le_pi])
  set C_err : ℝ := C_dig + C_χ * (3 + Real.log Real.pi + Real.pi / 2) + C_χ * C_dig
  set T'₁ : ℝ := T₁ + y
  set T'₂ : ℝ := T₂ + y
  have hT'₁_ge : 10 ≤ T'₁ := by dsimp [T'₁]; linarith [abs_nonneg y, neg_abs_le y]
  have hT'12 : T'₁ < T'₂ := by dsimp [T'₁, T'₂]; linarith
  have hT'2_le : T'₂ ≤ 10 * T'₁ := by
    dsimp [T'₁, T'₂]
    have hy1 : -|y| ≤ y := neg_abs_le y
    have hy2 : y ≤ |y| := le_abs_self y
    linarith [abs_nonneg y]
  have hlogT'₁_gt1 : 1 < Real.log T'₁ := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hE_pos : 0 < cggErrBound y T₁ T₂ c v j := cggErrBound_pos hT₁ hT12 hv j
  have hker_diff : ∀ t' ∈ Icc T'₁ T'₂,
      ‖cggFullKer y c v j t' - cggApproxKer y c v j t'‖ ≤
        C_err * v ^ (-c) * t' ^ (c - 3 / 2) * (Real.log T'₁) ^ j.natAbs := by
    intro t' ht'
    have ht'_pos : 0 < t' := by linarith [ht'.1]
    have ht'_ge1 : 1 ≤ t' := by linarith [ht'.1]
    have ht'y : 10 * (|y| + 1) ≤ t' - y := by dsimp [T'₁] at ht'; linarith [ht'.1]
    have habs_t' : |t'| = t' := abs_of_pos ht'_pos
    let M_χ : ℂ := Complex.exp ((Real.pi : ℂ) * I / 4) *
      Complex.exp (-(t' : ℂ) * I * Complex.log ((t' / (2 * Real.pi * Real.exp 1) : ℝ) : ℂ)) *
      ((t' / (2 * Real.pi) : ℝ) : ℂ) ^ ((c - 1 / 2 : ℝ) : ℂ)
    have hχ_bd : ‖PaperLib.RiemannZeta.chiFactor ((1 - c : ℝ) + (t' : ℂ) * I) - M_χ‖ ≤
        C_χ * (t' / (2 * Real.pi)) ^ (c - 1 / 2) * t'⁻¹ := by
      have h1 := hχ c t' hc1 hc2 ht'_ge1
      rw [habs_t'] at h1
      simpa only [M_χ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat] using h1
    have hMχ_norm : ‖M_χ‖ = (t' / (2 * Real.pi)) ^ (c - 1 / 2) := by
      dsimp [M_χ]
      have hre2 : (-(t' : ℂ) * I *
          Complex.log (((t' / (2 * Real.pi * Real.exp 1) : ℝ) : ℂ))).re = 0 := by
        rw [← Complex.ofReal_log (by positivity)]; simp
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
        show ((Real.pi : ℂ) * I / 4).re = 0 by simp, hre2, Real.exp_zero,
        mul_one, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]; simp
    have hlog_t'_bd : 0 < Real.log (t' / (2 * Real.pi)) ∧
        Real.log (t' / (2 * Real.pi)) ≤ 2 * Real.log T'₁ := by
      have hgt1 : 1 < t' / (2 * Real.pi) :=
        (one_lt_div h2pi_pos).mpr (by linarith [ht'.1, Real.pi_le_four])
      refine ⟨Real.log_pos hgt1, ?_⟩
      have hdiv : t' / (2 * Real.pi) ≤ T'₁ ^ 2 := by
        rw [div_le_iff₀ h2pi_pos]; nlinarith [ht'.1, ht'.2, Real.two_le_pi]
      calc Real.log (t' / (2 * Real.pi)) ≤ Real.log (T'₁ ^ 2) :=
            Real.log_le_log (by positivity) hdiv
        _ = 2 * Real.log T'₁ := by rw [Real.log_pow]; norm_num
    have hAsymp_norm : ‖cggAsymp j t'‖ ≤
        (3 + Real.log Real.pi + Real.pi / 2) * (Real.log T'₁) ^ j.natAbs := by
      rcases hj with rfl | rfl | rfl
      · simp [cggAsymp]; linarith [hlog_pi_nn, Real.pi_pos]
      · simp only [cggAsymp, one_ne_zero, ↓reduceIte, Int.natAbs_one, pow_one]
        have htri : ‖((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) -
            (Real.pi : ℂ) * I / 2‖ ≤
            Real.log (t' / (2 * Real.pi)) + Real.log Real.pi + Real.pi / 2 := by
          refine (norm_sub_le ((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ)
            ((Real.pi : ℂ) * I / 2)).trans ?_
          rw [Complex.norm_real, Real.norm_eq_abs, norm_div, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
            show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg zero_le_two,
            abs_of_pos Real.pi_pos,
            abs_of_nonneg (add_nonneg hlog_t'_bd.1.le hlog_pi_nn)]
        have h1 : ‖((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) -
            (Real.pi : ℂ) * I / 2‖ ≤ 2 * Real.log T'₁ + Real.log Real.pi + Real.pi / 2 :=
          htri.trans (by linarith [hlog_t'_bd.2])
        nlinarith [hlog_pi_nn, Real.pi_pos]
      · simp only [cggAsymp, show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega, ↓reduceIte,
          Int.reduceNeg, Int.natAbs_neg, Int.natAbs_one, pow_one]
        have htri : ‖((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) +
            (Real.pi : ℂ) * I / 2‖ ≤
            Real.log (t' / (2 * Real.pi)) + Real.log Real.pi + Real.pi / 2 := by
          refine (norm_add_le ((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ)
            ((Real.pi : ℂ) * I / 2)).trans ?_
          rw [Complex.norm_real, Real.norm_eq_abs, norm_div, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
            show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg zero_le_two,
            abs_of_pos Real.pi_pos,
            abs_of_nonneg (add_nonneg hlog_t'_bd.1.le hlog_pi_nn)]
        have h1 : ‖((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) +
            (Real.pi : ℂ) * I / 2‖ ≤ 2 * Real.log T'₁ + Real.log Real.pi + Real.pi / 2 :=
          htri.trans (by linarith [hlog_t'_bd.2])
        nlinarith [hlog_pi_nn, Real.pi_pos]
    have hf_diff : ‖cggFactor j ((c : ℂ) - ((t' - y : ℝ) : ℂ) * I) - cggAsymp j t'‖ ≤
        C_dig * t'⁻¹ * (Real.log T'₁) ^ j.natAbs := by
      rcases hj with rfl | rfl | rfl
      · simp only [cggFactor, ↓reduceIte, cggAsymp, sub_self, norm_zero, Int.natAbs_zero,
          pow_zero, mul_one]
        positivity
      · simp only [cggFactor, cggAsymp, one_ne_zero, ↓reduceIte, Int.natAbs_one, pow_one]
        calc ‖Complex.digamma (((c : ℂ) - ((t' - y : ℝ) : ℂ) * I) / 2) -
                (((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) -
                  (Real.pi : ℂ) * I / 2)‖
            ≤ C_dig * t'⁻¹ := (hdig c t' hc1 hc2 ht'y).1
          _ ≤ C_dig * t'⁻¹ * Real.log T'₁ := le_mul_of_one_le_right (by positivity) hlogT'₁_gt1.le
      · simp only [cggFactor, cggAsymp, show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega,
          ↓reduceIte, Int.reduceNeg, Int.natAbs_neg, Int.natAbs_one, pow_one]
        calc ‖Complex.digamma ((1 - ((c : ℂ) - ((t' - y : ℝ) : ℂ) * I)) / 2) -
                (((Real.log (t' / (2 * Real.pi)) + Real.log Real.pi : ℝ) : ℂ) +
                  (Real.pi : ℂ) * I / 2)‖
            ≤ C_dig * t'⁻¹ := (hdig c t' hc1 hc2 ht'y).2
          _ ≤ C_dig * t'⁻¹ * Real.log T'₁ := le_mul_of_one_le_right (by positivity) hlogT'₁_gt1.le
    have hv_eq : (v : ℂ) ^ (-((c : ℂ) - ((t' - y : ℝ) : ℂ) * I)) =
        (v : ℂ) ^ (-(c : ℂ) - (y : ℂ) * I) * (v : ℂ) ^ ((t' : ℂ) * I) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hv.ne')]
      congr 1; push_cast; ring
    have hv_norm : ‖(v : ℂ) ^ (-((c : ℂ) - ((t' - y : ℝ) : ℂ) * I))‖ = v ^ (-c) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hv]; simp
    have hApprox_eq : cggApproxKer y c v j t' =
        M_χ * cggAsymp j t' * (v : ℂ) ^ (-((c : ℂ) - ((t' - y : ℝ) : ℂ) * I)) := by
      dsimp [cggApproxKer, M_χ, cggBaseKer]
      rw [hv_eq]
      have hexp_v : Complex.exp (-(t' : ℂ) * I *
          Complex.log ((t' / (2 * Real.pi * Real.exp 1) : ℝ) : ℂ)) *
          (v : ℂ) ^ ((t' : ℂ) * I) =
          Complex.exp (-(t' : ℂ) * I *
            Complex.log ((t' / (2 * Real.pi * v * Real.exp 1) : ℝ) : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne'), ← Complex.exp_add]
        congr 1
        have hl1 : Complex.log ((t' / (2 * Real.pi * Real.exp 1) : ℝ) : ℂ) =
            ((Real.log t' - Real.log (2 * Real.pi) - 1 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_log (by positivity), Real.log_div ht'_pos.ne' (by positivity),
            Real.log_mul h2pi_pos.ne' (Real.exp_ne_zero 1), Real.log_exp]
          congr 1; ring
        have hl2 : Complex.log ((t' / (2 * Real.pi * v * Real.exp 1) : ℝ) : ℂ) =
            ((Real.log t' - Real.log (2 * Real.pi) - Real.log v - 1 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_log (by positivity), Real.log_div ht'_pos.ne' (by positivity),
            Real.log_mul (by positivity) (Real.exp_ne_zero 1),
            Real.log_mul h2pi_pos.ne' hv.ne', Real.log_exp]
          congr 1; ring
        have hcv : Complex.log (v : ℂ) = (Real.log v : ℂ) := (Complex.ofReal_log hv.le).symm
        rw [hl1, hl2, hcv]; push_cast; ring
      calc (v : ℂ) ^ (-(c : ℂ) - (y : ℂ) * I) * Complex.exp ((Real.pi : ℂ) * I / 4) *
              (Complex.exp (-(t' : ℂ) * I *
                Complex.log ((t' / (2 * Real.pi * v * Real.exp 1) : ℝ) : ℂ)) *
                ((t' / (2 * Real.pi) : ℝ) : ℂ) ^ ((c - 1 / 2 : ℝ) : ℂ) * cggAsymp j t')
          = (v : ℂ) ^ (-(c : ℂ) - (y : ℂ) * I) * Complex.exp ((Real.pi : ℂ) * I / 4) *
              ((Complex.exp (-(t' : ℂ) * I *
                Complex.log ((t' / (2 * Real.pi * Real.exp 1) : ℝ) : ℂ)) *
                (v : ℂ) ^ ((t' : ℂ) * I)) *
                ((t' / (2 * Real.pi) : ℝ) : ℂ) ^ ((c - 1 / 2 : ℝ) : ℂ) * cggAsymp j t') := by
              rw [hexp_v]
        _ = (Complex.exp ((Real.pi : ℂ) * I / 4) *
              Complex.exp (-(t' : ℂ) * I *
                Complex.log ((t' / (2 * Real.pi * Real.exp 1) : ℝ) : ℂ)) *
              ((t' / (2 * Real.pi) : ℝ) : ℂ) ^ ((c - 1 / 2 : ℝ) : ℂ)) *
              cggAsymp j t' *
              ((v : ℂ) ^ (-(c : ℂ) - (y : ℂ) * I) * (v : ℂ) ^ ((t' : ℂ) * I)) := by ring
    have hrpow_le : (t' / (2 * Real.pi)) ^ (c - 1 / 2) ≤ t' ^ (c - 1 / 2) :=
      Real.rpow_le_rpow (by positivity)
        (div_le_self ht'_pos.le (by linarith [Real.two_le_pi])) (by linarith)
    have hpow32 : t' ^ (c - 1 / 2) * t'⁻¹ = t' ^ (c - 3 / 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht'_pos]; congr 1; ring
    have hinv_le1 : t'⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht'_ge1
    set Δχ : ℂ := PaperLib.RiemannZeta.chiFactor ((1 - c : ℝ) + (t' : ℂ) * I) - M_χ
    set Δf : ℂ := cggFactor j ((c : ℂ) - ((t' - y : ℝ) : ℂ) * I) - cggAsymp j t'
    have hsplit_prod : cggFullKer y c v j t' - cggApproxKer y c v j t' =
        (Δχ * cggAsymp j t' + M_χ * Δf + Δχ * Δf) *
          (v : ℂ) ^ (-((c : ℂ) - ((t' - y : ℝ) : ℂ) * I)) := by
      dsimp [cggFullKer, Δχ, Δf]; rw [hApprox_eq]; ring
    rw [hsplit_prod, norm_mul, hv_norm]
    have htri : ‖Δχ * cggAsymp j t' + M_χ * Δf + Δχ * Δf‖ ≤
        ‖Δχ‖ * ‖cggAsymp j t'‖ + (t' / (2 * Real.pi)) ^ (c - 1 / 2) * ‖Δf‖ + ‖Δχ‖ * ‖Δf‖ := by
      calc ‖Δχ * cggAsymp j t' + M_χ * Δf + Δχ * Δf‖
          ≤ ‖Δχ * cggAsymp j t' + M_χ * Δf‖ + ‖Δχ * Δf‖ := norm_add_le _ _
        _ ≤ (‖Δχ * cggAsymp j t'‖ + ‖M_χ * Δf‖) + ‖Δχ * Δf‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = ‖Δχ‖ * ‖cggAsymp j t'‖ + ‖M_χ‖ * ‖Δf‖ + ‖Δχ‖ * ‖Δf‖ := by
            rw [norm_mul Δχ (cggAsymp j t'), norm_mul M_χ Δf, norm_mul Δχ Δf]
        _ = ‖Δχ‖ * ‖cggAsymp j t'‖ + (t' / (2 * Real.pi)) ^ (c - 1 / 2) * ‖Δf‖ +
            ‖Δχ‖ * ‖Δf‖ := by rw [hMχ_norm]
    have h1 : ‖Δχ‖ * ‖cggAsymp j t'‖ ≤
        C_χ * (3 + Real.log Real.pi + Real.pi / 2) * t' ^ (c - 3 / 2) *
          (Real.log T'₁) ^ j.natAbs := by
      calc ‖Δχ‖ * ‖cggAsymp j t'‖
          ≤ (C_χ * (t' / (2 * Real.pi)) ^ (c - 1 / 2) * t'⁻¹) *
              ((3 + Real.log Real.pi + Real.pi / 2) * (Real.log T'₁) ^ j.natAbs) :=
            mul_le_mul hχ_bd hAsymp_norm (norm_nonneg _) (by positivity)
        _ ≤ (C_χ * t' ^ (c - 1 / 2) * t'⁻¹) *
              ((3 + Real.log Real.pi + Real.pi / 2) * (Real.log T'₁) ^ j.natAbs) := by
            gcongr
        _ = C_χ * (3 + Real.log Real.pi + Real.pi / 2) *
              (t' ^ (c - 1 / 2) * t'⁻¹) * (Real.log T'₁) ^ j.natAbs := by ring
        _ = C_χ * (3 + Real.log Real.pi + Real.pi / 2) *
              t' ^ (c - 3 / 2) * (Real.log T'₁) ^ j.natAbs := by rw [hpow32]
    have h2 : (t' / (2 * Real.pi)) ^ (c - 1 / 2) * ‖Δf‖ ≤
        C_dig * t' ^ (c - 3 / 2) * (Real.log T'₁) ^ j.natAbs := by
      calc (t' / (2 * Real.pi)) ^ (c - 1 / 2) * ‖Δf‖
          ≤ t' ^ (c - 1 / 2) * (C_dig * t'⁻¹ * (Real.log T'₁) ^ j.natAbs) :=
            mul_le_mul hrpow_le hf_diff (norm_nonneg _) (by positivity)
        _ = C_dig * (t' ^ (c - 1 / 2) * t'⁻¹) * (Real.log T'₁) ^ j.natAbs := by ring
        _ = C_dig * t' ^ (c - 3 / 2) * (Real.log T'₁) ^ j.natAbs := by rw [hpow32]
    have h3 : ‖Δχ‖ * ‖Δf‖ ≤ C_χ * C_dig * t' ^ (c - 3 / 2) * (Real.log T'₁) ^ j.natAbs := by
      calc ‖Δχ‖ * ‖Δf‖
          ≤ (C_χ * (t' / (2 * Real.pi)) ^ (c - 1 / 2) * t'⁻¹) *
              (C_dig * t'⁻¹ * (Real.log T'₁) ^ j.natAbs) :=
            mul_le_mul hχ_bd hf_diff (norm_nonneg _) (by positivity)
        _ ≤ (C_χ * t' ^ (c - 1 / 2) * t'⁻¹) *
              (C_dig * 1 * (Real.log T'₁) ^ j.natAbs) := by gcongr
        _ = C_χ * C_dig * (t' ^ (c - 1 / 2) * t'⁻¹) * (Real.log T'₁) ^ j.natAbs := by ring
        _ = C_χ * C_dig * t' ^ (c - 3 / 2) * (Real.log T'₁) ^ j.natAbs := by rw [hpow32]
    have hv_nn : 0 ≤ v ^ (-c) := Real.rpow_nonneg hv.le _
    calc ‖Δχ * cggAsymp j t' + M_χ * Δf + Δχ * Δf‖ * v ^ (-c)
        ≤ ((C_χ * (3 + Real.log Real.pi + Real.pi / 2) + C_dig + C_χ * C_dig) *
            t' ^ (c - 3 / 2) * (Real.log T'₁) ^ j.natAbs) * v ^ (-c) := by
          refine mul_le_mul_of_nonneg_right ?_ hv_nn
          linarith
      _ = C_err * v ^ (-c) * t' ^ (c - 3 / 2) * (Real.log T'₁) ^ j.natAbs := by
          dsimp [C_err]; ring
  have hbase_cont : ContinuousOn (cggBaseKer c v) (Icc T'₁ T'₂) :=
    cggBaseKer_continuousOn hT'₁_ge hv
  have hasymp_cont : ContinuousOn (cggAsymp j) (Icc T'₁ T'₂) := by
    have hlog_real : ContinuousOn (fun t' : ℝ ↦ ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ))
        (Icc T'₁ T'₂) :=
      Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.comp (continuousOn_id.div_const _) fun t' ht' ↦
          (div_pos (by linarith [ht'.1]) h2pi_pos).ne')
    rcases hj with rfl | rfl | rfl
    · rw [show cggAsymp 0 = fun _ ↦ (1 : ℂ) by funext t'; simp only [cggAsymp, ↓reduceIte]]
      exact continuousOn_const
    · rw [show cggAsymp 1 = fun t' ↦
          ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) +
            (((Real.log Real.pi : ℝ) : ℂ) - (Real.pi : ℂ) * I / 2) by
        funext t'; simp only [cggAsymp, one_ne_zero, ↓reduceIte, Complex.ofReal_add]; ring]
      exact hlog_real.add continuousOn_const
    · rw [show cggAsymp (-1) = fun t' ↦
          ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) +
            (((Real.log Real.pi : ℝ) : ℂ) + (Real.pi : ℂ) * I / 2) by
        funext t'; simp only [cggAsymp, show (-1 : ℤ) ≠ 0 by omega,
          show (-1 : ℤ) ≠ 1 by omega, ↓reduceIte, Complex.ofReal_add]; ring]
      exact hlog_real.add continuousOn_const
  have happrox_cont : ContinuousOn (cggApproxKer y c v j) (Icc T'₁ T'₂) :=
    continuousOn_const.mul (hbase_cont.mul hasymp_cont)
  have hdigamma_im_ne : DifferentiableOn ℂ Complex.digamma {w : ℂ | w.im ≠ 0} := by
    have hopen : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
    have hG : DifferentiableOn ℂ Complex.Gamma {w : ℂ | w.im ≠ 0} := fun w hw ↦
      (Complex.differentiableAt_Gamma w fun m hm ↦
        hw (by simpa using congrArg Complex.im hm)).differentiableWithinAt
    have hG' : DifferentiableOn ℂ (deriv Complex.Gamma) {w : ℂ | w.im ≠ 0} := hG.deriv hopen
    rw [Complex.digamma_def]
    exact (hG'.div hG fun w hw ↦ Complex.Gamma_ne_zero fun m hm ↦
      hw (by simpa using congrArg Complex.im hm)).congr fun w _ ↦ logDeriv_apply _ _
  have hopen_im_ne : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  have hfull_cont : ContinuousOn (cggFullKer y c v j) (Icc T'₁ T'₂) := by
    intro t' ht'
    have ht'y_pos : 0 < t' - y := by dsimp [T'₁] at ht'; linarith [ht'.1, abs_nonneg y]
    have h1 :
        ContinuousAt (fun u : ℝ ↦ PaperLib.RiemannZeta.chiFactor ((1 - c : ℝ) + (u : ℂ) * I))
          t' := by
      have hz_re : (((1 - c : ℝ) : ℂ) + (t' : ℂ) * I).re < 1 := by
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]
        linarith
      have hopen_re : IsOpen {z : ℂ | z.re < 1} :=
        isOpen_lt Complex.continuous_re continuous_const
      have hχ_at : ContinuousAt PaperLib.RiemannZeta.chiFactor
          ((fun u : ℝ ↦ ((1 - c : ℝ) : ℂ) + (u : ℂ) * I) t') :=
        (PaperLib.RiemannZeta.differentiableOn_chiFactor.continuousOn.continuousAt
          (hopen_re.mem_nhds hz_re))
      have hs_cont : ContinuousAt (fun u : ℝ ↦ ((1 - c : ℝ) : ℂ) + (u : ℂ) * I) t' := by
        fun_prop
      exact ContinuousAt.comp (g := PaperLib.RiemannZeta.chiFactor) hχ_at hs_cont
    have h2 : ContinuousAt (fun u : ℝ ↦ cggFactor j ((c : ℂ) - ((u - y : ℝ) : ℂ) * I)) t' := by
      rcases hj with rfl | rfl | rfl
      · simp only [cggFactor, ↓reduceIte]
        exact continuousAt_const
      · simp only [cggFactor, one_ne_zero, ↓reduceIte]
        have hw_im : (((c : ℂ) - ((t' - y : ℝ) : ℂ) * I) / 2).im ≠ 0 := by
          simp; linarith
        have hw_sub : ContinuousAt (fun u : ℝ ↦ ((c : ℂ) - ((u - y : ℝ) : ℂ) * I) / 2) t' := by
          fun_prop
        exact ContinuousAt.comp
          (hdigamma_im_ne.continuousOn.continuousAt (hopen_im_ne.mem_nhds hw_im)) hw_sub
      · simp only [cggFactor, show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega, ↓reduceIte]
        have hw_im : ((1 - ((c : ℂ) - ((t' - y : ℝ) : ℂ) * I)) / 2).im ≠ 0 := by
          simp; linarith
        have hw_sub : ContinuousAt
            (fun u : ℝ ↦ (1 - ((c : ℂ) - ((u - y : ℝ) : ℂ) * I)) / 2) t' := by
          fun_prop
        exact ContinuousAt.comp
          (hdigamma_im_ne.continuousOn.continuousAt (hopen_im_ne.mem_nhds hw_im)) hw_sub
    have h3 : ContinuousAt (fun u : ℝ ↦ (v : ℂ) ^ (-((c : ℂ) - ((u - y : ℝ) : ℂ) * I))) t' :=
      ContinuousAt.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hv.ne'))
    exact ((h1.mul h2).mul h3).continuousWithinAt
  refine ⟨hfull_cont.intervalIntegrable_of_Icc hT'12.le,
    happrox_cont.intervalIntegrable_of_Icc hT'12.le, ?_⟩
  have hC_err_pos : 0 ≤ C_err := by
    dsimp [C_err]
    have h1 : 0 ≤ C_χ * (3 + Real.log Real.pi + Real.pi / 2) :=
      mul_nonneg hC_χ.le (by linarith [hlog_pi_nn, Real.pi_pos])
    linarith [hC_dig.le, mul_nonneg hC_χ.le hC_dig.le]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr h2pi_pos)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := C_err * v ^ (-c) * (10 ^ 10 * T'₁ ^ (c - 3 / 2)) * (Real.log T'₁) ^ j.natAbs)
    (f := fun t' : ℝ ↦ cggFullKer y c v j t' - cggApproxKer y c v j t') (a := T'₁) (b := T'₂)
    fun t' ht' ↦ by
      rw [Set.uIoc_of_le hT'12.le] at ht'
      have ht'_icc : t' ∈ Icc T'₁ T'₂ := ⟨ht'.1.le, ht'.2⟩
      have ht'_pos : 0 < t' := by linarith [ht'.1]
      have hpow_le : t' ^ (c - 3 / 2) ≤ 10 ^ 10 * T'₁ ^ (c - 3 / 2) := by
        have heq : t' = (t' / T'₁) * T'₁ := by field_simp [(by linarith : (0 : ℝ) < T'₁).ne']
        rw [heq, Real.mul_rpow (by positivity) (by linarith)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
        rcases le_or_gt (t' / T'₁) 1 with hr1 | hr1
        · calc (t' / T'₁) ^ (c - 3 / 2) ≤ (t' / T'₁) ^ (-1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by positivity) hr1 (by linarith)
            _ = T'₁ / t' := by rw [Real.rpow_neg_one, inv_div]
            _ ≤ 1 := (div_le_one ht'_pos).mpr ht'.1.le
            _ ≤ 10 ^ 10 := by norm_num
        · calc (t' / T'₁) ^ (c - 3 / 2) ≤ (t' / T'₁) ^ (10 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith)
            _ ≤ 10 ^ (10 : ℝ) := Real.rpow_le_rpow (by positivity)
                ((div_le_iff₀ (by linarith)).mpr (by linarith [ht'.2, hT'2_le])) (by norm_num)
            _ = 10 ^ 10 := by norm_num
      refine (hker_diff t' ht'_icc).trans ?_
      have hC_err_nn : 0 ≤ C_err * v ^ (-c) := by positivity
      have hlog_nn : 0 ≤ (Real.log T'₁) ^ j.natAbs := by positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le hC_err_nn) hlog_nn
  rw [abs_of_nonneg (sub_nonneg.mpr hT'12.le)] at hb
  have hpow12 : T'₁ ^ (c - 3 / 2) * T'₁ = T'₁ ^ (c - 1 / 2) := by
    conv_lhs => rhs; rw [← Real.rpow_one T'₁]
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  have hv_inv : v ^ (-c) = (v ^ c)⁻¹ := Real.rpow_neg hv.le c
  have h2pi_ge1 : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hE_ge1 : (Real.log T'₁) ^ j.natAbs / v ^ c * T'₁ ^ (c - 1 / 2) ≤
      cggErrBound y T₁ T₂ c v j := by
    dsimp [cggErrBound, T'₁]
    have h1 : 0 ≤ (T₁ + y) ^ (c + 1 / 2) /
        (|(T₁ + y) - 2 * Real.pi * v| + (T₁ + y) ^ (1 / 2 : ℝ)) :=
      div_nonneg (Real.rpow_nonneg (by linarith) _)
        (add_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _))
    have h2 : 0 ≤ (T₂ + y) ^ (c + 1 / 2) /
        (|(T₂ + y) - 2 * Real.pi * v| + (T₂ + y) ^ (1 / 2 : ℝ)) :=
      div_nonneg (Real.rpow_nonneg (by linarith) _)
        (add_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _))
    have h3 : 0 ≤ (Real.log (T₁ + y)) ^ j.natAbs / v ^ c := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) h3
  have hC_err_nn : 0 ≤ C_err * v ^ (-c) * (10 ^ 10 * T'₁ ^ (c - 3 / 2)) *
      (Real.log T'₁) ^ j.natAbs := by
    have : 0 ≤ T'₁ ^ (c - 3 / 2) := Real.rpow_nonneg (by linarith) _
    positivity
  rw [one_div]
  calc (2 * Real.pi)⁻¹ * ‖∫ t' in T'₁..T'₂, (cggFullKer y c v j t' - cggApproxKer y c v j t')‖
      ≤ 1 * ((C_err * v ^ (-c) * (10 ^ 10 * T'₁ ^ (c - 3 / 2)) *
          (Real.log T'₁) ^ j.natAbs) * (T'₂ - T'₁)) :=
        mul_le_mul (inv_le_one_iff₀.mpr (Or.inr h2pi_ge1)) hb (norm_nonneg _) zero_le_one
    _ ≤ (C_err * v ^ (-c) * (10 ^ 10 * T'₁ ^ (c - 3 / 2)) *
          (Real.log T'₁) ^ j.natAbs) * (10 * T'₁) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) hC_err_nn
    _ = 10 ^ 11 * C_err * ((Real.log T'₁) ^ j.natAbs * v ^ (-c)) *
          (T'₁ ^ (c - 3 / 2) * T'₁) := by ring
    _ = 10 ^ 11 * C_err * ((Real.log T'₁) ^ j.natAbs / v ^ c * T'₁ ^ (c - 1 / 2)) := by
        rw [hpow12, hv_inv, div_eq_mul_inv]; ring
    _ ≤ 10 ^ 12 * C_err * cggErrBound y T₁ T₂ c v j := by
        have h1011 : 10 ^ 11 * C_err * cggErrBound y T₁ T₂ c v j ≤
            10 ^ 12 * C_err * cggErrBound y T₁ T₂ c v j := by
          have : 0 ≤ C_err * cggErrBound y T₁ T₂ c v j := mul_nonneg hC_err_pos hE_pos.le
          linarith
        exact (mul_le_mul_of_nonneg_left hE_ge1 (by positivity)).trans h1011

private lemma cgg_main_integral_bound (y C_sp : ℝ) (hC_sp : 0 < C_sp)
    (hsp : ∀ a b u σ : ℝ, ∀ m : ℕ, 10 ≤ a → a < b → b ≤ 10 * a → 1 / 10 ≤ σ → σ ≤ 10 →
      m ≤ 1 → 0 < u →
      ‖(∫ t in a..b,
          Complex.exp (-(t : ℂ) * I * Complex.log ((t / (u * Real.exp 1) : ℝ) : ℂ)) *
            ((t / (2 * Real.pi) : ℝ) : ℂ) ^ ((σ - 1 / 2 : ℝ) : ℂ) *
            ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) ^ m) -
        (if a < u ∧ u ≤ b then
          ((2 * Real.pi : ℝ) : ℂ) ^ ((1 - σ : ℝ) : ℂ) * (u : ℂ) ^ (σ : ℂ) *
            Complex.exp (((u - Real.pi / 4 : ℝ) : ℂ) * I) *
            ((Real.log (u / (2 * Real.pi)) : ℝ) : ℂ) ^ m
        else 0)‖ ≤
        C_sp * (a ^ (σ - 1 / 2) + a ^ (σ + 1 / 2) / (|a - u| + a ^ (1 / 2 : ℝ)) +
          b ^ (σ + 1 / 2) / (|b - u| + b ^ (1 / 2 : ℝ))) * (Real.log a) ^ m)
    {T₁ T₂ c v : ℝ} {j : ℤ} (hT₁ : 10 * (|y| + 1) ≤ T₁) (hT12 : T₁ < T₂) (hT2 : T₂ < 2 * T₁)
    (hc1 : 1 / 2 ≤ c) (hc2 : c ≤ 10) (hv : 0 < v) (hj : j = 0 ∨ j = 1 ∨ j = -1) :
    ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t' in (T₁ + y)..(T₂ + y), cggApproxKer y c v j t') - cggMainTerm y T₁ T₂ v j‖ ≤
      C_sp * (1 + Real.log Real.pi + Real.pi / 2) * cggErrBound y T₁ T₂ c v j := by
  have hlog_pi_nn : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.two_le_pi])
  set T'₁ : ℝ := T₁ + y
  set T'₂ : ℝ := T₂ + y
  have hT'₁_ge : 10 ≤ T'₁ := by dsimp [T'₁]; linarith [abs_nonneg y, neg_abs_le y]
  have hT'12 : T'₁ < T'₂ := by dsimp [T'₁, T'₂]; linarith
  have hT'2_le : T'₂ ≤ 10 * T'₁ := by
    dsimp [T'₁, T'₂]
    have hy1 : -|y| ≤ y := neg_abs_le y
    have hy2 : y ≤ |y| := le_abs_self y
    linarith [abs_nonneg y]
  have hlogT'₁_gt1 : 1 < Real.log T'₁ := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hE_pos : 0 < cggErrBound y T₁ T₂ c v j := cggErrBound_pos hT₁ hT12 hv j
  have hbase_cont : ContinuousOn (cggBaseKer c v) (Icc T'₁ T'₂) :=
    cggBaseKer_continuousOn hT'₁_ge hv
  set Pref : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) * (v : ℂ) ^ (-(c : ℂ) - (y : ℂ) * I) *
    Complex.exp ((Real.pi : ℂ) * I / 4)
  have hPref_norm : ‖Pref‖ = (2 * Real.pi)⁻¹ * v ^ (-c) := by
    dsimp [Pref]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr h2pi_pos),
      Complex.norm_cpow_eq_rpow_re_of_pos hv, Complex.norm_exp,
      show ((Real.pi : ℂ) * I / 4).re = 0 by simp, Real.exp_zero, mul_one]; simp
  have hsp_eval : ∀ m : ℕ, m ≤ 1 →
      ‖Pref * (∫ t' in T'₁..T'₂,
          cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ m) -
        (if T'₁ < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T'₂ then
          (v : ℂ) ^ (-(y : ℂ) * I) * CircleMethod.stdExp v * ((Real.log v : ℝ) : ℂ) ^ m
        else 0)‖ ≤
        C_sp * (v ^ (-c) * (Real.log T'₁) ^ m *
          (T'₁ ^ (c - 1 / 2) +
            T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * v| + T'₁ ^ (1 / 2 : ℝ)) +
            T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * v| + T'₂ ^ (1 / 2 : ℝ)))) := by
    intro m hm
    have hsp_m := hsp T'₁ T'₂ (2 * Real.pi * v) c m hT'₁_ge hT'12 hT'2_le
      (by linarith : (1 / 10 : ℝ) ≤ c) hc2 hm (by positivity)
    have hmain_id : Pref *
        (if T'₁ < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T'₂ then
          ((2 * Real.pi : ℝ) : ℂ) ^ ((1 - c : ℝ) : ℂ) * ((2 * Real.pi * v : ℝ) : ℂ) ^ (c : ℂ) *
            Complex.exp (((2 * Real.pi * v - Real.pi / 4 : ℝ) : ℂ) * I) *
            ((Real.log ((2 * Real.pi * v) / (2 * Real.pi)) : ℝ) : ℂ) ^ m
        else 0) =
        if T'₁ < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T'₂ then
          (v : ℂ) ^ (-(y : ℂ) * I) * CircleMethod.stdExp v * ((Real.log v : ℝ) : ℂ) ^ m
        else 0 := by
      split_ifs with hcond
      · dsimp [Pref]
        rw [CircleMethod.stdExp_def, ← Complex.ofReal_cpow h2pi_pos.le (1 - c),
          ← Complex.ofReal_cpow (by positivity) c,
          show (2 * Real.pi * v) / (2 * Real.pi) = v by field_simp [h2pi_pos.ne']]
        have hrpow_2pi : (2 * Real.pi)⁻¹ * ((2 * Real.pi) ^ (1 - c) * (2 * Real.pi * v) ^ c) =
            v ^ c := by
          rw [Real.mul_rpow h2pi_pos.le hv.le, ← Real.rpow_neg_one,
            ← mul_assoc, ← mul_assoc, ← Real.rpow_add h2pi_pos, ← Real.rpow_add h2pi_pos]
          have hexp0 : (-1 : ℝ) + (1 - c) + c = 0 := by ring
          rw [hexp0, Real.rpow_zero, one_mul]
        have hv_cpow : (v : ℂ) ^ (-(c : ℂ) - (y : ℂ) * I) * ((v ^ c : ℝ) : ℂ) =
            (v : ℂ) ^ (-(y : ℂ) * I) := by
          rw [Complex.ofReal_cpow hv.le c,
            ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hv.ne')]
          congr 1; ring
        have hexp_2pi : Complex.exp ((Real.pi : ℂ) * I / 4) *
            Complex.exp (((2 * Real.pi * v - Real.pi / 4 : ℝ) : ℂ) * I) =
            Complex.exp (2 * (Real.pi : ℂ) * I * (v : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc ((1 / (2 * Real.pi) : ℝ) : ℂ) * (v : ℂ) ^ (-(c : ℂ) - (y : ℂ) * I) *
                Complex.exp ((Real.pi : ℂ) * I / 4) *
                ((((2 * Real.pi) ^ (1 - c) : ℝ) : ℂ) * (((2 * Real.pi * v) ^ c : ℝ) : ℂ) *
                Complex.exp (((2 * Real.pi * v - Real.pi / 4 : ℝ) : ℂ) * I) *
                ((Real.log v : ℝ) : ℂ) ^ m)
            = (((2 * Real.pi)⁻¹ * ((2 * Real.pi) ^ (1 - c) * (2 * Real.pi * v) ^ c) : ℝ) : ℂ) *
                (v : ℂ) ^ (-(c : ℂ) - (y : ℂ) * I) *
                (Complex.exp ((Real.pi : ℂ) * I / 4) *
                  Complex.exp (((2 * Real.pi * v - Real.pi / 4 : ℝ) : ℂ) * I)) *
                ((Real.log v : ℝ) : ℂ) ^ m := by push_cast; ring
          _ = ((v : ℂ) ^ (-(c : ℂ) - (y : ℂ) * I) * ((v ^ c : ℝ) : ℂ)) *
                Complex.exp (2 * (Real.pi : ℂ) * I * (v : ℂ)) *
                ((Real.log v : ℝ) : ℂ) ^ m := by rw [hrpow_2pi, hexp_2pi]; ring
          _ = (v : ℂ) ^ (-(y : ℂ) * I) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (v : ℝ)) *
                ((Real.log v : ℝ) : ℂ) ^ m := by
              rw [hv_cpow]
      · simp
    calc ‖Pref * (∫ t' in T'₁..T'₂,
            cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ m) -
          (if T'₁ < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T'₂ then
            (v : ℂ) ^ (-(y : ℂ) * I) * CircleMethod.stdExp v * ((Real.log v : ℝ) : ℂ) ^ m
          else 0)‖
        = ‖Pref * ((∫ t' in T'₁..T'₂,
              cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ m) -
            (if T'₁ < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T'₂ then
              ((2 * Real.pi : ℝ) : ℂ) ^ ((1 - c : ℝ) : ℂ) * ((2 * Real.pi * v : ℝ) : ℂ) ^ (c : ℂ) *
                Complex.exp (((2 * Real.pi * v - Real.pi / 4 : ℝ) : ℂ) * I) *
                ((Real.log ((2 * Real.pi * v) / (2 * Real.pi)) : ℝ) : ℂ) ^ m
            else 0))‖ := by rw [mul_sub, ← hmain_id]
      _ = (2 * Real.pi)⁻¹ * v ^ (-c) *
          ‖(∫ t' in T'₁..T'₂,
              cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ m) -
            (if T'₁ < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T'₂ then
              ((2 * Real.pi : ℝ) : ℂ) ^ ((1 - c : ℝ) : ℂ) * ((2 * Real.pi * v : ℝ) : ℂ) ^ (c : ℂ) *
                Complex.exp (((2 * Real.pi * v - Real.pi / 4 : ℝ) : ℂ) * I) *
                ((Real.log ((2 * Real.pi * v) / (2 * Real.pi)) : ℝ) : ℂ) ^ m
            else 0)‖ := by rw [norm_mul, hPref_norm]
      _ ≤ 1 * v ^ (-c) *
            (C_sp * (T'₁ ^ (c - 1 / 2) +
              T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * v| + T'₁ ^ (1 / 2 : ℝ)) +
              T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * v| + T'₂ ^ (1 / 2 : ℝ))) *
              (Real.log T'₁) ^ m) := by
          have h2pi_ge1 : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
          have hv_nn : 0 ≤ v ^ (-c) := Real.rpow_nonneg hv.le _
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right (inv_le_one_iff₀.mpr (Or.inr h2pi_ge1)) hv_nn)
            hsp_m (norm_nonneg _) (by positivity)
      _ = C_sp * (v ^ (-c) * (Real.log T'₁) ^ m *
            (T'₁ ^ (c - 1 / 2) +
              T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * v| + T'₁ ^ (1 / 2 : ℝ)) +
              T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * v| + T'₂ ^ (1 / 2 : ℝ)))) := by ring
  have hfactor : ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t' in T'₁..T'₂, cggApproxKer y c v j t' =
      Pref * ∫ t' in T'₁..T'₂, cggBaseKer c v t' * cggAsymp j t' := by
    simp_rw [cggApproxKer]
    rw [intervalIntegral.integral_const_mul]
    dsimp only [Pref]; ring
  rw [hfactor]
  have hv_inv : v ^ (-c) = (v ^ c)⁻¹ := Real.rpow_neg hv.le c
  have hlog_pow1_cont : ContinuousOn
      (fun t' : ℝ ↦ ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 1) (Icc T'₁ T'₂) := by
    have hlog_r : ContinuousOn (fun t' : ℝ ↦ ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ))
        (Icc T'₁ T'₂) :=
      Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.comp (continuousOn_id.div_const _) fun t' ht' ↦
          (div_pos (by linarith [ht'.1]) h2pi_pos).ne')
    simpa only [pow_one] using hlog_r
  rcases hj with rfl | rfl | rfl
  · have h0 := hsp_eval 0 (by norm_num)
    have hbd : C_sp * (v ^ (-c) * (Real.log T'₁) ^ 0 *
        (T'₁ ^ (c - 1 / 2) +
          T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * v| + T'₁ ^ (1 / 2 : ℝ)) +
          T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * v| + T'₂ ^ (1 / 2 : ℝ)))) =
        C_sp * cggErrBound y T₁ T₂ c v 0 := by
      dsimp [cggErrBound, T'₁, T'₂]
      simp only [pow_zero]
      rw [hv_inv, div_eq_mul_inv]; ring
    have hmt : (if T'₁ < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T'₂ then
        (v : ℂ) ^ (-(y : ℂ) * I) * CircleMethod.stdExp v * ((Real.log v : ℝ) : ℂ) ^ 0
      else 0) = cggMainTerm y T₁ T₂ v 0 := by
      dsimp only [cggMainTerm, T'₁, T'₂]
      by_cases hcond : T₁ + y < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T₂ + y
      · rw [ite_eq_left hcond, ite_eq_left hcond, cggMainFactor, ite_eq_left rfl, pow_zero,
          mul_one]
      · rw [ite_eq_right hcond, ite_eq_right hcond]
    have hasy : (fun t' ↦ cggBaseKer c v t' * cggAsymp 0 t') =
        (fun t' ↦ cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 0) := by
      funext t'; rw [cggAsymp, ite_eq_left rfl, pow_zero]
    rw [hasy, ← hmt]
    refine h0.trans ?_
    rw [hbd]
    have hpi : (1 : ℝ) ≤ 1 + Real.log Real.pi + Real.pi / 2 := by
      linarith [hlog_pi_nn, Real.pi_pos]
    have hce : 0 ≤ C_sp * cggErrBound y T₁ T₂ c v 0 := mul_nonneg hC_sp.le hE_pos.le
    calc C_sp * cggErrBound y T₁ T₂ c v 0 = C_sp * 1 * cggErrBound y T₁ T₂ c v 0 := by ring
      _ ≤ C_sp * (1 + Real.log Real.pi + Real.pi / 2) * cggErrBound y T₁ T₂ c v 0 := by
        have : 1 * (C_sp * cggErrBound y T₁ T₂ c v 0) ≤
            (1 + Real.log Real.pi + Real.pi / 2) * (C_sp * cggErrBound y T₁ T₂ c v 0) :=
          mul_le_mul_of_nonneg_right hpi hce
        linarith
  · set α : ℂ := ((Real.log Real.pi : ℝ) : ℂ) - (Real.pi : ℂ) * I / 2
    have hα_norm : ‖α‖ ≤ Real.log Real.pi + Real.pi / 2 := by
      dsimp [α]
      have htri := norm_sub_le ((Real.log Real.pi : ℝ) : ℂ) ((Real.pi : ℂ) * I / 2)
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hlog_pi_nn, norm_div, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_I, mul_one,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg zero_le_two] at htri
      exact htri
    have hsplit_j1 : ∫ t' in T'₁..T'₂, cggBaseKer c v t' * cggAsymp 1 t' =
        (∫ t' in T'₁..T'₂, cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 1) +
          α * ∫ t' in T'₁..T'₂,
            cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 0 := by
      calc ∫ t' in T'₁..T'₂, cggBaseKer c v t' * cggAsymp 1 t'
          = ∫ t' in T'₁..T'₂,
              (cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 1 +
                α * (cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 0)) :=
            intervalIntegral.integral_congr fun t' _ ↦ by
              rw [cggAsymp, ite_eq_right one_ne_zero, ite_eq_left rfl, pow_one, pow_zero,
                mul_one]
              dsimp only [α]; push_cast; ring
        _ = (∫ t' in T'₁..T'₂,
              cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 1) +
              ∫ t' in T'₁..T'₂,
                α * (cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 0) :=
            intervalIntegral.integral_add
              ((hbase_cont.mul hlog_pow1_cont).intervalIntegrable_of_Icc hT'12.le)
              ((continuousOn_const.mul
                (hbase_cont.mul continuousOn_const)).intervalIntegrable_of_Icc hT'12.le)
        _ = (∫ t' in T'₁..T'₂,
              cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 1) +
              α * ∫ t' in T'₁..T'₂,
                cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 0 := by
            rw [intervalIntegral.integral_const_mul]
    have hmain_j1 : cggMainTerm y T₁ T₂ v 1 =
        (if T'₁ < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T'₂ then
          (v : ℂ) ^ (-(y : ℂ) * I) * CircleMethod.stdExp v * ((Real.log v : ℝ) : ℂ) ^ 1
        else 0) +
        α * (if T'₁ < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T'₂ then
          (v : ℂ) ^ (-(y : ℂ) * I) * CircleMethod.stdExp v * ((Real.log v : ℝ) : ℂ) ^ 0
        else 0) := by
      dsimp only [cggMainTerm, T'₁, T'₂]
      by_cases hcond : T₁ + y < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T₂ + y
      · rw [ite_eq_left hcond, ite_eq_left hcond, ite_eq_left hcond,
          cggMainFactor_one_eq hv, pow_one, pow_zero, mul_one]
        dsimp only [α]; ring
      · rw [ite_eq_right hcond, ite_eq_right hcond, ite_eq_right hcond, mul_zero, add_zero]
    let term1 : ℂ := Pref * (∫ t' in T'₁..T'₂,
          cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 1) -
        (if T'₁ < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T'₂ then
          (v : ℂ) ^ (-(y : ℂ) * I) * CircleMethod.stdExp v * ((Real.log v : ℝ) : ℂ) ^ 1
        else 0)
    let term0 : ℂ := Pref * (∫ t' in T'₁..T'₂,
          cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 0) -
        (if T'₁ < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T'₂ then
          (v : ℂ) ^ (-(y : ℂ) * I) * CircleMethod.stdExp v * ((Real.log v : ℝ) : ℂ) ^ 0
        else 0)
    have hsub_eq : Pref * (∫ t' in T'₁..T'₂, cggBaseKer c v t' * cggAsymp 1 t') -
        cggMainTerm y T₁ T₂ v 1 = term1 + α * term0 := by
      rw [hsplit_j1, hmain_j1]
      dsimp only [term1, term0]
      ring
    have htri : ‖term1 + α * term0‖ ≤ ‖term1‖ + ‖α‖ * ‖term0‖ :=
      (norm_add_le term1 (α * term0)).trans (add_le_add le_rfl (norm_mul_le α term0))
    have h1 := hsp_eval 1 le_rfl
    have h0 := hsp_eval 0 (by norm_num)
    have hE_ge0 : (v ^ (-c) * (Real.log T'₁) ^ 0 *
        (T'₁ ^ (c - 1 / 2) +
          T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * v| + T'₁ ^ (1 / 2 : ℝ)) +
          T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * v| + T'₂ ^ (1 / 2 : ℝ)))) ≤
        cggErrBound y T₁ T₂ c v 1 := by
      dsimp [cggErrBound, T'₁, T'₂]; simp only [pow_one, pow_zero, mul_one]
      rw [hv_inv, div_eq_mul_inv]
      have hterm_nn : 0 ≤ (T₁ + y) ^ (c - 1 / 2) +
          (T₁ + y) ^ (c + 1 / 2) / (|T₁ + y - 2 * Real.pi * v| + (T₁ + y) ^ (1 / 2 : ℝ)) +
          (T₂ + y) ^ (c + 1 / 2) / (|T₂ + y - 2 * Real.pi * v| + (T₂ + y) ^ (1 / 2 : ℝ)) := by
        have h1 : 0 ≤ (T₁ + y) ^ (c - 1 / 2) := Real.rpow_nonneg (by linarith) _
        have h2 : 0 ≤ (T₁ + y) ^ (c + 1 / 2) /
            (|T₁ + y - 2 * Real.pi * v| + (T₁ + y) ^ (1 / 2 : ℝ)) :=
          div_nonneg (Real.rpow_nonneg (by linarith) _)
            (add_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _))
        have h3 : 0 ≤ (T₂ + y) ^ (c + 1 / 2) /
            (|T₂ + y - 2 * Real.pi * v| + (T₂ + y) ^ (1 / 2 : ℝ)) :=
          div_nonneg (Real.rpow_nonneg (by linarith) _)
            (add_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _))
        linarith
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (inv_nonneg.mpr (Real.rpow_nonneg hv.le c)) hlogT'₁_gt1.le)
        hterm_nn
    have hE_eq1 : (v ^ (-c) * (Real.log T'₁) ^ 1 *
        (T'₁ ^ (c - 1 / 2) +
          T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * v| + T'₁ ^ (1 / 2 : ℝ)) +
          T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * v| + T'₂ ^ (1 / 2 : ℝ)))) =
        cggErrBound y T₁ T₂ c v 1 := by
      dsimp [cggErrBound, T'₁, T'₂]; simp only [pow_one]
      rw [hv_inv, div_eq_mul_inv]; ring
    rw [hE_eq1] at h1
    have h0_bound_nn : 0 ≤ C_sp * (v ^ (-c) * (Real.log T'₁) ^ 0 *
        (T'₁ ^ (c - 1 / 2) +
          T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * v| + T'₁ ^ (1 / 2 : ℝ)) +
          T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * v| + T'₂ ^ (1 / 2 : ℝ)))) :=
      (norm_nonneg _).trans h0
    have hmul_α : ‖α‖ * (C_sp * (v ^ (-c) * (Real.log T'₁) ^ 0 *
        (T'₁ ^ (c - 1 / 2) +
          T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * v| + T'₁ ^ (1 / 2 : ℝ)) +
          T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * v| + T'₂ ^ (1 / 2 : ℝ))))) ≤
        (Real.log Real.pi + Real.pi / 2) * (C_sp * cggErrBound y T₁ T₂ c v 1) :=
      mul_le_mul hα_norm (mul_le_mul_of_nonneg_left hE_ge0 hC_sp.le) h0_bound_nn
        (by linarith [hlog_pi_nn, Real.pi_pos])
    have hmul2 : ‖α‖ * ‖term0‖ ≤
        (Real.log Real.pi + Real.pi / 2) * (C_sp * cggErrBound y T₁ T₂ c v 1) :=
      (mul_le_mul_of_nonneg_left h0 (norm_nonneg _)).trans hmul_α
    rw [hsub_eq]
    calc ‖term1 + α * term0‖ ≤ ‖term1‖ + ‖α‖ * ‖term0‖ := htri
      _ ≤ C_sp * cggErrBound y T₁ T₂ c v 1 +
            (Real.log Real.pi + Real.pi / 2) * (C_sp * cggErrBound y T₁ T₂ c v 1) :=
          add_le_add h1 hmul2
      _ = C_sp * (1 + Real.log Real.pi + Real.pi / 2) * cggErrBound y T₁ T₂ c v 1 := by ring
  · set β : ℂ := ((Real.log Real.pi : ℝ) : ℂ) + (Real.pi : ℂ) * I / 2
    have hβ_norm : ‖β‖ ≤ Real.log Real.pi + Real.pi / 2 := by
      dsimp [β]
      have htri := norm_add_le ((Real.log Real.pi : ℝ) : ℂ) ((Real.pi : ℂ) * I / 2)
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hlog_pi_nn, norm_div, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_I, mul_one,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg zero_le_two] at htri
      exact htri
    have hsplit_jm1 : ∫ t' in T'₁..T'₂, cggBaseKer c v t' * cggAsymp (-1) t' =
        (∫ t' in T'₁..T'₂, cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 1) +
          β * ∫ t' in T'₁..T'₂,
            cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 0 := by
      calc ∫ t' in T'₁..T'₂, cggBaseKer c v t' * cggAsymp (-1) t'
          = ∫ t' in T'₁..T'₂,
              (cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 1 +
                β * (cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 0)) :=
            intervalIntegral.integral_congr fun t' _ ↦ by
              rw [cggAsymp, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
                pow_one, pow_zero, mul_one]
              dsimp only [β]; push_cast; ring
        _ = (∫ t' in T'₁..T'₂,
              cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 1) +
              ∫ t' in T'₁..T'₂,
                β * (cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 0) :=
            intervalIntegral.integral_add
              ((hbase_cont.mul hlog_pow1_cont).intervalIntegrable_of_Icc hT'12.le)
              ((continuousOn_const.mul
                (hbase_cont.mul continuousOn_const)).intervalIntegrable_of_Icc hT'12.le)
        _ = (∫ t' in T'₁..T'₂,
              cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 1) +
              β * ∫ t' in T'₁..T'₂,
                cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 0 := by
            rw [intervalIntegral.integral_const_mul]
    have hmain_jm1 : cggMainTerm y T₁ T₂ v (-1) =
        (if T'₁ < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T'₂ then
          (v : ℂ) ^ (-(y : ℂ) * I) * CircleMethod.stdExp v * ((Real.log v : ℝ) : ℂ) ^ 1
        else 0) +
        β * (if T'₁ < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T'₂ then
          (v : ℂ) ^ (-(y : ℂ) * I) * CircleMethod.stdExp v * ((Real.log v : ℝ) : ℂ) ^ 0
        else 0) := by
      dsimp only [cggMainTerm, T'₁, T'₂]
      by_cases hcond : T₁ + y < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T₂ + y
      · rw [ite_eq_left hcond, ite_eq_left hcond, ite_eq_left hcond,
          cggMainFactor_neg_one_eq hv, pow_one, pow_zero, mul_one]
        dsimp only [β]; ring
      · rw [ite_eq_right hcond, ite_eq_right hcond, ite_eq_right hcond, mul_zero, add_zero]
    let term1 : ℂ := Pref * (∫ t' in T'₁..T'₂,
          cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 1) -
        (if T'₁ < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T'₂ then
          (v : ℂ) ^ (-(y : ℂ) * I) * CircleMethod.stdExp v * ((Real.log v : ℝ) : ℂ) ^ 1
        else 0)
    let term0 : ℂ := Pref * (∫ t' in T'₁..T'₂,
          cggBaseKer c v t' * ((Real.log (t' / (2 * Real.pi)) : ℝ) : ℂ) ^ 0) -
        (if T'₁ < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T'₂ then
          (v : ℂ) ^ (-(y : ℂ) * I) * CircleMethod.stdExp v * ((Real.log v : ℝ) : ℂ) ^ 0
        else 0)
    have hsub_eq : Pref * (∫ t' in T'₁..T'₂, cggBaseKer c v t' * cggAsymp (-1) t') -
        cggMainTerm y T₁ T₂ v (-1) = term1 + β * term0 := by
      rw [hsplit_jm1, hmain_jm1]
      dsimp only [term1, term0]
      ring
    have htri : ‖term1 + β * term0‖ ≤ ‖term1‖ + ‖β‖ * ‖term0‖ :=
      (norm_add_le term1 (β * term0)).trans (add_le_add le_rfl (norm_mul_le β term0))
    have h1 := hsp_eval 1 le_rfl
    have h0 := hsp_eval 0 (by norm_num)
    have hE_ge0 : (v ^ (-c) * (Real.log T'₁) ^ 0 *
        (T'₁ ^ (c - 1 / 2) +
          T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * v| + T'₁ ^ (1 / 2 : ℝ)) +
          T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * v| + T'₂ ^ (1 / 2 : ℝ)))) ≤
        cggErrBound y T₁ T₂ c v (-1) := by
      dsimp [cggErrBound, T'₁, T'₂]
      simp only [pow_one, pow_zero, mul_one]
      rw [hv_inv, div_eq_mul_inv]
      have hterm_nn : 0 ≤ (T₁ + y) ^ (c - 1 / 2) +
          (T₁ + y) ^ (c + 1 / 2) / (|T₁ + y - 2 * Real.pi * v| + (T₁ + y) ^ (1 / 2 : ℝ)) +
          (T₂ + y) ^ (c + 1 / 2) / (|T₂ + y - 2 * Real.pi * v| + (T₂ + y) ^ (1 / 2 : ℝ)) := by
        have h1 : 0 ≤ (T₁ + y) ^ (c - 1 / 2) := Real.rpow_nonneg (by linarith) _
        have h2 : 0 ≤ (T₁ + y) ^ (c + 1 / 2) /
            (|T₁ + y - 2 * Real.pi * v| + (T₁ + y) ^ (1 / 2 : ℝ)) :=
          div_nonneg (Real.rpow_nonneg (by linarith) _)
            (add_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _))
        have h3 : 0 ≤ (T₂ + y) ^ (c + 1 / 2) /
            (|T₂ + y - 2 * Real.pi * v| + (T₂ + y) ^ (1 / 2 : ℝ)) :=
          div_nonneg (Real.rpow_nonneg (by linarith) _)
            (add_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _))
        linarith
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (inv_nonneg.mpr (Real.rpow_nonneg hv.le c)) hlogT'₁_gt1.le)
        hterm_nn
    have hE_eq1 : (v ^ (-c) * (Real.log T'₁) ^ 1 *
        (T'₁ ^ (c - 1 / 2) +
          T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * v| + T'₁ ^ (1 / 2 : ℝ)) +
          T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * v| + T'₂ ^ (1 / 2 : ℝ)))) =
        cggErrBound y T₁ T₂ c v (-1) := by
      dsimp [cggErrBound, T'₁, T'₂]
      simp only [pow_one]
      rw [hv_inv, div_eq_mul_inv]; ring
    rw [hE_eq1] at h1
    have h0_bound_nn : 0 ≤ C_sp * (v ^ (-c) * (Real.log T'₁) ^ 0 *
        (T'₁ ^ (c - 1 / 2) +
          T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * v| + T'₁ ^ (1 / 2 : ℝ)) +
          T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * v| + T'₂ ^ (1 / 2 : ℝ)))) :=
      (norm_nonneg _).trans h0
    have hmul_β : ‖β‖ * (C_sp * (v ^ (-c) * (Real.log T'₁) ^ 0 *
        (T'₁ ^ (c - 1 / 2) +
          T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * v| + T'₁ ^ (1 / 2 : ℝ)) +
          T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * v| + T'₂ ^ (1 / 2 : ℝ))))) ≤
        (Real.log Real.pi + Real.pi / 2) * (C_sp * cggErrBound y T₁ T₂ c v (-1)) :=
      mul_le_mul hβ_norm (mul_le_mul_of_nonneg_left hE_ge0 hC_sp.le) h0_bound_nn
        (by linarith [hlog_pi_nn, Real.pi_pos])
    have hmul2 : ‖β‖ * ‖term0‖ ≤
        (Real.log Real.pi + Real.pi / 2) * (C_sp * cggErrBound y T₁ T₂ c v (-1)) :=
      (mul_le_mul_of_nonneg_left h0 (norm_nonneg _)).trans hmul_β
    rw [hsub_eq]
    calc ‖term1 + β * term0‖ ≤ ‖term1‖ + ‖β‖ * ‖term0‖ := htri
      _ ≤ C_sp * cggErrBound y T₁ T₂ c v (-1) +
            (Real.log Real.pi + Real.pi / 2) * (C_sp * cggErrBound y T₁ T₂ c v (-1)) :=
          add_le_add h1 hmul2
      _ = C_sp * (1 + Real.log Real.pi + Real.pi / 2) * cggErrBound y T₁ T₂ c v (-1) := by ring

/-- Conrey–Ghosh–Gonek twisted `χ`-integral estimate (`\label{lem:CGG-get schwifty}`,
`\eqref{eq:prunes}`). -/
theorem conrey_ghosh_gonek_chi_integral (y : ℝ) :
    ∃ C > 0, ∀ (T₁ T₂ c v : ℝ) (j : ℤ),
      10 * (|y| + 1) ≤ T₁ → T₁ < T₂ → T₂ < 2 * T₁ →
      1 / 2 ≤ c → c ≤ 10 → 0 < v → (j = 0 ∨ j = 1 ∨ j = -1) →
        ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
            (∫ t in T₂..T₁,
              PaperLib.RiemannZeta.chiFactor
                (1 - ((c : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
                cggFactor j ((c : ℂ) - (t : ℂ) * Complex.I) *
                (v : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)) * (-Complex.I)) -
          (if T₁ + y < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T₂ + y then
            (v : ℂ) ^ (-(y : ℂ) * Complex.I) * CircleMethod.stdExp v * cggMainFactor j v
          else 0)‖ ≤
          C * ((Real.log (T₁ + y)) ^ j.natAbs / v ^ c) *
            ((T₁ + y) ^ (c - 1 / 2) +
              (T₁ + y) ^ (c + 1 / 2) /
                (|(T₁ + y) - 2 * Real.pi * v| + (T₁ + y) ^ (1 / 2 : ℝ)) +
              (T₂ + y) ^ (c + 1 / 2) /
                (|(T₂ + y) - 2 * Real.pi * v| + (T₂ + y) ^ (1 / 2 : ℝ))) := by
  obtain ⟨C_χ, hC_χ, hχ⟩ := chiFactor_one_sub_add_mul_I_asymptotic (1 / 2) 10
  obtain ⟨C_dig, hC_dig, hdig⟩ := digamma_vertical_asymptotic y
  obtain ⟨C_sp, hC_sp, hsp⟩ := gonek_stationary_phase_integral
  have hlog_pi_nn : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.two_le_pi])
  set C_err : ℝ := C_dig + C_χ * (3 + Real.log Real.pi + Real.pi / 2) + C_χ * C_dig
  set C_tot : ℝ := 10 ^ 12 * C_err + C_sp * (1 + Real.log Real.pi + Real.pi / 2)
  refine ⟨C_tot, by positivity, fun T₁ T₂ c v j hT₁ hT12 hT2 hc1 hc2 hv hj ↦ ?_⟩
  have hpref_eq : (1 / (2 * (Real.pi : ℂ) * I)) *
      (∫ t in T₂..T₁,
        PaperLib.RiemannZeta.chiFactor (1 - ((c : ℂ) - (t : ℂ) * I) + (y : ℂ) * I) *
          cggFactor j ((c : ℂ) - (t : ℂ) * I) *
          (v : ℂ) ^ (-((c : ℂ) - (t : ℂ) * I)) * (-I)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t' in (T₁ + y)..(T₂ + y), cggFullKer y c v j t' := by
    have hcoeff : -((1 / (2 * (Real.pi : ℂ) * I)) * (-I)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
      push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hshift :
        ∫ t in T₁..T₂,
          PaperLib.RiemannZeta.chiFactor (1 - ((c : ℂ) - (t : ℂ) * I) + (y : ℂ) * I) *
            cggFactor j ((c : ℂ) - (t : ℂ) * I) *
            (v : ℂ) ^ (-((c : ℂ) - (t : ℂ) * I)) =
        ∫ t' in (T₁ + y)..(T₂ + y), cggFullKer y c v j t' := by
      rw [← intervalIntegral.integral_comp_add_right (f := cggFullKer y c v j) y]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [cggFullKer]
      have hs1 : 1 - ((c : ℂ) - (t : ℂ) * I) + (y : ℂ) * I =
          ((1 - c : ℝ) : ℂ) + ((t + y : ℝ) : ℂ) * I := by push_cast; ring
      have hs2 : t + y - y = t := add_sub_cancel_right t y
      rw [hs1, hs2]
    calc (1 / (2 * (Real.pi : ℂ) * I)) *
          (∫ t in T₂..T₁,
            PaperLib.RiemannZeta.chiFactor (1 - ((c : ℂ) - (t : ℂ) * I) + (y : ℂ) * I) *
              cggFactor j ((c : ℂ) - (t : ℂ) * I) *
              (v : ℂ) ^ (-((c : ℂ) - (t : ℂ) * I)) * (-I))
        = (1 / (2 * (Real.pi : ℂ) * I)) *
            (-(∫ t in T₁..T₂,
              PaperLib.RiemannZeta.chiFactor (1 - ((c : ℂ) - (t : ℂ) * I) + (y : ℂ) * I) *
                cggFactor j ((c : ℂ) - (t : ℂ) * I) *
                (v : ℂ) ^ (-((c : ℂ) - (t : ℂ) * I)) * (-I))) := by
            rw [intervalIntegral.integral_symm T₁ T₂]
      _ = (1 / (2 * (Real.pi : ℂ) * I)) *
            (-((∫ t in T₁..T₂,
              PaperLib.RiemannZeta.chiFactor (1 - ((c : ℂ) - (t : ℂ) * I) + (y : ℂ) * I) *
                cggFactor j ((c : ℂ) - (t : ℂ) * I) *
                (v : ℂ) ^ (-((c : ℂ) - (t : ℂ) * I))) * (-I))) := by
            rw [intervalIntegral.integral_mul_const]
      _ = -((1 / (2 * (Real.pi : ℂ) * I)) * (-I)) *
            (∫ t in T₁..T₂,
              PaperLib.RiemannZeta.chiFactor (1 - ((c : ℂ) - (t : ℂ) * I) + (y : ℂ) * I) *
                cggFactor j ((c : ℂ) - (t : ℂ) * I) *
                (v : ℂ) ^ (-((c : ℂ) - (t : ℂ) * I))) := by ring
      _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t' in (T₁ + y)..(T₂ + y), cggFullKer y c v j t' := by
            rw [hcoeff, hshift]
  obtain ⟨hfull_int, happrox_int, herr_int⟩ :=
    cgg_err_integral_bound y C_χ C_dig hC_χ hC_dig hχ hdig hT₁ hT12 hT2 hc1 hc2 hv hj
  have hmain_int :=
    cgg_main_integral_bound y C_sp hC_sp hsp hT₁ hT12 hT2 hc1 hc2 hv hj
  have hsplit_main :
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ t' in (T₁ + y)..(T₂ + y), cggFullKer y c v j t') -
        (if T₁ + y < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T₂ + y then
          (v : ℂ) ^ (-(y : ℂ) * I) * CircleMethod.stdExp v * cggMainFactor j v
        else 0) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ t' in (T₁ + y)..(T₂ + y), (cggFullKer y c v j t' - cggApproxKer y c v j t')) +
        (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ t' in (T₁ + y)..(T₂ + y), cggApproxKer y c v j t') - cggMainTerm y T₁ T₂ v j) := by
    dsimp only [cggMainTerm]
    rw [intervalIntegral.integral_sub hfull_int happrox_int]
    ring
  rw [hpref_eq, hsplit_main]
  have htri := (norm_add_le _ _).trans (add_le_add herr_int hmain_int)
  calc _ ≤ 10 ^ 12 * C_err * cggErrBound y T₁ T₂ c v j +
          C_sp * (1 + Real.log Real.pi + Real.pi / 2) * cggErrBound y T₁ T₂ c v j := htri
    _ = C_tot * ((Real.log (T₁ + y)) ^ j.natAbs / v ^ c) *
          ((T₁ + y) ^ (c - 1 / 2) +
            (T₁ + y) ^ (c + 1 / 2) / (|(T₁ + y) - 2 * Real.pi * v| + (T₁ + y) ^ (1 / 2 : ℝ)) +
            (T₂ + y) ^ (c + 1 / 2) / (|(T₂ + y) - 2 * Real.pi * v| + (T₂ + y) ^ (1 / 2 : ℝ))) := by
        dsimp [C_tot, cggErrBound]; ring

end Papers.arxiv_2405_11084
