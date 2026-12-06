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

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2405_11084.DirichletCoeffs

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaExplicitFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Chebyshev
import Papers.arxiv_2405_11084.ConditionalZetaBounds
import Papers.arxiv_2405_11084.TwistedVonMangoldtContour
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Twisted von Mangoldt Estimates under RH

This module formalizes the Gonek–Graham–Lee / Banks–Sinha twisted von Mangoldt sum estimates
under the Riemann Hypothesis from W. D. Banks, *Shifting the ordinates of zeros of the Riemann
zeta function* (`arXiv:2405.11084v2`, Section 2):

1. **Twisted Chebyshev asymptotic (`exists_twisted_vonMangoldt_sum_asymptotic`)**:
   under `RiemannHypothesis`,
   `∑_{1 ≤ n ≤ u} Λ(n) n^{i y} = u^{1 + i y} / (1 + i y) + O(u^{1/2} log^2(u + |y|))`
   uniformly for `y ≠ 0` and `u ≥ 2`.
2. **Reciprocal twisted von Mangoldt sum (`exists_twisted_vonMangoldt_div_sum_bound`)**:
   by Abel summation by parts,
   `∑_{1 ≤ n ≤ u} Λ(n) n^{i y} / n ≪ |y|⁻¹ + u^{-1/2} log^2(u + |y|) + log^2(|y| + 2)`.

## Main declarations

* `Papers.arxiv_2405_11084.exists_twisted_vonMangoldt_sum_asymptotic`
* `Papers.arxiv_2405_11084.exists_twisted_vonMangoldt_div_sum_bound`

## Source correspondence

* `shiftzeta_v2.tex` (`arXiv:2405.11084v2`, Section 2):
  - `\eqref{eq:GGLps}`: `exists_twisted_vonMangoldt_div_sum_bound`.

## Formalization Notes

* `\eqref{eq:GGLps}` (`arXiv:2405.11084v2`, Section 2): The source writes
  `∑_{n ≤ x} Λ(n) n^{iy} / n ≪ |y|⁻¹ + x^{-1/2} log^2(x + |y|) + 1` uniformly for `y ≠ 0`
  and `x ≥ 2`. As `x → ∞` for fixed `y ≠ 0`, the left-hand side converges to `-(ζ'/ζ)(1 - iy)`
  while the right-hand side converges to `O(|y|⁻¹ + 1)`, which would imply `‖(ζ'/ζ)(1 - iy)‖`
  is uniformly bounded as `|y| → ∞`, contradicting Dirichlet simultaneous approximation of
  `p^{iy}`. Replacing `+ 1` by `+ (Real.log (|y| + 2)) ^ 2` restores uniformity in `y ≠ 0`.
-/


@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction

namespace Papers.arxiv_2405_11084

/-- Under `RiemannHypothesis`, the twisted von Mangoldt sum satisfies
`‖∑_{1 ≤ n ≤ u} Λ(n) n^{i y} - u^{1 + i y} / (1 + i y)‖ ≤ C * u^{1/2} (log(u + |y|))^2`
uniformly for `y ≠ 0` and `2 ≤ u`. -/
theorem exists_twisted_vonMangoldt_sum_asymptotic (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ (y u : ℝ), y ≠ 0 → 2 ≤ u →
      ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ ((y : ℂ) * Complex.I)) -
        (u : ℂ) ^ ((1 : ℂ) + (y : ℂ) * Complex.I) / ((1 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C * (u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) := by
  obtain ⟨C_per, hC_per, hper⟩ := exists_perron_twisted_vonMangoldt_error_le
  obtain ⟨C_hor, hC_hor, hhor⟩ := exists_twin_good_height_and_logDeriv_bound
  obtain ⟨C_left, hC_left, hleft⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_neg_half_le
  obtain ⟨C_res0, hC_res0, hres0⟩ := exists_norm_logDeriv_neg_mul_I_le hRH
  obtain ⟨C_zero, hC_zero, hzero⟩ := exists_shifted_zero_sum_le hRH
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_tot : ℝ := 25 * C_per + 150 * C_hor * Real.exp 1 / (2 * π) +
    200 * C_left / (2 * π) + 2 * C_res0 + 50 * C_zero + 1 / (2 * (Real.log 2) ^ 2) + 16
  refine ⟨C_tot, by positivity, fun y u hy hu2 ↦ ?_⟩
  have hlog_uy_ge : Real.log 2 ≤ Real.log (u + |y|) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg y])
  have hlog_uy_pos : 0 < Real.log (u + |y|) := hlog2.trans_le hlog_uy_ge
  have hu_half_ge1 : (1 : ℝ) ≤ u ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  by_cases hu3 : u < 3
  · have hm_eq2 : ⌊u⌋₊ = 2 := by
      rw [Nat.floor_eq_iff (by linarith)]; norm_num; exact ⟨hu2, hu3⟩
    rw [hm_eq2]
    have hsum2 : ∑ n ∈ Finset.Icc 1 2,
        (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ ((y : ℂ) * I) =
        (Real.log 2 : ℂ) * (2 : ℂ) ^ ((y : ℂ) * I) := by
      rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2)]
      simp [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    rw [hsum2]
    have h1 : ‖(Real.log 2 : ℂ) * (2 : ℂ) ^ ((y : ℂ) * I)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog2.le,
        ← Complex.ofReal_ofNat, Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two]
      simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        Real.rpow_zero, mul_one]
      exact (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
    have h2 : ‖(u : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)‖ ≤ 3 := by
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      have hre1 : ((1 : ℂ) + (y : ℂ) * I).re = 1 := by simp
      have hden1 : (1 : ℝ) ≤ ‖(1 : ℂ) + (y : ℂ) * I‖ := by
        have h := Complex.abs_re_le_norm ((1 : ℂ) + (y : ℂ) * I); simpa using h
      rw [hre1, Real.rpow_one]
      exact (div_le_self (by linarith) hden1).trans hu3.le
    have hquarter : (1 / 4 : ℝ) ≤ u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2 := by
      have h2' := half_lt_log_two
      have hsq : (1 / 4 : ℝ) ≤ (Real.log (u + |y|)) ^ 2 := by
        calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.log (u + |y|)) ^ 2 := by gcongr; linarith
      calc (1 / 4 : ℝ) = 1 * (1 / 4 : ℝ) := (one_mul _).symm
        _ ≤ u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2 := by gcongr
    have hR_nn : 0 ≤ u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2 := by positivity
    have htri := norm_sub_le ((Real.log 2 : ℂ) * (2 : ℂ) ^ ((y : ℂ) * I))
      ((u : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I))
    have hC16 : 16 * (u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) ≤
        C_tot * (u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) := by
      have hpos_rest : 0 < 25 * C_per + 150 * C_hor * Real.exp 1 / (2 * π) +
          200 * C_left / (2 * π) + 2 * C_res0 + 50 * C_zero + 1 / (2 * (Real.log 2) ^ 2) := by
        positivity
      exact mul_le_mul_of_nonneg_right (by dsimp [C_tot]; linarith) hR_nn
    linarith
  push Not at hu3
  set m : ℕ := ⌊u⌋₊
  have hm3 : 3 ≤ m := Nat.le_floor hu3
  have hm2 : 2 ≤ m := by omega
  set x : ℝ := (m : ℝ) + 1 / 2
  have hm_ge3 : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hx3 : 3 ≤ x := by dsimp [x]; linarith
  have hx2 : 2 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hm_le_u : (m : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hu_lt_m1 : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
  have hx_le_2u : x ≤ 2 * u := by dsimp [x]; linarith
  set c : ℝ := 1 + 1 / Real.log x
  have hlogx_ge1 : (1 : ℝ) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx_pos]
    linarith [Real.exp_one_lt_d9]
  have hlogx_pos : 0 < Real.log x := by linarith
  have hc_le2 : c ≤ 2 := by
    have h1 : 1 / Real.log x ≤ 1 := div_le_one_of_le₀ hlogx_ge1 hlogx_pos.le
    dsimp [c]; linarith
  set T : ℝ := x + |y| + 12
  obtain ⟨T', hT'lo, hT'hi, hno_zero, hhor_bd⟩ := hhor y T (by dsimp [T]; linarith)
  have hT'_pos : 0 < T' := by linarith [abs_nonneg y]
  have hx_le_T' : x ≤ T' := by linarith [abs_nonneg y]
  have hlog5 : Real.log (T' + |y| + 7) ≤ 5 * Real.log (u + |y|) := by
    have hbase : 2 ≤ u + |y| := by linarith [abs_nonneg y]
    have hsq : 4 ≤ (u + |y|) ^ 2 := by nlinarith
    have hpow4 : 16 * (u + |y|) ≤ (u + |y|) ^ 5 := by
      have : (u + |y|) ^ 5 = ((u + |y|) ^ 2) ^ 2 * (u + |y|) := by ring
      nlinarith
    have hle : T' + |y| + 7 ≤ (u + |y|) ^ 5 := by dsimp [T, x] at hT'hi; linarith [abs_nonneg y]
    calc Real.log (T' + |y| + 7) ≤ Real.log ((u + |y|) ^ 5) := Real.log_le_log (by positivity) hle
      _ = 5 * Real.log (u + |y|) := by rw [Real.log_pow]; ring
  set F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta (s - (y : ℂ) * I) * (x : ℂ) ^ s / s
  have hdiv_res := twisted_contour_shift_identity hx2 (by linarith) hno_zero
  dsimp only at hdiv_res
  set I_bot : ℂ := ∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)
  set I_top : ℂ := ∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + (T' : ℂ) * I)
  set I_left : ℂ := ∫ v in (-T')..T', F (((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I)
  set I_right : ℂ := ∫ v in (-T')..T', F ((c : ℂ) + (v : ℂ) * I)
  set Z_term : ℂ :=
    ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 (T' + |y| + 1)).filter (fun ρ ↦ |ρ.im + y| < T'),
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ + (y : ℂ) * I) / (ρ + (y : ℂ) * I)
  have hxc : x ^ c = x * Real.exp 1 := by
    dsimp [c]; rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos,
      mul_one_div_cancel hlogx_pos.ne']
  have hc_ge1 : 1 ≤ c := by
    have : 0 < 1 / Real.log x := by positivity
    dsimp [c]; linarith
  have hhor_edge : ∀ (s_im : ℝ), |s_im| = T' →
      (∀ σ : ℝ, -1 ≤ σ → σ ≤ 2 →
        ‖logDeriv riemannZeta ((σ : ℂ) + (s_im : ℂ) * I - (y : ℂ) * I)‖ ≤
          C_hor * (Real.log (T + |y| + 7)) ^ 2) →
      ‖∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + (s_im : ℂ) * I)‖ ≤
        75 * C_hor * Real.exp 1 * (u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) := by
    intro s_im hs_im hld
    have hpt : ∀ σ ∈ Set.uIoc (-1 / 2 : ℝ) c,
        ‖F ((σ : ℂ) + (s_im : ℂ) * I)‖ ≤
          C_hor * (Real.log (T + |y| + 7)) ^ 2 * Real.exp 1 := by
      intro σ hσ
      rw [Set.uIoc_of_le (by linarith)] at hσ
      have hldσ := hld σ (by linarith [hσ.1]) (by linarith [hσ.2, hc_le2])
      have hpow : ‖(x : ℂ) ^ ((σ : ℂ) + (s_im : ℂ) * I)‖ ≤ x * Real.exp 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]
        rw [← hxc]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.2
      have hden : T' ≤ ‖(σ : ℂ) + (s_im : ℂ) * I‖ := by
        have h := Complex.abs_im_le_norm ((σ : ℂ) + (s_im : ℂ) * I); simpa [hs_im] using h
      dsimp [F]; rw [norm_div, norm_mul, norm_neg]
      calc ‖logDeriv riemannZeta ((σ : ℂ) + (s_im : ℂ) * I - (y : ℂ) * I)‖ *
            ‖(x : ℂ) ^ ((σ : ℂ) + (s_im : ℂ) * I)‖ / ‖(σ : ℂ) + (s_im : ℂ) * I‖
          ≤ (C_hor * (Real.log (T + |y| + 7)) ^ 2) * (x * Real.exp 1) / T' :=
            div_le_div₀ (by positivity) (mul_le_mul hldσ hpow (norm_nonneg _) (by positivity))
              hT'_pos hden
        _ = (C_hor * (Real.log (T + |y| + 7)) ^ 2 * Real.exp 1) * (x / T') := by ring
        _ ≤ (C_hor * (Real.log (T + |y| + 7)) ^ 2 * Real.exp 1) * 1 := by
            gcongr; exact (div_le_one hT'_pos).mpr hx_le_T'
        _ = C_hor * (Real.log (T + |y| + 7)) ^ 2 * Real.exp 1 := mul_one _
    have hlogT5 : (Real.log (T + |y| + 7)) ^ 2 ≤ 25 * (Real.log (u + |y|)) ^ 2 := by
      have hle : Real.log (T + |y| + 7) ≤ 5 * Real.log (u + |y|) :=
        (Real.log_le_log (by positivity) (by linarith)).trans hlog5
      have hnn : 0 ≤ Real.log (T + |y| + 7) :=
        Real.log_nonneg (by dsimp [T]; linarith [abs_nonneg y])
      calc (Real.log (T + |y| + 7)) ^ 2 ≤ (5 * Real.log (u + |y|)) ^ 2 := by gcongr
        _ = 25 * (Real.log (u + |y|)) ^ 2 := by ring
    have hlen : |c - (-1 / 2 : ℝ)| ≤ 3 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    calc ‖∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + (s_im : ℂ) * I)‖
        ≤ (C_hor * (Real.log (T + |y| + 7)) ^ 2 * Real.exp 1) * |c - (-1 / 2 : ℝ)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ ≤ (C_hor * (25 * (Real.log (u + |y|)) ^ 2) * Real.exp 1) * 3 := by gcongr
      _ = 75 * C_hor * Real.exp 1 * (1 * (Real.log (u + |y|)) ^ 2) := by ring
      _ ≤ 75 * C_hor * Real.exp 1 * (u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) := by gcongr
  have hI_top : ‖I_top‖ ≤ 75 * C_hor * Real.exp 1 *
      (u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) :=
    hhor_edge T' (abs_of_pos hT'_pos) (fun σ h1 h2 ↦ (hhor_bd σ h1 h2).1)
  have hI_bot : ‖I_bot‖ ≤ 75 * C_hor * Real.exp 1 *
      (u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) :=
    hhor_edge (-T') (by rw [abs_neg, abs_of_pos hT'_pos]) (fun σ h1 h2 ↦ by
      have heq : (σ : ℂ) + ((-T' : ℝ) : ℂ) * I - (y : ℂ) * I =
          (σ : ℂ) - (T' : ℂ) * I - (y : ℂ) * I := by push_cast; ring
      rw [heq]; exact (hhor_bd σ h1 h2).2)
  have hI_left : ‖I_left‖ ≤ 200 * C_left * (u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) := by
    have hpt : ∀ v ∈ Set.Ioc (-T') T',
        ‖F (((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤
          (10 * C_left * Real.log (u + |y|)) * (2 / (1 + |v|)) := by
      intro v hv
      have hv_abs : |v| ≤ T' := abs_le.mpr ⟨hv.1.le, hv.2⟩
      have hlog_vy : Real.log (|v - y| + 2) ≤ 5 * Real.log (u + |y|) := by
        have h1 : |v - y| + 2 ≤ T' + |y| + 7 := by
          have : |v - y| ≤ |v| + |y| := by simpa using abs_sub v y
          linarith
        exact (Real.log_le_log (by positivity) h1).trans hlog5
      have hld : ‖logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I - (y : ℂ) * I)‖ ≤
          5 * C_left * Real.log (u + |y|) := by
        have heq : ((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I - (y : ℂ) * I =
            (-1 / 2 : ℂ) + ((v - y : ℝ) : ℂ) * I := by push_cast; ring
        rw [heq]
        calc ‖logDeriv riemannZeta ((-1 / 2 : ℂ) + ((v - y : ℝ) : ℂ) * I)‖
            ≤ C_left * Real.log (|v - y| + 2) := hleft (v - y)
          _ ≤ C_left * (5 * Real.log (u + |y|)) := mul_le_mul_of_nonneg_left hlog_vy hC_left.le
          _ = 5 * C_left * Real.log (u + |y|) := by ring
      have hpow : ‖(x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤ 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have hden : (1 + |v|) / 4 ≤ ‖((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I‖ := by
        have h1 : (1 / 2 : ℝ) ≤ ‖((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I‖ := by
          have h := Complex.abs_re_le_norm (((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I)
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero] at h
          convert h using 2; norm_num
        have h2 : |v| ≤ ‖((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I‖ := by
          have h := Complex.abs_im_le_norm (((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I); simpa using h
        linarith
      dsimp [F]; rw [norm_div, norm_mul, norm_neg]
      calc ‖logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I - (y : ℂ) * I)‖ *
            ‖(x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I)‖ /
            ‖((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I‖
          ≤ (5 * C_left * Real.log (u + |y|)) * 1 / ((1 + |v|) / 4) :=
            div_le_div₀ (by positivity) (mul_le_mul hld hpow (norm_nonneg _) (by positivity))
              (by positivity) hden
        _ = (10 * C_left * Real.log (u + |y|)) * (2 / (1 + |v|)) := by field_simp; ring
    have hint_abs : ∫ v in (-T')..T', (2 : ℝ) / (1 + |v|) = 4 * Real.log (1 + T') := by
      have hcont_inv : Continuous fun v : ℝ ↦ (2 : ℝ) / (1 + |v|) :=
        continuous_const.div (continuous_const.add continuous_abs)
          (fun v ↦ (by positivity : (0 : ℝ) < 1 + |v|).ne')
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_inv.intervalIntegrable (-T') 0) (hcont_inv.intervalIntegrable 0 T')]
      have hpos_int : ∫ v in (0 : ℝ)..T', (2 : ℝ) / (1 + |v|) = 2 * Real.log (1 + T') := by
        have hcongr : ∫ v in (0 : ℝ)..T', (2 : ℝ) / (1 + |v|) =
            ∫ v in (0 : ℝ)..T', (2 : ℝ) * (1 + v)⁻¹ := by
          refine intervalIntegral.integral_congr fun v hv ↦ ?_
          rw [Set.uIcc_of_le hT'_pos.le] at hv
          rw [abs_of_nonneg hv.1, div_eq_mul_inv]
        rw [hcongr, intervalIntegral.integral_const_mul]
        have hftc : ∫ v in (0 : ℝ)..T', (1 + v)⁻¹ = Real.log (1 + T') := by
          have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (a := (0 : ℝ)) (b := T') (f := fun v ↦ Real.log (1 + v)) (f' := fun v ↦ (1 + v)⁻¹)
            (fun v hv ↦ by
              rw [Set.uIcc_of_le hT'_pos.le] at hv
              simpa using ((hasDerivAt_id v).const_add 1).log (by dsimp; linarith [hv.1]))
            (ContinuousOn.intervalIntegrable fun v hv ↦ by
              rw [Set.uIcc_of_le hT'_pos.le] at hv
              exact (continuousAt_const.add continuousAt_id).inv₀
                (by linarith [hv.1] : (1 : ℝ) + v ≠ 0) |>.continuousWithinAt)
          simpa using h
        rw [hftc]
      have hneg_int : ∫ v in (-T')..(0 : ℝ), (2 : ℝ) / (1 + |v|) =
          ∫ v in (0 : ℝ)..T', (2 : ℝ) / (1 + |v|) := by
        have h := intervalIntegral.integral_comp_neg (f := fun v : ℝ ↦ (2 : ℝ) / (1 + |v|))
          (a := 0) (b := T')
        simpa only [neg_zero, abs_neg] using h.symm
      rw [hneg_int, hpos_int]; ring
    have hlog1T : Real.log (1 + T') ≤ 5 * Real.log (u + |y|) :=
      (Real.log_le_log (by positivity) (by linarith [abs_nonneg y])).trans hlog5
    calc ‖I_left‖ ≤ ∫ v in (-T')..T', (10 * C_left * Real.log (u + |y|)) * (2 / (1 + |v|)) :=
          intervalIntegral.norm_integral_le_of_norm_le (by linarith)
            (Filter.Eventually.of_forall hpt)
            ((continuous_const.mul (continuous_const.div (continuous_const.add continuous_abs)
              (fun v ↦ (by positivity : (0 : ℝ) < 1 + |v|).ne'))).intervalIntegrable _ _)
      _ = (10 * C_left * Real.log (u + |y|)) * (4 * Real.log (1 + T')) := by
          rw [intervalIntegral.integral_const_mul, hint_abs]
      _ ≤ (10 * C_left * Real.log (u + |y|)) * (4 * (5 * Real.log (u + |y|))) := by gcongr
      _ = 200 * C_left * (1 * (Real.log (u + |y|)) ^ 2) := by ring
      _ ≤ 200 * C_left * (u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) := by gcongr
  set S_m : ℂ := ∑ n ∈ Finset.Icc 1 m,
    (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ ((y : ℂ) * I)
  have hper_bd : ‖((2 * π : ℝ) : ℂ)⁻¹ * I_right - S_m‖ ≤
      25 * C_per * (u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) := by
    have h := hper y m T' hm2 (by linarith)
    dsimp only at h
    have hint_eq :
        (∫ t in (-T')..T', (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I - (y : ℂ) * I)) *
        TauCeti.perronIntegrand x c t) = I_right := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [F, TauCeti.perronIntegrand_def, mul_div_assoc]
    rw [hint_eq] at h
    have hlogx_le : (Real.log x) ^ 2 ≤ 25 * (Real.log (u + |y|)) ^ 2 := by
      have h1 : Real.log x ≤ 5 * Real.log (u + |y|) :=
        (Real.log_le_log hx_pos (by linarith [abs_nonneg y])).trans hlog5
      calc (Real.log x) ^ 2 ≤ (5 * Real.log (u + |y|)) ^ 2 := by gcongr
        _ = 25 * (Real.log (u + |y|)) ^ 2 := by ring
    calc ‖((2 * π : ℝ) : ℂ)⁻¹ * I_right - S_m‖ ≤ C_per * (x * (Real.log x) ^ 2 / T') := h
      _ = C_per * (Real.log x) ^ 2 * (x / T') := by ring
      _ ≤ C_per * (25 * (Real.log (u + |y|)) ^ 2) * 1 := by
          gcongr; exact (div_le_one hT'_pos).mpr hx_le_T'
      _ = 25 * C_per * (1 * (Real.log (u + |y|)) ^ 2) := by ring
      _ ≤ 25 * C_per * (u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) := by gcongr
  have hres0_bd : ‖logDeriv riemannZeta (-(y : ℂ) * I)‖ ≤
      2 * C_res0 * (u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) := by
    have h1 : Real.log (|y| + 2) ≤ Real.log (u + |y|) :=
      Real.log_le_log (by positivity) (by linarith)
    have h1' : (1 : ℝ) ≤ 2 * Real.log (u + |y|) := by linarith [half_lt_log_two]
    calc ‖logDeriv riemannZeta (-(y : ℂ) * I)‖ ≤ C_res0 * Real.log (|y| + 2) := hres0 y
      _ ≤ C_res0 * (1 * Real.log (u + |y|)) := by gcongr; linarith
      _ ≤ C_res0 * ((2 * Real.log (u + |y|)) * Real.log (u + |y|)) := by gcongr
      _ = 2 * C_res0 * (1 * (Real.log (u + |y|)) ^ 2) := by ring
      _ ≤ 2 * C_res0 * (u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) := by gcongr
  have hzero_bd : ‖Z_term‖ ≤ 50 * C_zero * (u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) := by
    have hyT' : |y| ≤ T' := by linarith
    have hx_half : x ^ (1 / 2 : ℝ) ≤ 2 * u ^ (1 / 2 : ℝ) := by
      calc x ^ (1 / 2 : ℝ) ≤ (2 * u) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hx_pos.le hx_le_2u (by norm_num)
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ 2 * u ^ (1 / 2 : ℝ) := by
            gcongr; exact Real.rpow_le_self_of_one_le one_le_two (by norm_num)
    have hlog3 : (Real.log (T' + |y| + 3)) ^ 2 ≤ 25 * (Real.log (u + |y|)) ^ 2 := by
      have h1 : Real.log (T' + |y| + 3) ≤ 5 * Real.log (u + |y|) :=
        (Real.log_le_log (by positivity) (by linarith)).trans hlog5
      have hnn : 0 ≤ Real.log (T' + |y| + 3) := Real.log_nonneg (by linarith [abs_nonneg y])
      calc (Real.log (T' + |y| + 3)) ^ 2 ≤ (5 * Real.log (u + |y|)) ^ 2 := by gcongr
        _ = 25 * (Real.log (u + |y|)) ^ 2 := by ring
    calc ‖Z_term‖ ≤ C_zero * (x ^ (1 / 2 : ℝ) * (Real.log (T' + |y| + 3)) ^ 2) :=
          hzero x T' y hx2 hy hyT'
      _ ≤ C_zero * ((2 * u ^ (1 / 2 : ℝ)) * (25 * (Real.log (u + |y|)) ^ 2)) := by gcongr
      _ = 50 * C_zero * (u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) := by ring
  have hmain_diff :
      ‖(x : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) -
        (u : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)‖ ≤
      (1 / (2 * (Real.log 2) ^ 2)) * (u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) := by
    set s₁ : ℂ := (1 : ℂ) + (y : ℂ) * I
    have hs₁0 : s₁ ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s₁] at this
    have hftc : (x : ℂ) ^ s₁ / s₁ - (u : ℂ) ^ s₁ / s₁ =
        ∫ t in u..x, (t : ℂ) ^ ((y : ℂ) * I) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := u) (b := x) (f := fun t : ℝ ↦ (t : ℂ) ^ s₁ / s₁)
        (f' := fun t : ℝ ↦ (t : ℂ) ^ ((y : ℂ) * I))
        (fun t ht ↦ by
          have ht_pos : 0 < t := lt_of_lt_of_le (lt_min (by linarith) hx_pos) ht.1
          have hd : HasDerivAt (fun w : ℝ ↦ (w : ℂ) ^ s₁) (s₁ * (t : ℂ) ^ (s₁ - 1) * 1) t :=
            ((hasDerivAt_id (t : ℂ)).cpow_const (c := s₁) (Or.inl (by simp [ht_pos]))).comp_ofReal
          have hd' := hd.div_const s₁
          have hs₁_sub : s₁ - 1 = (y : ℂ) * I := by simp [s₁]
          rwa [mul_one, mul_div_cancel_left₀ _ hs₁0, hs₁_sub] at hd')
        (ContinuousOn.intervalIntegrable fun t ht ↦ by
          have ht_pos : 0 < t := lt_of_lt_of_le (lt_min (by linarith) hx_pos) ht.1
          exact ((hasDerivAt_id (t : ℂ)).cpow_const (c := (y : ℂ) * I)
            (Or.inl (by simp [ht_pos]))).comp_ofReal.continuousAt.continuousWithinAt)
      exact h.symm
    rw [hftc]
    have hpt : ∀ t ∈ Set.uIoc u x, ‖(t : ℂ) ^ ((y : ℂ) * I)‖ ≤ 1 := by
      intro t ht
      have ht_gt : min u x < t := (Set.mem_uIoc.mp ht).elim
        (fun h ↦ lt_of_le_of_lt (min_le_left _ _) h.1)
        (fun h ↦ lt_of_le_of_lt (min_le_right _ _) h.1)
      have ht_pos : 0 < t := lt_trans (lt_min (by linarith) hx_pos) ht_gt
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]; simp
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [one_mul] at hnorm
    have hxu_abs : |x - u| ≤ 1 / 2 := by rw [abs_le]; constructor <;> (dsimp [x]; linarith)
    have h1 : (1 / 2 : ℝ) ≤ (1 / (2 * (Real.log 2) ^ 2)) * (Real.log (u + |y|)) ^ 2 := by
      have hsq : (Real.log 2) ^ 2 ≤ (Real.log (u + |y|)) ^ 2 := by gcongr
      calc (1 / 2 : ℝ) = (1 / (2 * (Real.log 2) ^ 2)) * (Real.log 2) ^ 2 := by
            field_simp [hlog2.ne']
        _ ≤ (1 / (2 * (Real.log 2) ^ 2)) * (Real.log (u + |y|)) ^ 2 := by gcongr
    calc ‖∫ t in u..x, (t : ℂ) ^ ((y : ℂ) * I)‖ ≤ |x - u| := hnorm
      _ ≤ 1 / 2 := hxu_abs
      _ ≤ (1 / (2 * (Real.log 2) ^ 2)) * (1 * (Real.log (u + |y|)) ^ 2) := by linarith
      _ ≤ (1 / (2 * (Real.log 2) ^ 2)) * (u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) := by
          gcongr
  have hnorm_2piI : ‖(2 * (π : ℂ) * I)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hid : S_m - (u : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) =
      -(((2 * π : ℝ) : ℂ)⁻¹ * I_right - S_m) + (-logDeriv riemannZeta (-(y : ℂ) * I)) +
      (-Z_term) + (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left) +
      ((x : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) -
        (u : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) := by
    linear_combination hdiv_res
  change ‖S_m - (u : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)‖ ≤ _
  rw [hid]
  have hedges : ‖I_top - I_bot + I * I_left‖ ≤ ‖I_top‖ + ‖I_bot‖ + ‖I_left‖ := by
    calc ‖I_top - I_bot + I * I_left‖ ≤ ‖I_top - I_bot‖ + ‖I * I_left‖ := norm_add_le _ _
      _ ≤ (‖I_top‖ + ‖I_bot‖) + ‖I_left‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]; gcongr; exact norm_sub_le _ _
  have htri :
      ‖-(((2 * π : ℝ) : ℂ)⁻¹ * I_right - S_m) + (-logDeriv riemannZeta (-(y : ℂ) * I)) +
        (-Z_term) + (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left) +
        ((x : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) -
          (u : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I))‖ ≤
      ‖((2 * π : ℝ) : ℂ)⁻¹ * I_right - S_m‖ + ‖logDeriv riemannZeta (-(y : ℂ) * I)‖ +
        ‖Z_term‖ + (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖ + ‖I_left‖) +
        ‖(x : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) -
          (u : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)‖ := by
    have t1 := norm_add_le
      (-(((2 * π : ℝ) : ℂ)⁻¹ * I_right - S_m) + (-logDeriv riemannZeta (-(y : ℂ) * I)) +
        (-Z_term) + (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left))
      ((x : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) -
        (u : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I))
    have t2 := norm_add_le
      (-(((2 * π : ℝ) : ℂ)⁻¹ * I_right - S_m) + (-logDeriv riemannZeta (-(y : ℂ) * I)) +
        (-Z_term))
      ((2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left))
    have t3 := norm_add_le
      (-(((2 * π : ℝ) : ℂ)⁻¹ * I_right - S_m) + (-logDeriv riemannZeta (-(y : ℂ) * I)))
      (-Z_term)
    have t4 := norm_add_le
      (-(((2 * π : ℝ) : ℂ)⁻¹ * I_right - S_m))
      (-logDeriv riemannZeta (-(y : ℂ) * I))
    rw [norm_mul, hnorm_2piI] at t2
    rw [norm_neg] at t3
    rw [norm_neg, norm_neg] at t4
    have h2pi_nn : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
    have hmul_edges : (2 * π)⁻¹ * ‖I_top - I_bot + I * I_left‖ ≤
        (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖ + ‖I_left‖) :=
      mul_le_mul_of_nonneg_left hedges h2pi_nn
    linarith
  set R : ℝ := u ^ (1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2
  have hR_nn : 0 ≤ R := by positivity
  have hedge_R : (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖ + ‖I_left‖) ≤
      (150 * C_hor * Real.exp 1 / (2 * π) + 200 * C_left / (2 * π)) * R := by
    have hsum : ‖I_top‖ + ‖I_bot‖ + ‖I_left‖ ≤
        (150 * C_hor * Real.exp 1 + 200 * C_left) * R := by linarith
    calc (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖ + ‖I_left‖)
        ≤ (2 * π)⁻¹ * ((150 * C_hor * Real.exp 1 + 200 * C_left) * R) := by gcongr
      _ = (150 * C_hor * Real.exp 1 / (2 * π) + 200 * C_left / (2 * π)) * R := by ring
  have hsum_R : 25 * C_per * R + 2 * C_res0 * R + 50 * C_zero * R +
      (150 * C_hor * Real.exp 1 / (2 * π) + 200 * C_left / (2 * π)) * R +
      (1 / (2 * (Real.log 2) ^ 2)) * R ≤ C_tot * R := by
    have heq : C_tot * R = 25 * C_per * R + 2 * C_res0 * R + 50 * C_zero * R +
        (150 * C_hor * Real.exp 1 / (2 * π) + 200 * C_left / (2 * π)) * R +
        (1 / (2 * (Real.log 2) ^ 2)) * R + 16 * R := by dsimp [C_tot]; ring
    linarith
  linarith

/-! ### Section 2: Abel summation by parts (`\eqref{eq:GGLps}`) -/

private lemma abel_sum_Icc_two (S : ℕ → ℂ) (hS0 : S 0 = 0) (hS1 : S 1 = 0) {m : ℕ} (hm : 2 ≤ m) :
    ∑ n ∈ Finset.Icc 1 m, (S n - S (n - 1)) / (n : ℂ) =
      S m / (m : ℂ) +
        ∑ k ∈ Finset.Icc 2 (m - 1),
          S k * ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), hS0, hS1]
  | succ m hm ih =>
    have hsplit1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : m ∉ Finset.Icc 2 (m - 1) := by simp; omega
    rw [hsplit1, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel, hsplit2,
      Finset.sum_insert hnot2]
    ring

private lemma norm_twisted_main_abel_sum_le {y : ℝ} (hy : y ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    ‖((m : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) / (m : ℂ) +
      ∑ k ∈ Finset.Icc 2 (m - 1),
        ((k : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) *
          ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ))‖ ≤
      3 * |y|⁻¹ + 2 := by
  set s₁ : ℂ := (1 : ℂ) + (y : ℂ) * I
  have hy_pos : 0 < |y| := abs_pos.mpr hy
  have hs₁_ge_y : |y| ≤ ‖s₁‖ := by
    have h := Complex.abs_im_le_norm s₁; simpa [s₁] using h
  have hs₁_ge1 : (1 : ℝ) ≤ ‖s₁‖ := by
    have h := Complex.abs_re_le_norm s₁; simpa [s₁] using h
  have hs₁_ne : s₁ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hinv_s₁_y : ‖s₁⁻¹‖ ≤ |y|⁻¹ := by rw [norm_inv]; exact inv_anti₀ hy_pos hs₁_ge_y
  have hinv_s₁_1 : ‖s₁⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hs₁_ge1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htop_eq : ((m : ℂ) ^ s₁ / s₁) / (m : ℂ) = s₁⁻¹ * (m : ℂ) ^ ((y : ℂ) * I) := by
    have hpow : (m : ℂ) ^ s₁ = (m : ℂ) * (m : ℂ) ^ ((y : ℂ) * I) := by
      have h := Complex.cpow_add (1 : ℂ) ((y : ℂ) * I) hm_ne
      have hs₁_eq : s₁ = 1 + (y : ℂ) * I := rfl
      rw [hs₁_eq, h, Complex.cpow_one]
    rw [hpow]; field_simp [hs₁_ne, hm_ne]
  have htop_bd : ‖((m : ℂ) ^ s₁ / s₁) / (m : ℂ)‖ ≤ |y|⁻¹ := by
    rw [htop_eq, norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]
    simpa using hinv_s₁_y
  have hterm_eq : ∀ k ∈ Finset.Icc 2 (m - 1),
      ((k : ℂ) ^ s₁ / s₁) * ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ)) =
        s₁⁻¹ * ((k : ℂ) ^ ((y : ℂ) * I) / ((k : ℂ) + 1)) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1_ne : (k : ℂ) + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpow : (k : ℂ) ^ s₁ = (k : ℂ) * (k : ℂ) ^ ((y : ℂ) * I) := by
      have h := Complex.cpow_add (1 : ℂ) ((y : ℂ) * I) hk_ne
      have hs₁_eq : s₁ = 1 + (y : ℂ) * I := rfl
      rw [hs₁_eq, h, Complex.cpow_one]
    rw [hpow]; push_cast; field_simp [hs₁_ne, hk_ne, hk1_ne]; ring
  have hsum_eq : ∑ k ∈ Finset.Icc 2 (m - 1),
      ((k : ℂ) ^ s₁ / s₁) * ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ)) =
      s₁⁻¹ * ∑ k ∈ Finset.Icc 2 (m - 1), (k : ℂ) ^ ((y : ℂ) * I) / ((k : ℂ) + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl hterm_eq
  let J₁ : ℕ → ℂ := fun k ↦ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t : ℂ) ^ ((y : ℂ) * I - 1)
  let J₂ : ℕ → ℂ := fun k ↦
    ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
      ((t : ℂ) ^ ((y : ℂ) * I) - (k : ℂ) ^ ((y : ℂ) * I)) * (t : ℂ)⁻¹
  let J₃ : ℕ → ℂ := fun k ↦
    (k : ℂ) ^ ((y : ℂ) * I) *
      ((∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t : ℂ)⁻¹) - ((k : ℂ) + 1)⁻¹)
  have hdecomp : ∀ k ∈ Finset.Icc 2 (m - 1),
      (k : ℂ) ^ ((y : ℂ) * I) / ((k : ℂ) + 1) = J₁ k - J₂ k - J₃ k := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hcont1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ ((y : ℂ) * I - 1))
        (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      intro t ht; rw [Set.uIcc_of_le (by push_cast; linarith)] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
      exact ((hasDerivAt_id (t : ℂ)).cpow_const
        (Or.inl (by simp [ht_pos]))).comp_ofReal.continuousAt.continuousWithinAt
    have hcont2 : ContinuousOn
        (fun t : ℝ ↦ ((t : ℂ) ^ ((y : ℂ) * I) - (k : ℂ) ^ ((y : ℂ) * I)) * (t : ℂ)⁻¹)
        (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      intro t ht; rw [Set.uIcc_of_le (by push_cast; linarith)] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
      have hc1 : ContinuousAt (fun u : ℝ ↦ (u : ℂ) ^ ((y : ℂ) * I)) t :=
        ((hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simp [ht_pos]))).comp_ofReal.continuousAt
      exact ((hc1.sub continuousAt_const).mul
        (Complex.continuous_ofReal.continuousAt.inv₀
          (ofReal_ne_zero.mpr ht_pos.ne'))).continuousWithinAt
    have hsub_int : J₁ k - J₂ k =
        (k : ℂ) ^ ((y : ℂ) * I) * ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t : ℂ)⁻¹ := by
      dsimp [J₁, J₂]
      rw [← intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by push_cast; linarith)] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
      have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht_pos.ne'
      have hpow : (t : ℂ) ^ ((y : ℂ) * I - 1) = (t : ℂ) ^ ((y : ℂ) * I) * (t : ℂ)⁻¹ := by
        rw [sub_eq_add_neg, Complex.cpow_add _ _ ht_ne, Complex.cpow_neg, Complex.cpow_one]
      rw [hpow]; ring
    dsimp [J₃]; rw [hsub_int]; ring
  have hJ1_sum : ‖s₁⁻¹ * ∑ k ∈ Finset.Icc 2 (m - 1), J₁ k‖ ≤ 2 * |y|⁻¹ := by
    have hftc : ∀ k ∈ Finset.Icc 2 (m - 1),
        J₁ k = (((k + 1 : ℕ) : ℂ) ^ ((y : ℂ) * I) - (k : ℂ) ^ ((y : ℂ) * I)) / ((y : ℂ) * I) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hyI_ne : (y : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hy) Complex.I_ne_zero
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ))
        (f := fun t : ℝ ↦ (t : ℂ) ^ ((y : ℂ) * I) / ((y : ℂ) * I))
        (f' := fun t : ℝ ↦ (t : ℂ) ^ ((y : ℂ) * I - 1))
        (fun t ht ↦ by
          rw [Set.uIcc_of_le (by push_cast; linarith)] at ht
          have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
          have hd := ((hasDerivAt_id (t : ℂ)).cpow_const (c := (y : ℂ) * I)
            (Or.inl (by simp [ht_pos]))).comp_ofReal.div_const ((y : ℂ) * I)
          rwa [mul_one, mul_div_cancel_left₀ _ hyI_ne] at hd)
        (ContinuousOn.intervalIntegrable fun t ht ↦ by
          rw [Set.uIcc_of_le (by push_cast; linarith)] at ht
          have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
          exact ((hasDerivAt_id (t : ℂ)).cpow_const (c := (y : ℂ) * I - 1)
            (Or.inl (by simp [ht_pos]))).comp_ofReal.continuousAt.continuousWithinAt)
      dsimp [J₁]; rw [h, sub_div]; push_cast; rfl
    rcases eq_or_ne m 2 with rfl | hm3
    · simp
    · have hm3' : 3 ≤ m := by omega
      have htel : ∑ k ∈ Finset.Icc 2 (m - 1), J₁ k =
          ((m : ℂ) ^ ((y : ℂ) * I) - (2 : ℂ) ^ ((y : ℂ) * I)) / ((y : ℂ) * I) := by
        rw [Finset.sum_congr rfl hftc, ← Finset.sum_div]
        congr 1
        have h := Finset.sum_Ico_sub (fun k : ℕ ↦ (k : ℂ) ^ ((y : ℂ) * I)) (by omega : 2 ≤ m)
        have hIcc : Finset.Ico 2 m = Finset.Icc 2 (m - 1) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hIcc] at h; simpa using h
      rw [htel, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]
      have hnum : ‖(m : ℂ) ^ ((y : ℂ) * I) - (2 : ℂ) ^ ((y : ℂ) * I)‖ ≤ 2 := by
        have h1 : ‖(m : ℂ) ^ ((y : ℂ) * I)‖ = 1 := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]; simp
        have h2 : ‖(2 : ℂ) ^ ((y : ℂ) * I)‖ = 1 := by
          rw [← Complex.ofReal_ofNat, Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two]; simp
        linarith [norm_sub_le ((m : ℂ) ^ ((y : ℂ) * I)) ((2 : ℂ) ^ ((y : ℂ) * I))]
      calc ‖s₁⁻¹‖ * (‖(m : ℂ) ^ ((y : ℂ) * I) - (2 : ℂ) ^ ((y : ℂ) * I)‖ / |y|)
          ≤ 1 * (2 / |y|) := mul_le_mul hinv_s₁_1
            (div_le_div_of_nonneg_right hnum hy_pos.le) (by positivity) zero_le_one
        _ = 2 * |y|⁻¹ := by ring
  have hJ2_bd : ∀ k ∈ Finset.Icc 2 (m - 1),
      ‖s₁⁻¹ * J₂ k‖ ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    have hpt : ∀ t ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        ‖((t : ℂ) ^ ((y : ℂ) * I) - (k : ℂ) ^ ((y : ℂ) * I)) * (t : ℂ)⁻¹‖ ≤
          |y| / (k : ℝ) ^ 2 := by
      intro t ht
      rw [Set.uIoc_of_le (by push_cast; linarith)] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1.le
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u : ℝ ↦ (u : ℂ) ^ ((y : ℂ) * I))
        (f' := fun u : ℝ ↦ ((y : ℂ) * I) * (u : ℂ) ^ ((y : ℂ) * I - 1))
        (C := |y| / (k : ℝ))
        (fun u hu ↦ by
          rw [Set.mem_Icc] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hu.1
          simpa using (((hasDerivAt_id (u : ℂ)).cpow_const (c := (y : ℂ) * I)
            (Or.inl (by simp [hu_pos]))).comp_ofReal).hasDerivWithinAt)
        (fun u hu ↦ by
          rw [Set.mem_Icc] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hu.1
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
            Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
          simp only [sub_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, one_re, zero_sub]
          rw [Real.rpow_neg_one, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left hy_pos.le hk_pos hu.1)
        (convex_Icc (k : ℝ) t) (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at hmv
      have htk : t - (k : ℝ) ≤ 1 := by push_cast at ht; linarith [ht.2]
      have hdiff : ‖(t : ℂ) ^ ((y : ℂ) * I) - (k : ℂ) ^ ((y : ℂ) * I)‖ ≤ |y| / (k : ℝ) :=
        hmv.trans (by
          calc (|y| / (k : ℝ)) * (t - (k : ℝ)) ≤ (|y| / (k : ℝ)) * 1 := by gcongr
            _ = |y| / (k : ℝ) := mul_one _)
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
      calc ‖(t : ℂ) ^ ((y : ℂ) * I) - (k : ℂ) ^ ((y : ℂ) * I)‖ * t⁻¹
          ≤ (|y| / (k : ℝ)) * (k : ℝ)⁻¹ :=
            mul_le_mul hdiff (inv_anti₀ hk_pos ht.1.le) (inv_nonneg.mpr ht_pos.le) (by positivity)
        _ = |y| / (k : ℝ) ^ 2 := by ring
    have hJ2_norm : ‖J₂ k‖ ≤ |y| / (k : ℝ) ^ 2 := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      have hlen : |((k + 1 : ℕ) : ℝ) - (k : ℝ)| = 1 := by push_cast; simp
      rwa [hlen, mul_one] at h
    have hsq_le : 1 / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
      have h1 : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
        field_simp [hk_pos.ne', hk1_pos.ne']; ring
      rw [h1]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    rw [norm_mul]
    calc ‖s₁⁻¹‖ * ‖J₂ k‖ ≤ |y|⁻¹ * (|y| / (k : ℝ) ^ 2) :=
          mul_le_mul hinv_s₁_y hJ2_norm (norm_nonneg _) (by positivity)
      _ = 1 / (k : ℝ) ^ 2 := by field_simp [hy_pos.ne']
      _ ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := hsq_le
  have hJ3_bd : ∀ k ∈ Finset.Icc 2 (m - 1),
      ‖s₁⁻¹ * J₃ k‖ ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    have hk_succ_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hint_inv : (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t : ℂ)⁻¹) =
        ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) : ℝ) : ℂ) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ))
        (f := fun t : ℝ ↦ ((Real.log t : ℝ) : ℂ)) (f' := fun t : ℝ ↦ (t : ℂ)⁻¹)
        (fun t ht ↦ by
          rw [Set.uIcc_of_le (by push_cast; linarith)] at ht
          have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
          simpa using (Real.hasDerivAt_log ht_pos.ne').ofReal_comp)
        (ContinuousOn.intervalIntegrable fun t ht ↦ by
          rw [Set.uIcc_of_le (by push_cast; linarith)] at ht
          have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
          exact (Complex.continuous_ofReal.continuousAt.inv₀
            (ofReal_ne_zero.mpr ht_pos.ne')).continuousWithinAt)
      simpa only [Complex.ofReal_sub] using h
    have hlog_diff : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) - 1 / ((k : ℝ) + 1) ∧
        Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) - 1 / ((k : ℝ) + 1) ≤
          1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
      rw [← Real.log_div hk_succ_pos.ne' hk_pos.ne']
      have hlo := Real.one_sub_inv_le_log_of_pos (div_pos hk_succ_pos hk_pos)
      rw [inv_div] at hlo
      have hhi := Real.log_le_sub_one_of_pos (div_pos hk_succ_pos hk_pos)
      have heq1 : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k : ℝ) + 1) := by
        push_cast; field_simp; ring
      have heq2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 - 1 / ((k : ℝ) + 1) =
          1 / ((k : ℝ) * ((k : ℝ) + 1)) := by push_cast; field_simp; ring
      have hle : 1 / ((k : ℝ) * ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
        have h1 : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
          field_simp [hk_pos.ne', hk1_pos.ne']; ring
        rw [h1]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      constructor <;> linarith
    have hJ3_eq : J₃ k = (k : ℂ) ^ ((y : ℂ) * I) *
        ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) - 1 / ((k : ℝ) + 1) : ℝ) : ℂ) := by
      dsimp [J₃]; rw [hint_inv]; push_cast; ring
    rw [norm_mul, hJ3_eq, norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hk_pos, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hlog_diff.1]
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      Real.rpow_zero, one_mul]
    calc ‖s₁⁻¹‖ * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) - 1 / ((k : ℝ) + 1))
        ≤ 1 * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
          mul_le_mul hinv_s₁_1 hlog_diff.2 hlog_diff.1 zero_le_one
      _ = 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := one_mul _
  have htel_inv : ∑ k ∈ Finset.Icc 2 (m - 1), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤ 1 := by
    have hind : ∀ n : ℕ, 2 ≤ n →
        ∑ k ∈ Finset.Icc 2 (n - 1), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤
          1 - 1 / ((n : ℝ) - 1) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have hsp : Finset.Icc 2 n = insert n (Finset.Icc 2 (n - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : n ∉ Finset.Icc 2 (n - 1) := by simp; omega
        rw [Nat.add_sub_cancel, hsp, Finset.sum_insert hnot]
        push_cast; simp only [add_sub_cancel_right]; linarith
    have h1 := hind m hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hinv_nn : 0 ≤ 1 / ((m : ℝ) - 1) := by positivity
    linarith
  have hsplit_sum :
      s₁⁻¹ * ∑ k ∈ Finset.Icc 2 (m - 1), (k : ℂ) ^ ((y : ℂ) * I) / ((k : ℂ) + 1) =
      (s₁⁻¹ * ∑ k ∈ Finset.Icc 2 (m - 1), J₁ k) -
      (∑ k ∈ Finset.Icc 2 (m - 1), s₁⁻¹ * J₂ k) -
      (∑ k ∈ Finset.Icc 2 (m - 1), s₁⁻¹ * J₃ k) := by
    rw [Finset.sum_congr rfl hdecomp, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Finset.sum_sub_distrib]; ring
  rw [hsum_eq, hsplit_sum]
  have htri1 := norm_add_le (((m : ℂ) ^ s₁ / s₁) / (m : ℂ))
    ((s₁⁻¹ * ∑ k ∈ Finset.Icc 2 (m - 1), J₁ k) -
     (∑ k ∈ Finset.Icc 2 (m - 1), s₁⁻¹ * J₂ k) -
     (∑ k ∈ Finset.Icc 2 (m - 1), s₁⁻¹ * J₃ k))
  have htri2 := norm_sub_le ((s₁⁻¹ * ∑ k ∈ Finset.Icc 2 (m - 1), J₁ k) -
    (∑ k ∈ Finset.Icc 2 (m - 1), s₁⁻¹ * J₂ k)) (∑ k ∈ Finset.Icc 2 (m - 1), s₁⁻¹ * J₃ k)
  have htri3 := norm_sub_le (s₁⁻¹ * ∑ k ∈ Finset.Icc 2 (m - 1), J₁ k)
    (∑ k ∈ Finset.Icc 2 (m - 1), s₁⁻¹ * J₂ k)
  have hJ2_sum : ‖∑ k ∈ Finset.Icc 2 (m - 1), s₁⁻¹ * J₂ k‖ ≤ 1 :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum hJ2_bd).trans htel_inv)
  have hJ3_sum : ‖∑ k ∈ Finset.Icc 2 (m - 1), s₁⁻¹ * J₃ k‖ ≤ 1 :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum hJ3_bd).trans htel_inv)
  linarith

/-- Under `RiemannHypothesis`, the reciprocal twisted von Mangoldt sum satisfies
`‖∑_{1 ≤ n ≤ u} Λ(n) n^{i y} / n‖ ≤ C * (|y|⁻¹ + u^{-1/2} (log(u + |y|))^2 + (log(|y| + 2))^2)`
uniformly for `y ≠ 0` and `2 ≤ u` (`arXiv:2405.11084v2`, `\eqref{eq:GGLps}`, amended). -/
theorem exists_twisted_vonMangoldt_div_sum_bound (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ (y u : ℝ), y ≠ 0 → 2 ≤ u →
      ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) *
            (n : ℂ) ^ ((y : ℂ) * Complex.I) / (n : ℂ)‖ ≤
        C * (|y|⁻¹ + u ^ (-1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2 +
          (Real.log (|y| + 2)) ^ 2) := by
  obtain ⟨C₁, hC₁, hasymp⟩ := exists_twisted_vonMangoldt_sum_asymptotic hRH
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨3 + 2 / (Real.log 2) ^ 2 + 2 * C₁ + 2052 * C₁, by positivity, fun y u hy hu2 ↦ ?_⟩
  set m : ℕ := ⌊u⌋₊
  have hm2 : 2 ≤ m := Nat.le_floor hu2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_le_u : (m : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hu_le_2m : u ≤ 2 * (m : ℝ) := by
    have : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  let S : ℕ → ℂ := fun k ↦ ∑ n ∈ Finset.Icc 1 k,
    (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ ((y : ℂ) * I)
  let M : ℕ → ℂ := fun k ↦
    (k : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)
  let E : ℕ → ℂ := fun k ↦ S k - M k
  have hS0 : S 0 = 0 := by simp [S]
  have hS1 : S 1 = 0 := by simp [S, ArithmeticFunction.vonMangoldt_apply_one]
  have hterm : ∀ n ∈ Finset.Icc 1 m,
      (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ ((y : ℂ) * I) / (n : ℂ) =
        (S n - S (n - 1)) / (n : ℂ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    congr 1
    have hsp : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
    dsimp [S]; rw [hsp, Finset.sum_insert hnot]; ring
  rw [Finset.sum_congr rfl hterm, abel_sum_Icc_two S hS0 hS1 hm2]
  have hsplit : S m / (m : ℂ) +
      ∑ k ∈ Finset.Icc 2 (m - 1),
        S k * ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ)) =
      (M m / (m : ℂ) + ∑ k ∈ Finset.Icc 2 (m - 1),
        M k * ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ))) +
      E m / (m : ℂ) +
      ∑ k ∈ Finset.Icc 2 (m - 1),
        E k * ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ)) := by
    simp only [E, Finset.sum_sub_distrib, sub_mul, sub_div]; ring
  rw [hsplit]
  have hM_bd := norm_twisted_main_abel_sum_le hy hm2
  have hEm_bd : ‖E m / (m : ℂ)‖ ≤
      2 * C₁ * (u ^ (-1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) := by
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have h1 := hasymp y (m : ℝ) hy hm_ge2
    rw [Nat.floor_natCast] at h1
    rw [norm_div, Complex.norm_natCast]
    have hlog_le : Real.log ((m : ℝ) + |y|) ≤ Real.log (u + |y|) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog_nn : 0 ≤ Real.log ((m : ℝ) + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
    have hrpow_div : (m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) = (m : ℝ) ^ (-1 / 2 : ℝ) := by
      have : (m : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) ^ (1 + (-1 / 2 : ℝ)) := by norm_num
      rw [this, Real.rpow_add hm_pos, Real.rpow_one]; field_simp [hm_pos.ne']
    have hrpow_u : (m : ℝ) ^ (-1 / 2 : ℝ) ≤ 2 * u ^ (-1 / 2 : ℝ) := by
      calc (m : ℝ) ^ (-1 / 2 : ℝ) ≤ (u / 2) ^ (-1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
        _ = u ^ (-1 / 2 : ℝ) / (2 : ℝ) ^ (-1 / 2 : ℝ) :=
            Real.div_rpow (by linarith) (by norm_num) (-1 / 2 : ℝ)
        _ ≤ 2 * u ^ (-1 / 2 : ℝ) := by
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
            rw [div_le_iff₀ h2pos]
            have hge1 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (-1 / 2 : ℝ) := by
              have h := Real.rpow_add zero_lt_two 1 (-1 / 2 : ℝ)
              have hhalf : (1 : ℝ) + (-1 / 2 : ℝ) = (1 / 2 : ℝ) := by norm_num
              rw [hhalf, Real.rpow_one] at h
              rw [← h]; exact Real.one_le_rpow one_le_two (by norm_num)
            calc u ^ (-1 / 2 : ℝ) = 1 * u ^ (-1 / 2 : ℝ) := (one_mul _).symm
              _ ≤ (2 * (2 : ℝ) ^ (-1 / 2 : ℝ)) * u ^ (-1 / 2 : ℝ) :=
                  mul_le_mul_of_nonneg_right hge1 (Real.rpow_nonneg (x := u) (by linarith) _)
              _ = 2 * u ^ (-1 / 2 : ℝ) * (2 : ℝ) ^ (-1 / 2 : ℝ) := by ring
    calc ‖E m‖ / (m : ℝ)
        ≤ C₁ * ((m : ℝ) ^ (1 / 2 : ℝ) * (Real.log ((m : ℝ) + |y|)) ^ 2) / (m : ℝ) :=
          div_le_div_of_nonneg_right h1 hm_pos.le
      _ = C₁ * ((m : ℝ) ^ (-1 / 2 : ℝ) * (Real.log ((m : ℝ) + |y|)) ^ 2) := by
          rw [← hrpow_div]; ring
      _ ≤ C₁ * ((2 * u ^ (-1 / 2 : ℝ)) * (Real.log (u + |y|)) ^ 2) := by gcongr
      _ = 2 * C₁ * (u ^ (-1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) := by ring
  have hEk_bd : ∀ k ∈ Finset.Icc 2 (m - 1),
      ‖E k * ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ))‖ ≤
        2 * C₁ * ((k : ℝ) ^ (-3 / 2 : ℝ) * (Real.log (k : ℝ)) ^ 2) +
        2 * C₁ * (Real.log (|y| + 2)) ^ 2 * (k : ℝ) ^ (-3 / 2 : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h1 := hasymp y (k : ℝ) hy hk_ge2
    rw [Nat.floor_natCast] at h1
    have hdiff_norm : ‖(1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ)‖ ≤ 1 / (k : ℝ) ^ 2 := by
      have hsub : (1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ) =
          ((1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
        push_cast
        rw [div_sub_div _ _ (by exact_mod_cast hk_pos.ne') (by exact_mod_cast hk1_pos.ne')]
        ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith)
    have hlog_prod : (Real.log ((k : ℝ) + |y|)) ^ 2 ≤
        2 * (Real.log (k : ℝ)) ^ 2 + 2 * (Real.log (|y| + 2)) ^ 2 := by
      have hle : (k : ℝ) + |y| ≤ (k : ℝ) * (|y| + 2) := by nlinarith [abs_nonneg y]
      have hl : Real.log ((k : ℝ) + |y|) ≤ Real.log (k : ℝ) + Real.log (|y| + 2) :=
        (Real.log_le_log (by positivity) hle).trans_eq
          (Real.log_mul hk_pos.ne' (by positivity))
      have hnn : 0 ≤ Real.log ((k : ℝ) + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
      calc (Real.log ((k : ℝ) + |y|)) ^ 2
          ≤ (Real.log (k : ℝ) + Real.log (|y| + 2)) ^ 2 := by gcongr
        _ ≤ 2 * (Real.log (k : ℝ)) ^ 2 + 2 * (Real.log (|y| + 2)) ^ 2 := by
            linarith [sq_nonneg (Real.log (k : ℝ) - Real.log (|y| + 2))]
    have hrpow_32 : (k : ℝ) ^ (1 / 2 : ℝ) / (k : ℝ) ^ 2 = (k : ℝ) ^ (-3 / 2 : ℝ) := by
      have h1' : (k : ℝ) ^ (2 : ℝ) = (k : ℝ) ^ (2 : ℕ) := Real.rpow_natCast (k : ℝ) 2
      rw [← h1', ← Real.rpow_sub hk_pos]; norm_num
    rw [norm_mul]
    calc ‖E k‖ * ‖(1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ)‖
        ≤ (C₁ * ((k : ℝ) ^ (1 / 2 : ℝ) * (Real.log ((k : ℝ) + |y|)) ^ 2)) * (1 / (k : ℝ) ^ 2) :=
          mul_le_mul h1 hdiff_norm (norm_nonneg _) (by positivity)
      _ = C₁ * ((k : ℝ) ^ (-3 / 2 : ℝ) * (Real.log ((k : ℝ) + |y|)) ^ 2) := by
          rw [← hrpow_32]; ring
      _ ≤ C₁ * ((k : ℝ) ^ (-3 / 2 : ℝ) *
            (2 * (Real.log (k : ℝ)) ^ 2 + 2 * (Real.log (|y| + 2)) ^ 2)) := by gcongr
      _ = 2 * C₁ * ((k : ℝ) ^ (-3 / 2 : ℝ) * (Real.log (k : ℝ)) ^ 2) +
            2 * C₁ * (Real.log (|y| + 2)) ^ 2 * (k : ℝ) ^ (-3 / 2 : ℝ) := by ring
  have htel_rpow : ∀ (α : ℝ), 0 < α →
      ∑ k ∈ Finset.Icc 2 (m - 1), (k : ℝ) ^ (-1 - α) ≤ 1 / α := by
    intro α hα
    have hstep : ∀ k ∈ Finset.Icc 2 (m - 1),
        (k : ℝ) ^ (-1 - α) ≤ (1 / α) * (((k : ℝ) - 1) ^ (-α) - (k : ℝ) ^ (-α)) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
        (f := fun t : ℝ ↦ t ^ (-α)) (f' := fun t : ℝ ↦ (-α) * t ^ (-α - 1))
        (by linarith : (k : ℝ) - 1 < (k : ℝ))
        (ContinuousOn.rpow_const (fun t ht ↦ continuousAt_id.continuousWithinAt)
          (fun t ht ↦ Or.inl (by linarith [ht.1])))
        (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1])))
      rw [show (k : ℝ) - ((k : ℝ) - 1) = 1 by ring, div_one] at hslope
      have hc_pos : 0 < c := by linarith [hc.1]
      have hrpow_le : (k : ℝ) ^ (-1 - α) ≤ c ^ (-1 - α) :=
        Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
      have hdiff_eq : ((k : ℝ) - 1) ^ (-α) - (k : ℝ) ^ (-α) = α * c ^ (-1 - α) := by
        have h1 : (-α) * c ^ (-α - 1) = -α * c ^ (-1 - α) := by ring_nf
        linarith
      calc (k : ℝ) ^ (-1 - α) = (1 / α) * (α * (k : ℝ) ^ (-1 - α)) := by field_simp [hα.ne']
        _ ≤ (1 / α) * (α * c ^ (-1 - α)) := by gcongr
        _ = (1 / α) * (((k : ℝ) - 1) ^ (-α) - (k : ℝ) ^ (-α)) := by rw [hdiff_eq]
    have hind : ∀ n : ℕ, 2 ≤ n →
        ∑ k ∈ Finset.Icc 2 (n - 1), (((k : ℝ) - 1) ^ (-α) - (k : ℝ) ^ (-α)) ≤
          1 - ((n : ℝ) - 1) ^ (-α) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have hsp : Finset.Icc 2 n = insert n (Finset.Icc 2 (n - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : n ∉ Finset.Icc 2 (n - 1) := by simp; omega
        rw [Nat.add_sub_cancel, hsp, Finset.sum_insert hnot]
        push_cast; simp only [add_sub_cancel_right]; linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hnn : 0 ≤ ((m : ℝ) - 1) ^ (-α) := Real.rpow_nonneg hm1_pos.le _
    have hind_m := hind m hm2
    calc ∑ k ∈ Finset.Icc 2 (m - 1), (k : ℝ) ^ (-1 - α)
        ≤ ∑ k ∈ Finset.Icc 2 (m - 1), (1 / α) * (((k : ℝ) - 1) ^ (-α) - (k : ℝ) ^ (-α)) :=
          Finset.sum_le_sum hstep
      _ = (1 / α) * ∑ k ∈ Finset.Icc 2 (m - 1), (((k : ℝ) - 1) ^ (-α) - (k : ℝ) ^ (-α)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / α) * 1 := by gcongr; linarith
      _ = 1 / α := mul_one _
  have hsum_32 : ∑ k ∈ Finset.Icc 2 (m - 1), (k : ℝ) ^ (-3 / 2 : ℝ) ≤ 2 := by
    have h := htel_rpow (1 / 2 : ℝ) (by norm_num)
    convert h using 2 <;> norm_num
  have hsum_log : ∑ k ∈ Finset.Icc 2 (m - 1),
      (k : ℝ) ^ (-3 / 2 : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ 256 := by
    have hpt : ∀ k ∈ Finset.Icc 2 (m - 1),
        (k : ℝ) ^ (-3 / 2 : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ 64 * (k : ℝ) ^ (-5 / 4 : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hlog_le : Real.log (k : ℝ) ≤ 8 * (k : ℝ) ^ (1 / 8 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk_pos (1 / 8 : ℝ))
        rw [Real.log_rpow hk_pos] at h1; linarith
      have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
      have hsq : (Real.log (k : ℝ)) ^ 2 ≤ 64 * (k : ℝ) ^ (1 / 4 : ℝ) := by
        calc (Real.log (k : ℝ)) ^ 2 ≤ (8 * (k : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by gcongr
          _ = 64 * ((k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) ^ (1 / 8 : ℝ)) := by ring
          _ = 64 * (k : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
      calc (k : ℝ) ^ (-3 / 2 : ℝ) * (Real.log (k : ℝ)) ^ 2
          ≤ (k : ℝ) ^ (-3 / 2 : ℝ) * (64 * (k : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
        _ = 64 * ((k : ℝ) ^ (-3 / 2 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = 64 * (k : ℝ) ^ (-5 / 4 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
    have h4 : ∑ k ∈ Finset.Icc 2 (m - 1), (k : ℝ) ^ (-5 / 4 : ℝ) ≤ 4 := by
      have h := htel_rpow (1 / 4 : ℝ) (by norm_num)
      convert h using 2 <;> norm_num
    calc ∑ k ∈ Finset.Icc 2 (m - 1), (k : ℝ) ^ (-3 / 2 : ℝ) * (Real.log (k : ℝ)) ^ 2
        ≤ ∑ k ∈ Finset.Icc 2 (m - 1), 64 * (k : ℝ) ^ (-5 / 4 : ℝ) := Finset.sum_le_sum hpt
      _ = 64 * ∑ k ∈ Finset.Icc 2 (m - 1), (k : ℝ) ^ (-5 / 4 : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 64 * 4 := by gcongr
      _ = 256 := by norm_num
  have hE_sum_bd : ‖∑ k ∈ Finset.Icc 2 (m - 1),
      E k * ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ))‖ ≤
      (2052 * C₁) * (Real.log (|y| + 2)) ^ 2 := by
    have hquarter : (1 / 4 : ℝ) ≤ (Real.log (|y| + 2)) ^ 2 := by
      have h1 : Real.log 2 ≤ Real.log (|y| + 2) :=
        Real.log_le_log (by norm_num) (by linarith [abs_nonneg y])
      have h2 := half_lt_log_two
      calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.log (|y| + 2)) ^ 2 := by gcongr; linarith
    calc ‖∑ k ∈ Finset.Icc 2 (m - 1),
            E k * ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ))‖
        ≤ ∑ k ∈ Finset.Icc 2 (m - 1),
            ‖E k * ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 2 (m - 1),
            (2 * C₁ * ((k : ℝ) ^ (-3 / 2 : ℝ) * (Real.log (k : ℝ)) ^ 2) +
             2 * C₁ * (Real.log (|y| + 2)) ^ 2 * (k : ℝ) ^ (-3 / 2 : ℝ)) :=
          Finset.sum_le_sum hEk_bd
      _ = 2 * C₁ * (∑ k ∈ Finset.Icc 2 (m - 1),
            (k : ℝ) ^ (-3 / 2 : ℝ) * (Real.log (k : ℝ)) ^ 2) +
          2 * C₁ * (Real.log (|y| + 2)) ^ 2 *
            (∑ k ∈ Finset.Icc 2 (m - 1), (k : ℝ) ^ (-3 / 2 : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * C₁ * 256 + 2 * C₁ * (Real.log (|y| + 2)) ^ 2 * 2 := by gcongr
      _ = (2048 * C₁) * (1 / 4 : ℝ) + (4 * C₁) * (Real.log (|y| + 2)) ^ 2 := by ring
      _ ≤ (2048 * C₁) * (Real.log (|y| + 2)) ^ 2 + (4 * C₁) * (Real.log (|y| + 2)) ^ 2 := by
          gcongr
      _ = (2052 * C₁) * (Real.log (|y| + 2)) ^ 2 := by ring
  have h2_le_log : (2 : ℝ) ≤ (2 / (Real.log 2) ^ 2) * (Real.log (|y| + 2)) ^ 2 := by
    have hsq : (Real.log 2) ^ 2 ≤ (Real.log (|y| + 2)) ^ 2 :=
      pow_le_pow_left₀ hlog2.le (Real.log_le_log (by norm_num) (by linarith [abs_nonneg y])) 2
    calc (2 : ℝ) = (2 / (Real.log 2) ^ 2) * (Real.log 2) ^ 2 := by field_simp [hlog2.ne']
      _ ≤ (2 / (Real.log 2) ^ 2) * (Real.log (|y| + 2)) ^ 2 := by gcongr
  have htri1 := norm_add_le
    ((M m / (m : ℂ) + ∑ k ∈ Finset.Icc 2 (m - 1),
      M k * ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ))) + E m / (m : ℂ))
    (∑ k ∈ Finset.Icc 2 (m - 1),
      E k * ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ)))
  have htri2 := norm_add_le
    (M m / (m : ℂ) + ∑ k ∈ Finset.Icc 2 (m - 1),
      M k * ((1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ)))
    (E m / (m : ℂ))
  have hy_nn : (0 : ℝ) ≤ |y|⁻¹ := by positivity
  have hu_nn : 0 ≤ u ^ (-1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2 := by positivity
  have hly_nn : 0 ≤ (Real.log (|y| + 2)) ^ 2 := sq_nonneg _
  have hfinal_lin :
      (3 * |y|⁻¹ + (2 / (Real.log 2) ^ 2) * (Real.log (|y| + 2)) ^ 2) +
      2 * C₁ * (u ^ (-1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) +
      (2052 * C₁) * (Real.log (|y| + 2)) ^ 2 ≤
      (3 + 2 / (Real.log 2) ^ 2 + 2 * C₁ + 2052 * C₁) *
        (|y|⁻¹ + u ^ (-1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2 + (Real.log (|y| + 2)) ^ 2) := by
    have hdiff :
        (3 + 2 / (Real.log 2) ^ 2 + 2 * C₁ + 2052 * C₁) *
          (|y|⁻¹ + u ^ (-1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2 + (Real.log (|y| + 2)) ^ 2) -
        ((3 * |y|⁻¹ + (2 / (Real.log 2) ^ 2) * (Real.log (|y| + 2)) ^ 2) +
          2 * C₁ * (u ^ (-1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) +
          (2052 * C₁) * (Real.log (|y| + 2)) ^ 2) =
        (2 / (Real.log 2) ^ 2 + 2 * C₁ + 2052 * C₁) * |y|⁻¹ +
        (3 + 2 / (Real.log 2) ^ 2 + 2052 * C₁) *
          (u ^ (-1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) +
        (3 + 2 * C₁) * (Real.log (|y| + 2)) ^ 2 := by ring
    have hnonneg :
        0 ≤ (2 / (Real.log 2) ^ 2 + 2 * C₁ + 2052 * C₁) * |y|⁻¹ +
          (3 + 2 / (Real.log 2) ^ 2 + 2052 * C₁) *
            (u ^ (-1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2) +
          (3 + 2 * C₁) * (Real.log (|y| + 2)) ^ 2 := by positivity
    linarith
  linarith

end Papers.arxiv_2405_11084
