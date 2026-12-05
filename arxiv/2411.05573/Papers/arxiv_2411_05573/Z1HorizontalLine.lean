module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Hughes, Solomon Lugmayer,
   Andrew Pearce‐Crump, "The second moment of the Riemann zeta function at its local extrema",
   arXiv:2411.05573, https://arxiv.org/abs/2411.05573, DOI: https://doi.org/10.1112/jlms.70250.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05573.Z1Function

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Horizontal-Line Avoidance and Borel–Carathéodory Bounds for `Z₁'/Z₁`

This module establishes the upper-half-plane analyticity, meromorphic zero factorization, Jensen
zero-count bound, Borel–Carathéodory local partial-fraction expansion, and horizontal-line
avoidance bound `‖logDeriv Z1 (σ + T' * I)‖ ≤ C * (Real.log T) ^ 2` uniformly for `σ ∈ [-1, 2]`
for the Conrey–Ghosh auxiliary function `Z₁(s) = ζ'(s) - (1/2) (χ'/χ)(s) ζ(s)`.

## Main declarations

* `Papers.arxiv_2411_05573.Gammaℝ_ne_zero_of_im_ne`,
  `Papers.arxiv_2411_05573.analyticOnNhd_Z1_upperHalf`:
  upper-half-plane nonvanishing of `Γℝ` and analyticity of `Z₁`.
* `Papers.arxiv_2411_05573.exists_one_fourth_le_norm_Z1_two_add`: uniform lower bound
  `1 / 4 ≤ ‖Z₁(2 + it)‖` at sufficiently large height `t`.
* `Papers.arxiv_2411_05573.exists_analytic_factorization_Z1`,
  `Papers.arxiv_2411_05573.exists_Z1ZerosInClosedBall`: finite zero sets on upper-half-plane
  closed balls
  and analytic quotient factorization `Z₁ = P * q`.
* `Papers.arxiv_2411_05573.exists_sum_analyticOrderNatAt_Z1_le`: Jensen zero-count bound `O(log (t
  + 2))`
  in `closedBall (2 + t * I) 5`.
* `Papers.arxiv_2411_05573.exists_norm_logDeriv_Z1_sub_sum_le`: Borel–Carathéodory local
  partial-fraction expansion of `logDeriv Z1` on `closedBall (2 + t * I) 4`.
* `Papers.arxiv_2411_05573.exists_horizontal_line_logDeriv_Z1_le`: horizontal-line avoidance and
  `O((log T)²)` upper bound for `logDeriv Z1 (σ + T' * I)` uniformly for `-1 ≤ σ ≤ 2`.

## Source correspondence

`main.tex` (Hughes–Lugmayer–Pearce-Crump), Section `\label{Proof}`,
Subsection 4.2 (lines 413–421).

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Metric Real Set Topology

namespace Papers.arxiv_2411_05573

/-! ### Section 1: Upper-half-plane analyticity and vertical-strip growth of `Z₁` -/

/-- `Gammaℝ s` is nonzero whenever `s.im ≠ 0`. -/
theorem Gammaℝ_ne_zero_of_im_ne {s : ℂ} (hs : s.im ≠ 0) : Gammaℝ s ≠ 0 := by
  rw [ne_eq, Complex.Gammaℝ_eq_zero_iff]
  rintro ⟨n, hn⟩
  exact hs (by rw [hn]; simp)

/-- `Z₁` is analytic on the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem analyticOnNhd_Z1_upperHalf : AnalyticOnNhd ℂ Z1 {z : ℂ | 0 < z.im} := by
  intro z hz
  have hzim : 0 < z.im := hz
  have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hzim
  exact analyticAt_Z1 hz1 (Gammaℝ_ne_zero_of_im_ne hzim.ne')
    (Gammaℝ_ne_zero_of_im_ne (by simp; linarith))

private lemma abs_arg_le_three_pi_div_four {w : ℂ} (hre : -w.re ≤ |w.im|) (him : w.im ≠ 0) :
    |w.arg| ≤ Real.pi - Real.pi / 4 := by
  have hw0 : w ≠ 0 := fun h ↦ him (by simp [h])
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  by_cases hre0 : 0 ≤ w.re
  · exact (Complex.abs_arg_le_pi_div_two_iff.mpr hre0).trans (by linarith [Real.pi_pos])
  · push Not at hre0
    have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hle_norm : -w.re ≤ Real.cos (Real.pi / 4) * ‖w‖ := by
      have hsq : (-w.re) ^ 2 ≤ (Real.sqrt 2 / 2 * ‖w‖) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two]
        nlinarith [sq_abs w.im]
      have hnn1 : 0 ≤ -w.re := by linarith
      have hnn2 : 0 ≤ Real.sqrt 2 / 2 * ‖w‖ := by positivity
      rw [Real.cos_pi_div_four]
      nlinarith [sq_nonneg (-w.re - Real.sqrt 2 / 2 * ‖w‖)]
    have hcos_le : Real.cos (Real.pi - Real.pi / 4) ≤ Real.cos |w.arg| := by
      rw [Real.cos_pi_sub, Real.cos_abs, Complex.cos_arg hw0, le_div_iff₀ hnorm_pos]
      linarith
    by_contra hgt
    push Not at hgt
    linarith [Real.strictAntiOn_cos
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨abs_nonneg _, Complex.abs_arg_le_pi w⟩ hgt]

private lemma norm_fAux_le_linear {z : ℂ} {M : ℝ} (hM : 0 ≤ M) (hre : |z.re| ≤ M)
    (him : 2 * M + 4 ≤ z.im) :
    ‖fAux z‖ ≤
      (1 + 4 / (1 - Real.cos (Real.pi / 4)) ^ 2 + Real.pi + |Real.log Real.pi| + M + 3) *
        (2 + z.im) := by
  set C₀ : ℝ := 1 + 4 / (1 - Real.cos (Real.pi / 4)) ^ 2
  have hcos_lt : Real.cos (Real.pi / 4) < 1 := by
    rw [Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)
    linarith
  have hcos_pos : 0 < 1 - Real.cos (Real.pi / 4) := sub_pos.mpr hcos_lt
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  have hzim_pos : 0 < z.im := by linarith
  have hdig : ∀ w : ℂ, -w.re ≤ |w.im| → 2 ≤ |w.im| → |w.re| ≤ M + 1 → |w.im| ≤ z.im →
      ‖Complex.digamma w‖ ≤ C₀ + Real.pi + M + 1 + z.im := fun w hwr hwi hwre hwim ↦ by
    have hw_norm_ge : 2 ≤ ‖w‖ := hwi.trans (Complex.abs_im_le_norm w)
    have h1 := (Complex.norm_digamma_sub_log_le_of_abs_arg_le (δ := Real.pi / 4)
      (by positivity) (by linarith [Real.pi_pos])
      (abs_arg_le_three_pi_div_four hwr (fun h ↦ by simp [h] at hwi; linarith))).trans
      (div_le_self hC₀_pos.le (by linarith : 1 ≤ ‖w‖))
    have hw_norm_le : ‖w‖ ≤ M + 1 + z.im :=
      (Complex.norm_le_abs_re_add_abs_im w).trans (add_le_add hwre hwim)
    have hlog_le : ‖Complex.log w‖ ≤ (M + 1 + z.im) + Real.pi := by
      have hre_log : |(Complex.log w).re| ≤ M + 1 + z.im := by
        rw [Complex.log_re, abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have him_log : |(Complex.log w).im| ≤ Real.pi := by
        rw [Complex.log_im]; exact Complex.abs_arg_le_pi w
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hre_log him_log)
    linarith [norm_sub_norm_le (Complex.digamma w) (Complex.log w)]
  have hw1 : ‖Complex.digamma (z / 2)‖ ≤ C₀ + Real.pi + M + 1 + z.im := by
    apply hdig (z / 2)
    · simp only [div_ofNat_re, div_ofNat_im, abs_div, Nat.abs_ofNat]
      linarith [(abs_le.mp hre).1, abs_of_pos hzim_pos]
    · simp only [div_ofNat_im, abs_div, Nat.abs_ofNat, abs_of_pos hzim_pos]; linarith
    · simp only [div_ofNat_re, abs_div, Nat.abs_ofNat]; linarith
    · simp only [div_ofNat_im, abs_div, Nat.abs_ofNat, abs_of_pos hzim_pos]; linarith
  have hw2 : ‖Complex.digamma ((1 - z) / 2)‖ ≤ C₀ + Real.pi + M + 1 + z.im := by
    apply hdig ((1 - z) / 2)
    · simp only [div_ofNat_re, div_ofNat_im, sub_re, one_re, sub_im, one_im, zero_sub, abs_div,
        Nat.abs_ofNat, abs_neg, abs_of_pos hzim_pos]
      linarith [(abs_le.mp hre).2]
    · simp only [div_ofNat_im, sub_im, one_im, zero_sub, abs_div, Nat.abs_ofNat, abs_neg,
        abs_of_pos hzim_pos]; linarith
    · simp only [div_ofNat_re, sub_re, one_re, abs_div, Nat.abs_ofNat]
      have : |1 - z.re| ≤ M + 1 := (abs_sub _ _).trans (by rw [abs_one]; linarith)
      linarith
    · simp only [div_ofNat_im, sub_im, one_im, zero_sub, abs_div, Nat.abs_ofNat, abs_neg,
        abs_of_pos hzim_pos]; linarith
  rw [fAux_def, logDeriv_chi_eq_digamma (Gammaℝ_ne_zero_of_im_ne hzim_pos.ne')
    (Gammaℝ_ne_zero_of_im_ne (by simp; linarith))]
  have hnorm_chi :
      ‖(Real.log Real.pi : ℂ) - (1 / 2 : ℂ) * Complex.digamma ((1 - z) / 2) -
        (1 / 2 : ℂ) * Complex.digamma (z / 2)‖ ≤
      |Real.log Real.pi| + (C₀ + Real.pi + M + 1 + z.im) := by
    have htri1 := norm_sub_le ((Real.log Real.pi : ℂ) -
      (1 / 2 : ℂ) * Complex.digamma ((1 - z) / 2)) ((1 / 2 : ℂ) * Complex.digamma (z / 2))
    have htri2 := norm_sub_le (Real.log Real.pi : ℂ)
      ((1 / 2 : ℂ) * Complex.digamma ((1 - z) / 2))
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at htri1 htri2
    rw [Complex.norm_real, Real.norm_eq_abs] at htri2
    linarith
  rw [norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hstep : (1 / 2 : ℝ) * (|Real.log Real.pi| + (C₀ + Real.pi + M + 1 + z.im)) ≤
      C₀ + Real.pi + |Real.log Real.pi| + M + 3 + z.im := by
    linarith [Real.pi_pos, hC₀_pos, hM, hzim_pos, abs_nonneg (Real.log Real.pi)]
  have hlin : C₀ + Real.pi + |Real.log Real.pi| + M + 3 + z.im ≤
      (C₀ + Real.pi + |Real.log Real.pi| + M + 3) * (2 + z.im) := by
    have hge1 : 1 ≤ 2 + z.im := by linarith
    have hcoeff : 1 ≤ C₀ + Real.pi + |Real.log Real.pi| + M + 3 := by
      have := Real.pi_pos; have := abs_nonneg (Real.log Real.pi); linarith
    nlinarith
  exact (mul_le_mul_of_nonneg_left hnorm_chi (by norm_num)).trans (hstep.trans hlin)

private lemma exists_norm_Z1_le_on_strip :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ z : ℂ, |z.re| ≤ 8 → 20 ≤ z.im →
      ‖Z1 z‖ ≤ C * (2 + z.im) ^ A := by
  obtain ⟨Cs, As, hCs, hAs, hstrip⟩ := RiemannZeta.exists_norm_riemannZeta_le_on_strip (-9) 9
  set Cf : ℝ :=
    1 + 4 / (1 - Real.cos (Real.pi / 4)) ^ 2 + Real.pi + |Real.log Real.pi| + 8 + 3
  have hCf_pos : 0 < Cf := by
    have hcos_lt : Real.cos (Real.pi / 4) < 1 := by
      rw [Real.cos_pi_div_four]
      have hsq : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)
      linarith
    have := Real.pi_pos; have := abs_nonneg (Real.log Real.pi)
    dsimp [Cf]; positivity
  refine ⟨2 * Cs + Cf * Cs, As + 1, by positivity, by positivity, fun z hzre hzim ↦ ?_⟩
  have hzeta_bd : ∀ w ∈ closedBall z (1 / 2), ‖riemannZeta w‖ ≤ Cs * (2 + z.im) ^ As := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hw_re : |w.re - z.re| ≤ 1 / 2 := by
      simpa [sub_re] using (Complex.abs_re_le_norm (w - z)).trans hw
    have hw_im : |w.im - z.im| ≤ 1 / 2 := by
      simpa [sub_im] using (Complex.abs_im_le_norm (w - z)).trans hw
    have hw_re_abs : |w.re| ≤ 9 := by
      rw [abs_le] at hzre hw_re ⊢; constructor <;> linarith
    have hw_im_lo : 1 ≤ |w.im| := by
      rw [abs_of_pos (by linarith [(abs_le.mp hw_im).1])]; linarith [(abs_le.mp hw_im).1]
    have h1 := hstrip w (abs_le.mp hw_re_abs).1 (abs_le.mp hw_re_abs).2 hw_im_lo
    have hw_im_hi : 1 + |w.im| ≤ 2 + z.im := by
      rw [abs_of_pos (by linarith [(abs_le.mp hw_im).1])]; linarith [(abs_le.mp hw_im).2]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hw_im_hi hAs) hCs.le)
  have hdiff_cl : DiffContOnCl ℂ riemannZeta (ball z (1 / 2)) := by
    refine DifferentiableOn.diffContOnCl fun w hw ↦ ?_
    rw [closure_ball z (by norm_num : (1 / 2 : ℝ) ≠ 0), mem_closedBall, dist_eq_norm] at hw
    have hw_im : |w.im - z.im| ≤ 1 / 2 := by
      simpa [sub_im] using (Complex.abs_im_le_norm (w - z)).trans hw
    have hw1 : w ≠ 1 := fun h ↦ by rw [h, one_im] at hw_im; linarith [(abs_le.mp hw_im).1]
    exact (differentiableAt_riemannZeta hw1).differentiableWithinAt
  have hcauchy : ‖deriv riemannZeta z‖ ≤ 2 * Cs * (2 + z.im) ^ As := by
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0 : ℝ) < 1 / 2) hdiff_cl (fun w hw ↦ hzeta_bd w (sphere_subset_closedBall hw))
    linarith [show Cs * (2 + z.im) ^ As / (1 / 2) = 2 * Cs * (2 + z.im) ^ As by ring]
  have hz_bd := hzeta_bd z (mem_closedBall_self (by norm_num))
  have hf_bd : ‖fAux z‖ ≤ Cf * (2 + z.im) :=
    norm_fAux_le_linear (M := 8) (by norm_num) hzre (by linarith)
  have hpow1 : (2 + z.im) ^ As ≤ (2 + z.im) ^ (As + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hpow2 : (2 + z.im) * (2 + z.im) ^ As = (2 + z.im) ^ (As + 1) := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]; ring
  have h1 : ‖deriv riemannZeta z‖ ≤ 2 * Cs * (2 + z.im) ^ (As + 1) :=
    hcauchy.trans (mul_le_mul_of_nonneg_left hpow1 (by positivity))
  have h2 : ‖fAux z‖ * ‖riemannZeta z‖ ≤ Cf * Cs * (2 + z.im) ^ (As + 1) := by
    calc ‖fAux z‖ * ‖riemannZeta z‖
        ≤ (Cf * (2 + z.im)) * (Cs * (2 + z.im) ^ As) :=
          mul_le_mul hf_bd hz_bd (norm_nonneg _) (by positivity)
      _ = Cf * Cs * ((2 + z.im) * (2 + z.im) ^ As) := by ring
      _ = Cf * Cs * (2 + z.im) ^ (As + 1) := by rw [hpow2]
  rw [Z1_eq_add_fAux]
  exact (norm_add_le _ _).trans (by rw [norm_mul]; exact (add_le_add h1 h2).trans_eq (by ring))

/-- Uniform lower bound `1 / 4 ≤ ‖Z₁(2 + it)‖` for all sufficiently large `t`. -/
theorem exists_one_fourth_le_norm_Z1_two_add :
    ∃ T_lb : ℝ, 25 ≤ T_lb ∧ ∀ t : ℝ, T_lb ≤ t →
      (1 / 4 : ℝ) ≤ ‖Z1 ((2 : ℂ) + (t : ℂ) * I)‖ := by
  obtain ⟨Cf, hCf, hfbd⟩ := exists_norm_fAux_sub_half_log_le
  set T_lb : ℝ := max 25 (2 * Real.pi * Real.exp (2 * (Cf + 26)))
  refine ⟨T_lb, le_max_left _ _, fun t ht ↦ ?_⟩
  have ht25 : 25 ≤ t := (le_max_left _ _).trans ht
  set c : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hc_zeta : (1 / 4 : ℝ) ≤ ‖riemannZeta c‖ :=
    RiemannZeta.one_fourth_le_norm_riemannZeta_of_two_le_re (by simp [c])
  have hc_deriv : ‖deriv riemannZeta c‖ ≤ 6 := by
    have hdiff_cl : DiffContOnCl ℂ riemannZeta (ball c (1 / 2)) := by
      refine DifferentiableOn.diffContOnCl fun w hw ↦ ?_
      rw [closure_ball c (by norm_num : (1 / 2 : ℝ) ≠ 0), mem_closedBall, dist_eq_norm] at hw
      have hw_re : |w.re - 2| ≤ 1 / 2 := by
        simpa [c, sub_re] using (Complex.abs_re_le_norm (w - c)).trans hw
      have hw1 : w ≠ 1 := fun h ↦ by rw [h, one_re] at hw_re; linarith [(abs_le.mp hw_re).1]
      exact (differentiableAt_riemannZeta hw1).differentiableWithinAt
    have hsphere : ∀ w ∈ sphere c (1 / 2), ‖riemannZeta w‖ ≤ 3 := fun w hw ↦ by
      rw [mem_sphere_iff_norm] at hw
      have hw_re : |w.re - 2| ≤ 1 / 2 := by
        simpa [c, sub_re] using (Complex.abs_re_le_norm (w - c)).trans hw.le
      have h1 := RiemannZeta.norm_riemannZeta_le_one_add_inv (s := w)
        (by linarith [(abs_le.mp hw_re).1])
      have hinv : 1 / (w.re - 1) ≤ 2 := by
        rw [div_le_iff₀ (by linarith [(abs_le.mp hw_re).1])]; linarith [(abs_le.mp hw_re).1]
      linarith
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0 : ℝ) < 1 / 2) hdiff_cl hsphere
    linarith
  have hc_f : 26 ≤ ‖fAux c‖ := by
    have hf := hfbd c (by simp [c]) (by simp [c, abs_of_pos (by linarith : 0 < t)]; linarith)
    have hcim : |c.im| = t := by simp [c, abs_of_pos (by linarith : 0 < t)]
    rw [hcim] at hf
    have hcf_div : Cf / (1 + t) ≤ Cf := div_le_self hCf.le (by linarith)
    have hlog_ge : Cf + 26 ≤ (1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) := by
      have hexp : 2 * Real.pi * Real.exp (2 * (Cf + 26)) ≤ t := (le_max_right _ _).trans ht
      have hdiv : Real.exp (2 * (Cf + 26)) ≤ t / (2 * Real.pi) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hl := Real.log_le_log (Real.exp_pos _) hdiv
      rw [Real.log_exp] at hl
      linarith
    have htri := norm_sub_norm_le (((1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) (fAux c)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)] at htri
    linarith
  rw [Z1_eq_add_fAux, add_comm]
  have htri := norm_sub_norm_le (fAux c * riemannZeta c) (-deriv riemannZeta c)
  rw [sub_neg_eq_add, norm_neg, norm_mul] at htri
  have hprod : (26 : ℝ) * (1 / 4) ≤ ‖fAux c‖ * ‖riemannZeta c‖ :=
    mul_le_mul hc_f hc_zeta (by norm_num) (by positivity)
  linarith

/-! ### Section 2: Analytic zero factorization and Jensen zero count for `Z₁` -/

private lemma meromorphicOrderAt_prod_sub_pow (S : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    meromorphicOrderAt (fun w : ℂ ↦ ∏ ρ ∈ S, (w - ρ) ^ m ρ) z =
      if z ∈ S then ((m z : ℤ) : WithTop ℤ) else 0 := by
  induction S using Finset.cons_induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
    rw [(analyticAt_const (v := (1 : ℂ))).meromorphicOrderAt_eq,
      (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero]; rfl
  | cons a s has ih =>
    have hfn : (fun w : ℂ ↦ ∏ ρ ∈ Finset.cons a s has, (w - ρ) ^ m ρ) =
        (fun w : ℂ ↦ (w - a) ^ m a) * (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) := by
      ext w; simp only [Finset.prod_cons, Pi.mul_apply]
    have hm1 : MeromorphicAt (fun w : ℂ ↦ (w - a) ^ m a) z :=
      ((analyticAt_id.sub analyticAt_const).pow (m a)).meromorphicAt
    have hm2 : MeromorphicAt (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) z :=
      ((Differentiable.fun_finsetProd fun ρ _ ↦
        (differentiable_id.sub_const ρ).pow (m ρ)).analyticAt z).meromorphicAt
    rw [hfn, meromorphicOrderAt_mul hm1 hm2, ih]
    have hpow_ord : meromorphicOrderAt (fun w : ℂ ↦ (w - a) ^ m a) z =
        if z = a then ((m a : ℤ) : WithTop ℤ) else 0 := by
      have hsub_an : AnalyticAt ℂ (fun w : ℂ ↦ w - a) z := analyticAt_id.sub analyticAt_const
      change meromorphicOrderAt ((fun w : ℂ ↦ w - a) ^ m a) z = _
      rw [meromorphicOrderAt_pow hsub_an.meromorphicAt]
      by_cases hza : z = a
      · subst hza; simp [meromorphicOrderAt_id_sub_const]
      · simp only [hza, ↓reduceIte]
        have h0 : meromorphicOrderAt (fun w : ℂ ↦ w - a) z = 0 := by
          rw [hsub_an.meromorphicOrderAt_eq,
            hsub_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hza)]; rfl
        simp [h0]
    rw [hpow_ord]
    by_cases hza : z = a
    · subst hza; simp [has]
    · simp only [Finset.mem_cons, hza, false_or, ↓reduceIte, zero_add]

/-- Dividing `Z₁` by the finite zero polynomial `∏ ρ ∈ S, (z - ρ) ^ ord_ρ(Z₁)` over a finite set
`S` in the upper half-plane produces an analytic quotient `q` on `{z : ℂ | 0 < z.im}` with
`Z₁ = P * q` and `q ρ ≠ 0` on `S`. -/
theorem exists_analytic_factorization_Z1 (S : Finset ℂ) (hS : ∀ ρ ∈ S, 0 < ρ.im)
    (hZ1_nz : ∃ w : ℂ, 0 < w.im ∧ Z1 w ≠ 0) :
    ∃ q : ℂ → ℂ, AnalyticOnNhd ℂ q {z : ℂ | 0 < z.im} ∧
      (∀ z : ℂ, 0 < z.im → Z1 z = (∏ ρ ∈ S, (z - ρ) ^ analyticOrderNatAt Z1 ρ) * q z) ∧
      (∀ ρ ∈ S, q ρ ≠ 0) ∧
      (∀ z : ℂ, 0 < z.im → z ∉ S → (q z = 0 ↔ Z1 z = 0)) := by
  set U : Set ℂ := {z : ℂ | 0 < z.im}
  have hU_conn : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  set P : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (z - ρ) ^ analyticOrderNatAt Z1 ρ
  have hP_diff : Differentiable ℂ P :=
    Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const ρ).pow _
  have hZ1_an : AnalyticOnNhd ℂ Z1 U := analyticOnNhd_Z1_upperHalf
  obtain ⟨w₀, hw₀, hw₀_nz⟩ := hZ1_nz
  have hZ1_ne_top : ∀ z ∈ U, analyticOrderAt Z1 z ≠ ⊤ := fun z hz ↦
    hZ1_an.analyticOrderAt_ne_top_of_isPreconnected hU_conn hw₀ hz
      (by simp [(hZ1_an w₀ hw₀).analyticOrderAt_eq_zero.mpr hw₀_nz])
  have hZ1_ord : ∀ z ∈ U, meromorphicOrderAt Z1 z = ((analyticOrderNatAt Z1 z : ℤ) : WithTop ℤ) :=
    fun z hz ↦ by
      rw [(hZ1_an z hz).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt (hZ1_ne_top z hz)]
      simp
  set q : ℂ → ℂ := toMeromorphicNFOn (fun z ↦ Z1 z / P z) U
  have hqm : MeromorphicOn (fun z ↦ Z1 z / P z) U := fun z hz ↦
    (hZ1_an z hz).meromorphicAt.div (hP_diff.analyticAt z).meromorphicAt
  have hqnf : MeromorphicNFOn q U := meromorphicNFOn_toMeromorphicNFOn _ _
  have hqord : ∀ z ∈ U, meromorphicOrderAt q z =
      if z ∈ S then 0 else ((analyticOrderNatAt Z1 z : ℤ) : WithTop ℤ) := fun z hz ↦ by
    dsimp only [q]
    rw [meromorphicOrderAt_toMeromorphicNFOn hqm hz,
      fun_meromorphicOrderAt_div (hZ1_an z hz).meromorphicAt (hP_diff.analyticAt z).meromorphicAt,
      meromorphicOrderAt_prod_sub_pow S (analyticOrderNatAt Z1) z, hZ1_ord z hz]
    split_ifs <;> simp
  have hq_an : AnalyticOnNhd ℂ q U := fun z hz ↦
    (hqnf hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp (by rw [hqord z hz]; split_ifs <;> simp)
  have hP_ne : ∀ z : ℂ, z ∉ S → P z ≠ 0 := fun z hzS ↦
    Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hzS (h ▸ hρ))
  have hprod : ∀ z : ℂ, 0 < z.im → Z1 z = P z * q z := fun z hz ↦ by
    have hge : Z1 =ᶠ[𝓝[≠] z] fun w ↦ P w * q w := by
      have hPne : ∀ᶠ w in 𝓝[≠] z, P w ≠ 0 := by
        have hnot : ∀ᶠ w in 𝓝[≠] z, w ∉ (S : Set ℂ) := by
          have : ((S : Set ℂ) \ {z})ᶜ ∈ 𝓝[≠] z := nhdsWithin_le_nhds
            ((S.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
          filter_upwards [this, self_mem_nhdsWithin] with w hw hne hwS
          exact hw ⟨hwS, hne⟩
        filter_upwards [hnot] with w hw using hP_ne w hw
      filter_upwards [hqm.toMeromorphicNFOn_eq_self_on_nhdsNE hz, hPne] with w hqw hPw
      have hqw' : q w = Z1 w / P w := hqw
      rw [hqw', mul_div_cancel₀ _ hPw]
    exact (((hZ1_an z hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((hP_diff.analyticAt z).mul (hq_an z hz)).continuousAt).mp hge).eq_of_nhds
  refine ⟨q, hq_an, hprod, fun ρ hρ ↦ ?_, fun z hz hzS ↦ ?_⟩
  · exact (hqnf (hS ρ hρ)).meromorphicOrderAt_eq_zero_iff.mp
      (by rw [hqord ρ (hS ρ hρ)]; simp [hρ])
  · rw [hprod z hz, mul_eq_zero, or_iff_right (hP_ne z hzS)]

/-- Any closed ball strictly inside the upper half-plane contains only finitely many zeros of
`Z₁`. -/
theorem exists_Z1ZerosInClosedBall (c : ℂ) (r : ℝ) (hc : r < c.im)
    (hZ1_nz : ∃ w : ℂ, 0 < w.im ∧ Z1 w ≠ 0) :
    ∃ S : Finset ℂ, ∀ ρ : ℂ, ρ ∈ S ↔ ρ ∈ closedBall c r ∧ Z1 ρ = 0 := by
  classical
  have hsub : closedBall c r ⊆ {z : ℂ | 0 < z.im} := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    have him : |z.im - c.im| ≤ r := by
      simpa [sub_im] using (Complex.abs_im_le_norm (z - c)).trans hz
    change 0 < z.im
    linarith [(abs_le.mp him).1]
  obtain ⟨w, hw, hwnz⟩ := hZ1_nz
  have hfin : {z ∈ closedBall c r | Z1 z = 0}.Finite :=
    analyticOnNhd_Z1_upperHalf.finite_setOf_mem_and_eq_zero_of_isCompact
      (convex_halfSpace_im_gt 0).isPreconnected hw hwnz (isCompact_closedBall c r) hsub
  refine ⟨hfin.toFinset, fun ρ ↦ ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- **Jensen zero-count bound for `Z₁`**: for all sufficiently large `t`, the sum of zero
multiplicities of `Z₁` in `closedBall (2 + t * I) 5` is `O(log (t + 2))`. -/
theorem exists_sum_analyticOrderNatAt_Z1_le :
    ∃ C : ℝ, 0 < C ∧ ∃ T_j : ℝ, 25 ≤ T_j ∧ ∀ t : ℝ, T_j ≤ t →
      ∀ S : Finset ℂ, (∀ ρ : ℂ, ρ ∈ S ↔ ρ ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) 5 ∧ Z1 ρ = 0) →
        ((∑ ρ ∈ S, analyticOrderNatAt Z1 ρ : ℕ) : ℝ) ≤ C * Real.log (t + 2) := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hstrip⟩ := exists_norm_Z1_le_on_strip
  obtain ⟨T_lb, hT_lb, hcenter⟩ := exists_one_fourth_le_norm_Z1_two_add
  have hlog65 : 0 < Real.log ((6 : ℝ) / 5) := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 5 + 1) / Real.log 2 + A₁
  refine ⟨(K + 1) / Real.log ((6 : ℝ) / 5), by positivity, max 26 T_lb,
    by linarith [le_max_left (26 : ℝ) T_lb], fun t ht S hS ↦ ?_⟩
  have ht26 : 26 ≤ t := (le_max_left _ _).trans ht
  have ht_lb : T_lb ≤ t := (le_max_right _ _).trans ht
  set c : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hcb_sub : closedBall c |(6 : ℝ)| ⊆ {z : ℂ | 0 < z.im} := fun z hz ↦ by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6), mem_closedBall, dist_eq_norm] at hz
    have him : |z.im - t| ≤ 6 := by
      simpa [c, sub_im] using (Complex.abs_im_le_norm (z - c)).trans hz
    change 0 < z.im; linarith [(abs_le.mp him).1]
  have han : AnalyticOnNhd ℂ Z1 (closedBall c |(6 : ℝ)|) :=
    analyticOnNhd_Z1_upperHalf.mono hcb_sub
  set M : ℝ := max 1 C₁ * (8 + t) ^ A₁
  have hM1 : 1 ≤ M := by
    have h1 : 1 ≤ max 1 C₁ := le_max_left _ _
    have h2 : 1 ≤ (8 + t) ^ A₁ := Real.one_le_rpow (by linarith) hA₁
    nlinarith
  have hMbd : ∀ z ∈ sphere c |(6 : ℝ)|, ‖Z1 z‖ ≤ M := fun z hz ↦ by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6), mem_sphere_iff_norm] at hz
    have hre : |z.re - 2| ≤ 6 := by
      simpa [c, sub_re] using (Complex.abs_re_le_norm (z - c)).trans hz.le
    have him : |z.im - t| ≤ 6 := by
      simpa [c, sub_im] using (Complex.abs_im_le_norm (z - c)).trans hz.le
    have hzim20 : 20 ≤ z.im := by linarith [(abs_le.mp him).1]
    have h1 := hstrip z (by rw [abs_le] at hre ⊢; constructor <;> linarith) hzim20
    calc ‖Z1 z‖ ≤ C₁ * (2 + z.im) ^ A₁ := h1
      _ ≤ max 1 C₁ * (8 + t) ^ A₁ :=
            mul_le_mul (le_max_right _ _)
              (Real.rpow_le_rpow (by linarith) (by linarith [(abs_le.mp him).2]) hA₁)
              (by positivity) (by positivity)
  have hc_ge : (1 / 4 : ℝ) ≤ ‖Z1 c‖ := hcenter t ht_lb
  have hc_ne : Z1 c ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hc_ge; norm_num at hc_ge
  have hjen := han.sum_divisor_le (r := 5) (R := 6) (M := M)
    (by norm_num) (by norm_num) hM1 hc_ne hMbd
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 5)] at hjen
  have hZ1_ne_top : ∀ z ∈ closedBall c 5, analyticOrderAt Z1 z ≠ ⊤ := fun z hz ↦
    analyticOnNhd_Z1_upperHalf.analyticOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_im_gt 0).isPreconnected (by change 0 < c.im; simp [c]; linarith)
      (hcb_sub (closedBall_subset_closedBall (by rw [abs_of_pos (by norm_num)]; norm_num) hz))
      (by simp [(analyticOnNhd_Z1_upperHalf c (by change 0 < c.im; simp [c]; linarith))
        |>.analyticOrderAt_eq_zero.mpr hc_ne])
  have hdiv_eq : ∀ u : ℂ, MeromorphicOn.divisor Z1 (closedBall c 5) u =
      if u ∈ S then (analyticOrderNatAt Z1 u : ℤ) else 0 := fun u ↦ by
    by_cases hu : u ∈ closedBall c 5
    · have han5 : AnalyticOnNhd ℂ Z1 (closedBall c 5) :=
        han.mono (closedBall_subset_closedBall (by rw [abs_of_pos (by norm_num)]; norm_num))
      rw [han5.meromorphicOn.divisor_apply hu, (han5 u hu).meromorphicOrderAt_eq]
      have hord : ((analyticOrderAt Z1 u).map (↑)).untop₀ = (analyticOrderNatAt Z1 u : ℤ) := by
        rw [analyticOrderNatAt, ← ENat.natCast_toNat (hZ1_ne_top u hu)]; simp
      rw [hord]
      by_cases hz : Z1 u = 0
      · have hmem : u ∈ S := (hS u).mpr ⟨hu, hz⟩
        simp [hmem]
      · have hmem : u ∉ S := fun h ↦ hz ((hS u).mp h).2
        have h0 : analyticOrderNatAt Z1 u = 0 := by
          rw [analyticOrderNatAt, (han5 u hu).analyticOrderAt_eq_zero.mpr hz, ENat.toNat_zero]
        simp [hmem, h0]
    · have hmem : u ∉ S := fun h ↦ hu ((hS u).mp h).1
      simp only [hmem, ↓reduceIte]
      exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu
  have hsum_eq : ((∑ ρ ∈ S, analyticOrderNatAt Z1 ρ : ℕ) : ℝ) =
      ((∑ᶠ u, MeromorphicOn.divisor Z1 (closedBall c 5) u : ℤ) : ℝ) := by
    have hfin : ∑ᶠ u, MeromorphicOn.divisor Z1 (closedBall c 5) u =
        ∑ ρ ∈ S, (analyticOrderNatAt Z1 ρ : ℤ) := by
      simp_rw [hdiv_eq]
      rw [finsum_eq_sum_of_support_subset _ (s := S) fun u hu ↦ by
        rw [Function.mem_support] at hu; by_contra h
        exact hu (by simp [Finset.mem_coe.not.mp h])]
      exact Finset.sum_congr rfl fun u hu ↦ by simp [hu]
    rw [hfin]; push_cast; rfl
  rw [← hsum_eq] at hjen
  have hMdiv : M / ‖Z1 c‖ ≤ (4 * max 1 C₁) * (5 * (t + 2)) ^ A₁ := by
    have h8 : 8 + t ≤ 5 * (t + 2) := by linarith
    calc M / ‖Z1 c‖ ≤ M / (1 / 4) := by gcongr
      _ = (4 * max 1 C₁) * (8 + t) ^ A₁ := by dsimp [M]; ring
      _ ≤ (4 * max 1 C₁) * (5 * (t + 2)) ^ A₁ := by gcongr
  have hlog_bound : Real.log (M / ‖Z1 c‖) ≤ (K + 1) * Real.log (t + 2) := by
    have hp1 : (0 : ℝ) < 4 * max 1 C₁ := by positivity
    have hp2 : (0 : ℝ) < 5 * (t + 2) := by positivity
    have hlog_le : Real.log (M / ‖Z1 c‖) ≤
        Real.log (4 * max 1 C₁) + A₁ * (Real.log 5 + Real.log (t + 2)) := by
      calc Real.log (M / ‖Z1 c‖)
          ≤ Real.log ((4 * max 1 C₁) * (5 * (t + 2)) ^ A₁) :=
            Real.log_le_log (div_pos (by linarith) (by linarith)) hMdiv
        _ = Real.log (4 * max 1 C₁) + Real.log ((5 * (t + 2)) ^ A₁) :=
            Real.log_mul hp1.ne' (Real.rpow_pos_of_pos hp2 _).ne'
        _ = Real.log (4 * max 1 C₁) + A₁ * (Real.log 5 + Real.log (t + 2)) := by
            rw [Real.log_rpow hp2, Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) (by positivity)]
    have hlogt2 : Real.log 2 ≤ Real.log (t + 2) := Real.log_le_log (by norm_num) (by linarith)
    have h1 : Real.log (4 * max 1 C₁) + A₁ * Real.log 5 ≤
        (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 5 + 1) / Real.log 2 * Real.log (t + 2) := by
      have hrat : (1 : ℝ) ≤ Real.log (t + 2) / Real.log 2 := (one_le_div hlog2).mpr hlogt2
      have hnn : 0 ≤ |Real.log (4 * max 1 C₁)| + A₁ * Real.log 5 + 1 := by
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5); positivity
      have hmul := mul_le_mul_of_nonneg_left hrat hnn
      have hle_abs := le_abs_self (Real.log (4 * max 1 C₁))
      have hmul' : (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 5 + 1) / Real.log 2 *
          Real.log (t + 2) = (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 5 + 1) *
          (Real.log (t + 2) / Real.log 2) := by ring
      linarith
    have hlog_nn : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
    calc Real.log (M / ‖Z1 c‖)
        ≤ Real.log (4 * max 1 C₁) + A₁ * (Real.log 5 + Real.log (t + 2)) := hlog_le
      _ = (Real.log (4 * max 1 C₁) + A₁ * Real.log 5) + A₁ * Real.log (t + 2) := by ring
      _ ≤ (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 5 + 1) / Real.log 2 * Real.log (t + 2) +
            A₁ * Real.log (t + 2) + Real.log (t + 2) := by linarith
      _ = (K + 1) * Real.log (t + 2) := by dsimp [K]; ring
  calc ((∑ ρ ∈ S, analyticOrderNatAt Z1 ρ : ℕ) : ℝ)
      ≤ Real.log (M / ‖Z1 c‖) / Real.log ((6 : ℝ) / 5) := hjen
    _ ≤ ((K + 1) * Real.log (t + 2)) / Real.log ((6 : ℝ) / 5) := by gcongr
    _ = (K + 1) / Real.log ((6 : ℝ) / 5) * Real.log (t + 2) := by ring

/-! ### Section 3: Borel–Carathéodory partial fraction and horizontal-line avoidance -/

private lemma norm_logDeriv_le_of_nonvanishing_ball {q : ℂ → ℂ} {c s : ℂ} {B : ℝ}
    (hB : 0 < B) (hq_an : AnalyticOnNhd ℂ q (ball c 5)) (hq_ne : ∀ z ∈ ball c 5, q z ≠ 0)
    (hs : s ∈ closedBall c 4) (hbound : ∀ z ∈ ball c 5, Real.log (‖q z‖ / ‖q c‖) ≤ B) :
    ‖logDeriv q s‖ ≤ 36 * B := by
  have hsc : IsSimplyConnected (ball c 5) := by
    have : ContractibleSpace (ball c 5) := Metric.contractibleSpace_ball (by norm_num)
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
    (fun z hz ↦ (hq_an z hz).differentiableWithinAt)
    (by rintro ⟨z, hz, hz0⟩; exact hq_ne z hz hz0)
  set L₀ : ℂ → ℂ := fun w ↦ L (c + w) - L c
  have hL₀_diff : DifferentiableOn ℂ L₀ (ball 0 5) := fun w hw ↦ by
    have hcw : c + w ∈ ball c 5 := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    have hcomp : DifferentiableAt ℂ (fun u ↦ L (c + u)) w :=
      ((hLd (c + w) hcw).differentiableAt (isOpen_ball.mem_nhds hcw)).comp w
        (differentiableAt_id.const_add c)
    exact (hcomp.sub_const (L c)).differentiableWithinAt
  have hL₀_re : Set.MapsTo L₀ (ball 0 5) {z | z.re ≤ B} := fun w hw ↦ by
    have hcw : c + w ∈ ball c 5 := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    have hce : c ∈ ball c 5 := mem_ball_self (by norm_num)
    have hexp : Complex.exp (L₀ w) = q (c + w) / q c := by
      simp only [L₀, Complex.exp_sub]
      rw [show Complex.exp (L (c + w)) = q (c + w) from hLeq hcw,
        show Complex.exp (L c) = q c from hLeq hce]
    have hnorm_exp : Real.exp (L₀ w).re = ‖q (c + w)‖ / ‖q c‖ := by
      rw [← Complex.norm_exp, hexp, norm_div]
    rw [Set.mem_ofPred_eq, ← Real.log_exp (L₀ w).re, hnorm_exp]
    exact hbound (c + w) hcw
  have hL₀_norm : ∀ w ∈ closedBall (0 : ℂ) (9 / 2), ‖L₀ w‖ ≤ 18 * B := fun w hw ↦ by
    have hwn : ‖w‖ ≤ 9 / 2 := by simpa only [mem_closedBall, dist_zero_right] using hw
    have hw5 : w ∈ ball (0 : ℂ) 5 := by rw [mem_ball, dist_zero_right]; linarith
    have hbc := Complex.borelCaratheodory_zero hB hL₀_diff hL₀_re (by norm_num) hw5 (by simp [L₀])
    calc ‖L₀ w‖ ≤ 2 * B * ‖w‖ / (5 - ‖w‖) := hbc
      _ ≤ 2 * B * (9 / 2) / (1 / 2) :=
          div_le_div₀ (by positivity) (by gcongr) (by norm_num) (by linarith)
      _ = 18 * B := by ring
  have hsc_norm : ‖s - c‖ ≤ 4 := by simpa only [mem_closedBall, dist_eq_norm] using hs
  have hsub_cl : closedBall (s - c) (1 / 2) ⊆ ball (0 : ℂ) 5 := fun w hw ↦ by
    have h1 : ‖w - (s - c)‖ ≤ 1 / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hw
    have h2 : ‖w‖ ≤ ‖w - (s - c)‖ + ‖s - c‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w - (s - c)) (s - c)
    rw [mem_ball, dist_zero_right]; linarith
  have hsub_cl' : sphere (s - c) (1 / 2) ⊆ closedBall (0 : ℂ) (9 / 2) := fun w hw ↦ by
    have h1 : ‖w - (s - c)‖ = 1 / 2 := by simpa only [mem_sphere, dist_eq_norm] using hw
    have h2 : ‖w‖ ≤ ‖w - (s - c)‖ + ‖s - c‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w - (s - c)) (s - c)
    rw [mem_closedBall, dist_zero_right]; linarith
  have hdiffcl : DiffContOnCl ℂ L₀ (ball (s - c) (1 / 2)) := by
    have hcl : closure (ball (s - c) (1 / 2)) ⊆ ball (0 : ℂ) 5 := by
      rw [closure_ball _ (by norm_num)]; exact hsub_cl
    exact ⟨hL₀_diff.mono (ball_subset_closedBall.trans hsub_cl), hL₀_diff.continuousOn.mono hcl⟩
  have hderiv_bd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := s - c)
    (R := 1 / 2) (C := 18 * B) (by norm_num) hdiffcl (fun w hw ↦ hL₀_norm w (hsub_cl' hw))
  have hs_ball5 : s ∈ ball c 5 := by rw [mem_ball, dist_eq_norm]; linarith
  have hderiv_L₀ : deriv L₀ (s - c) = deriv L s := by
    have h1 : HasDerivAt L (deriv L s) s :=
      ((hLd s hs_ball5).differentiableAt (isOpen_ball.mem_nhds hs_ball5)).hasDerivAt
    have h1' : HasDerivAt L (deriv L (c + (s - c))) (c + (s - c)) := by
      simpa only [add_sub_cancel] using h1
    have h3 : HasDerivAt L₀ (deriv L (c + (s - c)) * 1) (s - c) :=
      (h1'.comp (s - c) ((hasDerivAt_id (s - c)).const_add c)).sub_const (L c)
    rw [h3.deriv, add_sub_cancel, mul_one]
  have hderiv_L : deriv L s = logDeriv q s :=
    TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hLd hLeq hs_ball5
  rw [← hderiv_L, ← hderiv_L₀]
  calc ‖deriv L₀ (s - c)‖ ≤ 18 * B / (1 / 2) := hderiv_bd
    _ = 36 * B := by ring

private lemma logDeriv_prod_sub_pow {S : Finset ℂ} (m : ℂ → ℕ) {z : ℂ} (hz : ∀ ρ ∈ S, z ≠ ρ) :
    logDeriv (fun w : ℂ ↦ ∏ ρ ∈ S, (w - ρ) ^ m ρ) z = ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ) := by
  induction S using Finset.cons_induction with
  | empty => simp [logDeriv_apply]
  | cons a s has ih =>
    have hza : z ≠ a := hz a (Finset.mem_cons_self a s)
    have hzs : ∀ ρ ∈ s, z ≠ ρ := fun ρ hρ ↦ hz ρ (Finset.mem_cons_of_mem hρ)
    have hfa : (z - a) ^ m a ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hza)
    have hfs : (∏ ρ ∈ s, (z - ρ) ^ m ρ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr (hzs ρ hρ))
    have hda : DifferentiableAt ℂ (fun w : ℂ ↦ (w - a) ^ m a) z := by fun_prop
    have hds : DifferentiableAt ℂ (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) z :=
      DifferentiableAt.fun_finsetProd fun ρ _ ↦ by fun_prop
    have hfn : (fun w : ℂ ↦ ∏ ρ ∈ Finset.cons a s has, (w - ρ) ^ m ρ) =
        (fun w : ℂ ↦ (w - a) ^ m a) * (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) := by
      ext w; simp only [Finset.prod_cons, Pi.mul_apply]
    rw [hfn, logDeriv_mul z hfa hfs hda hds, ih hzs, Finset.sum_cons]
    congr 1
    rw [logDeriv_apply]
    have hderiv : deriv (fun w : ℂ ↦ (w - a) ^ m a) z = (m a : ℂ) * (z - a) ^ (m a - 1) := by simp
    rw [hderiv]
    rcases Nat.eq_zero_or_pos (m a) with hm0 | hmpos
    · simp [hm0]
    · have hsub : z - a ≠ 0 := sub_ne_zero.mpr hza
      have hpow : (z - a) ^ m a = (z - a) ^ (m a - 1) * (z - a) := by
        rw [← pow_succ, Nat.sub_add_cancel hmpos]
      rw [hpow]; field_simp [hsub, pow_ne_zero _ hsub]

private lemma norm_Z1_quotient_ball_bound {t C₁ A₁ : ℝ} {q : ℂ → ℂ} {S : Finset ℂ}
    (ht26 : 26 ≤ t) (hA₁ : 0 ≤ A₁)
    (hstrip : ∀ z : ℂ, |z.re| ≤ 8 → 20 ≤ z.im → ‖Z1 z‖ ≤ C₁ * (2 + z.im) ^ A₁)
    (hS : ∀ ρ : ℂ, ρ ∈ S ↔ ρ ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) 5 ∧ Z1 ρ = 0)
    (hq_an : AnalyticOnNhd ℂ q {z : ℂ | 0 < z.im})
    (hprod : ∀ z : ℂ, 0 < z.im →
      Z1 z = (∏ ρ ∈ S, (z - ρ) ^ analyticOrderNatAt Z1 ρ) * q z) :
    ∀ z ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) 6,
      ‖q z‖ ≤ max 1 C₁ * (8 + t) ^ A₁ := by
  set c : ℂ := (2 : ℂ) + (t : ℂ) * I
  set P : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (z - ρ) ^ analyticOrderNatAt Z1 ρ
  have hcb6_sub : closedBall c 6 ⊆ {z : ℂ | 0 < z.im} := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    have him : |z.im - t| ≤ 6 := by
      simpa [c, sub_im] using (Complex.abs_im_le_norm (z - c)).trans hz
    change 0 < z.im; linarith [(abs_le.mp him).1]
  have hq_sphere : ∀ z ∈ sphere c 6, ‖q z‖ ≤ max 1 C₁ * (8 + t) ^ A₁ := fun z hz ↦ by
    have hdist : ‖z - c‖ = 6 := by simpa [mem_sphere, dist_eq_norm] using hz
    have hP_ge1 : (1 : ℝ) ≤ ‖P z‖ := by
      rw [norm_prod, show (1 : ℝ) = ∏ _ ∈ S, (1 : ℝ) by simp]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun ρ hρ ↦ ?_
      rw [norm_pow]; refine one_le_pow₀ ?_
      have hρdist : ‖ρ - c‖ ≤ 5 := by
        simpa [mem_closedBall, dist_eq_norm] using ((hS ρ).mp hρ).1
      have htri : ‖z - c‖ ≤ ‖z - ρ‖ + ‖ρ - c‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z - ρ) (ρ - c)
      linarith
    have hPz_ne : P z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hP_ge1; linarith
    have hq_eq : ‖q z‖ = ‖Z1 z‖ / ‖P z‖ := by
      have := congrArg norm (hprod z (hcb6_sub (sphere_subset_closedBall hz)))
      rw [norm_mul] at this
      rw [eq_div_iff (norm_pos_iff.mpr hPz_ne).ne', mul_comm, ← this]
    rw [hq_eq]
    refine (div_le_self (norm_nonneg _) hP_ge1).trans ?_
    have hre : |z.re - 2| ≤ 6 := by
      simpa [c, sub_re] using (Complex.abs_re_le_norm (z - c)).trans hdist.le
    have him : |z.im - t| ≤ 6 := by
      simpa [c, sub_im] using (Complex.abs_im_le_norm (z - c)).trans hdist.le
    have hzim20 : 20 ≤ z.im := by linarith [(abs_le.mp him).1]
    calc ‖Z1 z‖ ≤ C₁ * (2 + z.im) ^ A₁ :=
          hstrip z (by rw [abs_le] at hre ⊢; constructor <;> linarith) hzim20
      _ ≤ max 1 C₁ * (8 + t) ^ A₁ :=
          mul_le_mul (le_max_right _ _)
            (Real.rpow_le_rpow (by linarith) (by linarith [(abs_le.mp him).2]) hA₁)
            (by positivity) (by positivity)
  intro z hz
  have hdiff_on : DifferentiableOn ℂ q (closedBall c 6) := fun w hw ↦
    (hq_an w (hcb6_sub hw)).differentiableWithinAt
  exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (hdiff_on.diffContOnCl_ball subset_rfl)
    (fun w hw ↦ hq_sphere w (Metric.frontier_ball_subset_sphere hw))
    (by rwa [closure_ball c (by norm_num : (6 : ℝ) ≠ 0)])

/-- **Local partial-fraction expansion of `logDeriv Z1`**: on `closedBall (2 + t * I) 4`,
subtracting the zeros in `closedBall (2 + t * I) 5` leaves a remainder bounded by
`O(log (t + 2))`. -/
theorem exists_norm_logDeriv_Z1_sub_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∃ T_bc : ℝ, 25 ≤ T_bc ∧ ∀ (t : ℝ) (s : ℂ), T_bc ≤ t →
      ∀ S : Finset ℂ,
        (∀ ρ : ℂ, ρ ∈ S ↔ ρ ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) 5 ∧ Z1 ρ = 0) →
        s ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) 4 → Z1 s ≠ 0 →
        ‖logDeriv Z1 s - ∑ ρ ∈ S, (analyticOrderNatAt Z1 ρ : ℂ) / (s - ρ)‖ ≤
          C * Real.log (t + 2) := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hstrip⟩ := exists_norm_Z1_le_on_strip
  obtain ⟨T_lb, hT_lb, hcenter⟩ := exists_one_fourth_le_norm_Z1_two_add
  obtain ⟨C₂, hC₂, T_j, hT_j, hcount⟩ := exists_sum_analyticOrderNatAt_Z1_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K₀ : ℝ := (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 5 + 1) / Real.log 2 +
    A₁ + C₂ * Real.log 5 + 1
  refine ⟨36 * K₀, by positivity, max 26 (max T_lb T_j),
    by linarith [le_max_left (26 : ℝ) (max T_lb T_j)], fun t s ht S hS hs hZ1s ↦ ?_⟩
  have ht26 : 26 ≤ t := (le_max_left _ _).trans ht
  have ht_lb : T_lb ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have ht_j : T_j ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  set c : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hc_ge : (1 / 4 : ℝ) ≤ ‖Z1 c‖ := hcenter t ht_lb
  have hc_ne : Z1 c ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hc_ge; norm_num at hc_ge
  have hZ1_nz : ∃ w : ℂ, 0 < w.im ∧ Z1 w ≠ 0 := ⟨c, by simp [c]; linarith, hc_ne⟩
  have hS_im : ∀ ρ ∈ S, 0 < ρ.im := fun ρ hρ ↦ by
    have hmem : ‖ρ - c‖ ≤ 5 := by simpa [mem_closedBall, dist_eq_norm] using ((hS ρ).mp hρ).1
    have him : |ρ.im - t| ≤ 5 := by
      simpa [c, sub_im] using (Complex.abs_im_le_norm (ρ - c)).trans hmem
    linarith [(abs_le.mp him).1]
  obtain ⟨q, hq_an, hprod, hq_ne_S, hq_iff⟩ := exists_analytic_factorization_Z1 S hS_im hZ1_nz
  set P : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (z - ρ) ^ analyticOrderNatAt Z1 ρ
  have hP_diff : Differentiable ℂ P :=
    Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const ρ).pow _
  have hcb6_sub : closedBall c 6 ⊆ {z : ℂ | 0 < z.im} := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    have him : |z.im - t| ≤ 6 := by
      simpa [c, sub_im] using (Complex.abs_im_le_norm (z - c)).trans hz
    change 0 < z.im; linarith [(abs_le.mp him).1]
  have hq_ne5 : ∀ z ∈ closedBall c 5, q z ≠ 0 := fun z hz h0 ↦ by
    by_cases hzS : z ∈ S
    · exact hq_ne_S z hzS h0
    · exact hzS ((hS z).mpr ⟨hz,
        (hq_iff z (hcb6_sub (closedBall_subset_closedBall (by norm_num) hz)) hzS).mp h0⟩)
  have hq_ball6 := norm_Z1_quotient_ball_bound ht26 hA₁ hstrip hS hq_an hprod
  set M : ℝ := max 1 C₁ * (8 + t) ^ A₁
  have hM_pos : 0 < M := by positivity
  set N_S : ℕ := ∑ ρ ∈ S, analyticOrderNatAt Z1 ρ
  have hPc_le : ‖P c‖ ≤ (5 : ℝ) ^ N_S := by
    rw [norm_prod]
    calc ∏ ρ ∈ S, ‖(c - ρ) ^ analyticOrderNatAt Z1 ρ‖
        = ∏ ρ ∈ S, ‖c - ρ‖ ^ analyticOrderNatAt Z1 ρ :=
          Finset.prod_congr rfl fun ρ _ ↦ norm_pow _ _
      _ ≤ ∏ ρ ∈ S, (5 : ℝ) ^ analyticOrderNatAt Z1 ρ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun ρ hρ ↦ by
            have hρd : ‖c - ρ‖ ≤ 5 := by
              rw [norm_sub_rev]
              simpa [mem_closedBall, dist_eq_norm] using ((hS ρ).mp hρ).1
            gcongr
      _ = (5 : ℝ) ^ N_S := by rw [← Finset.prod_pow_eq_pow_sum]
  have hqc_ge : (1 / 4 : ℝ) * (5 : ℝ) ^ (-(N_S : ℝ)) ≤ ‖q c‖ := by
    have hprod_c := congrArg norm (hprod c (hcb6_sub (mem_closedBall_self (by norm_num))))
    rw [norm_mul] at hprod_c
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have h1 : (1 / 4 : ℝ) ≤ (5 : ℝ) ^ N_S * ‖q c‖ := by
      calc (1 / 4 : ℝ) ≤ ‖Z1 c‖ := hc_ge
        _ = ‖P c‖ * ‖q c‖ := hprod_c
        _ ≤ (5 : ℝ) ^ N_S * ‖q c‖ := by gcongr
    calc (1 / 4 : ℝ) * ((5 : ℝ) ^ N_S)⁻¹ = (1 / 4 : ℝ) / (5 : ℝ) ^ N_S := by ring
      _ ≤ ‖q c‖ := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hlogt2_pos : 0 < Real.log (t + 2) := Real.log_pos (by linarith)
  set B_re : ℝ := K₀ * Real.log (t + 2)
  have hratio_log : ∀ z ∈ ball c 5, Real.log (‖q z‖ / ‖q c‖) ≤ B_re := fun z hz ↦ by
    have hz6 : z ∈ closedBall c 6 := mem_closedBall.mpr (by linarith [mem_ball.mp hz])
    have hqc_pos : 0 < ‖q c‖ := norm_pos_iff.mpr (hq_ne5 c (mem_closedBall_self (by norm_num)))
    have hqz_pos : 0 < ‖q z‖ := norm_pos_iff.mpr (hq_ne5 z (ball_subset_closedBall hz))
    have hratio : ‖q z‖ / ‖q c‖ ≤ (4 * max 1 C₁) * (5 * (t + 2)) ^ A₁ * (5 : ℝ) ^ N_S := by
      have h8 : 8 + t ≤ 5 * (t + 2) := by linarith
      calc ‖q z‖ / ‖q c‖ ≤ M / ((1 / 4 : ℝ) * (5 : ℝ) ^ (-(N_S : ℝ))) :=
            div_le_div₀ hM_pos.le (hq_ball6 z hz6) (by positivity) hqc_ge
        _ = (4 * max 1 C₁) * (8 + t) ^ A₁ * (5 : ℝ) ^ N_S := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; dsimp [M]; field_simp
        _ ≤ (4 * max 1 C₁) * (5 * (t + 2)) ^ A₁ * (5 : ℝ) ^ N_S := by gcongr
    have hp1 : (0 : ℝ) < 4 * max 1 C₁ := by positivity
    have hp2 : (0 : ℝ) < 5 * (t + 2) := by positivity
    have hlog_le : Real.log (‖q z‖ / ‖q c‖) ≤
        Real.log (4 * max 1 C₁) + A₁ * (Real.log 5 + Real.log (t + 2)) +
          (N_S : ℝ) * Real.log 5 := by
      calc Real.log (‖q z‖ / ‖q c‖)
          ≤ Real.log ((4 * max 1 C₁) * (5 * (t + 2)) ^ A₁ * (5 : ℝ) ^ N_S) :=
            Real.log_le_log (div_pos hqz_pos hqc_pos) hratio
        _ = Real.log ((4 * max 1 C₁) * (5 * (t + 2)) ^ A₁) + Real.log ((5 : ℝ) ^ N_S) :=
            Real.log_mul (by positivity) (by positivity)
        _ = Real.log (4 * max 1 C₁) + Real.log ((5 * (t + 2)) ^ A₁) + (N_S : ℝ) * Real.log 5 := by
            rw [Real.log_mul hp1.ne' (Real.rpow_pos_of_pos hp2 _).ne', Real.log_pow]
        _ = Real.log (4 * max 1 C₁) + A₁ * (Real.log 5 + Real.log (t + 2)) +
              (N_S : ℝ) * Real.log 5 := by
            rw [Real.log_rpow hp2, Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) (by positivity)]
    have hlog_ge : Real.log 2 ≤ Real.log (t + 2) := Real.log_le_log zero_lt_two (by linarith)
    have h1 : Real.log (4 * max 1 C₁) + A₁ * Real.log 5 ≤
        (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 5 + 1) / Real.log 2 * Real.log (t + 2) := by
      have hrat : (1 : ℝ) ≤ Real.log (t + 2) / Real.log 2 := (one_le_div hlog2).mpr hlog_ge
      have hnn : 0 ≤ |Real.log (4 * max 1 C₁)| + A₁ * Real.log 5 + 1 := by
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5); positivity
      have hmul := mul_le_mul_of_nonneg_left hrat hnn
      have hle_abs := le_abs_self (Real.log (4 * max 1 C₁))
      have hmul' : (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 5 + 1) / Real.log 2 *
          Real.log (t + 2) = (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 5 + 1) *
          (Real.log (t + 2) / Real.log 2) := by ring
      linarith
    have hN_mul : (N_S : ℝ) * Real.log 5 ≤ C₂ * Real.log 5 * Real.log (t + 2) := by
      have h5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
      calc (N_S : ℝ) * Real.log 5 ≤ (C₂ * Real.log (t + 2)) * Real.log 5 :=
            mul_le_mul_of_nonneg_right (hcount t ht_j S hS) h5
        _ = C₂ * Real.log 5 * Real.log (t + 2) := by ring
    calc Real.log (‖q z‖ / ‖q c‖)
        ≤ Real.log (4 * max 1 C₁) + A₁ * (Real.log 5 + Real.log (t + 2)) +
            (N_S : ℝ) * Real.log 5 := hlog_le
      _ ≤ (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 5 + 1) / Real.log 2 * Real.log (t + 2) +
            A₁ * Real.log (t + 2) + C₂ * Real.log 5 * Real.log (t + 2) + Real.log (t + 2) := by
          linarith
      _ = B_re := by dsimp [B_re, K₀]; ring
  have hbd := norm_logDeriv_le_of_nonvanishing_ball (mul_pos (by positivity) hlogt2_pos)
    (hq_an.mono fun z hz ↦ hcb6_sub (mem_closedBall.mpr (by linarith [mem_ball.mp hz])))
    (fun z hz ↦ hq_ne5 z (ball_subset_closedBall hz)) hs hratio_log
  have hs_notS : ∀ ρ ∈ S, s ≠ ρ := fun ρ hρ hEq ↦ hZ1s (hEq ▸ ((hS ρ).mp hρ).2)
  have hPs_ne : P s ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr (hs_notS ρ hρ))
  have hs_ball5 : s ∈ closedBall c 5 := closedBall_subset_closedBall (by norm_num) hs
  have hs_im : 0 < s.im := hcb6_sub (closedBall_subset_closedBall (by norm_num) hs_ball5)
  have hlog_prod : logDeriv Z1 s = logDeriv P s + logDeriv q s := by
    have hev : Z1 =ᶠ[𝓝 s] fun z ↦ P z * q z := by
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hs_im] with z hz
      exact hprod z hz
    rw [logDeriv_apply, hev.deriv_eq, hev.self_of_nhds, ← logDeriv_apply,
      logDeriv_fun_mul s hPs_ne (hq_ne5 s hs_ball5) (hP_diff s)
        (hq_an s hs_im).differentiableAt]
  have hident :
      logDeriv Z1 s - ∑ ρ ∈ S, (analyticOrderNatAt Z1 ρ : ℂ) / (s - ρ) = logDeriv q s := by
    rw [hlog_prod, logDeriv_prod_sub_pow (analyticOrderNatAt Z1) hs_notS]; ring
  rw [hident]
  calc ‖logDeriv q s‖ ≤ 36 * B_re := hbd
    _ = 36 * K₀ * Real.log (t + 2) := by dsimp [B_re]; ring

/-- Horizontal-line avoidance and `(log T)²` upper bound for `logDeriv Z1`: for all sufficiently
large `T`, there exists `T' ∈ [T, T + 1]` such that `Z1 (σ + T' * I) ≠ 0` and
`‖logDeriv Z1 (σ + T' * I)‖ ≤ C * (Real.log T) ^ 2` uniformly for `σ ∈ [-1, 2]`. -/
theorem exists_horizontal_line_logDeriv_Z1_le :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 10 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ∃ T' ∈ Set.Icc T (T + 1),
        (∀ σ ∈ Set.Icc (-1 : ℝ) 2, Z1 ((σ : ℂ) + (T' : ℂ) * I) ≠ 0) ∧
        (∀ σ ∈ Set.Icc (-1 : ℝ) 2,
          ‖logDeriv Z1 ((σ : ℂ) + (T' : ℂ) * I)‖ ≤ C * (Real.log T) ^ 2) := by
  obtain ⟨C₁, hC₁, T_bc, hT_bc, hpf⟩ := exists_norm_logDeriv_Z1_sub_sum_le
  obtain ⟨C₂, hC₂, T_j, hT_j, hcount⟩ := exists_sum_analyticOrderNatAt_Z1_le
  obtain ⟨T_lb, hT_lb, hcenter⟩ := exists_one_fourth_le_norm_Z1_two_add
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_big : ℝ := (2 * C₁) / Real.log 2 + (2 * C₂) * (8 * C₂ + 4 / Real.log 2)
  refine ⟨C_big, by positivity, max 26 (max T_bc (max T_j T_lb)),
    by linarith [le_max_left (26 : ℝ) (max T_bc (max T_j T_lb))], fun T hT ↦ ?_⟩
  have hT26 : 26 ≤ T := (le_max_left _ _).trans hT
  have hT_bc' : T_bc ≤ T + 1 / 2 :=
    le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans hT) (by linarith)
  have hT_j' : T_j ≤ T + 1 / 2 :=
    le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans
      ((le_max_right _ _).trans hT)) (by linarith)
  have hT_lb' : T_lb ≤ T + 1 / 2 :=
    le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans
      ((le_max_right _ _).trans hT)) (by linarith)
  set c : ℂ := (2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * I
  have hc_nz : Z1 c ≠ 0 := fun h0 ↦ by
    have := hcenter (T + 1 / 2) hT_lb'; rw [h0, norm_zero] at this; norm_num at this
  obtain ⟨S, hS⟩ := exists_Z1ZerosInClosedBall c 5 (by simp [c]; linarith)
    ⟨c, by simp [c]; linarith, hc_nz⟩
  obtain ⟨T', hT'mem, hT'gap⟩ :=
    Complex.exists_mem_Icc_abs_sub_ge S (fun ρ ↦ ρ.im) (by linarith : T + 1 / 4 < T + 3 / 4)
  have hT'lo : T ≤ T' := by linarith [hT'mem.1]
  have hT'hi : T' ≤ T + 1 := by linarith [hT'mem.2]
  have hball4 : ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
      ((σ : ℂ) + (T' : ℂ) * I) ∈ closedBall c 4 := fun σ hσ ↦ by
    rw [mem_closedBall, dist_eq_norm]
    have hre : |((σ : ℂ) + (T' : ℂ) * I - c).re| ≤ 3 := by
      simp [c, abs_le]; constructor <;> linarith [hσ.1, hσ.2]
    have him : |((σ : ℂ) + (T' : ℂ) * I - c).im| ≤ 1 / 4 := by
      simp [c, abs_le]; constructor <;> linarith [hT'mem.1, hT'mem.2]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have hno_zero : ∀ σ ∈ Set.Icc (-1 : ℝ) 2, Z1 ((σ : ℂ) + (T' : ℂ) * I) ≠ 0 :=
    fun σ hσ hZ ↦ by
      have hmem : ((σ : ℂ) + (T' : ℂ) * I) ∈ S :=
        (hS _).mpr ⟨closedBall_subset_closedBall (by norm_num) (hball4 σ hσ), hZ⟩
      have hg := hT'gap _ hmem
      simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
        zero_add, add_zero, sub_self, abs_zero] at hg
      have hpos : (0 : ℝ) < (T + 3 / 4 - (T + 1 / 4)) / (2 * ((S.card : ℝ) + 1)) :=
        div_pos (by linarith) (by positivity)
      linarith
  refine ⟨T', ⟨hT'lo, hT'hi⟩, hno_zero, fun σ hσ ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (T' : ℂ) * I
  have hpf_s := hpf (T + 1 / 2) s hT_bc' S hS (hball4 σ hσ) (hno_zero σ hσ)
  have hlogT_ge : Real.log 2 ≤ Real.log T := Real.log_le_log zero_lt_two (by linarith)
  have hlogT_pos : 0 < Real.log T := hlog2.trans_le hlogT_ge
  have hlog_shift : Real.log (T + 1 / 2 + 2) ≤ 2 * Real.log T := by
    have hle : T + 1 / 2 + 2 ≤ T ^ 2 := by nlinarith
    exact (Real.log_le_log (by positivity) hle).trans (by rw [Real.log_pow]; norm_num)
  have hsum_ord : ((∑ ρ ∈ S, analyticOrderNatAt Z1 ρ : ℕ) : ℝ) ≤ 2 * C₂ * Real.log T :=
    (hcount (T + 1 / 2) hT_j' S hS).trans (by nlinarith)
  have hcard_le : (S.card : ℝ) ≤ 2 * C₂ * Real.log T := by
    have hle : S.card ≤ ∑ ρ ∈ S, analyticOrderNatAt Z1 ρ := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun ρ hρ ↦ Nat.pos_of_ne_zero fun h0 ↦ ?_
      have hZ0 := ((hS ρ).mp hρ).2
      have him_pos : 0 < ρ.im := by
        have hmem : ‖ρ - c‖ ≤ 5 := by simpa [mem_closedBall, dist_eq_norm] using ((hS ρ).mp hρ).1
        have him : |ρ.im - (T + 1 / 2)| ≤ 5 := by
          simpa [c, sub_im] using (Complex.abs_im_le_norm (ρ - c)).trans hmem
        linarith [(abs_le.mp him).1]
      have hnt := analyticOnNhd_Z1_upperHalf.analyticOrderAt_ne_top_of_isPreconnected
        (convex_halfSpace_im_gt 0).isPreconnected (by change 0 < c.im; simp [c]; linarith)
        him_pos (by simp [(analyticOnNhd_Z1_upperHalf c (by change 0 < c.im; simp [c]; linarith))
          |>.analyticOrderAt_eq_zero.mpr hc_nz])
      have heq0 : analyticOrderAt Z1 ρ = 0 := by
        rw [← ENat.natCast_toNat hnt]; change ((analyticOrderNatAt Z1 ρ : ℕ) : ℕ∞) = 0; simp [h0]
      exact ((analyticOnNhd_Z1_upperHalf ρ him_pos).analyticOrderAt_eq_zero.mp heq0) hZ0
    exact (Nat.cast_le.mpr hle).trans hsum_ord
  set δ₀ : ℝ := (T + 3 / 4 - (T + 1 / 4)) / (2 * ((S.card : ℝ) + 1))
  have hδ₀_eq : δ₀ = 1 / (4 * ((S.card : ℝ) + 1)) := by
    dsimp [δ₀]; field_simp; ring
  have hδ₀_pos : 0 < δ₀ := by rw [hδ₀_eq]; positivity
  have hsum_bd : ‖∑ ρ ∈ S, (analyticOrderNatAt Z1 ρ : ℂ) / (s - ρ)‖ ≤
      (1 / δ₀) * (2 * C₂ * Real.log T) := by
    calc ‖∑ ρ ∈ S, (analyticOrderNatAt Z1 ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ S, ‖(analyticOrderNatAt Z1 ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, (1 / δ₀) * (analyticOrderNatAt Z1 ρ : ℝ) := Finset.sum_le_sum fun ρ hρ ↦ by
          have hdist : δ₀ ≤ ‖s - ρ‖ := by
            have him_le : |T' - ρ.im| ≤ ‖s - ρ‖ := by
              simpa [s, sub_im] using Complex.abs_im_le_norm (s - ρ)
            exact (hT'gap ρ hρ).trans him_le
          rw [norm_div, Complex.norm_natCast]
          calc (analyticOrderNatAt Z1 ρ : ℝ) / ‖s - ρ‖ ≤ (analyticOrderNatAt Z1 ρ : ℝ) / δ₀ :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) hδ₀_pos hdist
            _ = (1 / δ₀) * (analyticOrderNatAt Z1 ρ : ℝ) := by ring
      _ = (1 / δ₀) * ((∑ ρ ∈ S, analyticOrderNatAt Z1 ρ : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]; push_cast; rfl
      _ ≤ (1 / δ₀) * (2 * C₂ * Real.log T) := by gcongr
  have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log T := by
    rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogT_ge
  have hinv_δ : 1 / δ₀ ≤ (8 * C₂ + 4 / Real.log 2) * Real.log T := by
    rw [hδ₀_eq, one_div_one_div]
    have h4 : (4 : ℝ) ≤ (4 / Real.log 2) * Real.log T := by
      have := mul_le_mul_of_nonneg_left h1_le (by norm_num : (0 : ℝ) ≤ 4)
      linarith [show 4 * (1 / Real.log 2 * Real.log T) = 4 / Real.log 2 * Real.log T by ring]
    nlinarith
  have hterm1 : C₁ * Real.log (T + 1 / 2 + 2) ≤ ((2 * C₁) / Real.log 2) * (Real.log T) ^ 2 := by
    have hlog_sq : Real.log T ≤ (1 / Real.log 2) * (Real.log T) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1_le hlogT_pos.le
      linarith [sq (Real.log T)]
    calc C₁ * Real.log (T + 1 / 2 + 2) ≤ (2 * C₁) * Real.log T := by nlinarith
      _ ≤ (2 * C₁) * ((1 / Real.log 2) * (Real.log T) ^ 2) := by gcongr
      _ = (2 * C₁) / Real.log 2 * (Real.log T) ^ 2 := by ring
  have hterm2 : (1 / δ₀) * (2 * C₂ * Real.log T) ≤
      (2 * C₂) * (8 * C₂ + 4 / Real.log 2) * (Real.log T) ^ 2 := by
    calc (1 / δ₀) * (2 * C₂ * Real.log T)
        ≤ ((8 * C₂ + 4 / Real.log 2) * Real.log T) * (2 * C₂ * Real.log T) := by gcongr
      _ = (2 * C₂) * (8 * C₂ + 4 / Real.log 2) * (Real.log T) ^ 2 := by ring
  have htri := norm_add_le
    (logDeriv Z1 s - ∑ ρ ∈ S, (analyticOrderNatAt Z1 ρ : ℂ) / (s - ρ))
    (∑ ρ ∈ S, (analyticOrderNatAt Z1 ρ : ℂ) / (s - ρ))
  rw [sub_add_cancel] at htri
  dsimp [C_big]
  linarith

end Papers.arxiv_2411_05573
