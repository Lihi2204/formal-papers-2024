module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Sharp pointwise estimate of
   $\alpha-$harmonic functions", arXiv:2402.16062, https://arxiv.org/abs/2402.16062. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16062.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.Binomial

import PaperLib.Analysis.SpecialFunctions.CosinePower
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Hypergeometric Means, Parseval Series, and Normalization Constants

Cosine-power integrals, Gaussian hypergeometric representation, Parseval series expansion,
monotonicity in the radius $r \in [0, 1]$, boundary evaluation at $r = 1$, and normalization
identities for David Kalaj, *Sharp pointwise estimate of $\alpha$-harmonic functions*
(`arXiv:2402.16062`), proved entirely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_16062.integral_abs_cos_rpow_zero_two_pi`,
  `Papers.arxiv_2402_16062.integral_cos_pow_zero_two_pi`:
  cosine-power integrals on $[0, 2\pi]$.
* `Papers.arxiv_2402_16062.integral_one_add_sq_add_two_mul_cos_rpow_eq_hypergeom`:
  hypergeometric evaluation of the circular mean of $(1 + r^2 + 2r \cos s)^m$.
* `Papers.arxiv_2402_16062.integral_one_add_sq_add_two_mul_cos_rpow_eq_tsum`,
  `Papers.arxiv_2402_16062.integral_two_add_two_mul_cos_rpow`,
  `Papers.arxiv_2402_16062.tsum_choose_sq_eq`:
  Parseval series $\sum_{n=0}^\infty \binom{m}{n}^2 r^{2n}$ and Gauss summation match at $r = 1$.
* `Papers.arxiv_2402_16062.monotoneOn_integral_one_add_sq_add_two_mul_cos_rpow`,
  `Papers.arxiv_2402_16062.integral_one_add_sq_add_two_mul_cos_rpow_le_one`,
  `Papers.arxiv_2402_16062.integral_one_add_sq_add_two_mul_cos_rpow_lt_one`,
  `Papers.arxiv_2402_16062.tendsto_integral_one_add_sq_add_two_mul_cos_rpow_one`:
  monotonicity, strictness for $m \ne 0$, and $r \to 1^-$ limit for $m > -1/2$.
* `Papers.arxiv_2402_16062.alphaPoissonNormConst_mul_integral_two_add_two_mul_cos`,
  `Papers.arxiv_2402_16062.alphaPoissonNormConst_mul_integral_le_one`,
  `Papers.arxiv_2402_16062.alphaPoissonNormConst_mul_integral_lt_one`,
  `Papers.arxiv_2402_16062.tendsto_alphaPoissonNormConst_mul_integral_one`:
  normalization identity and strict bounds for $c_\alpha$.

## Source correspondence

* `main.tex` (`arXiv:2402.16062`):
  - Section 1 (`c_\alpha` normalization, `L202`):
    `alphaPoissonNormConst_mul_integral_two_add_two_mul_cos`,
    `tendsto_alphaPoissonNormConst_mul_integral_one`.
  - Section 1 (`\label{const}`, `L241`) and Section 2 (`L271`):
    `integral_abs_cos_rpow_zero_two_pi`, `integral_cos_pow_zero_two_pi`.
  - Section 2 (`\label{bealr}`, `L271–274`):
    `integral_one_add_sq_add_two_mul_cos_rpow_eq_hypergeom`,
    `integral_one_add_sq_add_two_mul_cos_rpow_eq_tsum`,
    `integral_two_add_two_mul_cos_rpow`, `tsum_choose_sq_eq`,
    `monotoneOn_integral_one_add_sq_add_two_mul_cos_rpow`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Papers.arxiv_2402_16062

/-! ### 1. Cosine-Power Integrals -/

section CosinePowerIntegrals

private lemma intervalIntegrable_abs_cos_rpow_zero_pi_div_two {q : ℝ} (hq : -1 < q) :
    IntervalIntegrable (fun s : ℝ ↦ |Real.cos s| ^ q) volume 0 (π / 2) := by
  have hpi : 0 ≤ π / 2 := by positivity
  have hbase : IntervalIntegrable (fun s : ℝ ↦ (Real.cos s) ^ q) volume 0 (π / 2) :=
    Real.intervalIntegrable_cos_rpow hq ⟨by linarith, hpi⟩ ⟨by linarith, le_rfl⟩
  refine hbase.congr fun s hs ↦ ?_
  rw [uIoc_of_le hpi] at hs
  have hcos : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], hs.2⟩
  rw [abs_of_nonneg hcos]

private lemma integral_abs_cos_rpow_zero_pi_div_two {q : ℝ} (hq : -1 < q) :
    ∫ s in (0 : ℝ)..(π / 2), |Real.cos s| ^ q =
      (1 / 2) * ProbabilityTheory.beta ((q + 1) / 2) (1 / 2) := by
  have hpi : 0 ≤ π / 2 := by positivity
  have hcongr : ∫ s in (0 : ℝ)..(π / 2), |Real.cos s| ^ q =
      ∫ s in (0 : ℝ)..(π / 2), (Real.cos s) ^ q := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hpi] at hs
    rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], hs.2⟩)]
  rw [hcongr, Real.integral_cos_rpow_zero_pi_div_two hq]

private lemma intervalIntegrable_abs_cos_rpow_zero_pi {q : ℝ} (hq : -1 < q) :
    IntervalIntegrable (fun s : ℝ ↦ |Real.cos s| ^ q) volume 0 π := by
  have h1 := intervalIntegrable_abs_cos_rpow_zero_pi_div_two hq
  have h2 : IntervalIntegrable (fun s : ℝ ↦ |Real.cos s| ^ q) volume (π / 2) π := by
    have hc := h1.comp_sub_left π
    have hsub : (fun x : ℝ ↦ |Real.cos (π - x)| ^ q) = fun x : ℝ ↦ |Real.cos x| ^ q := by
      ext x; simp [Real.cos_pi_sub]
    rw [show π - 0 = π by ring, show π - π / 2 = π / 2 by ring] at hc
    exact (by simpa [hsub] using hc.symm)
  exact h1.trans h2

private lemma integral_abs_cos_rpow_zero_pi {q : ℝ} (hq : -1 < q) :
    ∫ s in (0 : ℝ)..π, |Real.cos s| ^ q = ProbabilityTheory.beta ((q + 1) / 2) (1 / 2) := by
  have h1 := intervalIntegrable_abs_cos_rpow_zero_pi_div_two hq
  have h2 : IntervalIntegrable (fun s : ℝ ↦ |Real.cos s| ^ q) volume (π / 2) π := by
    have hc := h1.comp_sub_left π
    have hsub : (fun x : ℝ ↦ |Real.cos (π - x)| ^ q) = fun x : ℝ ↦ |Real.cos x| ^ q := by
      ext x; simp [Real.cos_pi_sub]
    rw [show π - 0 = π by ring, show π - π / 2 = π / 2 by ring] at hc
    exact (by simpa [hsub] using hc.symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hsym : ∫ s in (π / 2)..π, |Real.cos s| ^ q =
      ∫ s in (0 : ℝ)..(π / 2), |Real.cos s| ^ q := by
    have hc := intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ |Real.cos s| ^ q) π
      (a := (0 : ℝ)) (b := π / 2)
    simp only [Real.cos_pi_sub, abs_neg, sub_zero, show π - π / 2 = π / 2 by ring] at hc
    exact hc.symm
  rw [hsym, integral_abs_cos_rpow_zero_pi_div_two hq]
  ring

/-- Normalized cosine-power integral on $[0, 2\pi]$: for every $q > -1$,
$$\frac{1}{2\pi}\int_0^{2\pi} |\cos s|^q\,ds =
  \frac{\Gamma\bigl(\frac{1+q}{2}\bigr)}{\sqrt{\pi}\,\Gamma\bigl(\frac{2+q}{2}\bigr)}.$$ -/
theorem integral_abs_cos_rpow_zero_two_pi {q : ℝ} (hq : -1 < q) :
    (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), |Real.cos s| ^ q =
      Real.Gamma ((1 + q) / 2) / (Real.sqrt π * Real.Gamma ((2 + q) / 2)) := by
  have h1 := intervalIntegrable_abs_cos_rpow_zero_pi hq
  have h2 : IntervalIntegrable (fun s : ℝ ↦ |Real.cos s| ^ q) volume π (2 * π) := by
    have hc := h1.comp_sub_right π
    have hsub : (fun x : ℝ ↦ |Real.cos (x - π)| ^ q) = fun x : ℝ ↦ |Real.cos x| ^ q := by
      ext x; simp [Real.cos_sub_pi]
    rw [zero_add, show π + π = 2 * π by ring] at hc
    exact (by simpa [hsub] using hc)
  have hsplit : ∫ s in (0 : ℝ)..(2 * π), |Real.cos s| ^ q =
      2 * ProbabilityTheory.beta ((q + 1) / 2) (1 / 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hshift : ∫ s in π..(2 * π), |Real.cos s| ^ q = ∫ s in (0 : ℝ)..π, |Real.cos s| ^ q := by
      have hc := intervalIntegral.integral_comp_add_right (fun s : ℝ ↦ |Real.cos s| ^ q) π
        (a := (0 : ℝ)) (b := π)
      simp only [Real.cos_add_pi, abs_neg, zero_add, show π + π = 2 * π by ring] at hc
      exact hc.symm
    rw [hshift, integral_abs_cos_rpow_zero_pi hq]
    ring
  rw [hsplit, ProbabilityTheory.beta, Real.Gamma_one_half_eq]
  have hsq : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt Real.pi_pos.le
  have hsqrt_ne : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi_ne : π ≠ 0 := Real.pi_ne_zero
  have ha1 : (q + 1) / 2 = (1 + q) / 2 := by ring
  have ha2 : (1 + q) / 2 + 1 / 2 = (2 + q) / 2 := by ring
  rw [ha1, ha2]
  field_simp [hsqrt_ne, hpi_ne]
  rw [Real.sq_sqrt Real.pi_pos.le]
  ring

/-- Integral of $\cos^n s$ over $[0, 2\pi]$ for every $n \in \mathbb{N}$:
$$\int_0^{2\pi} \cos^n s\,ds =
  \frac{(1 + (-1)^n)\sqrt{\pi}\,\Gamma((1+n)/2)}{\Gamma((2+n)/2)}.$$ -/
theorem integral_cos_pow_zero_two_pi (n : ℕ) :
    ∫ s in (0 : ℝ)..(2 * π), Real.cos s ^ n =
      (1 + (-1 : ℝ) ^ n) * Real.sqrt π * Real.Gamma ((1 + (n : ℝ)) / 2) /
        Real.Gamma ((2 + (n : ℝ)) / 2) := by
  rcases Nat.even_or_odd n with hn | hn
  · have hpow : ∀ s : ℝ, Real.cos s ^ n = |Real.cos s| ^ (n : ℝ) := fun s ↦ by
      rw [Real.rpow_natCast, hn.pow_abs]
    simp_rw [hpow]
    have hq : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have habs := integral_abs_cos_rpow_zero_two_pi hq
    have hint : ∫ s in (0 : ℝ)..(2 * π), |Real.cos s| ^ (n : ℝ) =
        2 * π * (Real.Gamma ((1 + (n : ℝ)) / 2) /
          (Real.sqrt π * Real.Gamma ((2 + (n : ℝ)) / 2))) := by
      have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
      calc ∫ s in (0 : ℝ)..(2 * π), |Real.cos s| ^ (n : ℝ)
          = (2 * π) * ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), |Real.cos s| ^ (n : ℝ)) := by
            field_simp [h2pi]
        _ = _ := by rw [habs]
    rw [hint, hn.neg_one_pow]
    have hsq : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt Real.pi_pos.le
    have hsqrt_ne : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hG_ne : Real.Gamma ((2 + (n : ℝ)) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [hsqrt_ne, hG_ne]
    nlinarith [hsq]
  · have h1 : IntervalIntegrable (fun s : ℝ ↦ Real.cos s ^ n) volume 0 π :=
      (Real.continuous_cos.pow n).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun s : ℝ ↦ Real.cos s ^ n) volume π (2 * π) :=
      (Real.continuous_cos.pow n).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hn.neg_one_pow]
    have hshift : ∫ s in π..(2 * π), Real.cos s ^ n = -(∫ s in (0 : ℝ)..π, Real.cos s ^ n) := by
      have hc := intervalIntegral.integral_comp_add_right (fun s : ℝ ↦ Real.cos s ^ n) π
        (a := (0 : ℝ)) (b := π)
      simp only [Real.cos_add_pi, zero_add, show π + π = 2 * π by ring, hn.neg_pow,
        intervalIntegral.integral_neg] at hc
      exact hc.symm
    rw [hshift]
    ring

end CosinePowerIntegrals

/-! ### 2. Binomial and Pochhammer Identities -/

section BinomialPochhammer

private lemma choose_succ_right_eq (m : ℝ) (n : ℕ) :
    Ring.choose m (n + 1) = Ring.choose m n * (m - n) / (n + 1 : ℝ) := by
  have hfac : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h1 : ((n + 1).factorial : ℝ) * Ring.choose m (n + 1) =
      (descPochhammer ℤ (n + 1)).smeval m := by
    simpa [nsmul_eq_mul] using (Ring.descPochhammer_eq_factorial_smul_choose m (n + 1)).symm
  have h0 : (n.factorial : ℝ) * Ring.choose m n = (descPochhammer ℤ n).smeval m := by
    simpa [nsmul_eq_mul] using (Ring.descPochhammer_eq_factorial_smul_choose m n).symm
  have hstep : (descPochhammer ℤ (n + 1)).smeval m =
      (descPochhammer ℤ n).smeval m * (m - n) := by
    rw [descPochhammer_succ_right]
    simp [Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast]
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hn1]
  have hmul : (n.factorial : ℝ) * (Ring.choose m (n + 1) * (n + 1 : ℝ)) =
      (n.factorial : ℝ) * (Ring.choose m n * (m - n)) := by
    calc (n.factorial : ℝ) * (Ring.choose m (n + 1) * (n + 1 : ℝ))
        = ((n + 1).factorial : ℝ) * Ring.choose m (n + 1) := by rw [hfac]; ring
      _ = (descPochhammer ℤ n).smeval m * (m - n) := by rw [h1, hstep]
      _ = (n.factorial : ℝ) * (Ring.choose m n * (m - n)) := by rw [← h0]; ring
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) hmul

private lemma choose_eq_neg_one_pow_mul_ascPochhammer (m : ℝ) (n : ℕ) :
    Ring.choose m n = (-1 : ℝ) ^ n * (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (-m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [choose_succ_right_eq, ih, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, Nat.factorial_succ]
    push_cast
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn1, hnf]
    ring

private lemma choose_sq_eq_ordinaryHypergeometricCoefficient (m : ℝ) (n : ℕ) :
    (Ring.choose m n) ^ 2 = ordinaryHypergeometricCoefficient (-m) (-m) 1 n := by
  rw [choose_eq_neg_one_pow_mul_ascPochhammer, ordinaryHypergeometricCoefficient,
    ascPochhammer_eval_one]
  have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc ((-1 : ℝ) ^ n * (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (-m)) ^ 2
      = ((-1 : ℝ) ^ n) ^ 2 * ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (-m) *
          (ascPochhammer ℝ n).eval (-m) * (n.factorial : ℝ)⁻¹) := by ring
    _ = _ := by rw [hsq, one_mul]

private lemma choose_two_mul_gamma_ratio (m : ℝ) (k : ℕ) :
    Ring.choose m (2 * k) *
        (Real.Gamma ((1 + ((2 * k : ℕ) : ℝ)) / 2) /
          (Real.sqrt π * Real.Gamma ((2 + ((2 * k : ℕ) : ℝ)) / 2))) =
      ordinaryHypergeometricCoefficient (1 / 2 - m / 2) (-m / 2) 1 k := by
  induction k with
  | zero =>
    have hsqrt : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2 : (2 : ℝ) / 2 = 1 := by norm_num
    simp only [Nat.mul_zero, Ring.choose_zero_right, Nat.cast_zero, add_zero, one_mul,
      h2, Real.Gamma_one, mul_one, Real.Gamma_one_half_eq,
      ordinaryHypergeometricCoefficient, Nat.factorial_zero, Nat.cast_one, inv_one,
      ascPochhammer_zero, Polynomial.eval_one]
    exact div_self hsqrt
  | succ k ih =>
    have hchoose : Ring.choose m (2 * (k + 1)) =
        Ring.choose m (2 * k) * (m - (2 * k : ℕ)) * (m - ((2 * k + 1 : ℕ) : ℝ)) /
          (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ)) := by
      have h1 := choose_succ_right_eq m (2 * k)
      have h2 := choose_succ_right_eq m (2 * k + 1)
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, h2, h1]
      push_cast
      have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have h2k2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      field_simp [h2k1, h2k2]
      ring
    have hG1 : Real.Gamma ((1 + ((2 * (k + 1) : ℕ) : ℝ)) / 2) =
        ((1 + ((2 * k : ℕ) : ℝ)) / 2) * Real.Gamma ((1 + ((2 * k : ℕ) : ℝ)) / 2) := by
      have heq : (1 + ((2 * (k + 1) : ℕ) : ℝ)) / 2 = (1 + ((2 * k : ℕ) : ℝ)) / 2 + 1 := by
        push_cast; ring
      rw [heq, Real.Gamma_add_one (by positivity)]
    have hG2 : Real.Gamma ((2 + ((2 * (k + 1) : ℕ) : ℝ)) / 2) =
        ((2 + ((2 * k : ℕ) : ℝ)) / 2) * Real.Gamma ((2 + ((2 * k : ℕ) : ℝ)) / 2) := by
      have heq : (2 + ((2 * (k + 1) : ℕ) : ℝ)) / 2 = (2 + ((2 * k : ℕ) : ℝ)) / 2 + 1 := by
        push_cast; ring
      rw [heq, Real.Gamma_add_one (by positivity)]
    have hhyp : ordinaryHypergeometricCoefficient (1 / 2 - m / 2) (-m / 2) 1 (k + 1) =
        ordinaryHypergeometricCoefficient (1 / 2 - m / 2) (-m / 2) 1 k *
          ((1 / 2 - m / 2 + (k : ℝ)) * (-m / 2 + (k : ℝ)) / ((k + 1 : ℝ) ^ 2)) := by
      simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_right,
        ascPochhammer_eval_one, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, Nat.factorial_succ]
      push_cast
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk1, hkf]
      ring
    rw [hhyp, ← ih, hchoose, hG1, hG2]
    have hsqrt : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hG2_ne : Real.Gamma ((2 + ((2 * k : ℕ) : ℝ)) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h2k2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp [hsqrt, hG2_ne, hk1, h2k1, h2k2]
    ring

private lemma summable_abs_choose_mul_pow (m : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Summable fun n : ℕ ↦ |Ring.choose m n| * u ^ n := by
  have hu_mem : u ∈ Metric.eball (0 : ℝ) (binomialSeries ℝ m).radius := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_of_nonneg hu0]
    refine lt_of_lt_of_le ?_ binomialSeries_radius_ge_one
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hu1
  have hsum := (binomialSeries ℝ m).summable_norm_apply hu_mem
  refine hsum.congr fun n ↦ ?_
  rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, Real.norm_eq_abs,
    abs_mul, abs_pow, abs_of_nonneg hu0]

private lemma gamma_duplication_ratio {m : ℝ} (hm : -1 / 2 < m) :
    Real.Gamma (1 + 2 * m) / Real.Gamma (1 + m) ^ 2 =
      2 ^ (2 * m) * Real.Gamma (m + 1 / 2) / (Real.sqrt π * Real.Gamma (m + 1)) := by
  have hdup := Real.Gamma_mul_Gamma_add_half (m + 1 / 2)
  have h1 : m + 1 / 2 + 1 / 2 = m + 1 := by ring
  have h2 : 2 * (m + 1 / 2) = 1 + 2 * m := by ring
  have h3 : 1 - 2 * (m + 1 / 2) = -(2 * m) := by ring
  have h4 : 1 + m = m + 1 := by ring
  rw [h1, h3, h2] at hdup
  have hsqrt : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hGm1 : Real.Gamma (m + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2pow : (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (-(2 * m)) = 1 := by
    rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  rw [h4, div_eq_div_iff (pow_ne_zero 2 hGm1) (mul_ne_zero hsqrt hGm1)]
  calc Real.Gamma (1 + 2 * m) * (Real.sqrt π * Real.Gamma (m + 1))
      = Real.Gamma (1 + 2 * m) * ((2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (-(2 * m))) *
          Real.sqrt π * Real.Gamma (m + 1) := by rw [h2pow]; ring
    _ = (2 : ℝ) ^ (2 * m) *
          (Real.Gamma (1 + 2 * m) * (2 : ℝ) ^ (-(2 * m)) * Real.sqrt π) *
          Real.Gamma (m + 1) := by ring
    _ = (2 : ℝ) ^ (2 * m) * (Real.Gamma (m + 1 / 2) * Real.Gamma (m + 1)) *
          Real.Gamma (m + 1) := by rw [← hdup]
    _ = 2 ^ (2 * m) * Real.Gamma (m + 1 / 2) * Real.Gamma (m + 1) ^ 2 := by ring

end BinomialPochhammer

/-! ### 3. Hypergeometric Representation -/

section HypergeometricRepresentation

/-- Hypergeometric representation of the circular mean of $(1 + r^2 + 2r \cos s)^m$:
for all $m \in \mathbb{R}$ and $r \in [0, 1)$,
$$\frac{1}{2\pi}\int_0^{2\pi} (1 + r^2 + 2r \cos s)^m\,ds =
  (1 + r^2)^m\,{}_2F_1\!\left(\tfrac{1-m}{2}, -\tfrac{m}{2}; 1; \frac{4r^2}{(1+r^2)^2}\right).$$ -/
theorem integral_one_add_sq_add_two_mul_cos_rpow_eq_hypergeom (m : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (1 + r ^ 2 + 2 * r * Real.cos s) ^ m =
      (1 + r ^ 2) ^ m *
        ordinaryHypergeometric (1 / 2 - m / 2) (-m / 2) 1 (4 * r ^ 2 / (1 + r ^ 2) ^ 2) := by
  set u : ℝ := 2 * r / (1 + r ^ 2)
  have h1r2_pos : 0 < 1 + r ^ 2 := by positivity
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by
    rw [div_lt_one h1r2_pos]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]
  have hfactor : ∀ s : ℝ,
      (1 + r ^ 2 + 2 * r * Real.cos s) ^ m = (1 + r ^ 2) ^ m * (1 + u * Real.cos s) ^ m := by
    intro s
    have hmul : 1 + r ^ 2 + 2 * r * Real.cos s = (1 + r ^ 2) * (1 + u * Real.cos s) := by
      dsimp only [u]; field_simp [h1r2_pos.ne']
    have hpos : 0 ≤ 1 + u * Real.cos s := by
      have hle : |u * Real.cos s| ≤ u := by
        rw [abs_mul, abs_of_nonneg hu0]
        exact mul_le_of_le_one_right hu0 (Real.abs_cos_le_one s)
      linarith [(abs_le.mp hle).1]
    rw [hmul, Real.mul_rpow h1r2_pos.le hpos]
  simp_rw [hfactor, intervalIntegral.integral_const_mul]
  rw [← mul_assoc, mul_comm (2 * π)⁻¹, mul_assoc]
  congr 1
  have hu_sq : u ^ 2 = 4 * r ^ 2 / (1 + r ^ 2) ^ 2 := by
    dsimp only [u]; field_simp [h1r2_pos.ne']; ring
  rw [← hu_sq]
  have h2pi_nonneg : (0 : ℝ) ≤ 2 * π := by positivity
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun s : ℝ ↦ Ring.choose m n * (u * Real.cos s) ^ n) μ := fun n ↦
    ((continuous_const.mul ((continuous_const.mul Real.continuous_cos).pow n)).aestronglyMeasurable)
  have h_bound : ∀ n : ℕ, ∀ᵐ s ∂μ,
      ‖Ring.choose m n * (u * Real.cos s) ^ n‖ ≤ |Ring.choose m n| * u ^ n := fun n ↦
    Eventually.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_mul, abs_of_nonneg hu0]
      gcongr
      exact mul_le_of_le_one_right hu0 (Real.abs_cos_le_one s)
  have h_bound_sum : ∀ᵐ _ ∂μ, Summable fun n : ℕ ↦ |Ring.choose m n| * u ^ n :=
    Eventually.of_forall fun _ ↦ summable_abs_choose_mul_pow m hu0 hu1
  have h_bound_int : Integrable (fun _ : ℝ ↦ ∑' n : ℕ, |Ring.choose m n| * u ^ n) μ :=
    integrable_const _
  have h_hasSum_pt : ∀ᵐ s ∂μ, HasSum (fun n : ℕ ↦ Ring.choose m n * (u * Real.cos s) ^ n)
      ((1 + u * Real.cos s) ^ m) := Eventually.of_forall fun s ↦ by
    have hs_mem : u * Real.cos s ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, ← ENNReal.ofReal_one]
      refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_
      rw [abs_mul, abs_of_nonneg hu0]
      exact (mul_le_of_le_one_right hu0 (Real.abs_cos_le_one s)).trans_lt hu1
    have hhs := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := m) |>.hasSum_sub hs_mem
    refine hhs.congr_fun fun n ↦ ?_
    rw [sub_zero, binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  have hsum_int := MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun n _ ↦ |Ring.choose m n| * u ^ n) hF_meas h_bound h_bound_sum h_bound_int h_hasSum_pt
  have hsum_scaled : HasSum
      (fun n : ℕ ↦ (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
        Ring.choose m n * (u * Real.cos s) ^ n)
      ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (1 + u * Real.cos s) ^ m) := by
    simpa only [μ, ← intervalIntegral.integral_of_le h2pi_nonneg] using hsum_int.mul_left (2 * π)⁻¹
  have hterm : ∀ n : ℕ,
      (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), Ring.choose m n * (u * Real.cos s) ^ n =
        Ring.choose m n * u ^ n *
          ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), Real.cos s ^ n) := fun n ↦ by
    simp_rw [mul_pow, ← mul_assoc, intervalIntegral.integral_const_mul]
    ring
  have hsum_even : HasSum
      (fun k : ℕ ↦ ordinaryHypergeometricCoefficient (1 / 2 - m / 2) (-m / 2) 1 k *
        (u ^ 2) ^ k)
      ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (1 + u * Real.cos s) ^ m) := by
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by dsimp only at h; omega
    have hsupp : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ 2 * k) →
        (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), Ring.choose m n * (u * Real.cos s) ^ n = 0 := by
      intro n hn
      rw [hterm, integral_cos_pow_zero_two_pi]
      have hodd : Odd n := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
        · exact absurd ⟨k, by dsimp only; omega⟩ hn
        · exact hodd
      rw [hodd.neg_one_pow]
      ring
    have hcomp := (hinj.hasSum_iff hsupp).mpr hsum_scaled
    refine hcomp.congr_fun fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hterm, integral_cos_pow_zero_two_pi, Even.neg_one_pow (even_two_mul k),
      ← choose_two_mul_gamma_ratio m k, pow_mul]
    have hsq : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt Real.pi_pos.le
    have hsqrt : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hG : Real.Gamma ((2 + ((2 * k : ℕ) : ℝ)) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [hsqrt, hpi, hG]
    rw [Real.sq_sqrt Real.pi_pos.le]
    ring
  rw [← hsum_even.tsum_eq, ordinaryHypergeometric_eq_tsum]
  rfl

end HypergeometricRepresentation

/-! ### 4. Parseval Series, Boundary Evaluation, and Monotonicity -/

section ParsevalAndMonotonicity

private lemma norm_one_add_r_exp_sq (r s : ℝ) :
    ‖(1 : ℂ) + (r : ℂ) * exp (I * (s : ℂ))‖ ^ 2 = 1 + r ^ 2 + 2 * r * Real.cos s := by
  rw [← Complex.normSq_eq_norm_sq]
  have hexp : exp (I * (s : ℂ)) = (Real.cos s : ℂ) + (Real.sin s : ℂ) * I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im]
  have hcs := Real.cos_sq_add_sin_sq s
  nlinarith

private lemma ofReal_one_add_sq_add_two_mul_cos_rpow (m : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (s : ℝ) :
    (((1 + r ^ 2 + 2 * r * Real.cos s) ^ m : ℝ) : ℂ) =
      ((1 : ℂ) + (r : ℂ) * exp (I * (s : ℂ))) ^ (m : ℂ) *
        star (((1 : ℂ) + (r : ℂ) * exp (I * (s : ℂ))) ^ (m : ℂ)) := by
  set z : ℂ := (1 : ℂ) + (r : ℂ) * exp (I * (s : ℂ))
  have hw_norm : ‖(r : ℂ) * exp (I * (s : ℂ))‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
      show I * (s : ℂ) = (s : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_ne : z ≠ 0 := by
    intro h0
    have h1 : ‖(1 : ℂ)‖ ≤ ‖(r : ℂ) * exp (I * (s : ℂ))‖ := by
      have : (1 : ℂ) = -((r : ℂ) * exp (I * (s : ℂ))) := eq_neg_of_add_eq_zero_left h0
      rw [this, norm_neg]
    rw [norm_one, hw_norm] at h1
    linarith
  have hnorm_cpow : ‖z ^ (m : ℂ)‖ = ‖z‖ ^ m := by
    rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.norm_exp, Complex.mul_re, Complex.log_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Real.rpow_def_of_pos (norm_pos_iff.mpr hz_ne)]
  have hmul_star : z ^ (m : ℂ) * star (z ^ (m : ℂ)) = ((‖z ^ (m : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul_star, hnorm_cpow]
  congr 1
  calc (1 + r ^ 2 + 2 * r * Real.cos s) ^ m
      = (‖z‖ ^ 2) ^ m := by rw [norm_one_add_r_exp_sq]
    _ = (‖z‖ ^ (2 : ℝ)) ^ m := by rw [Real.rpow_two]
    _ = ‖z‖ ^ (2 * m) := by rw [← Real.rpow_mul (norm_nonneg z)]
    _ = ‖z‖ ^ (m * 2) := by rw [mul_comm]
    _ = (‖z‖ ^ m) ^ (2 : ℝ) := by rw [Real.rpow_mul (norm_nonneg z)]
    _ = (‖z‖ ^ m) ^ 2 := by rw [Real.rpow_two]

private lemma integral_exp_I_int_mul_zero_two_pi (n k : ℕ) :
    (2 * π : ℂ)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
        exp (I * ((n : ℂ) * (s : ℂ))) * star (exp (I * ((k : ℂ) * (s : ℂ)))) =
      if n = k then 1 else 0 := by
  have hstar : ∀ s : ℝ, star (exp (I * ((k : ℂ) * (s : ℂ)))) =
      exp (-(I * ((k : ℂ) * (s : ℂ)))) := fun s ↦ by
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  simp_rw [hstar, ← Complex.exp_add]
  have harg : ∀ s : ℝ,
      I * ((n : ℂ) * (s : ℂ)) + -(I * ((k : ℂ) * (s : ℂ))) =
        (I * ((n : ℤ) - (k : ℤ) : ℤ)) * (s : ℂ) := fun s ↦ by
    push_cast; ring
  simp_rw [harg]
  split_ifs with hnk
  · subst hnk
    simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    have h2pi : (2 * (π : ℂ)) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    exact inv_mul_cancel₀ h2pi
  · have hc : I * (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero ?_
      exact_mod_cast sub_ne_zero.mpr (by omega : (n : ℤ) ≠ (k : ℤ))
    rw [integral_exp_mul_complex hc]
    have hexp2pi : exp (I * (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) * ((2 * π : ℝ) : ℂ)) = 1 := by
      have hre : I * (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) * ((2 * π : ℝ) : ℂ) =
          (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * (π : ℂ) * I) := by
        push_cast; ring
      rw [hre, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div, mul_zero]

/-- Parseval series representation of the circular mean of $(1 + r^2 + 2r\cos s)^m$:
for all $m \in \mathbb{R}$ and $r \in [0, 1)$,
$$\frac{1}{2\pi}\int_0^{2\pi} (1 + r^2 + 2r \cos s)^m\,ds =
  \sum_{n=0}^\infty \binom{m}{n}^2 r^{2n}.$$ -/
theorem integral_one_add_sq_add_two_mul_cos_rpow_eq_tsum (m : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (1 + r ^ 2 + 2 * r * Real.cos s) ^ m =
      ∑' n : ℕ, (Ring.choose m n) ^ 2 * r ^ (2 * n) := by
  have h2pi_nonneg : (0 : ℝ) ≤ 2 * π := by positivity
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  let u : ℕ → ℝ → ℂ := fun n s ↦
    ((Ring.choose m n : ℝ) : ℂ) * (r : ℂ) ^ n * exp (I * ((n : ℂ) * (s : ℂ)))
  let F : ℕ × ℕ → ℝ → ℂ := fun p s ↦ u p.1 s * star (u p.2 s)
  let B : ℕ × ℕ → ℝ := fun p ↦ (|Ring.choose m p.1| * r ^ p.1) * (|Ring.choose m p.2| * r ^ p.2)
  have hu_norm : ∀ n s, ‖u n s‖ = |Ring.choose m n| * r ^ n := fun n s ↦ by
    dsimp only [u]
    rw [norm_mul, norm_mul, Complex.norm_real, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hr0,
      show I * ((n : ℂ) * (s : ℂ)) = ((n * s : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsum_r : Summable fun n : ℕ ↦ |Ring.choose m n| * r ^ n :=
    summable_abs_choose_mul_pow m hr0 hr1
  have hB_sum : Summable B :=
    hsum_r.mul_of_nonneg hsum_r (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hF_meas : ∀ p : ℕ × ℕ, AEStronglyMeasurable (F p) μ := fun p ↦ by
    have hcont_u : ∀ k : ℕ, Continuous (u k) := fun k ↦
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)))
    exact ((hcont_u p.1).mul (continuous_star.comp (hcont_u p.2))).aestronglyMeasurable
  have h_bound : ∀ p : ℕ × ℕ, ∀ᵐ s ∂μ, ‖F p s‖ ≤ B p := fun p ↦
    Eventually.of_forall fun s ↦ by
      dsimp only [F, B]
      rw [norm_mul, norm_star, hu_norm, hu_norm]
  have h_bound_sum : ∀ᵐ _ ∂μ, Summable B := Eventually.of_forall fun _ ↦ hB_sum
  have h_bound_int : Integrable (fun _ : ℝ ↦ ∑' p : ℕ × ℕ, B p) μ := integrable_const _
  have h_hasSum_pt : ∀ᵐ s ∂μ,
      HasSum (fun p : ℕ × ℕ ↦ F p s) (((1 + r ^ 2 + 2 * r * Real.cos s) ^ m : ℝ) : ℂ) :=
    Eventually.of_forall fun s ↦ by
      rw [ofReal_one_add_sq_add_two_mul_cos_rpow m hr0 hr1 s]
      have hw_mem : (r : ℂ) * exp (I * (s : ℂ)) ∈ Metric.eball (0 : ℂ) 1 := by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_one]
        refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          show I * (s : ℂ) = (s : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr1
      have hhs_u : HasSum (fun n : ℕ ↦ u n s)
          (((1 : ℂ) + (r : ℂ) * exp (I * (s : ℂ))) ^ (m : ℂ)) := by
        have hhs := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (m : ℂ))
          |>.hasSum_sub hw_mem
        refine hhs.congr_fun fun n ↦ ?_
        rw [sub_zero, binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
          ← Complex.ofReal_choose, mul_pow, ← Complex.exp_nat_mul]
        dsimp only [u]
        rw [mul_assoc, show (n : ℂ) * (I * (s : ℂ)) = I * ((n : ℂ) * (s : ℂ)) by ring]
      have hhs_v : HasSum (fun k : ℕ ↦ star (u k s))
          (star (((1 : ℂ) + (r : ℂ) * exp (I * (s : ℂ))) ^ (m : ℂ))) :=
        hhs_u.map (starAddEquiv : ℂ ≃+ ℂ) continuous_star
      have hnorm_u : Summable fun n : ℕ ↦ ‖u n s‖ := by
        simpa only [hu_norm] using hsum_r
      have hnorm_v : Summable fun k : ℕ ↦ ‖star (u k s)‖ := by
        simpa only [norm_star, hu_norm] using hsum_r
      have hprod_sum : Summable (fun p : ℕ × ℕ ↦ F p s) :=
        summable_mul_of_summable_norm hnorm_u hnorm_v
      have hprod_eq := tsum_mul_tsum_of_summable_norm hnorm_u hnorm_v
      rw [hhs_u.tsum_eq, hhs_v.tsum_eq] at hprod_eq
      rw [hprod_eq]
      exact hprod_sum.hasSum
  have hsum_int := MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun p _ ↦ B p) hF_meas h_bound h_bound_sum h_bound_int h_hasSum_pt
  have hsum_scaled : HasSum
      (fun p : ℕ × ℕ ↦ (2 * π : ℂ)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), F p s)
      ((2 * π : ℂ)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
        (((1 + r ^ 2 + 2 * r * Real.cos s) ^ m : ℝ) : ℂ)) := by
    simpa only [μ, ← intervalIntegral.integral_of_le h2pi_nonneg] using
      hsum_int.mul_left (2 * π : ℂ)⁻¹
  have hterm : ∀ p : ℕ × ℕ,
      (2 * π : ℂ)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), F p s =
        if p.1 = p.2 then (((Ring.choose m p.1) ^ 2 * r ^ (2 * p.1) : ℝ) : ℂ) else 0 := by
    rintro ⟨n, k⟩
    have hre : ∀ s : ℝ, F (n, k) s =
        (((Ring.choose m n : ℝ) : ℂ) * ((Ring.choose m k : ℝ) : ℂ) *
          (r : ℂ) ^ n * (r : ℂ) ^ k) *
          (exp (I * ((n : ℂ) * (s : ℂ))) * star (exp (I * ((k : ℂ) * (s : ℂ))))) := fun s ↦ by
      simp only [F, u, star_mul', RCLike.star_def, map_pow, Complex.conj_ofReal]
      ring
    simp_rw [hre, intervalIntegral.integral_const_mul]
    rw [← mul_assoc, mul_comm (2 * π : ℂ)⁻¹, mul_assoc, integral_exp_I_int_mul_zero_two_pi]
    split_ifs with hnk
    · subst hnk
      push_cast
      rw [mul_one, two_mul, pow_add]
      ring
    · rw [mul_zero]
  have hdiag : HasSum (fun n : ℕ ↦ (((Ring.choose m n) ^ 2 * r ^ (2 * n) : ℝ) : ℂ))
      ((2 * π : ℂ)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
        (((1 + r ^ 2 + 2 * r * Real.cos s) ^ m : ℝ) : ℂ)) := by
    have hinj : Function.Injective (fun n : ℕ ↦ (n, n)) := fun a b h ↦ (Prod.mk.inj h).1
    have hsupp : ∀ p : ℕ × ℕ, p ∉ Set.range (fun n : ℕ ↦ (n, n)) →
        (2 * π : ℂ)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), F p s = 0 := by
      rintro ⟨n, k⟩ hp
      rw [hterm]
      have hne : n ≠ k := fun h ↦ hp ⟨n, by simp [h]⟩
      simp [hne]
    have hcomp := (hinj.hasSum_iff hsupp).mpr hsum_scaled
    refine hcomp.congr_fun fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hterm]
    simp
  have hreal : HasSum (fun n : ℕ ↦ (Ring.choose m n) ^ 2 * r ^ (2 * n))
      ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (1 + r ^ 2 + 2 * r * Real.cos s) ^ m) := by
    have hre := hdiag.map Complex.reAddGroupHom Complex.continuous_re
    have hlhs : (Complex.reAddGroupHom ∘
        fun n : ℕ ↦ (((Ring.choose m n) ^ 2 * r ^ (2 * n) : ℝ) : ℂ)) =
        fun n : ℕ ↦ (Ring.choose m n) ^ 2 * r ^ (2 * n) := by
      ext n
      change ((((Ring.choose m n) ^ 2 * r ^ (2 * n) : ℝ) : ℂ)).re = _
      exact Complex.ofReal_re _
    have hrhs : Complex.reAddGroupHom
        ((2 * π : ℂ)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
          (((1 + r ^ 2 + 2 * r * Real.cos s) ^ m : ℝ) : ℂ)) =
        (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (1 + r ^ 2 + 2 * r * Real.cos s) ^ m := by
      change ((2 * π : ℂ)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
          (((1 + r ^ 2 + 2 * r * Real.cos s) ^ m : ℝ) : ℂ)).re = _
      rw [intervalIntegral.integral_ofReal,
        show (2 * (π : ℂ))⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hlhs, hrhs] at hre
    exact hre
  exact hreal.tsum_eq.symm

/-- Boundary value at $r = 1$: for every $m > -1/2$,
$$\frac{1}{2\pi}\int_0^{2\pi} (2 + 2\cos s)^m\,ds =
  \frac{2^{2m}\,\Gamma(m + 1/2)}{\sqrt{\pi}\,\Gamma(m + 1)}.$$ -/
theorem integral_two_add_two_mul_cos_rpow {m : ℝ} (hm : -1 / 2 < m) :
    (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (2 + 2 * Real.cos s) ^ m =
      2 ^ (2 * m) * Real.Gamma (m + 1 / 2) / (Real.sqrt π * Real.Gamma (m + 1)) := by
  have hrew : ∀ s : ℝ, (2 + 2 * Real.cos s) ^ m =
      2 ^ (2 * m) * |Real.cos (s / 2)| ^ (2 * m) := fun s ↦ by
    have hcos : 2 + 2 * Real.cos s = 4 * |Real.cos (s / 2)| ^ 2 := by
      have hc := Real.cos_two_mul (s / 2)
      rw [show 2 * (s / 2) = s by ring] at hc
      rw [sq_abs]
      linarith
    rw [hcos, Real.mul_rpow (by norm_num) (sq_nonneg _),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul two_pos.le, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
  simp_rw [hrew, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_div (f := fun u : ℝ ↦ |Real.cos u| ^ (2 * m))
    (a := (0 : ℝ)) (b := 2 * π) (c := (2 : ℝ)) two_ne_zero
  simp only [zero_div, show (2 * π) / 2 = π by ring, smul_eq_mul] at hsub
  rw [hsub, integral_abs_cos_rpow_zero_pi (by linarith), ProbabilityTheory.beta,
    Real.Gamma_one_half_eq]
  have h1 : (2 * m + 1) / 2 = m + 1 / 2 := by ring
  have h2 : m + 1 / 2 + 1 / 2 = m + 1 := by ring
  rw [h1, h2]
  have hsqrt : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hG : Real.Gamma (m + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hsqrt, hpi, hG]
  rw [Real.sq_sqrt Real.pi_pos.le]
  ring

private lemma hasSum_choose_sq {m : ℝ} (hm : -1 / 2 < m) :
    HasSum (fun n : ℕ ↦ (Ring.choose m n) ^ 2)
      (2 ^ (2 * m) * Real.Gamma (m + 1 / 2) / (Real.sqrt π * Real.Gamma (m + 1))) := by
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hcab : 0 < (1 : ℝ) - (-m) - (-m) := by linarith
  have hgauss := Real.hasSum_ordinaryHypergeometricCoefficient hc hcab
  have hval : Real.Gamma 1 * Real.Gamma (1 - -m - -m) /
      (Real.Gamma (1 - -m) * Real.Gamma (1 - -m)) =
      2 ^ (2 * m) * Real.Gamma (m + 1 / 2) / (Real.sqrt π * Real.Gamma (m + 1)) := by
    rw [Real.Gamma_one, one_mul, show (1 : ℝ) - -m - -m = 1 + 2 * m by ring,
      show (1 : ℝ) - -m = 1 + m by ring, ← sq, gamma_duplication_ratio hm]
  rw [hval] at hgauss
  exact hgauss.congr_fun fun n ↦ choose_sq_eq_ordinaryHypergeometricCoefficient m n

/-- Gauss summation identity for squared binomial coefficients: for every $m > -1/2$,
$$\sum_{n=0}^\infty \binom{m}{n}^2 =
  \frac{2^{2m}\,\Gamma(m + 1/2)}{\sqrt{\pi}\,\Gamma(m + 1)}.$$ -/
theorem tsum_choose_sq_eq {m : ℝ} (hm : -1 / 2 < m) :
    ∑' n : ℕ, (Ring.choose m n) ^ 2 =
      2 ^ (2 * m) * Real.Gamma (m + 1 / 2) / (Real.sqrt π * Real.Gamma (m + 1)) :=
  (hasSum_choose_sq hm).tsum_eq

private lemma integral_one_add_sq_add_two_mul_cos_rpow_eq_tsum_of_le_one {m r : ℝ}
    (hm : -1 / 2 < m) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (1 + r ^ 2 + 2 * r * Real.cos s) ^ m =
      ∑' n : ℕ, (Ring.choose m n) ^ 2 * r ^ (2 * n) := by
  rcases hr1.lt_or_eq with hlt | rfl
  · exact integral_one_add_sq_add_two_mul_cos_rpow_eq_tsum m hr0 hlt
  · have h1 : ∀ s : ℝ, (1 : ℝ) + 1 ^ 2 + 2 * 1 * Real.cos s = 2 + 2 * Real.cos s := fun _ ↦ by
      ring
    simp_rw [h1, one_pow, mul_one]
    rw [integral_two_add_two_mul_cos_rpow hm, tsum_choose_sq_eq hm]

private lemma summable_choose_sq_mul_pow {m r : ℝ} (hm : -1 / 2 < m)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Summable fun n : ℕ ↦ (Ring.choose m n) ^ 2 * r ^ (2 * n) :=
  (hasSum_choose_sq hm).summable.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
    mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr0 hr1)

/-- Monotonicity in $r \in [0, 1]$ of the circular mean of $(1 + r^2 + 2r \cos s)^m$
for every $m > -1/2$. -/
theorem monotoneOn_integral_one_add_sq_add_two_mul_cos_rpow {m : ℝ} (hm : -1 / 2 < m) :
    MonotoneOn
      (fun r ↦ (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (1 + r ^ 2 + 2 * r * Real.cos s) ^ m)
      (Icc 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hle
  dsimp only
  rw [integral_one_add_sq_add_two_mul_cos_rpow_eq_tsum_of_le_one hm hr₁.1 hr₁.2,
    integral_one_add_sq_add_two_mul_cos_rpow_eq_tsum_of_le_one hm hr₂.1 hr₂.2]
  refine (summable_choose_sq_mul_pow hm hr₁.1 hr₁.2).tsum_le_tsum (fun n ↦ ?_)
    (summable_choose_sq_mul_pow hm hr₂.1 hr₂.2)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.1 hle (2 * n)) (sq_nonneg _)

/-- Upper bound at $r = 1$: for every $m > -1/2$ and $r \in [0, 1]$,
$$\frac{1}{2\pi}\int_0^{2\pi} (1 + r^2 + 2r \cos s)^m\,ds \le
  \frac{2^{2m}\,\Gamma(m + 1/2)}{\sqrt{\pi}\,\Gamma(m + 1)}.$$ -/
theorem integral_one_add_sq_add_two_mul_cos_rpow_le_one {m r : ℝ} (hm : -1 / 2 < m)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (1 + r ^ 2 + 2 * r * Real.cos s) ^ m ≤
      2 ^ (2 * m) * Real.Gamma (m + 1 / 2) / (Real.sqrt π * Real.Gamma (m + 1)) := by
  have hmono := monotoneOn_integral_one_add_sq_add_two_mul_cos_rpow hm ⟨hr0, hr1⟩
    ⟨zero_le_one, le_rfl⟩ hr1
  simpa only [one_pow, mul_one, show ∀ s : ℝ, (1 : ℝ) + 1 + 2 * Real.cos s = 2 + 2 * Real.cos s
    by intro; ring, integral_two_add_two_mul_cos_rpow hm] using hmono

/-- Strict upper bound for $m \ne 0$: for every $m > -1/2$ with $m \ne 0$ and $r \in [0, 1)$,
$$\frac{1}{2\pi}\int_0^{2\pi} (1 + r^2 + 2r \cos s)^m\,ds <
  \frac{2^{2m}\,\Gamma(m + 1/2)}{\sqrt{\pi}\,\Gamma(m + 1)}.$$ -/
theorem integral_one_add_sq_add_two_mul_cos_rpow_lt_one {m r : ℝ} (hm : -1 / 2 < m)
    (hm0 : m ≠ 0) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (1 + r ^ 2 + 2 * r * Real.cos s) ^ m <
      2 ^ (2 * m) * Real.Gamma (m + 1 / 2) / (Real.sqrt π * Real.Gamma (m + 1)) := by
  rw [integral_one_add_sq_add_two_mul_cos_rpow_eq_tsum m hr0 hr1, ← tsum_choose_sq_eq hm]
  refine (summable_choose_sq_mul_pow hm hr0 hr1.le).tsum_lt_tsum (i := 1)
    (fun n ↦ mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr0 hr1.le)) ?_
    (hasSum_choose_sq hm).summable
  rw [Ring.choose_one_right, mul_one]
  have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm0
  have hr2 : r ^ 2 < 1 := by nlinarith
  nlinarith

/-- Left-hand limit as $r \to 1^-$: for every $m > -1/2$,
$$\lim_{r \to 1^-} \frac{1}{2\pi}\int_0^{2\pi} (1 + r^2 + 2r \cos s)^m\,ds =
  \frac{2^{2m}\,\Gamma(m + 1/2)}{\sqrt{\pi}\,\Gamma(m + 1)}.$$ -/
theorem tendsto_integral_one_add_sq_add_two_mul_cos_rpow_one {m : ℝ} (hm : -1 / 2 < m) :
    Tendsto
      (fun r ↦ (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (1 + r ^ 2 + 2 * r * Real.cos s) ^ m)
      (𝓝[<] 1)
      (𝓝 (2 ^ (2 * m) * Real.Gamma (m + 1 / 2) / (Real.sqrt π * Real.Gamma (m + 1)))) := by
  rw [← tsum_choose_sq_eq hm]
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have hdom : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, (Ring.choose m n) ^ 2 * r ^ (2 * n))
      (𝓝[<] 1) (𝓝 (∑' n : ℕ, (Ring.choose m n) ^ 2)) := by
    refine tendsto_tsum_of_dominated_convergence (hasSum_choose_sq hm).summable (fun n ↦ ?_) ?_
    · have hcont : Continuous fun r : ℝ ↦ (Ring.choose m n) ^ 2 * r ^ (2 * n) :=
        continuous_const.mul (continuous_pow (2 * n))
      simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [hIoo] with r hr n
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _))]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)
  refine hdom.congr' ?_
  filter_upwards [hIoo] with r hr
  exact (integral_one_add_sq_add_two_mul_cos_rpow_eq_tsum m hr.1.le hr.2).symm

end ParsevalAndMonotonicity

/-! ### 5. Alpha-Poisson Normalization Identities -/

section Normalization

/-- Normalization identity for $c_\alpha$: for every $\alpha > -1$,
$$c_\alpha \cdot \frac{1}{2\pi}\int_0^{2\pi} (2 + 2\cos s)^{\alpha / 2}\,ds = 1.$$ -/
theorem alphaPoissonNormConst_mul_integral_two_add_two_mul_cos {α : ℝ} (hα : -1 < α) :
    alphaPoissonNormConst α *
      ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (2 + 2 * Real.cos s) ^ (α / 2)) = 1 := by
  have hm : -1 / 2 < α / 2 := by linarith
  rw [integral_two_add_two_mul_cos_rpow hm, ← gamma_duplication_ratio hm,
    alphaPoissonNormConst_def]
  have h2m : 1 + 2 * (α / 2) = 1 + α := by ring
  rw [h2m]
  have hG1 : Real.Gamma (1 + α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (1 + α / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [div_mul_div_comm, mul_comm (Real.Gamma (1 + α / 2) ^ 2),
    div_self (mul_ne_zero hG1 (pow_ne_zero 2 hG2))]

/-- Non-strict normalization bound for all $\alpha > -1$ and $r \in [0, 1]$:
$$c_\alpha \cdot \frac{1}{2\pi}\int_0^{2\pi} (1 + r^2 + 2r \cos s)^{\alpha / 2}\,ds \le 1.$$ -/
theorem alphaPoissonNormConst_mul_integral_le_one {α r : ℝ} (hα : -1 < α)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    alphaPoissonNormConst α *
      ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (1 + r ^ 2 + 2 * r * Real.cos s) ^ (α / 2)) ≤ 1 := by
  calc alphaPoissonNormConst α *
        ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (1 + r ^ 2 + 2 * r * Real.cos s) ^ (α / 2))
      ≤ alphaPoissonNormConst α *
        ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (2 + 2 * Real.cos s) ^ (α / 2)) := by
          rw [integral_two_add_two_mul_cos_rpow (by linarith : -1 / 2 < α / 2)]
          exact mul_le_mul_of_nonneg_left
            (integral_one_add_sq_add_two_mul_cos_rpow_le_one (by linarith) hr0 hr1)
            (alphaPoissonNormConst_pos hα).le
    _ = 1 := alphaPoissonNormConst_mul_integral_two_add_two_mul_cos hα

/-- Strict normalization bound for $\alpha > -1$, $\alpha \ne 0$, and $r \in [0, 1)$:
$$c_\alpha \cdot \frac{1}{2\pi}\int_0^{2\pi} (1 + r^2 + 2r \cos s)^{\alpha / 2}\,ds < 1.$$ -/
theorem alphaPoissonNormConst_mul_integral_lt_one {α r : ℝ} (hα : -1 < α) (hα0 : α ≠ 0)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    alphaPoissonNormConst α *
      ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (1 + r ^ 2 + 2 * r * Real.cos s) ^ (α / 2)) < 1 := by
  calc alphaPoissonNormConst α *
        ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (1 + r ^ 2 + 2 * r * Real.cos s) ^ (α / 2))
      < alphaPoissonNormConst α *
        ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (2 + 2 * Real.cos s) ^ (α / 2)) := by
          rw [integral_two_add_two_mul_cos_rpow (by linarith : -1 / 2 < α / 2)]
          exact mul_lt_mul_of_pos_left
            (integral_one_add_sq_add_two_mul_cos_rpow_lt_one (by linarith)
              (div_ne_zero hα0 two_ne_zero) hr0 hr1)
            (alphaPoissonNormConst_pos hα)
    _ = 1 := alphaPoissonNormConst_mul_integral_two_add_two_mul_cos hα

/-- Boundary limit for the normalized circular mean: for every $\alpha > -1$,
$$\lim_{r \to 1^-} c_\alpha \cdot
  \frac{1}{2\pi}\int_0^{2\pi} (1 + r^2 + 2r \cos s)^{\alpha / 2}\,ds = 1.$$ -/
theorem tendsto_alphaPoissonNormConst_mul_integral_one {α : ℝ} (hα : -1 < α) :
    Tendsto
      (fun r : ℝ ↦ alphaPoissonNormConst α *
        ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (1 + r ^ 2 + 2 * r * Real.cos s) ^ (α / 2)))
      (𝓝[<] 1) (𝓝 1) := by
  have hm : -1 / 2 < α / 2 := by linarith
  have hlim := (tendsto_integral_one_add_sq_add_two_mul_cos_rpow_one hm).const_mul
    (alphaPoissonNormConst α)
  rw [← integral_two_add_two_mul_cos_rpow hm,
    alphaPoissonNormConst_mul_integral_two_add_two_mul_cos hα] at hlim
  exact hlim

end Normalization

end Papers.arxiv_2402_16062
