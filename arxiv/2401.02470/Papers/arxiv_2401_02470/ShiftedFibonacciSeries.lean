module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "Combinatorial sums, series and integrals involving odd harmonic numbers", arXiv:2401.02470,
   https://arxiv.org/abs/2401.02470v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kunle Adegoke, Robert Frontczak, and Taras Goy, "Combinatorial sums, series and integrals involving
odd harmonic numbers", arXiv:2401.02470 (arXiv:2401.02470v1), https://arxiv.org/abs/2401.02470v1.
Original paper copyright © 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2401_02470/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2401_02470.BoyadzhievSeries
public import Papers.arxiv_2401_02470.LogIntegral
public import Papers.arxiv_2401_02470.SpecialGeneratingSeries

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Shifted-Binomial Gibonacci Series, Theorem 20, and Corollary 21

This module formalizes the first block of Section 5 (`L639–708`) of Adegoke, Frontczak, and Goy
(*Combinatorial sums, series and integrals involving odd harmonic numbers*, `arXiv:2401.02470v1`),
proved entirely under standard Lean axioms:
* `Theorem 19` (`\eqref{eq.c5ncid9}`, `\eqref{eq.qkd3rtj}`, `\eqref{eq.qwfkq8r}`, `L642–669`):
  shifted-binomial harmonic gibonacci series $\sum_{n=0}^\infty (\pm 1)^n \binom{n+p}{p}
  \frac{H_n G_{n+t}}{2^n}$ for $p \in \mathbb{N}$ and $t \in \mathbb{Z}$;
* Chen's Theorem 6 (`L673`) and `Theorem 20` (`\eqref{thm_gf1}`, `L676–697`) for
  $\sum_{n=0}^\infty \binom{2n}{n} H_{2n+1} x^n$ and its alternating counterpart on $|x| < 1/4$;
* `Corollary 21` (`L698–708`) for $\sum_{n=0}^\infty C_n H_{2n+1} x^n$ on $|x| < 1/4$.

## Main declarations (in `Papers.arxiv_2401_02470`)

* `hasSum_choose_add_mul_harmonic_mul_gibonacci_div_two_pow`
* `hasSum_neg_one_pow_mul_choose_add_mul_harmonic_mul_gibonacci_of_even`,
  `hasSum_neg_one_pow_mul_choose_add_mul_harmonic_mul_gibonacci_of_odd`
* `hasSum_centralBinom_mul_harmonic_two_mul`,
  `hasSum_centralBinom_mul_harmonic_two_mul_add_one`,
  `hasSum_centralBinom_mul_harmonic_two_mul_add_one_of_pos`,
  `hasSum_neg_one_pow_mul_centralBinom_mul_harmonic_two_mul_add_one`,
  `hasSum_neg_one_pow_mul_centralBinom_mul_harmonic_two_mul_add_one_of_pos`
* `hasSum_catalan_mul_harmonic_two_mul_add_one`,
  `hasSum_catalan_mul_harmonic_two_mul_add_one_of_pos`,
  `hasSum_catalan_mul_harmonic_two_mul_add_one_zero`

## Source correspondence

* Section 5 (`L639–708`) of `arXiv:2401.02470v1`: `Theorem 19`, Chen's Theorem 6 (`L673`),
  `Theorem 20` (`\eqref{thm_gf1}`, `L676–697`), and `Corollary 21` (`L698–708`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_02470

open Filter Finset Real
open scoped BigOperators Topology goldenRatio

/-! ### Private Golden-Ratio, Binet, and Calculus Helpers -/

private lemma sqrt5_pos : (0 : ℝ) < √5 := by positivity

private lemma sqrt5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma abs_goldenRatio_div_two_lt_one : |φ / 2| < 1 := by
  have h5 : √5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hphi2 : φ < 2 := by simp only [Real.goldenRatio]; linarith
  rw [abs_of_pos (div_pos Real.goldenRatio_pos zero_lt_two)]
  linarith

private lemma abs_goldenConj_div_two_lt_one : |ψ / 2| < 1 := by
  have h5 : 2 < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h5' : √5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpsi1 : -1 < ψ := by simp only [Real.goldenConj]; linarith
  rw [abs_of_neg (div_neg_of_neg_of_pos Real.goldenConj_neg zero_lt_two)]
  linarith

private lemma binet_gibonacci_comb (a b : ℝ) (m : ℤ) :
    ((b - a * ψ) * φ ^ m + (a * φ - b) * ψ ^ m) / √5 = gibonacci a b m := by
  rw [gibonacci_eq, Real.goldenRatio_sub_goldenConj]

private lemma binet_gibonacci_sub_comb (a b : ℝ) (m : ℤ) :
    (b - a * ψ) * φ ^ m - (a * φ - b) * ψ ^ m =
      gibonacci a b (m + 1) + gibonacci a b (m - 1) := by
  rw [gibonacci_eq, gibonacci_eq, Real.goldenRatio_sub_goldenConj]
  have hp1 : φ ^ (m + 1) = φ * φ ^ m := by
    rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_one, mul_comm]
  have hm1 : φ ^ (m - 1) = -ψ * φ ^ m := by
    rw [zpow_sub₀ Real.goldenRatio_ne_zero, zpow_one, div_eq_mul_inv, Real.inv_goldenRatio,
      mul_comm]
  have qp1 : ψ ^ (m + 1) = ψ * ψ ^ m := by
    rw [zpow_add₀ Real.goldenConj_ne_zero, zpow_one, mul_comm]
  have qm1 : ψ ^ (m - 1) = -φ * ψ ^ m := by
    rw [zpow_sub₀ Real.goldenConj_ne_zero, zpow_one, div_eq_mul_inv, Real.inv_goldenConj,
      mul_comm]
  rw [hp1, hm1, qp1, qm1, ← Real.goldenRatio_sub_goldenConj]
  have h5 : φ - ψ ≠ 0 := by rw [Real.goldenRatio_sub_goldenConj]; exact sqrt5_pos.ne'
  field_simp [h5]; ring

private lemma sum_Icc_one_two_mul (m : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Icc 1 (2 * m), f k = ∑ k ∈ Icc 1 m, (f (2 * k - 1) + f (2 * k)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega), ih, sum_Icc_succ_top (by omega),
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    ring

private lemma two_div_sqrt5_mul_pow (a b : ℕ) :
    (2 / √5) ^ (a + b) * (√5 / 2) ^ a = (2 / √5) ^ b := by
  rw [pow_add, mul_right_comm, ← mul_pow,
    show (2 / √5) * (√5 / 2) = 1 by field_simp [sqrt5_pos.ne'], one_pow, one_mul]

private lemma binet_k_add (a b : ℝ) (s : ℤ) (k : ℕ) :
    ((b - a * ψ) * φ ^ s * ((√5 / 2) ^ k * φ ^ (k : ℤ)) +
        (a * φ - b) * ψ ^ s * ((-1 : ℝ) ^ k * (√5 / 2) ^ k * ψ ^ (k : ℤ))) / √5 =
      (√5 / 2) ^ k *
        (if Even k then gibonacci a b (s + (k : ℤ))
         else (gibonacci a b (s + (k : ℤ) + 1) + gibonacci a b (s + (k : ℤ) - 1)) / √5) := by
  have hp : φ ^ s * φ ^ (k : ℤ) = φ ^ (s + (k : ℤ)) :=
    (zpow_add₀ Real.goldenRatio_ne_zero s k).symm
  have hq : ψ ^ s * ψ ^ (k : ℤ) = ψ ^ (s + (k : ℤ)) :=
    (zpow_add₀ Real.goldenConj_ne_zero s k).symm
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte, hk.neg_one_pow, ← binet_gibonacci_comb a b (s + (k : ℤ)), ← hp,
      ← hq]
    ring
  · simp only [hk, ↓reduceIte, (Nat.not_even_iff_odd.mp hk).neg_one_pow,
      ← binet_gibonacci_sub_comb a b (s + (k : ℤ)), ← hp, ← hq]
    ring

private lemma binet_k_sub (a b : ℝ) (s : ℤ) (k : ℕ) :
    ((b - a * ψ) * φ ^ s * ((√5 / 2) ^ k * φ ^ (k : ℤ)) -
        (a * φ - b) * ψ ^ s * ((-1 : ℝ) ^ k * (√5 / 2) ^ k * ψ ^ (k : ℤ))) / √5 =
      (√5 / 2) ^ k *
        (if Even k then (gibonacci a b (s + (k : ℤ) + 1) + gibonacci a b (s + (k : ℤ) - 1)) / √5
         else gibonacci a b (s + (k : ℤ))) := by
  have hp : φ ^ s * φ ^ (k : ℤ) = φ ^ (s + (k : ℤ)) :=
    (zpow_add₀ Real.goldenRatio_ne_zero s k).symm
  have hq : ψ ^ s * ψ ^ (k : ℤ) = ψ ^ (s + (k : ℤ)) :=
    (zpow_add₀ Real.goldenConj_ne_zero s k).symm
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte, hk.neg_one_pow, ← binet_gibonacci_sub_comb a b (s + (k : ℤ)),
      ← hp, ← hq]
    ring
  · simp only [hk, ↓reduceIte, (Nat.not_even_iff_odd.mp hk).neg_one_pow,
      ← binet_gibonacci_comb a b (s + (k : ℤ)), ← hp, ← hq]
    ring

private lemma harmonic_cast_le (n : ℕ) : (harmonic n : ℝ) ≤ (n : ℝ) := by
  rw [← Harmonic.genHarmonic_one]
  calc Harmonic.genHarmonic n 1 ≤ Harmonic.genHarmonic n 0 :=
        Harmonic.genHarmonic_anti_right n zero_le_one
    _ = (n : ℝ) := Harmonic.genHarmonic_zero n

private noncomputable def boya (p : ℕ) (x : ℝ) : ℝ :=
  ((harmonic p : ℝ) - Real.log (1 - x) - ∑ k ∈ Icc 1 p, (1 - x) ^ k / (k : ℝ)) /
    (1 - x) ^ (p + 1)

private lemma hasSum_choose_add_mul_harmonic_mul_gibonacci {a b s : ℝ} (p : ℕ) (t : ℤ)
    (h1 : |s * φ| < 1) (h2 : |s * ψ| < 1) :
    HasSum (fun n : ℕ ↦ ((n + p).choose p : ℝ) * (harmonic n : ℝ) *
        gibonacci a b ((n : ℤ) + t) * s ^ n)
      (((b - a * ψ) * φ ^ t * boya p (s * φ) + (a * φ - b) * ψ ^ t * boya p (s * ψ)) / √5) := by
  have hb1 := (hasSum_choose_add_mul_harmonic_mul_pow p h1).mul_left ((b - a * ψ) * φ ^ t / √5)
  have hb2 := (hasSum_choose_add_mul_harmonic_mul_pow p h2).mul_left ((a * φ - b) * ψ ^ t / √5)
  have hrhs :
      (b - a * ψ) * φ ^ t / √5 * boya p (s * φ) + (a * φ - b) * ψ ^ t / √5 * boya p (s * ψ) =
        ((b - a * ψ) * φ ^ t * boya p (s * φ) + (a * φ - b) * ψ ^ t * boya p (s * ψ)) / √5 := by
    ring
  rw [← hrhs]
  refine (hb1.add hb2).congr_fun fun n ↦ ?_
  have hch : (n + p).choose n = (n + p).choose p := by
    rw [← Nat.choose_symm (by omega : p ≤ n + p), Nat.add_sub_cancel_right]
  rw [hch, gibonacci_eq, Real.goldenRatio_sub_goldenConj,
    zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero,
    zpow_natCast, zpow_natCast, mul_pow, mul_pow]
  ring

/-! ### Theorem 19 (`L642–669`) -/

private lemma boya_half_phi (p : ℕ) :
    boya p (1 / 2 * φ) = 2 ^ (p + 1) * φ ^ (2 * (p : ℤ) + 2) *
      ((harmonic p : ℝ) + Real.log 2 + 2 * Real.log φ -
        ∑ k ∈ Icc 1 p, φ ^ (-2 * (k : ℤ)) / (2 ^ k * (k : ℝ))) := by
  have hsub : 1 - 1 / 2 * φ = 1 / (2 * φ ^ 2) := by
    have h1 : 1 - 1 / 2 * φ = ψ ^ 2 / 2 := by
      linarith [Real.goldenConj_sq, Real.goldenRatio_add_goldenConj]
    have h2 : φ ^ 2 * ψ ^ 2 = 1 := by
      rw [← mul_pow, Real.goldenRatio_mul_goldenConj]; norm_num
    rw [h1, div_eq_div_iff (by norm_num) (by positivity)]
    calc ψ ^ 2 * (2 * φ ^ 2) = 2 * (φ ^ 2 * ψ ^ 2) := by ring
      _ = 1 * 2 := by rw [h2]; ring
  have hlog : Real.log (1 - 1 / 2 * φ) = -(Real.log 2 + 2 * Real.log φ) := by
    rw [hsub, one_div, Real.log_inv,
      Real.log_mul (by norm_num) (pow_ne_zero 2 Real.goldenRatio_ne_zero), Real.log_pow]
    push_cast; ring
  have hden : 1 / (1 - 1 / 2 * φ) ^ (p + 1) = 2 ^ (p + 1) * φ ^ (2 * (p : ℤ) + 2) := by
    rw [hsub, div_pow, one_pow, one_div_one_div, mul_pow, ← pow_mul, ← zpow_natCast φ,
      show ((2 * (p + 1) : ℕ) : ℤ) = 2 * (p : ℤ) + 2 by push_cast; ring]
  dsimp [boya]
  rw [div_eq_mul_inv, ← one_div, hden, hlog, sub_mul, sub_mul]
  have hsum : (∑ k ∈ Icc 1 p, (1 - 1 / 2 * φ) ^ k / (k : ℝ)) *
        (2 ^ (p + 1) * φ ^ (2 * (p : ℤ) + 2)) =
      2 ^ (p + 1) * φ ^ (2 * (p : ℤ) + 2) *
        ∑ k ∈ Icc 1 p, φ ^ (-2 * (k : ℤ)) / (2 ^ k * (k : ℝ)) := by
    rw [mul_comm, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have hz : φ ^ (-2 * (k : ℤ)) = (φ ^ (2 * k))⁻¹ := by
      rw [show (-2 * (k : ℤ)) = -((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hpk : φ ^ (2 * k) ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
    rw [hsub, div_pow, one_pow, mul_pow, ← pow_mul, hz]
    field_simp [h2k, hpk]
  rw [hsum]; ring

private lemma boya_half_psi (p : ℕ) :
    boya p (1 / 2 * ψ) = 2 ^ (p + 1) * ψ ^ (2 * (p : ℤ) + 2) *
      ((harmonic p : ℝ) + Real.log 2 - 2 * Real.log φ -
        ∑ k ∈ Icc 1 p, ψ ^ (-2 * (k : ℤ)) / (2 ^ k * (k : ℝ))) := by
  have hsub : 1 - 1 / 2 * ψ = φ ^ 2 / 2 := by
    linarith [Real.goldenRatio_sq, Real.goldenRatio_add_goldenConj]
  have hsub' : 1 - 1 / 2 * ψ = 1 / (2 * ψ ^ 2) := by
    have h2 : φ ^ 2 * ψ ^ 2 = 1 := by
      rw [← mul_pow, Real.goldenRatio_mul_goldenConj]; norm_num
    rw [hsub, div_eq_div_iff (by norm_num)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.goldenConj_ne_zero))]
    calc φ ^ 2 * (2 * ψ ^ 2) = 2 * (φ ^ 2 * ψ ^ 2) := by ring
      _ = 1 * 2 := by rw [h2]; ring
  have hlog : Real.log (1 - 1 / 2 * ψ) = 2 * Real.log φ - Real.log 2 := by
    rw [hsub, Real.log_div (pow_ne_zero 2 Real.goldenRatio_ne_zero) (by norm_num), Real.log_pow]
    push_cast; ring
  have hden : 1 / (1 - 1 / 2 * ψ) ^ (p + 1) = 2 ^ (p + 1) * ψ ^ (2 * (p : ℤ) + 2) := by
    rw [hsub', div_pow, one_pow, one_div_one_div, mul_pow, ← pow_mul, ← zpow_natCast ψ,
      show ((2 * (p + 1) : ℕ) : ℤ) = 2 * (p : ℤ) + 2 by push_cast; ring]
  dsimp [boya]
  rw [div_eq_mul_inv, ← one_div, hden, hlog, sub_mul, sub_mul]
  have hsum : (∑ k ∈ Icc 1 p, (1 - 1 / 2 * ψ) ^ k / (k : ℝ)) *
        (2 ^ (p + 1) * ψ ^ (2 * (p : ℤ) + 2)) =
      2 ^ (p + 1) * ψ ^ (2 * (p : ℤ) + 2) *
        ∑ k ∈ Icc 1 p, ψ ^ (-2 * (k : ℤ)) / (2 ^ k * (k : ℝ)) := by
    rw [mul_comm, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have hz : ψ ^ (-2 * (k : ℤ)) = (ψ ^ (2 * k))⁻¹ := by
      rw [show (-2 * (k : ℤ)) = -((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hpk : ψ ^ (2 * k) ≠ 0 := pow_ne_zero _ Real.goldenConj_ne_zero
    rw [hsub', div_pow, one_pow, mul_pow, ← pow_mul, hz]
    field_simp [h2k, hpk]
  rw [hsum]; ring

private lemma boya_neg_half_phi (p : ℕ) :
    boya p (-1 / 2 * φ) = (2 / √5) ^ (p + 1) * φ ^ (-(p : ℤ) - 1) *
      ((harmonic p : ℝ) - Real.log (√5 / 2) - Real.log φ -
        ∑ k ∈ Icc 1 p, (√5 / 2) ^ k * φ ^ (k : ℤ) / (k : ℝ)) := by
  have hsub : 1 - (-1 / 2 * φ) = √5 / 2 * φ := by linarith [goldenRatio_add_two]
  have hlog : Real.log (1 - (-1 / 2 * φ)) = Real.log (√5 / 2) + Real.log φ := by
    rw [hsub, Real.log_mul (by positivity) Real.goldenRatio_ne_zero]
  have hden : 1 / (1 - (-1 / 2 * φ)) ^ (p + 1) = (2 / √5) ^ (p + 1) * φ ^ (-(p : ℤ) - 1) := by
    rw [hsub, mul_pow, show -(p : ℤ) - 1 = -((p + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, div_pow, one_div, mul_inv, ← inv_pow, inv_div, div_pow]
  dsimp [boya]
  rw [div_eq_mul_inv, ← one_div, hden, hlog,
    show ((harmonic p : ℝ) - (Real.log (√5 / 2) + Real.log φ)) =
      (harmonic p : ℝ) - Real.log (√5 / 2) - Real.log φ by ring, sub_mul, sub_mul]
  have hsum : (∑ k ∈ Icc 1 p, (1 - (-1 / 2 * φ)) ^ k / (k : ℝ)) *
        ((2 / √5) ^ (p + 1) * φ ^ (-(p : ℤ) - 1)) =
      (2 / √5) ^ (p + 1) * φ ^ (-(p : ℤ) - 1) *
        ∑ k ∈ Icc 1 p, (√5 / 2) ^ k * φ ^ (k : ℤ) / (k : ℝ) := by
    rw [mul_comm, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hsub, mul_pow, zpow_natCast]
  rw [hsum]; ring

private lemma boya_neg_half_psi (p : ℕ) :
    boya p (-1 / 2 * ψ) = (-1 : ℝ) ^ (p + 1) * (2 / √5) ^ (p + 1) * ψ ^ (-(p : ℤ) - 1) *
      ((harmonic p : ℝ) - Real.log (√5 / 2) + Real.log φ -
        ∑ k ∈ Icc 1 p, (-1 : ℝ) ^ k * (√5 / 2) ^ k * ψ ^ (k : ℤ) / (k : ℝ)) := by
  have hsub : 1 - (-1 / 2 * ψ) = √5 / 2 * (-ψ) := by
    have h4 : √5 * (-ψ) = 2 + ψ := by
      rw [← Real.goldenRatio_sub_goldenConj]
      calc (φ - ψ) * (-ψ) = -(φ * ψ) + ψ ^ 2 := by ring
        _ = -(-1) + (ψ + 1) := by rw [Real.goldenRatio_mul_goldenConj, Real.goldenConj_sq]
        _ = 2 + ψ := by ring
    linarith
  have hpsi_inv : -ψ = φ⁻¹ := Real.inv_goldenRatio.symm
  have hlog : Real.log (1 - (-1 / 2 * ψ)) = Real.log (√5 / 2) - Real.log φ := by
    rw [hsub, hpsi_inv, Real.log_mul (by positivity) (inv_ne_zero Real.goldenRatio_ne_zero),
      Real.log_inv]; ring
  have hden : 1 / (1 - (-1 / 2 * ψ)) ^ (p + 1) =
      (-1 : ℝ) ^ (p + 1) * (2 / √5) ^ (p + 1) * ψ ^ (-(p : ℤ) - 1) := by
    rw [hsub, mul_pow, show (-ψ) ^ (p + 1) = (-1 : ℝ) ^ (p + 1) * ψ ^ (p + 1) by
      rw [neg_eq_neg_one_mul, mul_pow],
      show -(p : ℤ) - 1 = -((p + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    have h1 : (-1 : ℝ) ^ (p + 1) = ((-1 : ℝ) ^ (p + 1))⁻¹ := by
      rcases Nat.even_or_odd (p + 1) with he | ho
      · simp [he.neg_one_pow]
      · simp [ho.neg_one_pow]
    rw [one_div, mul_inv, mul_inv, ← inv_pow, inv_div, ← h1]; ring
  dsimp [boya]
  rw [div_eq_mul_inv, ← one_div, hden, hlog,
    show ((harmonic p : ℝ) - (Real.log (√5 / 2) - Real.log φ)) =
      (harmonic p : ℝ) - Real.log (√5 / 2) + Real.log φ by ring, sub_mul]
  have hsum : (∑ k ∈ Icc 1 p, (1 - (-1 / 2 * ψ)) ^ k / (k : ℝ)) *
        ((-1 : ℝ) ^ (p + 1) * (2 / √5) ^ (p + 1) * ψ ^ (-(p : ℤ) - 1)) =
      (-1 : ℝ) ^ (p + 1) * (2 / √5) ^ (p + 1) * ψ ^ (-(p : ℤ) - 1) *
        ∑ k ∈ Icc 1 p, (-1 : ℝ) ^ k * (√5 / 2) ^ k * ψ ^ (k : ℤ) / (k : ℝ) := by
    rw [mul_comm, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hsub, mul_pow, show (-ψ) ^ k = (-1 : ℝ) ^ k * ψ ^ k by rw [neg_eq_neg_one_mul, mul_pow],
      zpow_natCast]; ring
  rw [hsum]; ring

/-- **Theorem 19** (`Section 5`, `\eqref{eq.c5ncid9}`, `L646–647`):
for $p \in \mathbb{N}$ and $t \in \mathbb{Z}$,
$\sum_{n=0}^\infty \binom{n+p}{p} \frac{H_n G_{n+t}}{2^n} =
(H_p + \ln 2) 2^{p+1} G_{t+2p+2} + \frac{2^{p+2}}{\sqrt{5}}(G_{t+2p+3} + G_{t+2p+1})\ln\varphi -
2^{p+1} \sum_{k=1}^p \frac{G_{t+2p-2k+2}}{2^k k}$. -/
theorem hasSum_choose_add_mul_harmonic_mul_gibonacci_div_two_pow (a b : ℝ) (p : ℕ) (t : ℤ) :
    HasSum (fun n : ℕ ↦ ((n + p).choose p : ℝ) * (harmonic n : ℝ) *
        gibonacci a b ((n : ℤ) + t) / 2 ^ n)
      (((harmonic p : ℝ) + Real.log 2) * 2 ^ (p + 1) *
          gibonacci a b (t + 2 * (p : ℤ) + 2) +
        2 ^ (p + 2) / √5 *
            (gibonacci a b (t + 2 * (p : ℤ) + 3) + gibonacci a b (t + 2 * (p : ℤ) + 1)) *
          Real.log φ -
        2 ^ (p + 1) * ∑ k ∈ Icc 1 p,
          gibonacci a b (t + 2 * (p : ℤ) - 2 * (k : ℤ) + 2) / (2 ^ k * (k : ℝ))) := by
  have h1 : |1 / 2 * φ| < 1 := by
    simpa [mul_comm, div_eq_mul_inv] using abs_goldenRatio_div_two_lt_one
  have h2 : |1 / 2 * ψ| < 1 := by
    simpa [mul_comm, div_eq_mul_inv] using abs_goldenConj_div_two_lt_one
  have h := hasSum_choose_add_mul_harmonic_mul_gibonacci (a := a) (b := b) p t h1 h2
  rw [boya_half_phi, boya_half_psi] at h
  have hpow_phi : φ ^ t * φ ^ (2 * (p : ℤ) + 2) = φ ^ (t + 2 * (p : ℤ) + 2) := by
    rw [← zpow_add₀ Real.goldenRatio_ne_zero]; congr 1; ring
  have hpow_psi : ψ ^ t * ψ ^ (2 * (p : ℤ) + 2) = ψ ^ (t + 2 * (p : ℤ) + 2) := by
    rw [← zpow_add₀ Real.goldenConj_ne_zero]; congr 1; ring
  have hsum_comb :
      ((b - a * ψ) * φ ^ (t + 2 * (p : ℤ) + 2) *
          (∑ k ∈ Icc 1 p, φ ^ (-2 * (k : ℤ)) / (2 ^ k * (k : ℝ))) +
        (a * φ - b) * ψ ^ (t + 2 * (p : ℤ) + 2) *
          (∑ k ∈ Icc 1 p, ψ ^ (-2 * (k : ℤ)) / (2 ^ k * (k : ℝ)))) / √5 =
        ∑ k ∈ Icc 1 p, gibonacci a b (t + 2 * (p : ℤ) - 2 * (k : ℤ) + 2) / (2 ^ k * (k : ℝ)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun k _ ↦ ?_
    have hz1 : φ ^ (t + 2 * (p : ℤ) + 2) * φ ^ (-2 * (k : ℤ)) =
        φ ^ (t + 2 * (p : ℤ) - 2 * (k : ℤ) + 2) := by
      rw [← zpow_add₀ Real.goldenRatio_ne_zero]; congr 1; ring
    have hq1 : ψ ^ (t + 2 * (p : ℤ) + 2) * ψ ^ (-2 * (k : ℤ)) =
        ψ ^ (t + 2 * (p : ℤ) - 2 * (k : ℤ) + 2) := by
      rw [← zpow_add₀ Real.goldenConj_ne_zero]; congr 1; ring
    calc _ = ((b - a * ψ) * (φ ^ (t + 2 * (p : ℤ) + 2) * φ ^ (-2 * (k : ℤ))) +
              (a * φ - b) * (ψ ^ (t + 2 * (p : ℤ) + 2) * ψ ^ (-2 * (k : ℤ)))) / √5 /
            (2 ^ k * (k : ℝ)) := by ring
      _ = _ := by rw [hz1, hq1, binet_gibonacci_comb]
  have h1_comb := binet_gibonacci_comb a b (t + 2 * (p : ℤ) + 2)
  have h2_comb := binet_gibonacci_sub_comb a b (t + 2 * (p : ℤ) + 2)
  rw [show t + 2 * (p : ℤ) + 2 + 1 = t + 2 * (p : ℤ) + 3 by ring,
    show t + 2 * (p : ℤ) + 2 - 1 = t + 2 * (p : ℤ) + 1 by ring] at h2_comb
  have hrhs :
      ((b - a * ψ) * φ ^ t * (2 ^ (p + 1) * φ ^ (2 * (p : ℤ) + 2) *
            ((harmonic p : ℝ) + Real.log 2 + 2 * Real.log φ -
              ∑ k ∈ Icc 1 p, φ ^ (-2 * (k : ℤ)) / (2 ^ k * (k : ℝ)))) +
          (a * φ - b) * ψ ^ t * (2 ^ (p + 1) * ψ ^ (2 * (p : ℤ) + 2) *
            ((harmonic p : ℝ) + Real.log 2 - 2 * Real.log φ -
              ∑ k ∈ Icc 1 p, ψ ^ (-2 * (k : ℤ)) / (2 ^ k * (k : ℝ))))) / √5 =
        ((harmonic p : ℝ) + Real.log 2) * 2 ^ (p + 1) * gibonacci a b (t + 2 * (p : ℤ) + 2) +
          2 ^ (p + 2) / √5 *
              (gibonacci a b (t + 2 * (p : ℤ) + 3) + gibonacci a b (t + 2 * (p : ℤ) + 1)) *
            Real.log φ -
          2 ^ (p + 1) * ∑ k ∈ Icc 1 p,
            gibonacci a b (t + 2 * (p : ℤ) - 2 * (k : ℤ) + 2) / (2 ^ k * (k : ℝ)) := by
    rw [← h1_comb, ← h2_comb, ← hsum_comb, ← hpow_phi, ← hpow_psi,
      show (2 : ℝ) ^ (p + 2) = 2 ^ (p + 1) * 2 by rw [pow_succ]]
    ring
  rw [hrhs] at h
  refine h.congr_fun fun n ↦ ?_
  rw [one_div, inv_pow]; ring

/-- **Theorem 19** (`Section 5`, `\eqref{eq.qkd3rtj}`, `L651–657`, even $p$):
$\sum_{n=0}^\infty (-1)^n \binom{n+p}{p} \frac{H_n G_{n+t}}{2^n}$ for even $p \in \mathbb{N}$. -/
theorem hasSum_neg_one_pow_mul_choose_add_mul_harmonic_mul_gibonacci_of_even
    (a b : ℝ) {p : ℕ} (hp : Even p) (t : ℤ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * ((n + p).choose p : ℝ) * (harmonic n : ℝ) *
        gibonacci a b ((n : ℤ) + t) / 2 ^ n)
      ((2 / √5) ^ (p + 1) *
          (((harmonic p : ℝ) - Real.log (√5 / 2)) / √5 *
              (gibonacci a b (t - (p : ℤ)) + gibonacci a b (t - (p : ℤ) - 2)) -
            gibonacci a b (t - (p : ℤ) - 1) * Real.log φ) -
        ∑ k ∈ Icc 1 (p / 2), (4 / 5 : ℝ) ^ (p / 2 - k) / (5 * (k : ℝ)) *
          (gibonacci a b (t + 2 * (k : ℤ) - (p : ℤ)) +
            (6 * (k : ℝ) - 1) / (2 * (k : ℝ) - 1) *
              gibonacci a b (t + 2 * (k : ℤ) - (p : ℤ) - 2))) := by
  obtain ⟨m, rfl⟩ := hp
  have hp2 : m + m = 2 * m := by omega
  have hp_div : (m + m) / 2 = m := by omega
  have h1 : |-1 / 2 * φ| < 1 := by
    rw [show -1 / 2 * φ = -(φ / 2) by ring, abs_neg]; exact abs_goldenRatio_div_two_lt_one
  have h2 : |-1 / 2 * ψ| < 1 := by
    rw [show -1 / 2 * ψ = -(ψ / 2) by ring, abs_neg]; exact abs_goldenConj_div_two_lt_one
  have h := hasSum_choose_add_mul_harmonic_mul_gibonacci (a := a) (b := b) (m + m) t h1 h2
  rw [boya_neg_half_phi, boya_neg_half_psi] at h
  have hneg_p : (-1 : ℝ) ^ (m + m + 1) = -1 := (Odd.neg_one_pow ⟨m, by omega⟩)
  set s : ℤ := t - (m + m : ℤ) - 1
  have hpow_phi : φ ^ t * φ ^ (-((m + m : ℕ) : ℤ) - 1) = φ ^ s := by
    rw [← zpow_add₀ Real.goldenRatio_ne_zero]; congr 1; simp only [s]; push_cast; ring
  have hpow_psi : ψ ^ t * ψ ^ (-((m + m : ℕ) : ℤ) - 1) = ψ ^ s := by
    rw [← zpow_add₀ Real.goldenConj_ne_zero]; congr 1; simp only [s]; push_cast; ring
  have hcomb1 := binet_gibonacci_comb a b s
  have hcomb2 := binet_gibonacci_sub_comb a b s
  have hs1 : s + 1 = t - (m + m : ℤ) := by simp only [s]; ring
  have hs2 : s - 1 = t - (m + m : ℤ) - 2 := by simp only [s]; ring
  have hsum_eq :
      (2 / √5) ^ (m + m + 1) *
          ((b - a * ψ) * φ ^ s * (∑ k ∈ Icc 1 (m + m), (√5 / 2) ^ k * φ ^ (k : ℤ) / (k : ℝ)) -
            (a * φ - b) * ψ ^ s *
              (∑ k ∈ Icc 1 (m + m), (-1 : ℝ) ^ k * (√5 / 2) ^ k * ψ ^ (k : ℤ) / (k : ℝ))) /
          √5 =
        ∑ k ∈ Icc 1 m, (4 / 5 : ℝ) ^ (m - k) / (5 * (k : ℝ)) *
          (gibonacci a b (t + 2 * (k : ℤ) - (m + m : ℤ)) +
            (6 * (k : ℝ) - 1) / (2 * (k : ℝ) - 1) *
              gibonacci a b (t + 2 * (k : ℤ) - (m + m : ℤ) - 2)) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum, sum_div, hp2, sum_Icc_one_two_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkm : k ≤ m := (mem_Icc.mp hk).2
    have hodd : ¬Even (2 * k - 1) := Nat.not_even_iff_odd.mpr ⟨k - 1, by omega⟩
    have hev : Even (2 * k) := even_two_mul k
    have h_o :
        ((b - a * ψ) * φ ^ s * ((√5 / 2) ^ (2 * k - 1) * φ ^ ((2 * k - 1 : ℕ) : ℤ)) -
            (a * φ - b) * ψ ^ s *
              ((-1 : ℝ) ^ (2 * k - 1) * (√5 / 2) ^ (2 * k - 1) * ψ ^ ((2 * k - 1 : ℕ) : ℤ))) /
            √5 =
          (√5 / 2) ^ (2 * k - 1) * gibonacci a b (t + 2 * (k : ℤ) - (m + m : ℤ) - 2) := by
      rw [binet_k_sub]
      simp only [hodd, ↓reduceIte]
      have hidx : s + ((2 * k - 1 : ℕ) : ℤ) = t + 2 * (k : ℤ) - (m + m : ℤ) - 2 := by
        simp only [s]; omega
      rw [hidx]
    have h_e :
        ((b - a * ψ) * φ ^ s * ((√5 / 2) ^ (2 * k) * φ ^ ((2 * k : ℕ) : ℤ)) -
            (a * φ - b) * ψ ^ s *
              ((-1 : ℝ) ^ (2 * k) * (√5 / 2) ^ (2 * k) * ψ ^ ((2 * k : ℕ) : ℤ))) / √5 =
          (√5 / 2) ^ (2 * k) *
            ((gibonacci a b (t + 2 * (k : ℤ) - (m + m : ℤ)) +
              gibonacci a b (t + 2 * (k : ℤ) - (m + m : ℤ) - 2)) / √5) := by
      rw [binet_k_sub]
      simp only [hev, ↓reduceIte]
      have hidx1 : s + ((2 * k : ℕ) : ℤ) + 1 = t + 2 * (k : ℤ) - (m + m : ℤ) := by
        simp only [s]; push_cast; ring
      have hidx2 : s + ((2 * k : ℕ) : ℤ) - 1 = t + 2 * (k : ℤ) - (m + m : ℤ) - 2 := by
        simp only [s]; push_cast; ring
      rw [hidx1, hidx2]
    have hp_o : (2 / √5) ^ (2 * m + 1) * (√5 / 2) ^ (2 * k - 1) = (4 / 5 : ℝ) ^ (m - k + 1) := by
      rw [show 2 * m + 1 = (2 * k - 1) + 2 * (m - k + 1) by omega, two_div_sqrt5_mul_pow,
        pow_mul, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, sqrt5_sq]
    have hp_e : (2 / √5) ^ (2 * m + 1) * (√5 / 2) ^ (2 * k) =
        2 / √5 * (4 / 5 : ℝ) ^ (m - k) := by
      rw [show 2 * m + 1 = 2 * k + (2 * (m - k) + 1) by omega, two_div_sqrt5_mul_pow,
        pow_succ', pow_mul, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, sqrt5_sq]
    have h2k1 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      have : 1 ≤ 2 * k := by omega
      push_cast [this]; ring
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hlin : 2 * (k : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    have hsplit :
        (2 / √5) ^ (2 * m + 1) *
            ((b - a * ψ) * φ ^ s *
                  ((√5 / 2) ^ (2 * k - 1) * φ ^ ((2 * k - 1 : ℕ) : ℤ) /
                    ((2 * k - 1 : ℕ) : ℝ)) -
                (a * φ - b) * ψ ^ s *
                  ((-1 : ℝ) ^ (2 * k - 1) * (√5 / 2) ^ (2 * k - 1) *
                    ψ ^ ((2 * k - 1 : ℕ) : ℤ) / ((2 * k - 1 : ℕ) : ℝ))) / √5 +
          (2 / √5) ^ (2 * m + 1) *
            ((b - a * ψ) * φ ^ s *
                  ((√5 / 2) ^ (2 * k) * φ ^ ((2 * k : ℕ) : ℤ) / ((2 * k : ℕ) : ℝ)) -
                (a * φ - b) * ψ ^ s *
                  ((-1 : ℝ) ^ (2 * k) * (√5 / 2) ^ (2 * k) * ψ ^ ((2 * k : ℕ) : ℤ) /
                    ((2 * k : ℕ) : ℝ))) / √5 =
          (2 / √5) ^ (2 * m + 1) / ((2 * k - 1 : ℕ) : ℝ) *
              (((b - a * ψ) * φ ^ s * ((√5 / 2) ^ (2 * k - 1) * φ ^ ((2 * k - 1 : ℕ) : ℤ)) -
                (a * φ - b) * ψ ^ s *
                  ((-1 : ℝ) ^ (2 * k - 1) * (√5 / 2) ^ (2 * k - 1) *
                    ψ ^ ((2 * k - 1 : ℕ) : ℤ))) / √5) +
            (2 / √5) ^ (2 * m + 1) / (2 * (k : ℝ)) *
              (((b - a * ψ) * φ ^ s * ((√5 / 2) ^ (2 * k) * φ ^ ((2 * k : ℕ) : ℤ)) -
                (a * φ - b) * ψ ^ s *
                  ((-1 : ℝ) ^ (2 * k) * (√5 / 2) ^ (2 * k) * ψ ^ ((2 * k : ℕ) : ℤ))) / √5) := by
      push_cast; ring
    have h5 : (2 / √5) / √5 = 2 / 5 := by rw [div_div, ← sq, sqrt5_sq]
    rw [hsplit, h_o, h_e]
    have ht1 :
        (2 / √5) ^ (2 * m + 1) / ((2 * k - 1 : ℕ) : ℝ) *
            ((√5 / 2) ^ (2 * k - 1) * gibonacci a b (t + 2 * (k : ℤ) - (m + m : ℤ) - 2)) =
          ((4 / 5 : ℝ) ^ (m - k) * (4 / 5)) / (2 * (k : ℝ) - 1) *
            gibonacci a b (t + 2 * (k : ℤ) - (m + m : ℤ) - 2) := by
      calc _ = ((2 / √5) ^ (2 * m + 1) * (√5 / 2) ^ (2 * k - 1)) / ((2 * k - 1 : ℕ) : ℝ) *
            gibonacci a b (t + 2 * (k : ℤ) - (m + m : ℤ) - 2) := by ring
        _ = _ := by rw [hp_o, h2k1, pow_succ]
    have ht2 :
        (2 / √5) ^ (2 * m + 1) / (2 * (k : ℝ)) *
            ((√5 / 2) ^ (2 * k) *
              ((gibonacci a b (t + 2 * (k : ℤ) - (m + m : ℤ)) +
                gibonacci a b (t + 2 * (k : ℤ) - (m + m : ℤ) - 2)) / √5)) =
          (4 / 5 : ℝ) ^ (m - k) / (5 * (k : ℝ)) *
            (gibonacci a b (t + 2 * (k : ℤ) - (m + m : ℤ)) +
              gibonacci a b (t + 2 * (k : ℤ) - (m + m : ℤ) - 2)) := by
      calc _ = ((2 / √5) ^ (2 * m + 1) * (√5 / 2) ^ (2 * k)) / √5 / (2 * (k : ℝ)) *
            (gibonacci a b (t + 2 * (k : ℤ) - (m + m : ℤ)) +
              gibonacci a b (t + 2 * (k : ℤ) - (m + m : ℤ) - 2)) := by ring
        _ = (2 / √5 * (4 / 5 : ℝ) ^ (m - k)) / √5 / (2 * (k : ℝ)) *
            (gibonacci a b (t + 2 * (k : ℤ) - (m + m : ℤ)) +
              gibonacci a b (t + 2 * (k : ℤ) - (m + m : ℤ) - 2)) := by rw [hp_e]
        _ = ((2 / √5) / √5) * ((4 / 5 : ℝ) ^ (m - k) / (2 * (k : ℝ))) *
            (gibonacci a b (t + 2 * (k : ℤ) - (m + m : ℤ)) +
              gibonacci a b (t + 2 * (k : ℤ) - (m + m : ℤ) - 2)) := by ring
        _ = _ := by rw [h5]; ring
    rw [ht1, ht2]
    field_simp [hk0, hlin]; ring
  have hrhs :
      ((b - a * ψ) * φ ^ t * ((2 / √5) ^ (m + m + 1) * φ ^ (-((m + m : ℕ) : ℤ) - 1) *
            ((harmonic (m + m) : ℝ) - Real.log (√5 / 2) - Real.log φ -
              ∑ k ∈ Icc 1 (m + m), (√5 / 2) ^ k * φ ^ (k : ℤ) / (k : ℝ))) +
          (a * φ - b) * ψ ^ t * ((-1 : ℝ) ^ (m + m + 1) * (2 / √5) ^ (m + m + 1) *
            ψ ^ (-((m + m : ℕ) : ℤ) - 1) *
            ((harmonic (m + m) : ℝ) - Real.log (√5 / 2) + Real.log φ -
              ∑ k ∈ Icc 1 (m + m), (-1 : ℝ) ^ k * (√5 / 2) ^ k * ψ ^ (k : ℤ) / (k : ℝ)))) /
          √5 =
        (2 / √5) ^ (m + m + 1) *
            (((harmonic (m + m) : ℝ) - Real.log (√5 / 2)) / √5 *
                (gibonacci a b (t - (m + m : ℤ)) + gibonacci a b (t - (m + m : ℤ) - 2)) -
              gibonacci a b (t - (m + m : ℤ) - 1) * Real.log φ) -
          ∑ k ∈ Icc 1 ((m + m) / 2), (4 / 5 : ℝ) ^ ((m + m) / 2 - k) / (5 * (k : ℝ)) *
            (gibonacci a b (t + 2 * (k : ℤ) - (m + m : ℤ)) +
              (6 * (k : ℝ) - 1) / (2 * (k : ℝ) - 1) *
                gibonacci a b (t + 2 * (k : ℤ) - (m + m : ℤ) - 2)) := by
    rw [hneg_p, hp_div, ← hsum_eq, show t - (m + m : ℤ) - 1 = s from rfl, ← hs2, ← hs1, ← hcomb1,
      ← hcomb2, ← hpow_phi, ← hpow_psi]
    ring
  rw [hrhs] at h
  refine h.congr_fun fun n ↦ ?_
  rw [neg_div, one_div, neg_eq_neg_one_mul (2⁻¹ : ℝ), mul_pow, inv_pow]; ring

/-- **Theorem 19** (`Section 5`, `\eqref{eq.qwfkq8r}`, `L659–665`, odd $p$):
$\sum_{n=0}^\infty (-1)^n \binom{n+p}{p} \frac{H_n G_{n+t}}{2^n}$ for odd $p \in \mathbb{N}$. -/
theorem hasSum_neg_one_pow_mul_choose_add_mul_harmonic_mul_gibonacci_of_odd
    (a b : ℝ) {p : ℕ} (hp : Odd p) (t : ℤ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * ((n + p).choose p : ℝ) * (harmonic n : ℝ) *
        gibonacci a b ((n : ℤ) + t) / 2 ^ n)
      ((2 / √5) ^ (p + 1) *
          (((harmonic p : ℝ) - Real.log (√5 / 2)) * gibonacci a b (t - (p : ℤ) - 1) -
            Real.log φ / √5 *
              (gibonacci a b (t - (p : ℤ)) + gibonacci a b (t - (p : ℤ) - 2))) -
        8 / 25 * ∑ k ∈ Icc 1 ((p - 1) / 2),
          (4 / 5 : ℝ) ^ ((p - 1) / 2 - k) / (2 * (k : ℝ) - 1) *
            ((14 * (k : ℝ) - 5) / (4 * (k : ℝ)) *
                gibonacci a b (t + 2 * (k : ℤ) - (p : ℤ) - 1) +
              gibonacci a b (t + 2 * (k : ℤ) - (p : ℤ) - 3)) -
        2 * (gibonacci a b t + gibonacci a b (t - 2)) / (5 * (p : ℝ))) := by
  obtain ⟨m, rfl⟩ := hp
  have hp_div : (2 * m + 1 - 1) / 2 = m := by omega
  have h1 : |-1 / 2 * φ| < 1 := by
    rw [show -1 / 2 * φ = -(φ / 2) by ring, abs_neg]; exact abs_goldenRatio_div_two_lt_one
  have h2 : |-1 / 2 * ψ| < 1 := by
    rw [show -1 / 2 * ψ = -(ψ / 2) by ring, abs_neg]; exact abs_goldenConj_div_two_lt_one
  have h := hasSum_choose_add_mul_harmonic_mul_gibonacci (a := a) (b := b) (2 * m + 1) t h1 h2
  rw [boya_neg_half_phi, boya_neg_half_psi] at h
  have hneg_p : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    exact (even_two_mul (m + 1)).neg_one_pow
  set s : ℤ := t - (2 * m + 1 : ℤ) - 1
  have hpow_phi : φ ^ t * φ ^ (-((2 * m + 1 : ℕ) : ℤ) - 1) = φ ^ s := by
    rw [← zpow_add₀ Real.goldenRatio_ne_zero]; congr 1; simp only [s]; push_cast; ring
  have hpow_psi : ψ ^ t * ψ ^ (-((2 * m + 1 : ℕ) : ℤ) - 1) = ψ ^ s := by
    rw [← zpow_add₀ Real.goldenConj_ne_zero]; congr 1; simp only [s]; push_cast; ring
  have hcomb1 := binet_gibonacci_comb a b s
  have hcomb2 := binet_gibonacci_sub_comb a b s
  have hs1 : s + 1 = t - (2 * m + 1 : ℤ) := by simp only [s]; ring
  have hs2 : s - 1 = t - (2 * m + 1 : ℤ) - 2 := by simp only [s]; ring
  have hsum_eq :
      (2 / √5) ^ (2 * m + 1 + 1) *
          ((b - a * ψ) * φ ^ s *
              (∑ k ∈ Icc 1 (2 * m + 1), (√5 / 2) ^ k * φ ^ (k : ℤ) / (k : ℝ)) +
            (a * φ - b) * ψ ^ s *
              (∑ k ∈ Icc 1 (2 * m + 1),
                (-1 : ℝ) ^ k * (√5 / 2) ^ k * ψ ^ (k : ℤ) / (k : ℝ))) / √5 =
        8 / 25 * ∑ k ∈ Icc 1 m,
          (4 / 5 : ℝ) ^ (m - k) / (2 * (k : ℝ) - 1) *
            ((14 * (k : ℝ) - 5) / (4 * (k : ℝ)) *
                gibonacci a b (t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 1) +
              gibonacci a b (t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 3)) +
        2 * (gibonacci a b t + gibonacci a b (t - 2)) / (5 * ((2 * m + 1 : ℕ) : ℝ)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, sum_Icc_succ_top (by omega), sum_Icc_one_two_mul,
      mul_add, add_div, mul_sum, sum_div]
    have htop :
        (2 / √5) ^ (2 * m + 1 + 1) *
            ((b - a * ψ) * φ ^ s *
                ((√5 / 2) ^ (2 * m + 1) * φ ^ ((2 * m + 1 : ℕ) : ℤ) / ((2 * m + 1 : ℕ) : ℝ)) +
              (a * φ - b) * ψ ^ s *
                ((-1 : ℝ) ^ (2 * m + 1) * (√5 / 2) ^ (2 * m + 1) * ψ ^ ((2 * m + 1 : ℕ) : ℤ) /
                  ((2 * m + 1 : ℕ) : ℝ))) / √5 =
          2 * (gibonacci a b t + gibonacci a b (t - 2)) / (5 * ((2 * m + 1 : ℕ) : ℝ)) := by
      have hodd : ¬Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
      have hk_add :
          ((b - a * ψ) * φ ^ s * ((√5 / 2) ^ (2 * m + 1) * φ ^ ((2 * m + 1 : ℕ) : ℤ)) +
              (a * φ - b) * ψ ^ s *
                ((-1 : ℝ) ^ (2 * m + 1) * (√5 / 2) ^ (2 * m + 1) * ψ ^ ((2 * m + 1 : ℕ) : ℤ))) /
              √5 =
            (√5 / 2) ^ (2 * m + 1) * ((gibonacci a b t + gibonacci a b (t - 2)) / √5) := by
        rw [binet_k_add]
        simp only [hodd, ↓reduceIte]
        have hs_add : s + ((2 * m + 1 : ℕ) : ℤ) + 1 = t := by simp only [s]; push_cast; ring
        have hs_sub : s + ((2 * m + 1 : ℕ) : ℤ) - 1 = t - 2 := by simp only [s]; push_cast; ring
        rw [hs_add, hs_sub]
      have hp_t : (2 / √5) ^ (2 * m + 1 + 1) * (√5 / 2) ^ (2 * m + 1) = 2 / √5 := by
        rw [two_div_sqrt5_mul_pow, pow_one]
      have hsplit_t :
          (2 / √5) ^ (2 * m + 1 + 1) *
              ((b - a * ψ) * φ ^ s *
                  ((√5 / 2) ^ (2 * m + 1) * φ ^ ((2 * m + 1 : ℕ) : ℤ) / ((2 * m + 1 : ℕ) : ℝ)) +
                (a * φ - b) * ψ ^ s *
                  ((-1 : ℝ) ^ (2 * m + 1) * (√5 / 2) ^ (2 * m + 1) * ψ ^ ((2 * m + 1 : ℕ) : ℤ) /
                    ((2 * m + 1 : ℕ) : ℝ))) / √5 =
            (2 / √5) ^ (2 * m + 1 + 1) / ((2 * m + 1 : ℕ) : ℝ) *
              (((b - a * ψ) * φ ^ s * ((√5 / 2) ^ (2 * m + 1) * φ ^ ((2 * m + 1 : ℕ) : ℤ)) +
                (a * φ - b) * ψ ^ s *
                  ((-1 : ℝ) ^ (2 * m + 1) * (√5 / 2) ^ (2 * m + 1) *
                    ψ ^ ((2 * m + 1 : ℕ) : ℤ))) / √5) := by ring
      have h5 : (2 / √5) / √5 = 2 / 5 := by rw [div_div, ← sq, sqrt5_sq]
      calc _ = (2 / √5) ^ (2 * m + 1 + 1) / ((2 * m + 1 : ℕ) : ℝ) *
              ((√5 / 2) ^ (2 * m + 1) * ((gibonacci a b t + gibonacci a b (t - 2)) / √5)) := by
            rw [hsplit_t, hk_add]
        _ = ((2 / √5) ^ (2 * m + 1 + 1) * (√5 / 2) ^ (2 * m + 1)) / √5 /
              ((2 * m + 1 : ℕ) : ℝ) * (gibonacci a b t + gibonacci a b (t - 2)) := by ring
        _ = _ := by rw [hp_t, h5]; ring
    rw [htop]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkm : k ≤ m := (mem_Icc.mp hk).2
    have hodd : ¬Even (2 * k - 1) := Nat.not_even_iff_odd.mpr ⟨k - 1, by omega⟩
    have hev : Even (2 * k) := even_two_mul k
    have h_o :
        ((b - a * ψ) * φ ^ s * ((√5 / 2) ^ (2 * k - 1) * φ ^ ((2 * k - 1 : ℕ) : ℤ)) +
            (a * φ - b) * ψ ^ s *
              ((-1 : ℝ) ^ (2 * k - 1) * (√5 / 2) ^ (2 * k - 1) * ψ ^ ((2 * k - 1 : ℕ) : ℤ))) /
            √5 =
          (√5 / 2) ^ (2 * k - 1) *
            ((gibonacci a b (t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 1) +
              gibonacci a b (t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 3)) / √5) := by
      rw [binet_k_add]
      simp only [hodd, ↓reduceIte]
      have hidx1 : s + ((2 * k - 1 : ℕ) : ℤ) + 1 = t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 1 := by
        simp only [s]; omega
      have hidx2 : s + ((2 * k - 1 : ℕ) : ℤ) - 1 = t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 3 := by
        simp only [s]; omega
      rw [hidx1, hidx2]
    have h_e :
        ((b - a * ψ) * φ ^ s * ((√5 / 2) ^ (2 * k) * φ ^ ((2 * k : ℕ) : ℤ)) +
            (a * φ - b) * ψ ^ s *
              ((-1 : ℝ) ^ (2 * k) * (√5 / 2) ^ (2 * k) * ψ ^ ((2 * k : ℕ) : ℤ))) / √5 =
          (√5 / 2) ^ (2 * k) * gibonacci a b (t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 1) := by
      rw [binet_k_add]
      simp only [hev, ↓reduceIte]
      have hidx : s + ((2 * k : ℕ) : ℤ) = t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 1 := by
        simp only [s]; push_cast; ring
      rw [hidx]
    have hp_o : (2 / √5) ^ (2 * m + 1 + 1) * (√5 / 2) ^ (2 * k - 1) =
        2 / √5 * (4 / 5 : ℝ) ^ (m - k + 1) := by
      rw [show 2 * m + 1 + 1 = (2 * k - 1) + (2 * (m - k + 1) + 1) by omega, two_div_sqrt5_mul_pow,
        pow_succ', pow_mul, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, sqrt5_sq]
    have hp_e : (2 / √5) ^ (2 * m + 1 + 1) * (√5 / 2) ^ (2 * k) =
        (4 / 5 : ℝ) ^ (m - k + 1) := by
      rw [show 2 * m + 1 + 1 = 2 * k + 2 * (m - k + 1) by omega, two_div_sqrt5_mul_pow,
        pow_mul, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, sqrt5_sq]
    have h2k1 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      have : 1 ≤ 2 * k := by omega
      push_cast [this]; ring
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hlin : 2 * (k : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    have hsplit :
        (2 / √5) ^ (2 * m + 1 + 1) *
            (((b - a * ψ) * φ ^ s *
                  ((√5 / 2) ^ (2 * k - 1) * φ ^ ((2 * k - 1 : ℕ) : ℤ) /
                    ((2 * k - 1 : ℕ) : ℝ)) +
                (a * φ - b) * ψ ^ s *
                  ((-1 : ℝ) ^ (2 * k - 1) * (√5 / 2) ^ (2 * k - 1) *
                    ψ ^ ((2 * k - 1 : ℕ) : ℤ) / ((2 * k - 1 : ℕ) : ℝ))) +
              ((b - a * ψ) * φ ^ s *
                  ((√5 / 2) ^ (2 * k) * φ ^ ((2 * k : ℕ) : ℤ) / ((2 * k : ℕ) : ℝ)) +
                (a * φ - b) * ψ ^ s *
                  ((-1 : ℝ) ^ (2 * k) * (√5 / 2) ^ (2 * k) * ψ ^ ((2 * k : ℕ) : ℤ) /
                    ((2 * k : ℕ) : ℝ)))) / √5 =
          (2 / √5) ^ (2 * m + 1 + 1) / ((2 * k - 1 : ℕ) : ℝ) *
              (((b - a * ψ) * φ ^ s * ((√5 / 2) ^ (2 * k - 1) * φ ^ ((2 * k - 1 : ℕ) : ℤ)) +
                (a * φ - b) * ψ ^ s *
                  ((-1 : ℝ) ^ (2 * k - 1) * (√5 / 2) ^ (2 * k - 1) *
                    ψ ^ ((2 * k - 1 : ℕ) : ℤ))) / √5) +
            (2 / √5) ^ (2 * m + 1 + 1) / (2 * (k : ℝ)) *
              (((b - a * ψ) * φ ^ s * ((√5 / 2) ^ (2 * k) * φ ^ ((2 * k : ℕ) : ℤ)) +
                (a * φ - b) * ψ ^ s *
                  ((-1 : ℝ) ^ (2 * k) * (√5 / 2) ^ (2 * k) * ψ ^ ((2 * k : ℕ) : ℤ))) / √5) := by
      push_cast; ring
    have h5 : (2 / √5) / √5 = 2 / 5 := by rw [div_div, ← sq, sqrt5_sq]
    rw [hsplit, h_o, h_e]
    have ht1 :
        (2 / √5) ^ (2 * m + 1 + 1) / ((2 * k - 1 : ℕ) : ℝ) *
            ((√5 / 2) ^ (2 * k - 1) *
              ((gibonacci a b (t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 1) +
                gibonacci a b (t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 3)) / √5)) =
          8 / 25 * ((4 / 5 : ℝ) ^ (m - k) / (2 * (k : ℝ) - 1)) *
            (gibonacci a b (t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 1) +
              gibonacci a b (t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 3)) := by
      calc _ = ((2 / √5) ^ (2 * m + 1 + 1) * (√5 / 2) ^ (2 * k - 1)) / √5 /
              ((2 * k - 1 : ℕ) : ℝ) *
            (gibonacci a b (t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 1) +
              gibonacci a b (t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 3)) := by ring
        _ = (2 / √5 * ((4 / 5 : ℝ) ^ (m - k) * (4 / 5))) / √5 / (2 * (k : ℝ) - 1) *
            (gibonacci a b (t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 1) +
              gibonacci a b (t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 3)) := by
            rw [hp_o, h2k1, pow_succ]
        _ = ((2 / √5) / √5 * (4 / 5)) * ((4 / 5 : ℝ) ^ (m - k) / (2 * (k : ℝ) - 1)) *
            (gibonacci a b (t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 1) +
              gibonacci a b (t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 3)) := by ring
        _ = _ := by rw [h5]; ring
    have ht2 :
        (2 / √5) ^ (2 * m + 1 + 1) / (2 * (k : ℝ)) *
            ((√5 / 2) ^ (2 * k) * gibonacci a b (t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 1)) =
          ((4 / 5 : ℝ) ^ (m - k) * (4 / 5)) / (2 * (k : ℝ)) *
            gibonacci a b (t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 1) := by
      calc _ = ((2 / √5) ^ (2 * m + 1 + 1) * (√5 / 2) ^ (2 * k)) / (2 * (k : ℝ)) *
            gibonacci a b (t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 1) := by ring
        _ = _ := by rw [hp_e, pow_succ]
    rw [ht1, ht2]
    field_simp [hk0, hlin]; ring
  have hrhs :
      ((b - a * ψ) * φ ^ t * ((2 / √5) ^ (2 * m + 1 + 1) * φ ^ (-((2 * m + 1 : ℕ) : ℤ) - 1) *
            ((harmonic (2 * m + 1) : ℝ) - Real.log (√5 / 2) - Real.log φ -
              ∑ k ∈ Icc 1 (2 * m + 1), (√5 / 2) ^ k * φ ^ (k : ℤ) / (k : ℝ))) +
          (a * φ - b) * ψ ^ t * ((-1 : ℝ) ^ (2 * m + 1 + 1) * (2 / √5) ^ (2 * m + 1 + 1) *
            ψ ^ (-((2 * m + 1 : ℕ) : ℤ) - 1) *
            ((harmonic (2 * m + 1) : ℝ) - Real.log (√5 / 2) + Real.log φ -
              ∑ k ∈ Icc 1 (2 * m + 1),
                (-1 : ℝ) ^ k * (√5 / 2) ^ k * ψ ^ (k : ℤ) / (k : ℝ)))) / √5 =
        (2 / √5) ^ (2 * m + 1 + 1) *
            (((harmonic (2 * m + 1) : ℝ) - Real.log (√5 / 2)) *
                gibonacci a b (t - (2 * m + 1 : ℤ) - 1) -
              Real.log φ / √5 *
                (gibonacci a b (t - (2 * m + 1 : ℤ)) +
                  gibonacci a b (t - (2 * m + 1 : ℤ) - 2))) -
          8 / 25 * ∑ k ∈ Icc 1 ((2 * m + 1 - 1) / 2),
            (4 / 5 : ℝ) ^ ((2 * m + 1 - 1) / 2 - k) / (2 * (k : ℝ) - 1) *
              ((14 * (k : ℝ) - 5) / (4 * (k : ℝ)) *
                  gibonacci a b (t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 1) +
                gibonacci a b (t + 2 * (k : ℤ) - (2 * m + 1 : ℤ) - 3)) -
          2 * (gibonacci a b t + gibonacci a b (t - 2)) / (5 * ((2 * m + 1 : ℕ) : ℝ)) := by
    rw [hneg_p, hp_div]
    calc _ = (2 / √5) ^ (2 * m + 1 + 1) *
            (((harmonic (2 * m + 1) : ℝ) - Real.log (√5 / 2)) *
                (((b - a * ψ) * (φ ^ t * φ ^ (-((2 * m + 1 : ℕ) : ℤ) - 1)) +
                  (a * φ - b) * (ψ ^ t * ψ ^ (-((2 * m + 1 : ℕ) : ℤ) - 1))) / √5) -
              Real.log φ / √5 *
                ((b - a * ψ) * (φ ^ t * φ ^ (-((2 * m + 1 : ℕ) : ℤ) - 1)) -
                  (a * φ - b) * (ψ ^ t * ψ ^ (-((2 * m + 1 : ℕ) : ℤ) - 1)))) -
          (2 / √5) ^ (2 * m + 1 + 1) *
            ((b - a * ψ) * (φ ^ t * φ ^ (-((2 * m + 1 : ℕ) : ℤ) - 1)) *
                (∑ k ∈ Icc 1 (2 * m + 1), (√5 / 2) ^ k * φ ^ (k : ℤ) / (k : ℝ)) +
              (a * φ - b) * (ψ ^ t * ψ ^ (-((2 * m + 1 : ℕ) : ℤ) - 1)) *
                (∑ k ∈ Icc 1 (2 * m + 1),
                  (-1 : ℝ) ^ k * (√5 / 2) ^ k * ψ ^ (k : ℤ) / (k : ℝ))) / √5 := by ring
      _ = _ := by rw [hpow_phi, hpow_psi, hcomb1, hcomb2, hs2, hs1, hsum_eq]; ring
  rw [hrhs] at h
  refine h.congr_fun fun n ↦ ?_
  rw [neg_div, one_div, neg_eq_neg_one_mul (2⁻¹ : ℝ), mul_pow, inv_pow]; ring

/-! ### Chen Theorem 6 (`L673`) and Theorem 20 (`\eqref{thm_gf1}`, `L676–697`) -/

/-- **Chen Theorem 6** (`Section 5`, `L673`):
$\sum_{n=0}^\infty \binom{2n}{n} H_{2n} x^n =
\frac{1}{\sqrt{1 - 4x}} \ln\left(\frac{1 + \sqrt{1 - 4x}}{2(1 - 4x)}\right)$
for $|x| < 1/4$. -/
theorem hasSum_centralBinom_mul_harmonic_two_mul {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * (harmonic (2 * n) : ℝ) * x ^ n)
      (1 / √(1 - 4 * x) * Real.log ((1 + √(1 - 4 * x)) / (2 * (1 - 4 * x)))) := by
  have h1 := (hasSum_centralBinom_mul_harmonic_mul_pow hx).mul_left (1 / 2 : ℝ)
  have h2 := hasSum_centralBinom_mul_oddHarmonic_mul_pow hx
  have hpos : 0 < 1 - 4 * x := by linarith [abs_lt.mp hx]
  have hrt : 0 < √(1 - 4 * x) := Real.sqrt_pos.mpr hpos
  have hsq : √(1 - 4 * x) ^ 2 = 1 - 4 * x := Real.sq_sqrt hpos.le
  have hdiv : (1 + √(1 - 4 * x)) / (2 * (1 - 4 * x)) =
      ((1 + √(1 - 4 * x)) / (2 * √(1 - 4 * x))) * (√(1 - 4 * x))⁻¹ := by
    field_simp [hrt.ne']; exact hsq
  have hrhs :
      1 / 2 * (2 / √(1 - 4 * x) * Real.log ((1 + √(1 - 4 * x)) / (2 * √(1 - 4 * x)))) +
          -Real.log (1 - 4 * x) / (2 * √(1 - 4 * x)) =
        1 / √(1 - 4 * x) * Real.log ((1 + √(1 - 4 * x)) / (2 * (1 - 4 * x))) := by
    rw [hdiv, Real.log_mul (by positivity) (inv_ne_zero hrt.ne'), Real.log_inv,
      ← hsq, Real.log_pow, hsq]
    push_cast; ring
  rw [← hrhs]
  refine (h1.add h2).congr_fun fun n ↦ ?_
  rw [harmonic_two_mul n]; ring

/-- **Theorem 20** (`Section 5`, `\eqref{thm_gf1}`, `L679–680`, full $|x| < 1/4$):
$\sum_{n=0}^\infty \binom{2n}{n} H_{2n+1} x^n =
\frac{1}{\sqrt{1 - 4x}} \ln\left(\frac{1 + \sqrt{1 - 4x}}{2(1 - 4x)}\right) +
\mathrm{arcsinSqrtRatio}(x)$. -/
theorem hasSum_centralBinom_mul_harmonic_two_mul_add_one {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * (harmonic (2 * n + 1) : ℝ) * x ^ n)
      (1 / √(1 - 4 * x) * Real.log ((1 + √(1 - 4 * x)) / (2 * (1 - 4 * x))) +
        arcsinSqrtRatio x) := by
  have h1 := hasSum_centralBinom_mul_harmonic_two_mul hx
  have h2 := hasSum_centralBinom_div_two_mul_add_one hx
  refine (h1.add h2).congr_fun fun n ↦ ?_
  rw [harmonic_two_mul_add_one n, oddHarmonic_one_succ n, ← add_assoc, ← harmonic_two_mul n]
  ring

/-- **Theorem 20** (`Section 5`, `\eqref{thm_gf1}`, `L679–680`, $0 < x < 1/4$):
explicit $\arcsin(2\sqrt{x}) / (2\sqrt{x})$ form. -/
theorem hasSum_centralBinom_mul_harmonic_two_mul_add_one_of_pos {x : ℝ} (hx0 : 0 < x)
    (hx : x < 1 / 4) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * (harmonic (2 * n + 1) : ℝ) * x ^ n)
      (1 / √(1 - 4 * x) * Real.log ((1 + √(1 - 4 * x)) / (2 * (1 - 4 * x))) +
        Real.arcsin (2 * √x) / (2 * √x)) := by
  have h := hasSum_centralBinom_mul_harmonic_two_mul_add_one
    (abs_lt.mpr ⟨by linarith, hx⟩)
  rwa [arcsinSqrtRatio_of_pos hx0] at h

/-- **Theorem 20** (`Section 5`, `L681`, alternating form for $|x| < 1/4$):
$\sum_{n=0}^\infty (-1)^n \binom{2n}{n} H_{2n+1} x^n$ on $|x| < 1/4$. -/
theorem hasSum_neg_one_pow_mul_centralBinom_mul_harmonic_two_mul_add_one {x : ℝ}
    (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) * (harmonic (2 * n + 1) : ℝ) * x ^ n)
      (1 / √(1 + 4 * x) * Real.log ((1 + √(1 + 4 * x)) / (2 * (1 + 4 * x))) +
        arcsinSqrtRatio (-x)) := by
  have h := hasSum_centralBinom_mul_harmonic_two_mul_add_one (x := -x) (by rwa [abs_neg])
  rw [show 1 - 4 * -x = 1 + 4 * x by ring] at h
  refine h.congr_fun fun n ↦ ?_
  rw [neg_eq_neg_one_mul x, mul_pow]; ring

/-- **Theorem 20** (`Section 5`, `L681`, $0 < x < 1/4$):
explicit $\ln(2\sqrt{x} + \sqrt{1 + 4x}) / (2\sqrt{x})$ form. -/
theorem hasSum_neg_one_pow_mul_centralBinom_mul_harmonic_two_mul_add_one_of_pos {x : ℝ}
    (hx0 : 0 < x) (hx : x < 1 / 4) :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) * (harmonic (2 * n + 1) : ℝ) * x ^ n)
      (1 / √(1 + 4 * x) * Real.log ((1 + √(1 + 4 * x)) / (2 * (1 + 4 * x))) +
        Real.log (2 * √x + √(1 + 4 * x)) / (2 * √x)) := by
  have h := hasSum_neg_one_pow_mul_centralBinom_mul_harmonic_two_mul_add_one
    (abs_lt.mpr ⟨by linarith, hx⟩)
  rwa [arcsinSqrtRatio_neg_of_pos hx0] at h

/-! ### Corollary 21 (`L698–708`) -/

private lemma catalan_le_four_pow (n : ℕ) : (catalan n : ℝ) ≤ 4 ^ n := by
  have h1 : (catalan n : ℝ) ≤ (Nat.centralBinom n : ℝ) := by
    rw [catalan_eq_centralBinom_div]
    exact_mod_cast Nat.div_le_self n.centralBinom (n + 1)
  exact h1.trans (by exact_mod_cast Nat.centralBinom_le_four_pow n)

private lemma succ_mul_catalan_eq_centralBinom (n : ℕ) :
    ((n : ℝ) + 1) * (catalan n : ℝ) = (Nat.centralBinom n : ℝ) := by
  have hnat : (n + 1) * catalan n = Nat.centralBinom n := by
    rw [catalan_eq_centralBinom_div]
    exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n)
  have hR : ((n + 1 : ℕ) : ℝ) * (catalan n : ℝ) = (Nat.centralBinom n : ℝ) := by exact_mod_cast hnat
  push_cast at hR; exact hR

private lemma hasDerivAt_cor21_R1 {y : ℝ} (hy : 0 < 1 - 4 * y) :
    HasDerivAt (fun z : ℝ ↦ Real.log 2 - (1 + √(1 - 4 * z)) * Real.log (1 + √(1 - 4 * z)) +
        √(1 - 4 * z) * Real.log (2 * (1 - 4 * z)))
      (2 / √(1 - 4 * y) * Real.log ((1 + √(1 - 4 * y)) / (2 * (1 - 4 * y))) -
        2 / √(1 - 4 * y)) y := by
  have hrt_pos : 0 < √(1 - 4 * y) := Real.sqrt_pos.mpr hy
  have hsq : √(1 - 4 * y) ^ 2 = 1 - 4 * y := Real.sq_sqrt hy.le
  have hlin : HasDerivAt (fun z : ℝ ↦ 1 - 4 * z) (-4) y := by
    simpa using ((hasDerivAt_id y).const_mul 4).const_sub 1
  have hrt : HasDerivAt (fun z : ℝ ↦ √(1 - 4 * z)) (-2 / √(1 - 4 * y)) y := by
    refine ((Real.hasDerivAt_sqrt hy.ne').comp y hlin).congr_deriv ?_; ring
  have h1rt : HasDerivAt (fun z : ℝ ↦ 1 + √(1 - 4 * z)) (-2 / √(1 - 4 * y)) y := by
    simpa using hrt.const_add 1
  have h1p_pos : 0 < 1 + √(1 - 4 * y) := by positivity
  have hlog1 : HasDerivAt (fun z : ℝ ↦ Real.log (1 + √(1 - 4 * z)))
      (-2 / √(1 - 4 * y) / (1 + √(1 - 4 * y))) y := h1rt.log h1p_pos.ne'
  have h2lin : HasDerivAt (fun z : ℝ ↦ 2 * (1 - 4 * z)) (-8) y :=
    (hlin.const_mul 2).congr_deriv (by ring)
  have hlog2 : HasDerivAt (fun z : ℝ ↦ Real.log (2 * (1 - 4 * z))) (-8 / (2 * (1 - 4 * y))) y :=
    h2lin.log (by positivity)
  have htot := ((hasDerivAt_const y (Real.log 2)).sub (h1rt.mul hlog1)).add (hrt.mul hlog2)
  refine htot.congr_deriv ?_
  rw [Real.log_div h1p_pos.ne' (by positivity)]
  field_simp [hrt_pos.ne', h1p_pos.ne', hy.ne']; rw [hsq]; ring

private lemma hasDerivAt_cor21_R2_pos {y : ℝ} (hy0 : 0 < y) (hy : y < 1 / 4) :
    HasDerivAt (fun z : ℝ ↦ 2 * √z * Real.arcsin (2 * √z))
      (2 * (Real.arcsin (2 * √y) / (2 * √y)) + 2 / √(1 - 4 * y)) y := by
  have hy_rt : 0 < √y := Real.sqrt_pos.mpr hy0
  have h2rt : HasDerivAt (fun z : ℝ ↦ 2 * √z) (1 / √y) y := by
    refine ((Real.hasDerivAt_sqrt hy0.ne').const_mul 2).congr_deriv ?_; ring
  have hlt : 2 * √y < 1 := by
    have hsq : (2 * √y) ^ 2 < 1 ^ 2 := by rw [mul_pow, Real.sq_sqrt hy0.le]; linarith
    nlinarith
  have hne1 : 2 * √y ≠ -1 := by linarith [hy_rt]
  have hasin : HasDerivAt (fun z : ℝ ↦ Real.arcsin (2 * √z))
      (1 / √(1 - (2 * √y) ^ 2) * (1 / √y)) y :=
    HasDerivAt.comp y (Real.hasDerivAt_arcsin hne1 hlt.ne) h2rt
  refine (h2rt.mul hasin).congr_deriv ?_
  rw [mul_pow, Real.sq_sqrt hy0.le, show (2 : ℝ) ^ 2 * y = 4 * y by ring]
  have h14 : 0 < 1 - 4 * y := by linarith
  have hrt14 : √(1 - 4 * y) ≠ 0 := by positivity
  field_simp [hy_rt.ne', hrt14]

private lemma hasDerivAt_cor21_R2_neg {y : ℝ} (hy0 : y < 0) (hy : -1 / 4 < y) :
    HasDerivAt (fun z : ℝ ↦ -2 * √(-z) * Real.arsinh (2 * √(-z)))
      (2 * (Real.arsinh (2 * √(-y)) / (2 * √(-y))) + 2 / √(1 - 4 * y)) y := by
  have hy_neg : 0 < -y := neg_pos.mpr hy0
  have hy_rt : 0 < √(-y) := Real.sqrt_pos.mpr hy_neg
  have hneg : HasDerivAt (fun z : ℝ ↦ -z) (-1) y := (hasDerivAt_id y).neg
  have h2rt : HasDerivAt (fun z : ℝ ↦ -2 * √(-z)) (1 / √(-y)) y := by
    refine (((Real.hasDerivAt_sqrt hy_neg.ne').comp y hneg).const_mul (-2)).congr_deriv ?_; ring
  have h2rt_pos : HasDerivAt (fun z : ℝ ↦ 2 * √(-z)) (-1 / √(-y)) y := by
    refine (((Real.hasDerivAt_sqrt hy_neg.ne').comp y hneg).const_mul 2).congr_deriv ?_; ring
  have hasinh : HasDerivAt (fun z : ℝ ↦ Real.arsinh (2 * √(-z)))
      ((√(1 + (2 * √(-y)) ^ 2))⁻¹ * (-1 / √(-y))) y :=
    (Real.hasDerivAt_arsinh _).comp y h2rt_pos
  refine (h2rt.mul hasinh).congr_deriv ?_
  rw [mul_pow, Real.sq_sqrt hy_neg.le, show 1 + (2 : ℝ) ^ 2 * -y = 1 - 4 * y by ring]
  have h14 : 0 < 1 - 4 * y := by linarith
  have hrt14 : √(1 - 4 * y) ≠ 0 := by positivity
  field_simp [hy_rt.ne', hrt14]

/-- **Corollary 21** (`Section 5`, `L698–708`, full $|x| < 1/4$, $x \ne 0$):
$\sum_{n=0}^\infty C_n H_{2n+1} x^n = \frac{1}{2x} \big(\ln 2 -
(1 + \sqrt{1 - 4x}) \ln(1 + \sqrt{1 - 4x}) + \sqrt{1 - 4x} \ln(2(1 - 4x)) +
4x\,\mathrm{arcsinSqrtRatio}(x)\big)$. -/
theorem hasSum_catalan_mul_harmonic_two_mul_add_one {x : ℝ} (hx : |x| < 1 / 4) (hx0 : x ≠ 0) :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * (harmonic (2 * n + 1) : ℝ) * x ^ n)
      (1 / (2 * x) * (Real.log 2 -
        (1 + √(1 - 4 * x)) * Real.log (1 + √(1 - 4 * x)) +
        √(1 - 4 * x) * Real.log (2 * (1 - 4 * x)) + 4 * x * arcsinSqrtRatio x)) := by
  let f : ℕ → ℝ → ℝ := fun n y ↦ 2 * (catalan n : ℝ) * (harmonic (2 * n + 1) : ℝ) * y ^ (n + 1)
  let g : ℕ → ℝ → ℝ := fun n y ↦ 2 * (Nat.centralBinom n : ℝ) * (harmonic (2 * n + 1) : ℝ) * y ^ n
  have hsum_f : ∀ y ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4), Summable (fun n ↦ f n y) := by
    intro y hy
    have hy_abs : |y| < 1 / 4 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
    have h4y : |4 * abs y| < 1 := by
      rw [abs_of_nonneg (by positivity)]; linarith
    have hmaj : Summable (fun n : ℕ ↦ 4 * ((n + 1).choose 1 : ℝ) * (4 * |y|) ^ n) :=
      ((hasSum_choose_add_mul_pow 1 h4y).summable.mul_left 4).congr fun n ↦ by ring
    refine hmaj.of_norm_bounded fun n ↦ ?_
    dsimp [f]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (harmonic_nonneg _), abs_pow]
    have hcat := catalan_le_four_pow n
    have hH : (harmonic (2 * n + 1) : ℝ) ≤ 2 * (n : ℝ) + 1 := by
      exact_mod_cast harmonic_cast_le (2 * n + 1)
    have hy1 : |y| ≤ 1 := by linarith
    have hyp : |y| ^ (n + 1) ≤ |y| ^ n := by
      rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hy1
    have hHn : 2 * (2 * (n : ℝ) + 1) ≤ 4 * ((n + 1).choose 1 : ℝ) := by
      simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]; linarith
    calc 2 * (catalan n : ℝ) * (harmonic (2 * n + 1) : ℝ) * |y| ^ (n + 1)
        ≤ 2 * 4 ^ n * (2 * (n : ℝ) + 1) * |y| ^ n := by gcongr; exact harmonic_nonneg _
      _ = (2 * (2 * (n : ℝ) + 1)) * (4 * |y|) ^ n := by rw [mul_pow]; ring
      _ ≤ 4 * ((n + 1).choose 1 : ℝ) * (4 * |y|) ^ n := by gcongr
  let S : ℝ → ℝ := fun y ↦ ∑' n : ℕ, f n y
  have hderiv_S : ∀ y ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4),
      HasDerivAt S (2 * (1 / √(1 - 4 * y) *
          Real.log ((1 + √(1 - 4 * y)) / (2 * (1 - 4 * y))) + arcsinSqrtRatio y)) y := by
    intro y hy
    have hy_abs : |y| < 1 / 4 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
    set r : ℝ := (|y| + 1 / 4) / 2
    have hr0 : 0 ≤ r := by positivity
    have hr14 : r < 1 / 4 := by simp only [r]; linarith
    have hy_mem : y ∈ Set.Ioo (-r) r := abs_lt.mp (by simp only [r]; linarith)
    let u : ℕ → ℝ := fun n ↦ 4 * ((n + 1).choose 1 : ℝ) * (4 * r) ^ n
    have hu : Summable u := by
      have hs := hasSum_choose_add_mul_pow 1 (x := 4 * r)
        (by rw [abs_of_nonneg (by positivity)]; linarith)
      exact (hs.summable.mul_left 4).congr fun n ↦ by simp only [u]; ring
    have hd_all : ∀ n z, z ∈ Set.Ioo (-r) r → HasDerivAt (f n) (g n z) z := fun n z _ ↦ by
      dsimp [f, g]
      have hd := ((hasDerivAt_id z).pow (n + 1)).const_mul
        (2 * (catalan n : ℝ) * (harmonic (2 * n + 1) : ℝ))
      refine hd.congr_deriv ?_
      simp only [Nat.add_sub_cancel, id_eq, mul_one]
      have hcb := succ_mul_catalan_eq_centralBinom n
      push_cast
      calc 2 * (catalan n : ℝ) * (harmonic (2 * n + 1) : ℝ) * (((n : ℝ) + 1) * z ^ n)
          = 2 * (((n : ℝ) + 1) * (catalan n : ℝ)) * (harmonic (2 * n + 1) : ℝ) * z ^ n := by ring
        _ = 2 * (Nat.centralBinom n : ℝ) * (harmonic (2 * n + 1) : ℝ) * z ^ n := by rw [hcb]
    have hbd_all : ∀ n z, z ∈ Set.Ioo (-r) r → ‖g n z‖ ≤ u n := fun n z hz ↦ by
      dsimp [g, u]
      have hzr : |z| ≤ r := (abs_lt.mpr hz).le
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (harmonic_nonneg _), abs_pow]
      have hcb : (Nat.centralBinom n : ℝ) ≤ 4 ^ n := by
        exact_mod_cast Nat.centralBinom_le_four_pow n
      have hH : (harmonic (2 * n + 1) : ℝ) ≤ 2 * (n : ℝ) + 1 := by
        exact_mod_cast harmonic_cast_le (2 * n + 1)
      have hHn : 2 * (2 * (n : ℝ) + 1) ≤ 4 * ((n + 1).choose 1 : ℝ) := by
        simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]; linarith
      calc 2 * (Nat.centralBinom n : ℝ) * (harmonic (2 * n + 1) : ℝ) * |z| ^ n
          ≤ 2 * 4 ^ n * (2 * (n : ℝ) + 1) * r ^ n := by gcongr; exact harmonic_nonneg _
        _ = (2 * (2 * (n : ℝ) + 1)) * (4 * r) ^ n := by rw [mul_pow]; ring
        _ ≤ 4 * ((n + 1).choose 1 : ℝ) * (4 * r) ^ n := by gcongr
    have hderiv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      hd_all hbd_all hy_mem (hsum_f y hy) hy_mem
    have hsum_g := (hasSum_centralBinom_mul_harmonic_two_mul_add_one hy_abs).mul_left 2
    have hts : ∑' n : ℕ, g n y = 2 * (1 / √(1 - 4 * y) *
        Real.log ((1 + √(1 - 4 * y)) / (2 * (1 - 4 * y))) + arcsinSqrtRatio y) := by
      rw [← hsum_g.tsum_eq]; refine tsum_congr fun n ↦ ?_; dsimp [g]; ring
    rwa [hts] at hderiv
  let R1 : ℝ → ℝ := fun z ↦ Real.log 2 - (1 + √(1 - 4 * z)) * Real.log (1 + √(1 - 4 * z)) +
    √(1 - 4 * z) * Real.log (2 * (1 - 4 * z))
  have hS0 : S 0 = 0 := by dsimp [S, f]; simp [tsum_zero]
  have hR1_0 : R1 0 = 0 := by dsimp [R1]; norm_num; ring
  have hS_cont : ContinuousAt S 0 := (hderiv_S 0 ⟨by norm_num, by norm_num⟩).continuousAt
  have hR1_cont : ContinuousAt R1 0 := (hasDerivAt_cor21_R1 (y := 0) (by norm_num)).continuousAt
  have hSx_eq : S x = R1 x + 4 * x * arcsinSqrtRatio x := by
    rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
    · have hx_mem : x ∈ Set.Ioo (-1 / 4 : ℝ) 0 := ⟨by linarith [(abs_lt.mp hx).1], hx_neg⟩
      let H : ℝ → ℝ := fun z ↦ S z - (R1 z + (-2 * √(-z) * Real.arsinh (2 * √(-z))))
      have hH_deriv : ∀ y ∈ Set.Ioo (-1 / 4 : ℝ) 0, HasDerivAt H 0 y := fun y hy ↦ by
        have hS' := hderiv_S y ⟨hy.1, by linarith [hy.2]⟩
        have hR1' := hasDerivAt_cor21_R1 (y := y) (by linarith [hy.2])
        have hR2' := hasDerivAt_cor21_R2_neg hy.2 hy.1
        have hcomb := hS'.sub (hR1'.add hR2')
        rw [arcsinSqrtRatio_of_neg hy.2] at hcomb
        exact hcomb.congr_deriv (by ring)
      have hconst : ∀ y ∈ Set.Ioo (-1 / 4 : ℝ) 0, H x = H y := fun y hy ↦
        isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun z hz ↦ (hH_deriv z hz).differentiableAt.differentiableWithinAt)
          (fun z hz ↦ (hH_deriv z hz).deriv) hx_mem hy
      have hH_tend : Tendsto H (𝓝[<] 0) (𝓝 0) := by
        have hR2_cont : ContinuousAt (fun z : ℝ ↦ -2 * √(-z) * Real.arsinh (2 * √(-z))) 0 := by
          fun_prop
        have hcont : ContinuousAt H 0 := hS_cont.sub (hR1_cont.add hR2_cont)
        have hH0 : H 0 = 0 := by simp [H, hS0, hR1_0]
        simpa [hH0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hconst_tend : Tendsto H (𝓝[<] 0) (𝓝 (H x)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 / 4 : ℝ) < 0)] with y hy
        exact hconst y hy
      have hHx0 : H x = 0 := tendsto_nhds_unique hconst_tend hH_tend
      have hR2_eq : -2 * √(-x) * Real.arsinh (2 * √(-x)) = 4 * x * arcsinSqrtRatio x := by
        rw [arcsinSqrtRatio_of_neg hx_neg]
        have hrt : √(-x) ≠ 0 := Real.sqrt_ne_zero'.mpr (neg_pos.mpr hx_neg)
        have hsq : √(-x) ^ 2 = -x := Real.sq_sqrt (by linarith)
        field_simp [hrt]; linarith [hsq]
      dsimp [H] at hHx0; linarith
    · have hx_mem : x ∈ Set.Ioo (0 : ℝ) (1 / 4) := ⟨hx_pos, (abs_lt.mp hx).2⟩
      let H : ℝ → ℝ := fun z ↦ S z - (R1 z + 2 * √z * Real.arcsin (2 * √z))
      have hH_deriv : ∀ y ∈ Set.Ioo (0 : ℝ) (1 / 4), HasDerivAt H 0 y := fun y hy ↦ by
        have hS' := hderiv_S y ⟨by linarith [hy.1], hy.2⟩
        have hR1' := hasDerivAt_cor21_R1 (y := y) (by linarith [hy.2])
        have hR2' := hasDerivAt_cor21_R2_pos hy.1 hy.2
        have hcomb := hS'.sub (hR1'.add hR2')
        rw [arcsinSqrtRatio_of_pos hy.1] at hcomb
        exact hcomb.congr_deriv (by ring)
      have hconst : ∀ y ∈ Set.Ioo (0 : ℝ) (1 / 4), H x = H y := fun y hy ↦
        isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun z hz ↦ (hH_deriv z hz).differentiableAt.differentiableWithinAt)
          (fun z hz ↦ (hH_deriv z hz).deriv) hx_mem hy
      have hH_tend : Tendsto H (𝓝[>] 0) (𝓝 0) := by
        have hR2_cont : ContinuousAt (fun z : ℝ ↦ 2 * √z * Real.arcsin (2 * √z)) 0 := by fun_prop
        have hcont : ContinuousAt H 0 := hS_cont.sub (hR1_cont.add hR2_cont)
        have hH0 : H 0 = 0 := by simp [H, hS0, hR1_0]
        simpa [hH0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hconst_tend : Tendsto H (𝓝[>] 0) (𝓝 (H x)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
        exact hconst y hy
      have hHx0 : H x = 0 := tendsto_nhds_unique hconst_tend hH_tend
      have hR2_eq : 2 * √x * Real.arcsin (2 * √x) = 4 * x * arcsinSqrtRatio x := by
        rw [arcsinSqrtRatio_of_pos hx_pos]
        have hrt : √x ≠ 0 := Real.sqrt_ne_zero'.mpr hx_pos
        have hsq : √x ^ 2 = x := Real.sq_sqrt hx_pos.le
        field_simp [hrt]; linarith [hsq]
      dsimp [H] at hHx0; linarith
  have hS_has : HasSum (fun n : ℕ ↦ f n x) (S x) :=
    (hsum_f x ⟨by linarith [(abs_lt.mp hx).1], (abs_lt.mp hx).2⟩).hasSum
  rw [hSx_eq] at hS_has
  have hdiv := hS_has.div_const (2 * x)
  rw [show (R1 x + 4 * x * arcsinSqrtRatio x) / (2 * x) =
      1 / (2 * x) * (R1 x + 4 * x * arcsinSqrtRatio x) by ring] at hdiv
  refine hdiv.congr_fun fun n ↦ ?_
  dsimp [f]; rw [pow_succ]; field_simp [hx0]

/-- **Corollary 21** (`Section 5`, `L701–702`, $0 < x < 1/4$):
explicit $\arcsin(2\sqrt{x})$ form. -/
theorem hasSum_catalan_mul_harmonic_two_mul_add_one_of_pos {x : ℝ} (hx0 : 0 < x)
    (hx : x < 1 / 4) :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * (harmonic (2 * n + 1) : ℝ) * x ^ n)
      (1 / (2 * x) * (Real.log 2 -
        (1 + √(1 - 4 * x)) * Real.log (1 + √(1 - 4 * x)) +
        √(1 - 4 * x) * Real.log (2 * (1 - 4 * x)) + 2 * √x * Real.arcsin (2 * √x))) := by
  have h := hasSum_catalan_mul_harmonic_two_mul_add_one
    (abs_lt.mpr ⟨by linarith, hx⟩) hx0.ne'
  rw [arcsinSqrtRatio_of_pos hx0] at h
  have hrt : √x ≠ 0 := Real.sqrt_ne_zero'.mpr hx0
  have hsq : √x ^ 2 = x := Real.sq_sqrt hx0.le
  have heq : 4 * x * (Real.arcsin (2 * √x) / (2 * √x)) = 2 * √x * Real.arcsin (2 * √x) := by
    field_simp [hrt]; linarith [hsq]
  rwa [heq] at h

/-- **Corollary 21** (`Section 5`, `L701–702`, $x = 0$):
$\sum_{n=0}^\infty C_n H_{2n+1} 0^n = 1$. -/
theorem hasSum_catalan_mul_harmonic_two_mul_add_one_zero :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * (harmonic (2 * n + 1) : ℝ) * (0 : ℝ) ^ n) 1 := by
  have h0 : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) 1 :=
    hasSum_single 0 fun n hn ↦ ite_eq_right hn
  refine h0.congr_fun fun n ↦ ?_
  rcases n with _ | k
  · norm_num [harmonic_succ, harmonic_zero]
  · simp [zero_pow (Nat.succ_ne_zero k)]

end Papers.arxiv_2401_02470
