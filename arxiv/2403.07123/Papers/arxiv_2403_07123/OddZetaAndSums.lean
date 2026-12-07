module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mümün Can, Levent Kargın, Mehmet Cenkci,
   Ayhan Dil, "On certain harmonic zeta functions", arXiv:2403.07123,
   https://arxiv.org/abs/2403.07123. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
public import PaperLib.NumberTheory.Harmonic.OddEulerSum
public import Papers.arxiv_2403_07123.AltHarmonicAnalytic
public import Papers.arxiv_2403_07123.Defs
public import Papers.arxiv_2403_07123.HarmonicZetaAnalytic
public import Papers.arxiv_2403_07123.HurwitzZetaPos

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Odd Harmonic Zeta Function, Parametric Euler Sums, and Series Evaluations

Formalizes Section 5 and the positive-integer identities Eqs. (10)–(12) from
Section 1 of `C_H_Zeta.tex` (`arXiv:2403.07123v1`):

- The shift relation Eq. (38) for `zetaH3`, Theorem 1.3 (Eqs. (8)–(9)) expressing
  $S_{1,s}^{++}(0, 1/2)$ and $\zeta_O(s)$ in terms of $\zeta_H(s)$, $\eta_H(s)$, and
  $\zeta_H(s, 1/2)$, and the Dirichlet series representation `hasSum_zetaOdd` on
  $\mathrm{Re}(s) > 1$.
- Positive-integer identities Eqs. (10)–(12) relating $\eta_H(m)$, $\zeta_H(m, 1/2)$, and
  $\eta_{H^-}(m)$ to $\zeta_H(m)$, $\zeta_O(m)$, and $S_{1,m}^{++}(0, 1/2)$ for $m \ge 2$.
- Removable singularity resolution at $s = 0$ (`tendsto_zetaOdd_zero`,
  `tendsto_paramEulerSumPP_zero`), full meromorphic analyticity `analyticOnNhd_zetaOdd`, and
  radius-$2$ Laurent expansions (Corollaries 5.1–5.2) on $0 < \|s - 1\| < 2$ with closed-form
  coefficients `gammaO_eq` (Eq. (39)) and `dCoeff_eq` (Eq. (40)).
- Simple-pole residues at $s = 1 - 2m$ ($m \ge 1$), vanishing of $\zeta_O(-2m)$ (Corollary 5.4),
  weight-$3$ evaluations $\zeta_O(2)$ and $S_{1,2}^{++}(0, 1/2)$, and the four factorial series
  sums.

## Source correspondence (`C_H_Zeta.tex`)

- Eq. (38) (L1635–1638) & Theorem 1.3 (Eqs. (8)–(9)): `zetaH3_shift_half_eq`,
  `theorem_mteo3_paramEulerSumPP`, `theorem_mteo3_zetaOdd`, `hasSum_zetaOdd`.
- Eqs. (10)–(12) (L412–421): `etaH_nat_eq`, `zetaH_half_nat_eq`, `etaHMinus_nat_eq`.
- Corollaries 5.1 & 5.2 / Eqs. (39)–(40) (L1695–1732): `analyticOnNhd_zetaOdd`,
  `hasSum_zetaOdd_laurent_at_one`, `gammaO_eq`, `hasSum_paramEulerSumPP_laurent_at_one`,
  `dCoeff_eq`.
- Poles, Corollary 5.3, and Corollary 5.4 (L1744–1796):
  `tendsto_paramEulerSumPP_residue_one_sub_two_mul`, `tendsto_zetaOdd_residue_one_sub_two_mul`,
  `tendsto_paramEulerSumPP_zero`, `tendsto_zetaOdd_zero`, `zetaOdd_neg_two_mul`.
- Weight-$3$ values and factorial series (L1813–1830): `zetaOdd_two`,
  `paramEulerSumPP_two_zero_half`, `hasSum_dCoeff_div_factorial`, `hasSum_gammaO_div_factorial`,
  `hasSum_neg_one_pow_gammaO_div_factorial`, `hasSum_neg_one_pow_dCoeff_div_factorial`.

## Formalization notes

In `C_H_Zeta.tex` L1816, $\sum_{n=0}^\infty d_n / n! = \gamma$ reflects the printed value
$S_{1,0}^{++}(0, 1/2) = 1$ in Corollary 5.3; the true limit is $1 / 2$
(`tendsto_paramEulerSumPP_zero`), yielding $\sum_{n=0}^\infty d_n / n! = \gamma - 1 / 2$
(`hasSum_dCoeff_div_factorial`).
-/

public section

open Complex Real Filter MeasureTheory Finset PaperLib.DirichletEta
open scoped Topology

namespace Papers.arxiv_2403_07123

/-! ### 0. Pole-Set Helpers -/

private lemma complex_log_two : Complex.log 2 = (Real.log 2 : ℂ) := by
  rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_log zero_le_two]

private lemma not_mem_oddPoles_of_re_gt_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s ≠ 1) :
    s ∉ ({(1 : ℂ)} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ))) := by
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range, not_or, not_exists]
  refine ⟨h1, fun j hj ↦ ?_⟩
  have hre := congrArg Complex.re hj
  rw [show (1 : ℂ) - 2 * ((j + 1 : ℕ) : ℂ) = ((1 - 2 * ((j : ℝ) + 1) : ℝ) : ℂ) by
    push_cast; ring, Complex.ofReal_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) j]

private lemma not_mem_poles_of_re_gt_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s ≠ 1) :
    s ∉ ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ))) := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at h0
  have hodd := not_mem_oddPoles_of_re_gt_zero h0 h1
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, not_or,
    not_exists] at hodd ⊢
  exact ⟨⟨hodd.1, hs0⟩, hodd.2⟩

private lemma not_mem_oddPoles_of_norm_sub_one_lt_two {z : ℂ} (hz1 : z ≠ 1)
    (hz2 : ‖z - 1‖ < 2) :
    z ∉ ({(1 : ℂ)} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ))) := by
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range, not_or, not_exists]
  refine ⟨hz1, fun j hj ↦ ?_⟩
  have hdist : ‖z - 1‖ = 2 * ((j : ℝ) + 1) := by
    rw [← hj, show 1 - 2 * ((j + 1 : ℕ) : ℂ) - 1 = (-((2 * ((j : ℝ) + 1) : ℝ) : ℂ)) by
      push_cast; ring, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) j]

private lemma not_mem_poles_of_norm_sub_one_lt_half {z : ℂ} (hz1 : z ≠ 1)
    (hz : ‖z - 1‖ < 1 / 2) :
    z ∉ ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ))) := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz; norm_num at hz
  have hodd := not_mem_oddPoles_of_norm_sub_one_lt_two hz1 (by linarith)
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, not_or,
    not_exists] at hodd ⊢
  exact ⟨⟨hodd.1, hz0⟩, hodd.2⟩

/-! ### 1. Finite Harmonic Parity Identities, Eq. (38), and Theorem 1.3 -/

private lemma two_mul_shiftedHarmonic_zero (a : ℂ) :
    2 * shiftedHarmonic 0 a = shiftedHarmonic 0 (a / 2) := by
  simp only [shiftedHarmonic_zero, inv_div]; ring

private lemma two_mul_shiftedHarmonic_two_mul_succ (m : ℕ) (a : ℂ) :
    2 * shiftedHarmonic (2 * (m + 1)) a =
      shiftedHarmonic (m + 1) (a / 2) + shiftedHarmonic m ((a + 1) / 2) := by
  induction m with
  | zero =>
    simp only [zero_add, mul_one, shiftedHarmonic_def, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    have h0 : 2 * a⁻¹ = (a / 2)⁻¹ := by rw [inv_div]; ring
    have h1 : 2 * (1 + a)⁻¹ = ((a + 1) / 2)⁻¹ := by rw [inv_div]; ring
    have h2 : 2 * (2 + a)⁻¹ = (1 + a / 2)⁻¹ := by
      rw [show (1 : ℂ) + a / 2 = (2 + a) / 2 by ring, inv_div]; ring
    linear_combination h0 + h1 + h2
  | succ m ih =>
    have hstep1 : 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by omega
    rw [hstep1, shiftedHarmonic_succ, shiftedHarmonic_succ, mul_add, mul_add, ih,
      shiftedHarmonic_succ (m + 1) (a / 2), shiftedHarmonic_succ m ((a + 1) / 2)]
    have hodd : 2 * (((2 * (m + 1) + 1 : ℕ) : ℂ) + a)⁻¹ =
        (((m + 1 : ℕ) : ℂ) + (a + 1) / 2)⁻¹ := by
      have hc : (((2 * (m + 1) + 1 : ℕ) : ℂ) + a) =
          2 * (((m + 1 : ℕ) : ℂ) + (a + 1) / 2) := by push_cast; ring
      rw [hc, mul_inv]; ring
    have heven : 2 * (((2 * (m + 1) + 1 + 1 : ℕ) : ℂ) + a)⁻¹ =
        (((m + 1 + 1 : ℕ) : ℂ) + a / 2)⁻¹ := by
      have hc : (((2 * (m + 1) + 1 + 1 : ℕ) : ℂ) + a) =
          2 * (((m + 1 + 1 : ℕ) : ℂ) + a / 2) := by push_cast; ring
      rw [hc, mul_inv]; ring
    linear_combination hodd + heven

private lemma paramHarmonic_half_eq (n : ℕ) :
    paramHarmonic (n + 1) (1 / 2 : ℂ) = 2 * ((Harmonic.oddHarmonic (n + 2) 1 : ℂ) - 1) := by
  induction n with
  | zero =>
    rw [paramHarmonic_succ_eq_shiftedHarmonic, shiftedHarmonic_zero,
      Harmonic.oddHarmonic_succ, Harmonic.oddHarmonic_one_left]
    norm_num [Real.rpow_neg_one]
  | succ n ih =>
    rw [paramHarmonic_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1 + 1),
      ← paramHarmonic_def, ih, Harmonic.oddHarmonic_succ (n + 2) 1, Real.rpow_neg_one]
    have h1 : (((n + 1 + 1 : ℕ) : ℂ) + 1 / 2)⁻¹ = 2 * (2 * ((n + 2 : ℕ) : ℂ) + 1)⁻¹ := by
      have hc : (((n + 1 + 1 : ℕ) : ℂ) + 1 / 2) = (2 * ((n + 2 : ℕ) : ℂ) + 1) / 2 := by
        push_cast; ring
      rw [hc, inv_div]; ring
    push_cast
    simp only [Nat.cast_add, Nat.cast_ofNat] at h1 ⊢
    linear_combination h1

private lemma zetaH3_shift_half_eq_of_re_gt_one {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 1 < s.re) :
    zetaH3 s ((a + 1) / 2) ((a + 1) / 2 + 1 / 2) =
      (2 : ℂ) ^ s * (etaH s a + zetaH s a) - zetaH s (a / 2) := by
  have hsum_sum : HasSum (fun n : ℕ ↦ (1 + (-1 : ℂ) ^ n) * shiftedHarmonic n (a : ℂ) /
        ((n : ℂ) + (a : ℂ)) ^ s) (etaH s a + zetaH s a) :=
    ((hasSum_etaH ha hs).add (hasSum_zetaH ha hs)).congr_fun fun _ ↦ by ring
  have hcpow_even : ∀ k : ℕ, (((2 * k : ℕ) : ℂ) + (a : ℂ)) ^ s =
      (2 : ℂ) ^ s * ((k : ℂ) + ((a / 2 : ℝ) : ℂ)) ^ s := fun k ↦ by
    have ha2 : 0 ≤ (k : ℝ) + a / 2 := by positivity
    have heq : (((2 * k : ℕ) : ℂ) + (a : ℂ)) =
        ((2 : ℝ) : ℂ) * (((k : ℝ) + a / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.mul_cpow_ofReal_nonneg zero_le_two ha2 s]; push_cast; rfl
  have h0_pow : ((0 : ℂ) + (a : ℂ)) ^ s =
      (2 : ℂ) ^ s * ((0 : ℂ) + ((a / 2 : ℝ) : ℂ)) ^ s := by
    simpa using hcpow_even 0
  have h0_term :
      (1 + (-1 : ℂ) ^ (2 * 0)) * shiftedHarmonic (2 * 0) (a : ℂ) /
          (((2 * 0 : ℕ) : ℂ) + (a : ℂ)) ^ s =
        (2 : ℂ) ^ (-s) * (shiftedHarmonic 0 ((a / 2 : ℝ) : ℂ) /
          ((0 : ℂ) + ((a / 2 : ℝ) : ℂ)) ^ s) := by
    rw [mul_zero, pow_zero, Nat.cast_zero, show (1 : ℂ) + 1 = 2 by ring, h0_pow,
      div_eq_mul_inv, two_mul_shiftedHarmonic_zero, mul_inv, ← Complex.cpow_neg 2 s]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat]; ring
  have hsucc_term : ∀ m : ℕ,
      (1 + (-1 : ℂ) ^ (2 * (m + 1))) * shiftedHarmonic (2 * (m + 1)) (a : ℂ) /
          (((2 * (m + 1) : ℕ) : ℂ) + (a : ℂ)) ^ s =
        (2 : ℂ) ^ (-s) *
          (shiftedHarmonic m (((a + 1) / 2 : ℝ) : ℂ) /
              ((m : ℂ) + (((a + 1) / 2 + 1 / 2 : ℝ) : ℂ)) ^ s +
            shiftedHarmonic (m + 1) ((a / 2 : ℝ) : ℂ) /
              (((m + 1 : ℕ) : ℂ) + ((a / 2 : ℝ) : ℂ)) ^ s) := fun m ↦ by
    have hpow1 : (-1 : ℂ) ^ (2 * (m + 1)) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [hpow1, show (1 : ℂ) + 1 = 2 by ring, hcpow_even (m + 1), div_eq_mul_inv,
      two_mul_shiftedHarmonic_two_mul_succ, mul_inv, ← Complex.cpow_neg 2 s]
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat,
      Nat.cast_add, Nat.cast_one]
    rw [show (m : ℂ) + (((a : ℂ) + 1) / 2 + 1 / 2) = (m : ℂ) + 1 + (a : ℂ) / 2 by ring]
    ring
  have htail_zetaH : HasSum (fun m : ℕ ↦ shiftedHarmonic (m + 1) ((a / 2 : ℝ) : ℂ) /
        (((m + 1 : ℕ) : ℂ) + ((a / 2 : ℝ) : ℂ)) ^ s)
      (zetaH s (a / 2) -
        shiftedHarmonic 0 ((a / 2 : ℝ) : ℂ) / ((0 : ℂ) + ((a / 2 : ℝ) : ℂ)) ^ s) := by
    have h := (hasSum_nat_add_iff' 1).mpr (hasSum_zetaH (half_pos ha) hs)
    simpa only [Finset.sum_range_one, Nat.cast_zero] using h
  have htail_zetaH3 : HasSum (fun m : ℕ ↦ shiftedHarmonic m (((a + 1) / 2 : ℝ) : ℂ) /
        ((m : ℂ) + (((a + 1) / 2 + 1 / 2 : ℝ) : ℂ)) ^ s)
      (zetaH3 s ((a + 1) / 2) ((a + 1) / 2 + 1 / 2)) :=
    hasSum_zetaH3 (by positivity) (by positivity) hs
  have heven_tail : HasSum (fun m : ℕ ↦
        (1 + (-1 : ℂ) ^ (2 * (m + 1))) * shiftedHarmonic (2 * (m + 1)) (a : ℂ) /
          (((2 * (m + 1) : ℕ) : ℂ) + (a : ℂ)) ^ s)
      ((2 : ℂ) ^ (-s) * (zetaH3 s ((a + 1) / 2) ((a + 1) / 2 + 1 / 2) +
        (zetaH s (a / 2) -
          shiftedHarmonic 0 ((a / 2 : ℝ) : ℂ) / ((0 : ℂ) + ((a / 2 : ℝ) : ℂ)) ^ s))) :=
    ((htail_zetaH3.add htail_zetaH).mul_left ((2 : ℂ) ^ (-s))).congr_fun hsucc_term
  have heven : HasSum (fun k : ℕ ↦
        (1 + (-1 : ℂ) ^ (2 * k)) * shiftedHarmonic (2 * k) (a : ℂ) /
          (((2 * k : ℕ) : ℂ) + (a : ℂ)) ^ s)
      ((2 : ℂ) ^ (-s) * (zetaH3 s ((a + 1) / 2) ((a + 1) / 2 + 1 / 2) + zetaH s (a / 2))) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, h0_term]
    convert heven_tail using 1; ring
  have hodd : HasSum (fun k : ℕ ↦
        (1 + (-1 : ℂ) ^ (2 * k + 1)) * shiftedHarmonic (2 * k + 1) (a : ℂ) /
          (((2 * k + 1 : ℕ) : ℂ) + (a : ℂ)) ^ s) 0 := by
    refine hasSum_zero.congr_fun fun k ↦ ?_
    have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    simp [hpow]
  have hcomb := hsum_sum.unique (heven.even_add_odd hodd)
  rw [add_zero] at hcomb
  have hmul := congrArg ((2 : ℂ) ^ s * ·) hcomb
  rw [← mul_assoc, ← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel, Complex.cpow_zero,
    one_mul] at hmul
  linear_combination -hmul

/-- Shift-half relation (`C_H_Zeta.tex`, Eq. (38)): for `a > 0` and
$s \notin \{1, 0\} \cup \{1 - 2j : j \ge 1\}$,
$$\zeta_H\left(s, \frac{a + 1}{2}, \frac{a + 1}{2} + \frac{1}{2}\right)
  = 2^s \bigl(\eta_H(s, a) + \zeta_H(s, a)\bigr) - \zeta_H\left(s, \frac{a}{2}\right).$$ -/
theorem zetaH3_shift_half_eq {a : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : s ∉ ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ)))) :
    zetaH3 s ((a + 1) / 2) ((a + 1) / 2 + 1 / 2) =
      (2 : ℂ) ^ s * (etaH s a + zetaH s a) - zetaH s (a / 2) := by
  let S : Set ℂ := {(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ))
  let α : ℝ := min 0 (s.re - 1)
  let U : Set ℂ := {w : ℂ | α < w.re} \ S
  have hpre : IsPreconnected U := isPreconnected_re_gt_sdiff_of_subset_one_sub_nat α fun w hw ↦ by
    rcases hw with (rfl | rfl) | ⟨j, rfl⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2 * (j + 1), by push_cast; ring⟩
  have hLHS : AnalyticOnNhd ℂ (fun z : ℂ ↦ zetaH3 z ((a + 1) / 2) ((a + 1) / 2 + 1 / 2)) U := by
    refine (analyticOnNhd_zetaH3 (by positivity) (by positivity)).mono fun z hz ↦ ?_
    have hzS : z ∉ S := hz.2
    simp only [S, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
      not_or, not_exists] at hzS
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      not_or, not_exists]
    refine ⟨hzS.1.1, fun n ⟨hn, hB⟩ ↦ ?_⟩
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show 1 + (a + 1) / 2 - ((a + 1) / 2 + 1 / 2) = (1 / 2 : ℝ) by ring,
        show m + m + 1 = 2 * m + 1 by omega] at hB
      exact hB (realBernoulliEval_two_mul_add_one_half m)
    · exact hzS.2 m (by rw [hn]; push_cast; ring)
  have hpow : AnalyticOnNhd ℂ (fun z : ℂ ↦ (2 : ℂ) ^ z) U :=
    DifferentiableOn.analyticOnNhd
      (fun z _ ↦ (differentiable_id.const_cpow (.inl two_ne_zero) z).differentiableWithinAt)
      isOpen_univ |>.mono (Set.subset_univ _)
  have hRHS : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ (2 : ℂ) ^ z * (etaH z a + zetaH z a) - zetaH z (a / 2)) U :=
    (hpow.mul (((analyticOnNhd_etaH ha).mono (Set.subset_univ _)).add
      ((analyticOnNhd_zetaH ha).mono fun _ hw ↦ hw.2))).sub
      ((analyticOnNhd_zetaH (half_pos ha)).mono fun _ hw ↦ hw.2)
  have hev : (fun z : ℂ ↦ zetaH3 z ((a + 1) / 2) ((a + 1) / 2 + 1 / 2)) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ ↦ (2 : ℂ) ^ z * (etaH z a + zetaH z a) - zetaH z (a / 2)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact zetaH3_shift_half_eq_of_re_gt_one ha hz
  have h2_mem : (2 : ℂ) ∈ U :=
    ⟨by dsimp [α]; linarith [min_le_left (0 : ℝ) (s.re - 1)],
      not_mem_poles_of_re_gt_zero (by simp) (by norm_num)⟩
  exact hLHS.eqOn_of_preconnected_of_eventuallyEq hRHS hpre h2_mem hev
    ⟨by dsimp [α]; linarith [min_le_right (0 : ℝ) (s.re - 1)], hs⟩

/-- Evaluation of the parametric Euler sum (`C_H_Zeta.tex`, Theorem 1.3, Eq. (8)): for
$s \notin \{1, 0\} \cup \{1 - 2j : j \ge 1\}$,
$$S_{1,s}^{++}\left(0, \frac{1}{2}\right)
  = 2^s \bigl(\eta_H(s) + \zeta_H(s)\bigr) - \zeta_H\left(s, \frac{1}{2}\right).$$ -/
theorem theorem_mteo3_paramEulerSumPP {s : ℂ}
    (hs : s ∉ ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ)))) :
    paramEulerSumPP s 0 (1 / 2) = (2 : ℂ) ^ s * (etaH s 1 + zetaH s 1) - zetaH s (1 / 2) := by
  have h := zetaH3_shift_half_eq zero_lt_one hs
  rw [show ((1 + 1) / 2 : ℝ) = 0 + 1 by norm_num,
    show (0 + 1 + 1 / 2 : ℝ) = 1 / 2 + 1 by norm_num, ← paramEulerSumPP_def] at h
  simpa using h

/-- Formula for the odd harmonic zeta function (`C_H_Zeta.tex`, Theorem 1.3, Eq. (9)):
for $s \notin \{1, 0\} \cup \{1 - 2j : j \ge 1\}$,
$$\zeta_O(s) = \frac{1}{2}(2^s - 1)\zeta_H(s) - 2^{s-1}\eta_H(s).$$ -/
theorem theorem_mteo3_zetaOdd {s : ℂ}
    (hs : s ∉ ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ)))) :
    zetaOdd s = (1 / 2 : ℂ) * ((2 : ℂ) ^ s - 1) * zetaH s 1 - (2 : ℂ) ^ (s - 1) * etaH s 1 :=
  zetaOdd_of_ne_zero fun h0 ↦ hs (Or.inl (Or.inr h0))

/-- Dirichlet series representation of `zetaOdd s` (`C_H_Zeta.tex`, L1652–1688) for
$\mathrm{Re}(s) > 1$, derived via Eq. (38) at $a = 2$ and $S_{1,s}^{++}(1/2, 1)$:
$$\zeta_O(s) = \sum_{n=1}^\infty \frac{O_n}{n^s}.$$ -/
theorem hasSum_zetaOdd {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ (Harmonic.oddHarmonic (n + 1) 1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s)
      (zetaOdd s) := by
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs; norm_num at hs
  have hs1 : s ≠ 1 := fun h1 ↦ by simp [h1] at hs
  have hs_poles := not_mem_poles_of_re_gt_zero (by linarith) hs1
  have hpp := hasSum_paramEulerSumPP (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) hs
  have hzeta_tail : HasSum (fun n : ℕ ↦ (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s) (riemannZeta s - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr (hasSum_one_div_hurwitzZetaPos zero_lt_one hs)
    rw [hurwitzZetaPos_one] at h
    simp only [Finset.sum_range_one, Nat.cast_zero, Complex.ofReal_one, zero_add,
      Complex.one_cpow, div_one] at h
    refine h.congr_fun fun n ↦ ?_
    congr 2; push_cast; ring
  have hsum_tail : HasSum
      (fun n : ℕ ↦ (Harmonic.oddHarmonic (n + 2) 1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s)
      (paramEulerSumPP s (1 / 2) 1 / 2 + riemannZeta s - 1) := by
    rw [show paramEulerSumPP s (1 / 2) 1 / 2 + riemannZeta s - 1 =
        (1 / 2 : ℂ) * paramEulerSumPP s (1 / 2) 1 + (riemannZeta s - 1) by ring]
    refine ((hpp.mul_left (1 / 2 : ℂ)).add hzeta_tail).congr_fun fun n ↦ ?_
    have hden : (((n + 1 : ℕ) : ℂ) + ((1 : ℝ) : ℂ)) = ((n + 2 : ℕ) : ℂ) := by
      push_cast; ring
    rw [hden, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, paramHarmonic_half_eq]
    ring
  have hsum_full : HasSum
      (fun n : ℕ ↦ (Harmonic.oddHarmonic (n + 1) 1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s)
      (paramEulerSumPP s (1 / 2) 1 / 2 + riemannZeta s) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    have hhead : (Harmonic.oddHarmonic (0 + 1) 1 : ℂ) / ((0 + 1 : ℕ) : ℂ) ^ s = 1 := by simp
    rw [hhead]
    convert hsum_tail using 1
  have hz2 : zetaH s 2 = zetaH s 1 - riemannZeta s := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, zetaH_add_one zero_lt_one hs_poles, Complex.ofReal_one,
      inv_one, one_mul, hurwitzZetaPos_one]
  have h18 := zetaH3_shift_half_eq (a := 2) two_pos hs_poles
  rw [show ((2 + 1) / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    show (1 / 2 + 1 + 1 / 2 : ℝ) = 1 + 1 by norm_num, ← paramEulerSumPP_def,
    show (2 / 2 : ℝ) = 1 by norm_num, etaH_two_eq s, hz2,
    dirichletEta_eq_of_ne_one hs1] at h18
  have hpow2 : (2 : ℂ) ^ s * (2 : ℂ) ^ (1 - s) = 2 := by
    rw [← Complex.cpow_add _ _ two_ne_zero, add_sub_cancel, Complex.cpow_one]
  have hpow_sub : (2 : ℂ) ^ (s - 1) = (2 : ℂ) ^ s / 2 := by
    rw [Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_one]
  have hval : paramEulerSumPP s (1 / 2) 1 / 2 + riemannZeta s = zetaOdd s := by
    rw [h18, zetaOdd_of_ne_zero hs0, hpow_sub]
    linear_combination -(1 / 2 : ℂ) * riemannZeta s * hpow2
  rwa [hval] at hsum_full

/-! ### 2. Positive-Integer Relations Eqs. (10)–(12) (`C_H_Zeta.tex` §1, L412–421) -/

private lemma shiftedHarmonic_two_mul_add_skew (k : ℕ) :
    shiftedHarmonic (2 * k) 1 + shiftedSkewHarmonic (2 * k) 1 = shiftedHarmonic k (1 / 2) := by
  induction k with
  | zero => simp only [mul_zero, shiftedHarmonic_zero, shiftedSkewHarmonic_zero]; norm_num
  | succ k ih =>
    have hk2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hk2, shiftedHarmonic_def, Finset.sum_range_succ, Finset.sum_range_succ,
      ← shiftedHarmonic_def, shiftedSkewHarmonic_def, Finset.sum_range_succ,
      Finset.sum_range_succ, ← shiftedSkewHarmonic_def]
    have hpow1 : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hpow2 : (-1 : ℂ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, neg_one_sq, one_pow]
    have hc1 : (((2 * k + 1 : ℕ) : ℂ) + 1)⁻¹ +
        (-1 : ℂ) ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℂ) + 1) = 0 := by rw [hpow1]; ring
    have hc2 : (((2 * k + 1 + 1 : ℕ) : ℂ) + 1)⁻¹ +
        (-1 : ℂ) ^ (2 * k + 1 + 1) / (((2 * k + 1 + 1 : ℕ) : ℂ) + 1) =
        (((k + 1 : ℕ) : ℂ) + 1 / 2)⁻¹ := by
      have hden : (((2 * k + 1 + 1 : ℕ) : ℂ) + 1) = 2 * (((k + 1 : ℕ) : ℂ) + 1 / 2) := by
        push_cast; ring
      rw [hpow2, hden]; simp only [one_div]; rw [← two_mul, mul_inv_rev]; ring
    rw [shiftedHarmonic_succ k (1 / 2)]
    linear_combination ih + hc1 + hc2

private lemma shiftedHarmonic_two_mul_add_one_sub_skew (k : ℕ) :
    shiftedHarmonic (2 * k + 1) 1 - shiftedSkewHarmonic (2 * k + 1) 1 =
      shiftedHarmonic k 1 := by
  induction k with
  | zero =>
    simp only [mul_zero, zero_add, shiftedHarmonic_def, shiftedSkewHarmonic_def,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
  | succ k ih =>
    have hk2 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
    rw [hk2, shiftedHarmonic_def, Finset.sum_range_succ, Finset.sum_range_succ,
      ← shiftedHarmonic_def, shiftedSkewHarmonic_def, Finset.sum_range_succ,
      Finset.sum_range_succ, ← shiftedSkewHarmonic_def]
    have hpow1 : (-1 : ℂ) ^ (2 * k + 2) = 1 := by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul, neg_one_sq, one_pow]
    have hpow2 : (-1 : ℂ) ^ (2 * k + 2 + 1) = -1 := by
      rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega, pow_add, pow_mul, neg_one_sq,
        one_pow, one_mul, pow_one]
    have hc1 : (((2 * k + 2 : ℕ) : ℂ) + 1)⁻¹ -
        (-1 : ℂ) ^ (2 * k + 2) / (((2 * k + 2 : ℕ) : ℂ) + 1) = 0 := by rw [hpow1]; ring
    have hc2 : (((2 * k + 2 + 1 : ℕ) : ℂ) + 1)⁻¹ -
        (-1 : ℂ) ^ (2 * k + 2 + 1) / (((2 * k + 2 + 1 : ℕ) : ℂ) + 1) =
        (((k + 1 : ℕ) : ℂ) + 1)⁻¹ := by
      have hden : (((2 * k + 2 + 1 : ℕ) : ℂ) + 1) = 2 * (((k + 1 : ℕ) : ℂ) + 1) := by
        push_cast; ring
      rw [hpow2, hden, div_eq_mul_inv, neg_one_mul, sub_neg_eq_add, ← two_mul, mul_inv_rev]; ring
    rw [shiftedHarmonic_succ k 1]
    linear_combination ih + hc1 + hc2

private lemma zetaH_half_eq_of_re_gt_one {s : ℂ} (hs : 1 < s.re) :
    zetaH s (1 / 2) = ((2 : ℂ) ^ s - 1) * zetaH s 1 + (2 : ℂ) ^ s * etaHMinus s 1 := by
  have hcomb : HasSum (fun n : ℕ ↦ (shiftedHarmonic n 1 + (-1 : ℂ) ^ n *
        shiftedSkewHarmonic n 1) / ((n : ℂ) + 1) ^ s) (zetaH s 1 + etaHMinus s 1) := by
    refine ((hasSum_zetaH zero_lt_one hs).add (hasSum_etaHMinus zero_lt_one hs)).congr_fun
      fun n ↦ ?_
    simp only [Complex.ofReal_one]; ring
  have heven : HasSum (fun k : ℕ ↦
        (shiftedHarmonic (2 * k) 1 + (-1 : ℂ) ^ (2 * k) * shiftedSkewHarmonic (2 * k) 1) /
          (((2 * k : ℕ) : ℂ) + 1) ^ s) ((2 : ℂ) ^ (-s) * zetaH s (1 / 2)) := by
    refine ((hasSum_zetaH (by norm_num : (0 : ℝ) < 1 / 2) hs).mul_left
      ((2 : ℂ) ^ (-s))).congr_fun fun k ↦ ?_
    have hpow : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    have hden : (((2 * k : ℕ) : ℂ) + 1) ^ s = (2 : ℂ) ^ s * ((k : ℂ) + (1 / 2 : ℝ)) ^ s := by
      have heq : (((2 * k : ℕ) : ℂ) + 1) =
          ((2 : ℝ) : ℂ) * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.mul_cpow_ofReal_nonneg zero_le_two (by positivity) s]; push_cast; rfl
    rw [hpow, one_mul, shiftedHarmonic_two_mul_add_skew, hden, div_eq_mul_inv, mul_inv,
      ← Complex.cpow_neg 2 s]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; ring
  have hodd : HasSum (fun k : ℕ ↦
        (shiftedHarmonic (2 * k + 1) 1 + (-1 : ℂ) ^ (2 * k + 1) *
            shiftedSkewHarmonic (2 * k + 1) 1) /
          (((2 * k + 1 : ℕ) : ℂ) + 1) ^ s) ((2 : ℂ) ^ (-s) * zetaH s 1) := by
    refine ((hasSum_zetaH zero_lt_one hs).mul_left ((2 : ℂ) ^ (-s))).congr_fun fun k ↦ ?_
    have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hden : (((2 * k + 1 : ℕ) : ℂ) + 1) ^ s = (2 : ℂ) ^ s * ((k : ℂ) + 1) ^ s := by
      have heq : (((2 * k + 1 : ℕ) : ℂ) + 1) =
          ((2 : ℝ) : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.mul_cpow_ofReal_nonneg zero_le_two (by positivity) s]; push_cast; rfl
    rw [hpow, neg_one_mul, ← sub_eq_add_neg, shiftedHarmonic_two_mul_add_one_sub_skew, hden,
      div_eq_mul_inv, mul_inv, ← Complex.cpow_neg 2 s]
    simp only [Complex.ofReal_one]; ring
  have heq := hcomb.unique (heven.even_add_odd hodd)
  have hmul := congrArg ((2 : ℂ) ^ s * ·) heq
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← Complex.cpow_add _ _ two_ne_zero,
    add_neg_cancel, Complex.cpow_zero, one_mul, one_mul] at hmul
  linear_combination -hmul

private lemma natCast_not_mem_poles {m : ℕ} (hm : 2 ≤ m) :
    (m : ℂ) ∉ ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ))) :=
  not_mem_poles_of_re_gt_zero
    (by simp only [Complex.natCast_re]; exact_mod_cast (by omega : 0 < m))
    (fun h ↦ absurd (congrArg Complex.re h) (by
      simp only [Complex.natCast_re, Complex.one_re]; exact_mod_cast (by omega : m ≠ 1)))

/-- Positive-integer identity (`C_H_Zeta.tex`, Eq. (10)): for every $m \ge 2$,
$$2^{m-1}\eta_H(m) = \frac{1}{2}(2^m - 1)\zeta_H(m) - \zeta_O(m).$$ -/
theorem etaH_nat_eq {m : ℕ} (hm : 2 ≤ m) :
    (2 : ℂ) ^ (m - 1) * etaH (m : ℂ) 1 =
      (1 / 2 : ℂ) * ((2 : ℂ) ^ m - 1) * zetaH (m : ℂ) 1 - zetaOdd (m : ℂ) := by
  have h := theorem_mteo3_zetaOdd (natCast_not_mem_poles hm)
  have hpow1 : (2 : ℂ) ^ (m : ℂ) = (2 : ℂ) ^ m := Complex.cpow_natCast 2 m
  have hpow2 : (2 : ℂ) ^ ((m : ℂ) - 1) = (2 : ℂ) ^ (m - 1) := by
    rw [show (m : ℂ) - 1 = ((m - 1 : ℕ) : ℂ) by rw [Nat.cast_sub (by omega)]; push_cast; rfl,
      Complex.cpow_natCast]
  rw [hpow1, hpow2] at h
  linear_combination h

/-- Positive-integer identity (`C_H_Zeta.tex`, Eq. (11)): for every $m \ge 2$,
$$\zeta_H\left(m, \frac{1}{2}\right) = (2^{m+1} - 1)\zeta_H(m) - 2\zeta_O(m) -
  S_{1,m}^{++}\left(0, \frac{1}{2}\right).$$ -/
theorem zetaH_half_nat_eq {m : ℕ} (hm : 2 ≤ m) :
    zetaH (m : ℂ) (1 / 2) =
      ((2 : ℂ) ^ (m + 1) - 1) * zetaH (m : ℂ) 1 - 2 * zetaOdd (m : ℂ) -
        paramEulerSumPP (m : ℂ) 0 (1 / 2) := by
  have h19 := theorem_mteo3_paramEulerSumPP (natCast_not_mem_poles hm)
  have h20a := etaH_nat_eq hm
  have hpow2m : (2 : ℂ) ^ m = 2 * (2 : ℂ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  rw [Complex.cpow_natCast, hpow2m] at h19
  rw [hpow2m] at h20a
  rw [pow_succ', hpow2m]
  linear_combination h19 + 2 * h20a

/-- Positive-integer identity (`C_H_Zeta.tex`, Eq. (12)): for every $m \ge 2$,
$$2^m \eta_{H^-}(m) = 2^m \zeta_H(m) - 2\zeta_O(m) -
  S_{1,m}^{++}\left(0, \frac{1}{2}\right).$$ -/
theorem etaHMinus_nat_eq {m : ℕ} (hm : 2 ≤ m) :
    (2 : ℂ) ^ m * etaHMinus (m : ℂ) 1 =
      (2 : ℂ) ^ m * zetaH (m : ℂ) 1 - 2 * zetaOdd (m : ℂ) -
        paramEulerSumPP (m : ℂ) 0 (1 / 2) := by
  have hm_re : 1 < ((m : ℕ) : ℂ).re := by
    simp only [Complex.natCast_re, Nat.one_lt_cast]; omega
  have h3 := zetaH_half_eq_of_re_gt_one hm_re
  rw [Complex.cpow_natCast] at h3
  have h20b := zetaH_half_nat_eq hm
  rw [pow_succ'] at h20b
  linear_combination -h3 + h20b

/-! ### 3. Analyticity at `s = 0` and Radius-`2` Laurent Expansions (Corollaries 5.1–5.2) -/

/-- Punctured limit $\lim_{s \to 0,\, s \neq 0} \zeta_O(s) = 0$ (`C_H_Zeta.tex`, Corollary 5.3
and L1777–1782). -/
theorem tendsto_zetaOdd_zero : Tendsto zetaOdd (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
  have hd : HasDerivAt (fun z : ℂ ↦ (2 : ℂ) ^ z) (Real.log 2 : ℂ) 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).const_cpow (.inl two_ne_zero)
    simpa only [id_eq, Complex.cpow_zero, one_mul, mul_one, complex_log_two] using h
  have hslope : Tendsto (fun z : ℂ ↦ ((2 : ℂ) ^ z - 1) / z) (𝓝[≠] (0 : ℂ))
      (𝓝 (Real.log 2 : ℂ)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hd).congr fun z ↦ ?_
    simp [slope_def_field]
  have hpow_sub : Tendsto (fun z : ℂ ↦ (2 : ℂ) ^ z - 1) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ ↦ (2 : ℂ) ^ z - 1) 0 :=
      (differentiable_id.const_cpow (.inl two_ne_zero) 0).continuousAt.sub continuousAt_const
    simpa using hc.continuousWithinAt.tendsto
  have hfirst : Tendsto (fun z : ℂ ↦ (1 / 2 : ℂ) * ((2 : ℂ) ^ z - 1) * zetaH z 1)
      (𝓝[≠] (0 : ℂ)) (𝓝 ((Real.log 2 : ℂ) / 4)) := by
    have hlim := ((hpow_sub.mul (tendsto_zetaH_sub_half_div_zero zero_lt_one)).add
      (hslope.const_mul (1 / 2 : ℂ))).const_mul (1 / 2 : ℂ)
    rw [zero_mul, zero_add, show (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (Real.log 2 : ℂ)) =
        (Real.log 2 : ℂ) / 4 by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    field_simp [hz]; ring
  have hsecond : Tendsto (fun z : ℂ ↦ (2 : ℂ) ^ (z - 1) * etaH z 1) (𝓝[≠] (0 : ℂ))
      (𝓝 ((Real.log 2 : ℂ) / 4)) := by
    have hc1 : ContinuousAt (fun z : ℂ ↦ (2 : ℂ) ^ (z - 1)) 0 :=
      ((differentiable_id.sub_const 1).const_cpow (.inl two_ne_zero) 0).continuousAt
    have hc2 : ContinuousAt (fun z : ℂ ↦ etaH z 1) 0 :=
      (differentiable_etaH zero_lt_one 0).continuousAt
    have hval : (2 : ℂ) ^ ((0 : ℂ) - 1) * etaH 0 1 = (Real.log 2 : ℂ) / 4 := by
      rw [zero_sub, Complex.cpow_neg, Complex.cpow_one, etaH_zero_one]; ring
    exact hval ▸ (hc1.mul hc2).continuousWithinAt.tendsto
  simpa only [sub_self] using (hfirst.sub hsecond).congr' (by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    exact (zetaOdd_of_ne_zero hz).symm)

/-- Meromorphic analyticity of `zetaOdd` away from $\{1\} \cup \{1 - 2j : j \ge 1\}$; the
singularity at $s = 0$ is removable with value `zetaOdd 0 = 0`. -/
theorem analyticOnNhd_zetaOdd :
    AnalyticOnNhd ℂ zetaOdd
      ({(1 : ℂ)} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ)))ᶜ := by
  let S_odd : Set ℂ := {(1 : ℂ)} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ))
  let S : Set ℂ := {(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ))
  have hS_odd_open : IsOpen S_oddᶜ := isOpen_compl_of_subset_one_sub_nat fun w hw ↦ by
    rcases hw with rfl | ⟨j, rfl⟩
    · exact ⟨0, by simp⟩
    · exact ⟨2 * (j + 1), by push_cast; ring⟩
  have han_away : AnalyticOnNhd ℂ zetaOdd Sᶜ := by
    intro s hs
    have hs0 : s ≠ 0 := fun h0 ↦ hs (Or.inl (Or.inr h0))
    have hev : zetaOdd =ᶠ[𝓝 s] fun z : ℂ ↦
        (1 / 2 : ℂ) * ((2 : ℂ) ^ z - 1) * zetaH z 1 - (2 : ℂ) ^ (z - 1) * etaH z 1 := by
      filter_upwards [eventually_ne_nhds hs0] with z hz
      exact zetaOdd_of_ne_zero hz
    have hpow1 : AnalyticAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ z) s :=
      (differentiable_id.const_cpow (.inl two_ne_zero)).analyticAt s
    have hpow2 : AnalyticAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ (z - 1)) s :=
      ((differentiable_id.sub_const 1).const_cpow (.inl two_ne_zero)).analyticAt s
    exact (((analyticAt_const.mul (hpow1.sub analyticAt_const)).mul
      (analyticOnNhd_zetaH zero_lt_one s hs)).sub
      (hpow2.mul (analyticOnNhd_etaH zero_lt_one s (Set.mem_univ s)))).congr hev.symm
  intro s hs
  rcases eq_or_ne s 0 with rfl | hs0
  · refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · have h0_mem : (0 : ℂ) ∈ S_oddᶜ :=
        not_mem_oddPoles_of_norm_sub_one_lt_two (by norm_num) (by norm_num)
      filter_upwards [nhdsWithin_le_nhds (hS_odd_open.mem_nhds h0_mem), self_mem_nhdsWithin]
        with z hz hzne
      exact (han_away z fun hmem ↦ by
        rcases hmem with (h1 | h0) | ⟨j, hj⟩
        · exact hz (Or.inl h1)
        · exact hzne h0
        · exact hz (Or.inr ⟨j, hj⟩)).differentiableAt
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, zetaOdd_zero]
      exact tendsto_zetaOdd_zero
  · refine han_away s fun hmem ↦ ?_
    rcases hmem with (h1 | h0) | ⟨j, hj⟩
    · exact hs (Or.inl h1)
    · exact hs0 h0
    · exact hs (Or.inr ⟨j, hj⟩)

/-- Punctured limit $\lim_{s \to 0,\, s \neq 0} S_{1,s}^{++}(0, 1/2) = \frac{1}{2}$
(`C_H_Zeta.tex`, repaired Corollary 5.3). -/
theorem tendsto_paramEulerSumPP_zero :
    Tendsto (fun s : ℂ ↦ paramEulerSumPP s 0 (1 / 2)) (𝓝[≠] (0 : ℂ)) (𝓝 (1 / 2 : ℂ)) := by
  have h0_mem : (0 : ℂ) ∈ ({(1 : ℂ)} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ)))ᶜ :=
    not_mem_oddPoles_of_norm_sub_one_lt_two (by norm_num) (by norm_num)
  have hcont : ContinuousAt (fun s : ℂ ↦ paramEulerSumPP s 0 (1 / 2)) 0 :=
    (analyticOnNhd_paramEulerSumPP_half 0 h0_mem).continuousAt
  rw [← paramEulerSumPP_zero_zero_half]
  exact hcont.continuousWithinAt.tendsto

private lemma hasSum_laurent_ball_two {f : ℂ → ℂ} {c₂ c₁ : ℂ}
    (hf_an : AnalyticOnNhd ℂ f ({(1 : ℂ)} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ)))ᶜ)
    (hh : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z : ℂ ↦ f z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h)
    {s : ℂ} (hs0 : 0 < ‖s - 1‖) (hs2 : ‖s - 1‖ < 2) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * laurentCoeffAtOne f c₂ c₁ n / (n.factorial : ℂ) *
        (s - 1) ^ n)
      (f s - c₂ / (s - 1) ^ 2 - c₁ / (s - 1)) := by
  obtain ⟨h, hh_an, hev⟩ := hh
  let F : ℂ → ℂ := fun z ↦ if z = 1 then h 1 else f z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1)
  have hF_nhds1 : F =ᶠ[𝓝 (1 : ℂ)] h := by
    filter_upwards [eventually_nhdsWithin_iff.mp hev] with z hz
    rcases eq_or_ne z 1 with rfl | hz1
    · simp [F]
    · simp [F, hz1, hz hz1]
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball (1 : ℂ) 2) := by
    intro z hz
    rcases eq_or_ne z 1 with rfl | hz1
    · exact hh_an.congr hF_nhds1.symm
    · have hz_norm : ‖z - 1‖ < 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hz_mem := not_mem_oddPoles_of_norm_sub_one_lt_two hz1 hz_norm
      have hzw : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      have hF_eq : F =ᶠ[𝓝 z] fun w ↦ f w - c₂ / (w - 1) ^ 2 - c₁ / (w - 1) := by
        filter_upwards [eventually_ne_nhds hz1] with w hw
        simp [F, hw]
      exact (((hf_an z hz_mem).sub (analyticAt_const.div ((analyticAt_id.sub
        analyticAt_const).pow 2) (pow_ne_zero 2 hzw))).sub
        (analyticAt_const.div (analyticAt_id.sub analyticAt_const) hzw)).congr hF_eq.symm
  have hs_mem : s ∈ Metric.ball (1 : ℂ) 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs2
  have hs_ne : s ≠ 1 := fun h1 ↦ by simp [h1] at hs0
  have hts := Complex.hasSum_taylorSeries_on_ball hF_an.differentiableOn hs_mem
  have hF_s : F s = f s - c₂ / (s - 1) ^ 2 - c₁ / (s - 1) := by simp [F, hs_ne]
  rw [hF_s] at hts
  refine hts.congr_fun fun n ↦ ?_
  have hcoeff : (-1 : ℂ) ^ n * laurentCoeffAtOne f c₂ c₁ n = iteratedDeriv n F 1 := by
    rw [laurentCoeffAtOne_eq_of_analyticAt n hh_an hev, hF_nhds1.iteratedDeriv_eq n, ← mul_assoc,
      ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [smul_eq_mul, smul_eq_mul, hcoeff, div_eq_mul_inv]; ring

private lemma laurentCoeffAtOne_congr {f₁ f₂ : ℂ → ℂ} {c₂ c₁ : ℂ} (m : ℕ)
    (hf : f₁ =ᶠ[𝓝[≠] (1 : ℂ)] f₂)
    (hh : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ f₂ z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h) :
    laurentCoeffAtOne f₁ c₂ c₁ m = laurentCoeffAtOne f₂ c₂ c₁ m := by
  obtain ⟨h, hh_an, hev⟩ := hh
  have hev1 : (fun z ↦ f₁ z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h := by
    filter_upwards [hf, hev] with z hz1 hz2
    rw [hz1, hz2]
  rw [laurentCoeffAtOne_eq_of_analyticAt m hh_an hev1,
    laurentCoeffAtOne_eq_of_analyticAt m hh_an hev]

private lemma exists_analyticAt_etaH_one :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z : ℂ ↦ etaH z 1 - 0 / (z - 1) ^ 2 - 0 / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h :=
  ⟨fun z ↦ etaH z 1, analyticOnNhd_etaH zero_lt_one 1 (Set.mem_univ 1),
    Eventually.of_forall fun z ↦ by simp⟩

private lemma exists_analyticAt_zetaH_add_smul_etaH_one (α : ℂ) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z : ℂ ↦ zetaH z 1 + α * etaH z 1 - 1 / (z - 1) ^ 2 -
        (Real.eulerMascheroniConstant : ℂ) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h := by
  have hfz := stieltjesConst_zero_one ▸ exists_analyticAt_zetaH_one zero_lt_one
  have hfa := exists_analyticAt_laurent_const_mul α exists_analyticAt_etaH_one
  simpa only [add_zero, mul_zero] using exists_analyticAt_laurent_add hfz hfa

private lemma laurentCoeffAtOne_two_cpow_mul_zetaH_add_smul_etaH (α : ℂ) (n : ℕ) :
    laurentCoeffAtOne (fun z : ℂ ↦ (2 : ℂ) ^ z * (zetaH z 1 + α * etaH z 1)) (2 * 1)
        (2 * ((Real.eulerMascheroniConstant : ℂ) + 1 * Complex.log 2)) n =
      2 * (-1 : ℂ) ^ n * ((Real.log 2 : ℂ) / ((n : ℂ) + 2) +
          (Real.eulerMascheroniConstant : ℂ)) * (Real.log 2 : ℂ) ^ (n + 1) / ((n : ℂ) + 1) +
        2 * (-1 : ℂ) ^ n * ∑ v ∈ Finset.range (n + 1), (n.choose v : ℂ) *
          ((-1 : ℂ) ^ v * gammaH v 1 + α * iteratedDeriv v (fun s ↦ etaH s 1) 1) *
          (Real.log 2 : ℂ) ^ (n - v) := by
  have hfz := stieltjesConst_zero_one ▸ exists_analyticAt_zetaH_one zero_lt_one
  have hfa := exists_analyticAt_laurent_const_mul α exists_analyticAt_etaH_one
  have hf := exists_analyticAt_zetaH_add_smul_etaH_one α
  have hcp := laurentCoeffAtOne_cpow_mul (by norm_num : (2 : ℂ) ≠ 0) n hf
  rw [hcp, complex_log_two]
  have hcoeff_v : ∀ v ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ (n - v) * (Real.log 2 : ℂ) ^ (n - v) *
        laurentCoeffAtOne (fun z ↦ zetaH z 1 + α * etaH z 1) 1
          (Real.eulerMascheroniConstant : ℂ) v =
      (-1 : ℂ) ^ n * ((-1 : ℂ) ^ v * gammaH v 1 +
          α * iteratedDeriv v (fun s ↦ etaH s 1) 1) *
        (Real.log 2 : ℂ) ^ (n - v) := fun v hv ↦ by
    have hv_le : v ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    have hvv : (-1 : ℂ) ^ v * (-1 : ℂ) ^ v = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hpow_neg : (-1 : ℂ) ^ (n - v) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ v := by
      calc (-1 : ℂ) ^ (n - v)
          = (-1 : ℂ) ^ (n - v) * ((-1 : ℂ) ^ v * (-1 : ℂ) ^ v) := by rw [hvv, mul_one]
        _ = (-1 : ℂ) ^ (n - v + v) * (-1 : ℂ) ^ v := by rw [← mul_assoc, ← pow_add]
        _ = (-1 : ℂ) ^ n * (-1 : ℂ) ^ v := by rw [Nat.sub_add_cancel hv_le]
    have hadd_v := laurentCoeffAtOne_add v hfz hfa
    have hz_v : laurentCoeffAtOne (fun z ↦ zetaH z 1) 1 (Real.eulerMascheroniConstant : ℂ) v =
        gammaH v 1 := stieltjesConst_zero_one ▸ laurentCoeffAtOne_zetaH zero_lt_one v
    have ha_v : laurentCoeffAtOne (fun z ↦ α * etaH z 1) (α * 0) (α * 0) v =
        α * ((-1 : ℂ) ^ v * iteratedDeriv v (fun s ↦ etaH s 1) 1) := by
      rw [laurentCoeffAtOne_const_mul α v exists_analyticAt_etaH_one,
        show laurentCoeffAtOne (fun z ↦ etaH z 1) 0 0 v = gammaHTilde v from
          (gammaHTilde_def v).symm,
        iteratedDeriv_etaH_one v]
      linear_combination -α * gammaHTilde v * hvv
    simp only [add_zero, mul_zero] at hadd_v ha_v
    rw [hadd_v, hz_v, ha_v, hpow_neg]
    linear_combination α * (Real.log 2 : ℂ) ^ (n - v) * (-1 : ℂ) ^ n *
      iteratedDeriv v (fun s ↦ etaH s 1) 1 * hvv
  have hsum_eq : ∑ v ∈ Finset.range (n + 1), (n.choose v : ℂ) * (-1 : ℂ) ^ (n - v) *
        (Real.log 2 : ℂ) ^ (n - v) *
        laurentCoeffAtOne (fun z ↦ zetaH z 1 + α * etaH z 1) 1
          (Real.eulerMascheroniConstant : ℂ) v =
      (-1 : ℂ) ^ n * ∑ v ∈ Finset.range (n + 1), (n.choose v : ℂ) *
        ((-1 : ℂ) ^ v * gammaH v 1 + α * iteratedDeriv v (fun s ↦ etaH s 1) 1) *
        (Real.log 2 : ℂ) ^ (n - v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [mul_assoc (n.choose v : ℂ), mul_assoc (n.choose v : ℂ), hcoeff_v v hv]; ring
  rw [hsum_eq]
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  have hlog_pow : (Real.log 2 : ℂ) ^ (n + 2) = (Real.log 2 : ℂ) * (Real.log 2 : ℂ) ^ (n + 1) := by
    rw [pow_succ']
  rw [hlog_pow]
  field_simp [hn1, hn2]

private lemma hev_zetaOdd_one :
    zetaOdd =ᶠ[𝓝[≠] (1 : ℂ)] fun z : ℂ ↦
      (1 / 2 : ℂ) * ((2 : ℂ) ^ z * (zetaH z 1 + (-1 : ℂ) * etaH z 1)) -
        (1 / 2 : ℂ) * zetaH z 1 := by
  filter_upwards [eventually_ne_nhdsWithin (one_ne_zero : (1 : ℂ) ≠ 0)] with z hz0
  have hpow : (2 : ℂ) ^ (z - 1) = (1 / 2 : ℂ) * (2 : ℂ) ^ z := by
    rw [Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_one]; ring
  rw [zetaOdd_of_ne_zero hz0, hpow]; ring

private lemma exists_analyticAt_zetaOdd_one :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z : ℂ ↦ zetaOdd z - (1 / 2 : ℂ) / (z - 1) ^ 2 -
        ((Real.log 2 : ℂ) + (Real.eulerMascheroniConstant : ℂ) / 2) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)]
        h := by
  have hfz := stieltjesConst_zero_one ▸ exists_analyticAt_zetaH_one zero_lt_one
  have hg1 := exists_analyticAt_laurent_cpow_mul (by norm_num : (2 : ℂ) ≠ 0)
    (exists_analyticAt_zetaH_add_smul_etaH_one (-1))
  have hg2 := exists_analyticAt_laurent_const_mul (1 / 2 : ℂ) hg1
  have hfzh := exists_analyticAt_laurent_const_mul (1 / 2 : ℂ) hfz
  obtain ⟨h, hh_an, hev⟩ := exists_analyticAt_laurent_sub hg2 hfzh
  have hc2 : (1 / 2 : ℂ) * ((2 : ℂ) * 1) - (1 / 2 : ℂ) * 1 = 1 / 2 := by ring
  have hc1 : (1 / 2 : ℂ) * ((2 : ℂ) * ((Real.eulerMascheroniConstant : ℂ) +
      1 * Complex.log 2)) - (1 / 2 : ℂ) * (Real.eulerMascheroniConstant : ℂ) =
      (Real.log 2 : ℂ) + (Real.eulerMascheroniConstant : ℂ) / 2 := by rw [complex_log_two]; ring
  rw [hc2, hc1] at hev
  refine ⟨h, hh_an, ?_⟩
  filter_upwards [hev, hev_zetaOdd_one] with z hz hze
  rw [hze, hz]

/-- Local Laurent expansion of $\zeta_O(s)$ around $s = 1$ on $0 < \|s - 1\| < 2$
(`C_H_Zeta.tex`, Corollary 5.1):
$$\zeta_O(s) - \frac{1}{2(s - 1)^2} - \frac{\log 2 + \gamma / 2}{s - 1}
  = \sum_{n=0}^\infty (-1)^n \frac{\gamma_O(n)}{n!} (s - 1)^n.$$ -/
theorem hasSum_zetaOdd_laurent_at_one {s : ℂ} (hs0 : 0 < ‖s - 1‖) (hs2 : ‖s - 1‖ < 2) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * gammaO n / (n.factorial : ℂ) * (s - 1) ^ n)
      (zetaOdd s - (1 / 2 : ℂ) / (s - 1) ^ 2 -
        ((Real.log 2 : ℂ) + (Real.eulerMascheroniConstant : ℂ) / 2) / (s - 1)) := by
  simpa only [gammaO_def] using
    hasSum_laurent_ball_two analyticOnNhd_zetaOdd exists_analyticAt_zetaOdd_one hs0 hs2

/-- Closed-form expression for the odd harmonic Stieltjes constants $\gamma_O(n)$
(`C_H_Zeta.tex`, Eq. (39), L1704–1711). -/
theorem gammaO_eq (n : ℕ) :
    gammaO n =
      (-1 : ℂ) ^ n * ((Real.log 2 : ℂ) / ((n : ℂ) + 2) +
          (Real.eulerMascheroniConstant : ℂ)) * (Real.log 2 : ℂ) ^ (n + 1) / ((n : ℂ) + 1) -
        (1 / 2 : ℂ) * gammaH n 1 +
        (-1 : ℂ) ^ n * ∑ v ∈ Finset.range (n + 1), (n.choose v : ℂ) *
          ((-1 : ℂ) ^ v * gammaH v 1 - iteratedDeriv v (fun s ↦ etaH s 1) 1) *
          (Real.log 2 : ℂ) ^ (n - v) := by
  have hfz := stieltjesConst_zero_one ▸ exists_analyticAt_zetaH_one zero_lt_one
  have hg1 := exists_analyticAt_laurent_cpow_mul (by norm_num : (2 : ℂ) ≠ 0)
    (exists_analyticAt_zetaH_add_smul_etaH_one (-1))
  have hg2 := exists_analyticAt_laurent_const_mul (1 / 2 : ℂ) hg1
  have hfzh := exists_analyticAt_laurent_const_mul (1 / 2 : ℂ) hfz
  have hc2 : (1 / 2 : ℂ) * ((2 : ℂ) * 1) - (1 / 2 : ℂ) * 1 = 1 / 2 := by ring
  have hc1 : (1 / 2 : ℂ) * ((2 : ℂ) * ((Real.eulerMascheroniConstant : ℂ) +
      1 * Complex.log 2)) - (1 / 2 : ℂ) * (Real.eulerMascheroniConstant : ℂ) =
      (Real.log 2 : ℂ) + (Real.eulerMascheroniConstant : ℂ) / 2 := by rw [complex_log_two]; ring
  have hsub_an := exists_analyticAt_laurent_sub hg2 hfzh
  rw [hc2, hc1] at hsub_an
  have hcongr := laurentCoeffAtOne_congr n hev_zetaOdd_one hsub_an
  rw [← gammaO_def] at hcongr
  have hsub := laurentCoeffAtOne_sub n hg2 hfzh
  rw [hc2, hc1] at hsub
  have hz_n : laurentCoeffAtOne (fun z ↦ zetaH z 1) 1 (Real.eulerMascheroniConstant : ℂ) n =
      gammaH n 1 := stieltjesConst_zero_one ▸ laurentCoeffAtOne_zetaH zero_lt_one n
  rw [hcongr, hsub, laurentCoeffAtOne_const_mul (1 / 2 : ℂ) n hg1,
    laurentCoeffAtOne_const_mul (1 / 2 : ℂ) n hfz, hz_n,
    laurentCoeffAtOne_two_cpow_mul_zetaH_add_smul_etaH (-1) n]
  simp only [neg_one_mul, ← sub_eq_add_neg]; ring

private lemma stieltjesConst_zero_half :
    stieltjesConst 0 (1 / 2) = 2 * (Real.log 2 : ℂ) + (Real.eulerMascheroniConstant : ℂ) := by
  rw [stieltjesConst_zero_eq_neg_digamma (by norm_num),
    show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num,
    Complex.digamma_one_half, complex_log_two]
  ring

private lemma hev_paramEulerSumPP_one :
    (fun z : ℂ ↦ paramEulerSumPP z 0 (1 / 2)) =ᶠ[𝓝[≠] (1 : ℂ)] fun z : ℂ ↦
      (2 : ℂ) ^ z * (zetaH z 1 + (1 : ℂ) * etaH z 1) - zetaH z (1 / 2) := by
  filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℂ) (by norm_num :
    (0 : ℝ) < 1 / 2))) self_mem_nhdsWithin] with z ⟨hzb, hz1⟩
  have hnorm : ‖z - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hzb
  rw [theorem_mteo3_paramEulerSumPP (not_mem_poles_of_norm_sub_one_lt_half hz1 hnorm), one_mul]
  ring

private lemma exists_analyticAt_paramEulerSumPP_one :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z : ℂ ↦ paramEulerSumPP z 0 (1 / 2) - 1 / (z - 1) ^ 2 -
        (Real.eulerMascheroniConstant : ℂ) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h := by
  have hg1 := exists_analyticAt_laurent_cpow_mul (by norm_num : (2 : ℂ) ≠ 0)
    (exists_analyticAt_zetaH_add_smul_etaH_one 1)
  have hfzh :=
    stieltjesConst_zero_half ▸ exists_analyticAt_zetaH_one (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨h, hh_an, hev⟩ := exists_analyticAt_laurent_sub hg1 hfzh
  have hc2 : (2 : ℂ) * 1 - 1 = 1 := by ring
  have hc1 : (2 : ℂ) * ((Real.eulerMascheroniConstant : ℂ) + 1 * Complex.log 2) -
      (2 * (Real.log 2 : ℂ) + (Real.eulerMascheroniConstant : ℂ)) =
      (Real.eulerMascheroniConstant : ℂ) := by rw [complex_log_two]; ring
  rw [hc2, hc1] at hev
  refine ⟨h, hh_an, ?_⟩
  filter_upwards [hev, hev_paramEulerSumPP_one] with z hz hzp
  rw [hzp, hz]

/-- Local Laurent expansion of $S_{1,s}^{++}(0, 1/2)$ around $s = 1$ on $0 < \|s - 1\| < 2$
(`C_H_Zeta.tex`, Corollary 5.2):
$$S_{1,s}^{++}\left(0, \frac{1}{2}\right) - \frac{1}{(s - 1)^2} - \frac{\gamma}{s - 1}
  = \sum_{n=0}^\infty (-1)^n \frac{d_n}{n!} (s - 1)^n.$$ -/
theorem hasSum_paramEulerSumPP_laurent_at_one {s : ℂ} (hs0 : 0 < ‖s - 1‖) (hs2 : ‖s - 1‖ < 2) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * dCoeff n / (n.factorial : ℂ) * (s - 1) ^ n)
      (paramEulerSumPP s 0 (1 / 2) - 1 / (s - 1) ^ 2 -
        (Real.eulerMascheroniConstant : ℂ) / (s - 1)) := by
  have han : AnalyticOnNhd ℂ (fun s ↦ paramEulerSumPP s 0 (1 / 2))
      ({(1 : ℂ)} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ)))ᶜ :=
    analyticOnNhd_paramEulerSumPP_half
  simpa only [dCoeff_def] using
    hasSum_laurent_ball_two han exists_analyticAt_paramEulerSumPP_one hs0 hs2

/-- Closed-form expression for the Laurent coefficients $d_n$ of $S_{1,s}^{++}(0, 1/2)$
(`C_H_Zeta.tex`, Eq. (40), L1723–1730). -/
theorem dCoeff_eq (n : ℕ) :
    dCoeff n =
      -gammaH n (1 / 2) +
        2 * (-1 : ℂ) ^ n * ((Real.log 2 : ℂ) / ((n : ℂ) + 2) +
          (Real.eulerMascheroniConstant : ℂ)) * (Real.log 2 : ℂ) ^ (n + 1) / ((n : ℂ) + 1) +
        2 * (-1 : ℂ) ^ n * ∑ v ∈ Finset.range (n + 1), (n.choose v : ℂ) *
          ((-1 : ℂ) ^ v * gammaH v 1 + iteratedDeriv v (fun s ↦ etaH s 1) 1) *
          (Real.log 2 : ℂ) ^ (n - v) := by
  have hg1 := exists_analyticAt_laurent_cpow_mul (by norm_num : (2 : ℂ) ≠ 0)
    (exists_analyticAt_zetaH_add_smul_etaH_one 1)
  have hfzh :=
    stieltjesConst_zero_half ▸ exists_analyticAt_zetaH_one (by norm_num : (0 : ℝ) < 1 / 2)
  have hc2 : (2 : ℂ) * 1 - 1 = 1 := by ring
  have hc1 : (2 : ℂ) * ((Real.eulerMascheroniConstant : ℂ) + 1 * Complex.log 2) -
      (2 * (Real.log 2 : ℂ) + (Real.eulerMascheroniConstant : ℂ)) =
      (Real.eulerMascheroniConstant : ℂ) := by rw [complex_log_two]; ring
  have hsub_an := exists_analyticAt_laurent_sub hg1 hfzh
  rw [hc2, hc1] at hsub_an
  have hcongr := laurentCoeffAtOne_congr n hev_paramEulerSumPP_one hsub_an
  rw [← dCoeff_def] at hcongr
  have hsub := laurentCoeffAtOne_sub n hg1 hfzh
  rw [hc2, hc1] at hsub
  have hzh : laurentCoeffAtOne (fun z ↦ zetaH z (1 / 2)) 1
      (2 * (Real.log 2 : ℂ) + (Real.eulerMascheroniConstant : ℂ)) n = gammaH n (1 / 2) := by
    rw [← stieltjesConst_zero_half, gammaH_def]
  rw [hcongr, hsub, hzh, laurentCoeffAtOne_two_cpow_mul_zetaH_add_smul_etaH 1 n]
  simp only [one_mul]; ring

/-! ### 4. Simple-Pole Residues at `1 - 2m` and Negative-Even Zeros (`C_H_Zeta.tex` L1734–1796) -/

private lemma eventually_not_mem_poles_nhdsNE (m : ℕ) :
    ∀ᶠ s : ℂ in 𝓝[≠] (1 - 2 * (m : ℂ)),
      s ∉ ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ))) := by
  let s₀ : ℂ := 1 - 2 * (m : ℂ)
  let T : Set ℂ := ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ))) \ {s₀}
  have hT_open : IsOpen Tᶜ := isOpen_compl_of_subset_one_sub_nat fun w hw ↦ by
    rcases hw.1 with (rfl | rfl) | ⟨j, rfl⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2 * (j + 1), by push_cast; ring⟩
  filter_upwards [nhdsWithin_le_nhds (hT_open.mem_nhds (fun h ↦ h.2 rfl)), self_mem_nhdsWithin]
    with s hs hne hs_mem
  rcases hs_mem with (rfl | rfl) | ⟨j, rfl⟩
  · exact hs ⟨Or.inl (Or.inl rfl), hne⟩
  · exact hs ⟨Or.inl (Or.inr rfl), hne⟩
  · exact hs ⟨Or.inr ⟨j, rfl⟩, hne⟩

/-- Residue of $S_{1,s}^{++}(0, 1/2)$ at $s = 1 - 2m$ ($m \ge 1$, `C_H_Zeta.tex` L1744–1746):
$$\mathrm{Res}\left(S_{1,s}^{++}\left(0, \frac{1}{2}\right), s = 1 - 2m\right)
  = (2^{1 - 2m} - 1)\,\zeta(1 - 2m).$$ -/
theorem tendsto_paramEulerSumPP_residue_one_sub_two_mul {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun s : ℂ ↦ (s - (1 - 2 * (m : ℂ))) * paramEulerSumPP s 0 (1 / 2))
      (𝓝[≠] (1 - 2 * (m : ℂ)))
      (𝓝 (((2 : ℂ) ^ (1 - 2 * (m : ℂ)) - 1) * riemannZeta (1 - 2 * (m : ℂ)))) := by
  let s₀ : ℂ := 1 - 2 * (m : ℂ)
  have hpow : Tendsto (fun s : ℂ ↦ (2 : ℂ) ^ s) (𝓝[≠] s₀) (𝓝 ((2 : ℂ) ^ s₀)) :=
    ((differentiable_id.const_cpow (.inl two_ne_zero) s₀).continuousAt).continuousWithinAt.tendsto
  have heta : Tendsto (fun s : ℂ ↦ (s - s₀) * etaH s 1) (𝓝[≠] s₀) (𝓝 0) := by
    have hsub : Tendsto (fun s : ℂ ↦ s - s₀) (𝓝[≠] s₀) (𝓝 0) :=
      (sub_self s₀) ▸ (continuousAt_id.sub continuousAt_const).continuousWithinAt.tendsto
    have hc : Tendsto (fun s : ℂ ↦ etaH s 1) (𝓝[≠] s₀) (𝓝 (etaH s₀ 1)) :=
      ((differentiable_etaH zero_lt_one s₀).continuousAt).continuousWithinAt.tendsto
    simpa only [zero_mul] using hsub.mul hc
  have hz1 := tendsto_zetaH_residue_one_sub_two_mul zero_lt_one hm
  have hz2 := tendsto_zetaH_residue_one_sub_two_mul (by norm_num : (0 : ℝ) < 1 / 2) hm
  have hlim := ((hpow.mul (heta.add hz1)).sub hz2)
  rw [zero_add, show (2 : ℂ) ^ s₀ * riemannZeta s₀ - riemannZeta s₀ =
    ((2 : ℂ) ^ s₀ - 1) * riemannZeta s₀ by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_not_mem_poles_nhdsNE m] with s hs
  rw [theorem_mteo3_paramEulerSumPP hs]; ring

/-- Residue of $\zeta_O(s)$ at $s = 1 - 2m$ ($m \ge 1$, `C_H_Zeta.tex` L1749–1751):
$$\mathrm{Res}(\zeta_O(s), s = 1 - 2m) = \frac{1}{2}(2^{1 - 2m} - 1)\,\zeta(1 - 2m).$$ -/
theorem tendsto_zetaOdd_residue_one_sub_two_mul {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun s : ℂ ↦ (s - (1 - 2 * (m : ℂ))) * zetaOdd s)
      (𝓝[≠] (1 - 2 * (m : ℂ)))
      (𝓝 ((1 / 2 : ℂ) * ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) - 1) *
        riemannZeta (1 - 2 * (m : ℂ)))) := by
  let s₀ : ℂ := 1 - 2 * (m : ℂ)
  have hpow1 : Tendsto (fun s : ℂ ↦ (1 / 2 : ℂ) * ((2 : ℂ) ^ s - 1)) (𝓝[≠] s₀)
      (𝓝 ((1 / 2 : ℂ) * ((2 : ℂ) ^ s₀ - 1))) :=
    (tendsto_const_nhds.mul (((differentiable_id.const_cpow
      (.inl two_ne_zero) s₀).continuousAt).continuousWithinAt.tendsto.sub tendsto_const_nhds))
  have hpow2 : Tendsto (fun s : ℂ ↦ (2 : ℂ) ^ (s - 1)) (𝓝[≠] s₀) (𝓝 ((2 : ℂ) ^ (s₀ - 1))) :=
    (((differentiable_id.sub_const 1).const_cpow
      (.inl two_ne_zero) s₀).continuousAt).continuousWithinAt.tendsto
  have heta : Tendsto (fun s : ℂ ↦ (s - s₀) * etaH s 1) (𝓝[≠] s₀) (𝓝 0) := by
    have hsub : Tendsto (fun s : ℂ ↦ s - s₀) (𝓝[≠] s₀) (𝓝 0) :=
      (sub_self s₀) ▸ (continuousAt_id.sub continuousAt_const).continuousWithinAt.tendsto
    have hc : Tendsto (fun s : ℂ ↦ etaH s 1) (𝓝[≠] s₀) (𝓝 (etaH s₀ 1)) :=
      ((differentiable_etaH zero_lt_one s₀).continuousAt).continuousWithinAt.tendsto
    simpa only [zero_mul] using hsub.mul hc
  have hz1 := tendsto_zetaH_residue_one_sub_two_mul zero_lt_one hm
  have hlim := (hpow1.mul hz1).sub (hpow2.mul heta)
  rw [mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_not_mem_poles_nhdsNE m] with s hs
  rw [theorem_mteo3_zetaOdd hs]; ring

/-- Trivial zeros of $\zeta_O(s)$ at negative even integers (`C_H_Zeta.tex`, L1792–1794):
for every $m \ge 1$, $\zeta_O(-2m) = 0$. -/
theorem zetaOdd_neg_two_mul {m : ℕ} (hm : 1 ≤ m) : zetaOdd (-2 * (m : ℂ)) = 0 := by
  have hm0 : -2 * (m : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.natCast_im, mul_zero, sub_zero, Complex.zero_re] at hre
    linarith [(by exact_mod_cast hm : (1 : ℝ) ≤ m)]
  rw [zetaOdd_of_ne_zero hm0, zetaH_neg_two_mul_one hm,
    show (-2 * (m : ℂ)) = -(2 * (m : ℂ)) by ring, etaH_neg_two_mul_one hm]
  have hpow1 : (2 : ℂ) ^ (-(2 * (m : ℂ))) = ((2 : ℂ) ^ (2 * m))⁻¹ := by
    rw [Complex.cpow_neg, show (2 * (m : ℂ)) = ((2 * m : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast]
  have hpow2 : (2 : ℂ) ^ (-(2 * (m : ℂ)) - 1) = (((2 : ℂ) ^ (2 * m)) * 2)⁻¹ := by
    rw [Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_neg, Complex.cpow_one,
      show (2 * (m : ℂ)) = ((2 * m : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast, div_eq_mul_inv, mul_inv]
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pow_ne : (2 : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [hpow1, hpow2]
  field_simp [hm_ne, h2pow_ne]; ring

/-! ### 5. Weight-3 (`s = 2`) Evaluations and Factorial Series (`C_H_Zeta.tex` L1813–1830) -/

/-- Weight-3 evaluation (`C_H_Zeta.tex`, L1820–1821):
$$\zeta_O(2) = \frac{7}{4}\zeta(3).$$ -/
theorem zetaOdd_two : zetaOdd 2 = 7 / 4 * riemannZeta 3 := by
  have hs : (1 : ℝ) < (2 : ℂ).re := by simp
  have hodd := Harmonic.oddHarmonicEulerSum_one_two
  rw [Harmonic.oddHarmonicEulerSum_def] at hodd
  have hs_real := (Harmonic.summable_oddHarmonicEulerSum (n := 1) (m := 2) le_rfl le_rfl).hasSum
  rw [hodd] at hs_real
  have hs_c : HasSum (fun n : ℕ ↦ (Harmonic.oddHarmonic (n + 1) 1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^
        (2 : ℂ)) (7 / 4 * riemannZeta 3) := by
    have hc := Complex.ofRealCLM.hasSum hs_real
    rw [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_ofNat, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
      Harmonic.coe_re_riemannZeta_nat (n := 3) (by omega)] at hc
    refine hc.congr_fun fun n ↦ ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Nat.cast_one]
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast; rfl
  exact (hasSum_zetaOdd hs).unique hs_c

/-- Weight-3 evaluation (`C_H_Zeta.tex`, L1822):
$$S_{1,2}^{++}\left(0, \frac{1}{2}\right) = 7\zeta(3) - \pi^2 \log 2.$$ -/
theorem paramEulerSumPP_two_zero_half :
    paramEulerSumPP 2 0 (1 / 2) = 7 * riemannZeta 3 - (Real.pi : ℂ) ^ 2 * Real.log 2 := by
  have hs : (1 : ℝ) < (2 : ℂ).re := by simp
  have hpp := hasSum_paramEulerSumPP (a := 0) (b := 1 / 2) (s := 2)
    (by norm_num) (by norm_num) hs
  have hts := Harmonic.tsum_genHarmonic_one_div_odd_pow_two
  have hsum_r := (Harmonic.summable_genHarmonic_sub_one_div_odd_pow (n := 1) (m := 2)
    le_rfl le_rfl).hasSum
  rw [Nat.cast_one, hts] at hsum_r
  have htail := ((hasSum_nat_add_iff' 1).mpr hsum_r).mul_left 4
  simp only [Finset.sum_range_one, Harmonic.genHarmonic_zero_left, zero_div, sub_zero] at htail
  have hval_r : 4 * (7 / 4 * (riemannZeta 3).re - 3 / 2 * (riemannZeta 2).re * Real.log 2) =
      7 * (riemannZeta 3).re - Real.pi ^ 2 * Real.log 2 := by
    rw [Harmonic.riemannZeta_two_re]; ring
  rw [hval_r] at htail
  have hc := Complex.ofRealCLM.hasSum htail
  rw [Complex.ofRealCLM_apply, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_mul, Complex.ofReal_pow,
    show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
    Harmonic.coe_re_riemannZeta_nat (n := 3) (by omega)] at hc
  have hpp_eq : HasSum (fun n : ℕ ↦ ((4 * (Harmonic.genHarmonic (n + 1) 1 /
        (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 2) : ℝ) : ℂ)) (paramEulerSumPP 2 0 (1 / 2)) := by
    refine hpp.congr_fun fun n ↦ ?_
    rw [paramHarmonic_succ_eq_shiftedHarmonic]
    push_cast
    rw [zero_add, shiftedHarmonic_one_eq_genHarmonic,
      show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast
    have hden : ((n : ℂ) + 1 + 1 / 2) = (2 * ((n : ℂ) + 1) + 1) / 2 := by ring
    rw [hden, div_pow, div_div_eq_mul_div]; ring
  exact hpp_eq.unique hc

/-- Factorial series for $d_n$ (`C_H_Zeta.tex`, repaired L1816):
$$\sum_{n=0}^\infty \frac{d_n}{n!} = \gamma - \frac{1}{2}.$$ -/
theorem hasSum_dCoeff_div_factorial :
    HasSum (fun n : ℕ ↦ dCoeff n / (n.factorial : ℂ))
      ((Real.eulerMascheroniConstant : ℂ) - 1 / 2) := by
  have h := hasSum_paramEulerSumPP_laurent_at_one (s := 0) (by simp) (by norm_num)
  rw [paramEulerSumPP_zero_zero_half, show (1 / 2 : ℂ) - 1 / ((0 : ℂ) - 1) ^ 2 -
    (Real.eulerMascheroniConstant : ℂ) / ((0 : ℂ) - 1) =
    (Real.eulerMascheroniConstant : ℂ) - 1 / 2 by ring] at h
  refine h.congr_fun fun n ↦ ?_
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [zero_sub]
  linear_combination -(dCoeff n / (n.factorial : ℂ)) * hsq

/-- Factorial series for $\gamma_O(n)$ (`C_H_Zeta.tex`, L1817–1818):
$$\sum_{n=0}^\infty \frac{\gamma_O(n)}{n!} = \frac{\gamma - 1}{2} + \log 2.$$ -/
theorem hasSum_gammaO_div_factorial :
    HasSum (fun n : ℕ ↦ gammaO n / (n.factorial : ℂ))
      (((Real.eulerMascheroniConstant : ℂ) - 1) / 2 + Real.log 2) := by
  have h := hasSum_zetaOdd_laurent_at_one (s := 0) (by simp) (by norm_num)
  rw [zetaOdd_zero, show (0 : ℂ) - (1 / 2 : ℂ) / ((0 : ℂ) - 1) ^ 2 -
    ((Real.log 2 : ℂ) + (Real.eulerMascheroniConstant : ℂ) / 2) / ((0 : ℂ) - 1) =
    ((Real.eulerMascheroniConstant : ℂ) - 1) / 2 + Real.log 2 by ring] at h
  refine h.congr_fun fun n ↦ ?_
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [zero_sub]
  linear_combination -(gammaO n / (n.factorial : ℂ)) * hsq

/-- Alternating factorial series for $\gamma_O(n)$ (`C_H_Zeta.tex`, L1825–1827):
$$\sum_{n=0}^\infty (-1)^n \frac{\gamma_O(n)}{n!}
  = \frac{7}{4}\zeta(3) - \frac{1 + \gamma}{2} - \log 2.$$ -/
theorem hasSum_neg_one_pow_gammaO_div_factorial :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * gammaO n / (n.factorial : ℂ))
      (7 / 4 * riemannZeta 3 - (1 + Real.eulerMascheroniConstant) / 2 - Real.log 2) := by
  have h := hasSum_zetaOdd_laurent_at_one (s := 2)
    (by norm_num [show (2 : ℂ) - 1 = 1 by ring])
    (by norm_num [show (2 : ℂ) - 1 = 1 by ring])
  rw [zetaOdd_two, show 7 / 4 * riemannZeta 3 - (1 / 2 : ℂ) / ((2 : ℂ) - 1) ^ 2 -
    ((Real.log 2 : ℂ) + (Real.eulerMascheroniConstant : ℂ) / 2) / ((2 : ℂ) - 1) =
    7 / 4 * riemannZeta 3 - (1 + Real.eulerMascheroniConstant) / 2 - Real.log 2 by ring] at h
  refine h.congr_fun fun n ↦ ?_
  norm_num [show (2 : ℂ) - 1 = 1 by ring]

/-- Alternating factorial series for $d_n$ (`C_H_Zeta.tex`, L1828–1829):
$$\sum_{n=0}^\infty (-1)^n \frac{d_n}{n!}
  = 7\zeta(3) - \gamma - \pi^2 \log 2 - 1.$$ -/
theorem hasSum_neg_one_pow_dCoeff_div_factorial :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * dCoeff n / (n.factorial : ℂ))
      (7 * riemannZeta 3 - Real.eulerMascheroniConstant -
        (Real.pi : ℂ) ^ 2 * Real.log 2 - 1) := by
  have h := hasSum_paramEulerSumPP_laurent_at_one (s := 2)
    (by norm_num [show (2 : ℂ) - 1 = 1 by ring])
    (by norm_num [show (2 : ℂ) - 1 = 1 by ring])
  rw [paramEulerSumPP_two_zero_half, show 7 * riemannZeta 3 - (Real.pi : ℂ) ^ 2 * Real.log 2 -
    1 / ((2 : ℂ) - 1) ^ 2 - (Real.eulerMascheroniConstant : ℂ) / ((2 : ℂ) - 1) =
    7 * riemannZeta 3 - Real.eulerMascheroniConstant -
      (Real.pi : ℂ) ^ 2 * Real.log 2 - 1 by ring] at h
  refine h.congr_fun fun n ↦ ?_
  norm_num [show (2 : ℂ) - 1 = 1 by ring]

end Papers.arxiv_2403_07123
