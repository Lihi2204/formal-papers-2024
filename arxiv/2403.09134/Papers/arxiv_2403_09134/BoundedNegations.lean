module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Gurumukhani, Ramamohan Paturi, Pavel
   Pudlák, Michael Saks, Navid Talebanfard, "Local Enumeration and Majority Lower Bounds",
   arXiv:2403.09134, https://arxiv.org/abs/2403.09134. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09134.MainTheorem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CNFs with Bounded Positive/Negative Literals (Theorem 2)

This module formalizes Section 6 (`sections/3positivesat.tex`) and Theorem 2 (`thm:enum3negate`,
`sections/introduction.tex:271-274`) of `arXiv:2403.09134`:
1. The exact binomial-entropy Proposition (`sections/3positivesat.tex:7-9`).
2. The `O(1.8204^n)` minimal-satisfying-assignment enumeration algorithm for arbitrary-width CNFs
   with at most 3 positive literals per clause.
3. The sharp repair for CNFs with at most 3 negative literals per clause (enumerating all
   *maximal* satisfying assignments and deciding satisfiability in `≤ 2 * 1.8204^n`), plus a
   counterexample disproving the literal minimal-assignment statement in the negative-bounded case.
-/

public section

namespace Papers.arxiv_2403_09134

open Cslib Cslib.BitString Cslib.Circuits.Boolean Cslib.Logic.PL Finset

/-! ### Binary entropy and binomial tail bounds (`sections/3positivesat.tex:7-9`) -/

section BinomialEntropy

/-- Binary entropy in bits: `H_2(x) = -(x log x + (1 - x) log (1 - x)) / log 2`. -/
@[expose] noncomputable def binEntropyBits (x : ℝ) : ℝ :=
  -(x * Real.log x + (1 - x) * Real.log (1 - x)) / Real.log 2

theorem binEntropyBits_half : binEntropyBits (1 / 2) = 1 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [binEntropyBits, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hhalf]
  field_simp
  ring

/-- **Proposition (`sections/3positivesat.tex:7-9`)**:
For every `0 < n` and `k ≤ n / 2`, `∑_{i=0}^k choose n i ≤ 2^{n H_2(k / n)}`. -/
theorem sum_choose_le_two_pow_binEntropy {n k : ℕ} (hn : 0 < n) (hk : 2 * k ≤ n) :
    (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ)) ≤
      (2 : ℝ) ^ ((n : ℝ) * binEntropyBits ((k : ℝ) / n)) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [binEntropyBits]
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hkn : k ≤ n := by omega
    have hlt_n : k < n := by omega
    set p : ℝ := (k : ℝ) / (n : ℝ)
    have hp_pos : 0 < p := div_pos hkpos hnpos
    have h1mp_pos : 0 < 1 - p := by
      have : p < 1 := (div_lt_one hnpos).mpr (by exact_mod_cast hlt_n)
      linarith
    have hp_le : p ≤ 1 - p := by
      have : p ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hnpos (by norm_num)]
        have : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
        linarith
      linarith
    have hbinom : (1 : ℝ) = ∑ i ∈ Finset.range (n + 1),
        p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ) := by
      have h := add_pow p (1 - p) n
      simp only [add_sub_cancel, one_pow] at h
      exact h
    have hsub : Finset.range (k + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (by omega)
    have hterm_ge : ∀ i ∈ Finset.range (k + 1),
        p ^ k * (1 - p) ^ (n - k) ≤ p ^ i * (1 - p) ^ (n - i) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hki : k = i + (k - i) := by omega
      have hni : n - i = (k - i) + (n - k) := by omega
      have hpow_le : p ^ (k - i) ≤ (1 - p) ^ (k - i) :=
        pow_le_pow_left₀ hp_pos.le hp_le (k - i)
      have h1 : 0 ≤ p ^ i := pow_nonneg hp_pos.le i
      have h2 : 0 ≤ (1 - p) ^ (n - k) := pow_nonneg h1mp_pos.le (n - k)
      have h3 : p ^ i * p ^ (k - i) * (1 - p) ^ (n - k) ≤
          p ^ i * (1 - p) ^ (k - i) * (1 - p) ^ (n - k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le h1) h2
      have hpk : p ^ k = p ^ i * p ^ (k - i) := by conv_lhs => rw [hki, pow_add]
      have h1ni : (1 - p) ^ (n - i) = (1 - p) ^ (k - i) * (1 - p) ^ (n - k) := by
        conv_lhs => rw [hni, pow_add]
      rw [hpk, h1ni]
      linarith
    have hprod_le : p ^ k * (1 - p) ^ (n - k) *
        (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ)) ≤ 1 := by
      calc
        p ^ k * (1 - p) ^ (n - k) * (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ))
          = ∑ i ∈ Finset.range (k + 1), p ^ k * (1 - p) ^ (n - k) * (n.choose i : ℝ) := by
              rw [Finset.mul_sum]
        _ ≤ ∑ i ∈ Finset.range (k + 1), p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ) := by
              refine Finset.sum_le_sum fun i hi ↦
                mul_le_mul_of_nonneg_right (hterm_ge i hi) (Nat.cast_nonneg _)
        _ ≤ ∑ i ∈ Finset.range (n + 1), p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ by positivity
        _ = 1 := hbinom.symm
    have hpow_eq : p ^ k * (1 - p) ^ (n - k) =
        ((2 : ℝ) ^ ((n : ℝ) * binEntropyBits p))⁻¹ := by
      have hlhs_pos : 0 < p ^ k * (1 - p) ^ (n - k) := by positivity
      have hlog_lhs : Real.log (p ^ k * (1 - p) ^ (n - k)) =
          (n : ℝ) * (p * Real.log p + (1 - p) * Real.log (1 - p)) := by
        rw [Real.log_mul (pow_pos hp_pos k).ne' (pow_pos h1mp_pos (n - k)).ne',
          Real.log_pow, Real.log_pow]
        have hnp : (n : ℝ) * p = (k : ℝ) := mul_div_cancel₀ _ hnpos.ne'
        have hn1p : (n : ℝ) * (1 - p) = ((n - k : ℕ) : ℝ) := by
          rw [Nat.cast_sub hkn, mul_sub, mul_one, hnp]
        have hcalc : (n : ℝ) * (p * Real.log p + (1 - p) * Real.log (1 - p)) =
            ((n : ℝ) * p) * Real.log p + ((n : ℝ) * (1 - p)) * Real.log (1 - p) := by ring
        rw [hcalc, hnp, hn1p]
      have h2eq : (2 : ℝ) ^ ((n : ℝ) * binEntropyBits p) =
          Real.exp (-((n : ℝ) * (p * Real.log p + (1 - p) * Real.log (1 - p)))) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), binEntropyBits]
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
        congr 1
        field_simp
      rw [h2eq, ← Real.exp_neg, neg_neg, ← hlog_lhs, Real.exp_log hlhs_pos]
    have h2pos : 0 < (2 : ℝ) ^ ((n : ℝ) * binEntropyBits p) := by positivity
    rw [hpow_eq] at hprod_le
    have := mul_le_mul_of_nonneg_left hprod_le h2pos.le
    rw [← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul, mul_one] at this
    exact this

/-- Cutoff depth `d(n) = ⌊(127 / 178) * n⌋ ≈ ⌊0.71348 * n⌋` balancing the tree search and
exhaustive tail bounds below `1.8204 ^ n`. -/
@[expose] def boundedPosCutoff (n : ℕ) : ℕ := 127 * n / 178

/-- Exact upper-tail bound for exhaustive search above `boundedPosCutoff n`:
`∑_{i = d(n) + 1}^n choose n i ≤ 1.8204 ^ n` for every `n : ℕ`. -/
theorem sum_choose_upper_tail_le (n : ℕ) :
    (∑ i ∈ Finset.Icc (boundedPosCutoff n + 1) n, (n.choose i : ℝ)) ≤ (1.8204 : ℝ) ^ n := by
  set p₀ : ℝ := 51 / 178
  set q₀ : ℝ := 127 / 178
  have hp₀ : 0 < p₀ := by norm_num [p₀]
  have hq₀ : 0 < q₀ := by norm_num [q₀]
  have hsum1 : q₀ + p₀ = 1 := by norm_num [p₀, q₀]
  have hrat_pos : 0 < p₀ / q₀ := div_pos hp₀ hq₀
  have hrat_le1 : p₀ / q₀ ≤ 1 := by norm_num [p₀, q₀]
  have hbinom : (1 : ℝ) = ∑ i ∈ Finset.range (n + 1),
      q₀ ^ i * p₀ ^ (n - i) * (n.choose i : ℝ) := by
    have h := add_pow q₀ p₀ n
    rw [hsum1, one_pow] at h
    exact h
  set B : ℝ := q₀ ^ ((127 : ℝ) / 178) * p₀ ^ ((51 : ℝ) / 178)
  have hB_pos : 0 < B := by positivity
  have hterm_ge : ∀ i ∈ Finset.Icc (boundedPosCutoff n + 1) n,
      B ^ n ≤ q₀ ^ i * p₀ ^ (n - i) := by
    intro i hi
    obtain ⟨hilo, hihi⟩ := Finset.mem_Icc.mp hi
    have hni_le : ((n - i : ℕ) : ℝ) ≤ (51 : ℝ) / 178 * (n : ℝ) := by
      have h1 : 178 * (n - i) ≤ 51 * n := by
        unfold boundedPosCutoff at hilo
        omega
      have h1r : (178 : ℝ) * ((n - i : ℕ) : ℝ) ≤ 51 * (n : ℝ) := by exact_mod_cast h1
      linarith
    have hlhs : q₀ ^ i * p₀ ^ (n - i) = q₀ ^ n * (p₀ / q₀) ^ ((n - i : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, div_pow p₀ q₀ (n - i)]
      have hni : n = i + (n - i) := by omega
      have hpow : q₀ ^ n = q₀ ^ i * q₀ ^ (n - i) := by conv_lhs => rw [hni, pow_add]
      have hqne : q₀ ^ (n - i) ≠ 0 := (pow_pos hq₀ _).ne'
      rw [hpow, mul_assoc, mul_comm (q₀ ^ (n - i)), div_mul_cancel₀ _ hqne]
    have hBn : B ^ n = q₀ ^ n * (p₀ / q₀) ^ ((51 : ℝ) / 178 * (n : ℝ)) := by
      rw [← Real.rpow_natCast B n]
      dsimp only [B]
      rw [Real.mul_rpow (Real.rpow_nonneg hq₀.le _) (Real.rpow_nonneg hp₀.le _),
        ← Real.rpow_mul hq₀.le, ← Real.rpow_mul hp₀.le, Real.div_rpow hp₀.le hq₀.le,
        ← Real.rpow_natCast q₀ n]
      have hq_exp : q₀ ^ ((n : ℝ) : ℝ) / q₀ ^ ((51 : ℝ) / 178 * (n : ℝ)) =
          q₀ ^ ((127 : ℝ) / 178 * (n : ℝ)) := by
        rw [← Real.rpow_sub hq₀]
        congr 1; ring
      rw [mul_div_assoc', mul_comm (q₀ ^ (n : ℝ)), mul_div_assoc, hq_exp]
      ring
    rw [hlhs, hBn]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hrat_pos hrat_le1 hni_le) (pow_nonneg hq₀.le n)
  have hsub : Finset.Icc (boundedPosCutoff n + 1) n ⊆ Finset.range (n + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  have hprod_le : B ^ n * (∑ i ∈ Finset.Icc (boundedPosCutoff n + 1) n, (n.choose i : ℝ)) ≤ 1 := by
    calc
      B ^ n * (∑ i ∈ Finset.Icc (boundedPosCutoff n + 1) n, (n.choose i : ℝ))
        = ∑ i ∈ Finset.Icc (boundedPosCutoff n + 1) n, B ^ n * (n.choose i : ℝ) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.Icc (boundedPosCutoff n + 1) n,
            q₀ ^ i * p₀ ^ (n - i) * (n.choose i : ℝ) :=
            Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_right (hterm_ge i hi) (Nat.cast_nonneg _)
      _ ≤ ∑ i ∈ Finset.range (n + 1), q₀ ^ i * p₀ ^ (n - i) * (n.choose i : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ by positivity
      _ = 1 := hbinom.symm
  have h1_le : (1 : ℝ) ≤ (1.8204 : ℝ) * B := by
    have hpow178 : (1 : ℝ) ≤ ((1.8204 : ℝ) * B) ^ (178 : ℕ) := by
      have hB178 : B ^ (178 : ℕ) = q₀ ^ (127 : ℕ) * p₀ ^ (51 : ℕ) := by
        rw [← Real.rpow_natCast B 178]
        dsimp only [B]
        rw [Real.mul_rpow (Real.rpow_nonneg hq₀.le _) (Real.rpow_nonneg hp₀.le _),
          ← Real.rpow_mul hq₀.le, ← Real.rpow_mul hp₀.le]
        norm_num
      rw [mul_pow, hB178]
      dsimp only [p₀, q₀]
      norm_num
    by_contra hlt
    push Not at hlt
    have hpow_lt : ((1.8204 : ℝ) * B) ^ (178 : ℕ) < 1 ^ (178 : ℕ) :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    norm_num at hpow_lt
    linarith
  have hBinv : B⁻¹ ≤ 1.8204 := by
    rw [inv_le_iff_one_le_mul₀ hB_pos]
    linarith
  have hstep := mul_le_mul_of_nonneg_left hprod_le (pow_nonneg (inv_nonneg.mpr hB_pos.le) n)
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hB_pos.ne', one_pow, one_mul, mul_one] at hstep
  exact hstep.trans (pow_le_pow_left₀ (inv_nonneg.mpr hB_pos.le) hBinv n)

/-- Exact tree-side bound at `d = boundedPosCutoff n`:
`FMin (3 * d - n) d ≤ 1.8204 ^ n` for every `n : ℕ`. -/
theorem fmin_bounded_pos_le (n : ℕ) :
    FMin ((3 * boundedPosCutoff n - n : ℕ) : ℤ) ((boundedPosCutoff n : ℕ) : ℤ) ≤
      (1.8204 : ℝ) ^ n := by
  set d := boundedPosCutoff n
  by_cases hn2 : n < 2
  · have hd0 : d = 0 := by unfold d boundedPosCutoff; omega
    simp only [hd0, mul_zero, Nat.zero_sub, Nat.cast_zero, FMin_zero_zero]
    exact one_le_pow₀ (by norm_num)
  · have hge2 : 2 ≤ n := by omega
    have hd_lo : n ≤ 2 * d := by unfold d boundedPosCutoff; omega
    have hd_hi : d ≤ n := by unfold d boundedPosCutoff; omega
    have hw_lo : d ≤ 3 * d - n := by omega
    have hw_hi : 3 * d - n ≤ 2 * d := by omega
    have hw_3d : 3 * d - n ≤ 3 * d := by omega
    rw [FMin_eq_mPrimeFormula hw_3d, mPrimeFormula_eq_mPrimeReal hw_3d]
    have h1p : 0 < 2 + lam := two_add_lam_pos
    have h2p : 0 < 1 + 2 * lam := one_add_two_lam_pos
    have hF2_eq : mPrimeReal ((3 * d - n : ℕ) : ℝ) (d : ℝ) =
        (1 + 2 * lam) ^ ((2 * d - n : ℕ) : ℝ) * (2 + lam) ^ ((n - d : ℕ) : ℝ) := by
      have hwcast : ((3 * d - n : ℕ) : ℝ) = 3 * (d : ℝ) - (n : ℝ) := by
        rw [Nat.cast_sub (by omega : n ≤ 3 * d), Nat.cast_mul, Nat.cast_ofNat]
      by_cases heq : 3 * d - n = d
      · have hle : ((3 * d - n : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast heq.le
        rw [mPrimeReal_of_le hle, heq]
        have hsub0 : (d : ℝ) - (d : ℝ) = 0 := sub_self _
        have h2d0 : 2 * d - n = 0 := by omega
        have hnd : n - d = d := by omega
        rw [hsub0, Real.rpow_zero, mul_one, h2d0, hnd, Nat.cast_zero, Real.rpow_zero, one_mul]
      · have hgt : ¬ (((3 * d - n : ℕ) : ℝ) ≤ (d : ℝ)) := by
          exact not_le.mpr (by exact_mod_cast (by omega : d < 3 * d - n))
        have hle2 : ((3 * d - n : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hw_hi
        rw [mPrimeReal_of_gt_le hgt hle2, hwcast]
        have e1 : 3 * (d : ℝ) - (n : ℝ) - (d : ℝ) = ((2 * d - n : ℕ) : ℝ) := by
          rw [Nat.cast_sub hd_lo, Nat.cast_mul, Nat.cast_ofNat]; ring
        have e2 : 2 * (d : ℝ) - (3 * (d : ℝ) - (n : ℝ)) = ((n - d : ℕ) : ℝ) := by
          rw [Nat.cast_sub hd_hi]; ring
        rw [e1, e2]
    rw [hF2_eq]
    have hbase_ge1 : (1 : ℝ) ≤ (1 + 2 * lam) ^ 2 / (2 + lam) := by
      rw [one_le_div h1p]
      nlinarith [lam_sq, lam_gt]
    have hsplit : (1 + 2 * lam) ^ ((2 * d - n : ℕ) : ℝ) * (2 + lam) ^ ((n - d : ℕ) : ℝ) =
        ((1 + 2 * lam) ^ 2 / (2 + lam)) ^ (d : ℝ) * ((2 + lam) / (1 + 2 * lam)) ^ (n : ℝ) := by
      rw [Nat.cast_sub hd_lo, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hd_hi,
        Real.rpow_sub h2p, Real.rpow_sub h1p, Real.div_rpow (sq_pos_of_pos h2p).le h1p.le,
        Real.div_rpow h1p.le h2p.le, ← Real.rpow_natCast (1 + 2 * lam) 2,
        ← Real.rpow_mul h2p.le]
      norm_num
      ring
    have hd_rle : (d : ℝ) ≤ (127 : ℝ) / 178 * (n : ℝ) := by
      have h1 : 178 * d ≤ 127 * n := Nat.mul_div_le (127 * n) 178
      have h1r : (178 : ℝ) * (d : ℝ) ≤ 127 * (n : ℝ) := by exact_mod_cast h1
      linarith
    have hstep1 : ((1 + 2 * lam) ^ 2 / (2 + lam)) ^ (d : ℝ) *
        ((2 + lam) / (1 + 2 * lam)) ^ (n : ℝ) ≤
        ((1 + 2 * lam) ^ ((76 : ℝ) / 178) * (2 + lam) ^ ((51 : ℝ) / 178)) ^ n := by
      have hmono := Real.rpow_le_rpow_of_exponent_le hbase_ge1 hd_rle
      have hrew : ((1 + 2 * lam) ^ 2 / (2 + lam)) ^ ((127 : ℝ) / 178 * (n : ℝ)) *
          ((2 + lam) / (1 + 2 * lam)) ^ (n : ℝ) =
          ((1 + 2 * lam) ^ ((76 : ℝ) / 178) * (2 + lam) ^ ((51 : ℝ) / 178)) ^ n := by
        rw [← Real.rpow_natCast _ n,
          Real.mul_rpow (Real.rpow_nonneg h2p.le _) (Real.rpow_nonneg h1p.le _),
          ← Real.rpow_mul h2p.le, ← Real.rpow_mul h1p.le,
          Real.div_rpow (sq_pos_of_pos h2p).le h1p.le, Real.div_rpow h1p.le h2p.le,
          ← Real.rpow_natCast (1 + 2 * lam) 2, ← Real.rpow_mul h2p.le]
        have h2a : (1 + 2 * lam) ^ ((2 : ℕ) * ((127 : ℝ) / 178 * (n : ℝ))) /
            (1 + 2 * lam) ^ (n : ℝ) = (1 + 2 * lam) ^ ((76 : ℝ) / 178 * (n : ℝ)) := by
          rw [← Real.rpow_sub h2p]; congr 1; norm_num; ring
        have h1a : (2 + lam) ^ (n : ℝ) / (2 + lam) ^ ((127 : ℝ) / 178 * (n : ℝ)) =
            (2 + lam) ^ ((51 : ℝ) / 178 * (n : ℝ)) := by
          rw [← Real.rpow_sub h1p]; congr 1; ring
        rw [div_mul_div_comm, mul_comm ((2 + lam) ^ ((127 : ℝ) / 178 * (n : ℝ))),
          ← div_mul_div_comm, h2a, h1a]
      rw [← hrew]
      exact mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg (div_pos h1p h2p).le _)
    have hbase_le : (1 + 2 * lam) ^ ((76 : ℝ) / 178) * (2 + lam) ^ ((51 : ℝ) / 178) ≤ 1.8204 := by
      have hpow178 :
          ((1 + 2 * lam) ^ ((76 : ℝ) / 178) * (2 + lam) ^ ((51 : ℝ) / 178)) ^ (178 : ℕ) ≤
            (1.8204 : ℝ) ^ (178 : ℕ) := by
        rw [mul_pow, ← Real.rpow_natCast _ 178, ← Real.rpow_natCast _ 178,
          ← Real.rpow_mul h2p.le, ← Real.rpow_mul h1p.le]
        rw [show ((76 : ℝ) / 178) * (178 : ℕ) = (76 : ℕ) by norm_num,
          show ((51 : ℝ) / 178) * (178 : ℕ) = (51 : ℕ) by norm_num,
          Real.rpow_natCast, Real.rpow_natCast]
        have h2le : (1 + 2 * lam) ^ (76 : ℕ) ≤ (2.1547006 : ℝ) ^ (76 : ℕ) :=
          pow_le_pow_left₀ h2p.le (by linarith [lam_lt]) 76
        have h1le : (2 + lam) ^ (51 : ℕ) ≤ (2.5773503 : ℝ) ^ (51 : ℕ) :=
          pow_le_pow_left₀ h1p.le (by linarith [lam_lt]) 51
        have hmul : (1 + 2 * lam) ^ (76 : ℕ) * (2 + lam) ^ (51 : ℕ) ≤
            (2.1547006 : ℝ) ^ (76 : ℕ) * (2.5773503 : ℝ) ^ (51 : ℕ) :=
          mul_le_mul h2le h1le (pow_nonneg h1p.le _) (by positivity)
        have hnum : (2.1547006 : ℝ) ^ (76 : ℕ) * (2.5773503 : ℝ) ^ (51 : ℕ) ≤
            (1.8204 : ℝ) ^ (178 : ℕ) := by norm_num
        exact hmul.trans hnum
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 1.8204) (by norm_num : 178 ≠ 0)
      linarith
    rw [hsplit]
    exact hstep1.trans (pow_le_pow_left₀ (by positivity) hbase_le n)

end BinomialEntropy

/-! ### Bounded positive/negative literal CNFs and Theorem 2 (`sections/3positivesat.tex`) -/

section BoundedLiterals

variable {X : Type*}

/-- Every clause of `F` contains at most `k` positive literals. -/
@[expose] def HasBoundedPosLiterals (k : ℕ) (F : CNF X) : Prop :=
  ∀ c ∈ F, (c.filter fun l ↦ l.2).length ≤ k

/-- Every clause of `F` contains at most `k` negative literals. -/
@[expose] def HasBoundedNegLiterals (k : ℕ) (F : CNF X) : Prop :=
  ∀ c ∈ F, (c.filter fun l ↦ !l.2).length ≤ k

/-- A satisfying assignment `α` is *minimal* if no strictly smaller subset of `true` coordinates
satisfies `F`. -/
@[expose] def IsMinimalSat [Fintype X] [DecidableEq X] (F : CNF X) (α : X → Bool) : Prop :=
  IsMinimalTransversal F (finsetOfAssignment α)

instance instDecidableIsMinimalSat [Fintype X] [DecidableEq X] (F : CNF X) (α : X → Bool) :
    Decidable (IsMinimalSat F α) :=
  inferInstanceAs (Decidable (IsMinimalTransversal F (finsetOfAssignment α)))

theorem isMinimalSat_iff [Fintype X] [DecidableEq X] (F : CNF X) (α : X → Bool) :
    IsMinimalSat F α ↔ IsMinimalTransversal F (finsetOfAssignment α) := Iff.rfl

/-- A satisfying assignment `α` is *maximal* if its bitwise negation is a minimal satisfying
assignment of `flipCNF (fun _ ↦ true) F` (equivalently, `F.eval α = true` and setting any `false`
coordinate to `true` falsifies `F`). -/
@[expose] def IsMaximalSat [Fintype X] [DecidableEq X] (F : CNF X) (α : X → Bool) : Prop :=
  IsMinimalSat (flipCNF (fun _ ↦ true) F) (fun v ↦ !α v)

instance instDecidableIsMaximalSat [Fintype X] [DecidableEq X] (F : CNF X) (α : X → Bool) :
    Decidable (IsMaximalSat F α) :=
  inferInstanceAs (Decidable (IsMinimalSat (flipCNF (fun _ ↦ true) F) (fun v ↦ !α v)))

theorem hasBoundedPosLiterals_flipAll_of_neg {k : ℕ} {F : CNF X}
    (h : HasBoundedNegLiterals k F) :
    HasBoundedPosLiterals k (flipCNF (fun _ ↦ true) F) := by
  intro c' hc'
  rw [mem_flipCNF] at hc'
  obtain ⟨c, hcF, rfl⟩ := hc'
  rw [length_filter_pos_flipClause_true]
  exact h c hcF

/-- Replace every leaf `.leaf b` of `T` with `.leaf true` (`⊥`) without changing internal nodes,
edge labels, edge orderings, or expected leaves visited. -/
def toBotLeaf : LTree X → LTree X
  | .leaf _ => .leaf true
  | .node cs => .node (cs.attach.map fun ⟨p, _⟩ ↦ (p.1, toBotLeaf p.2))
termination_by T => sizeOf T
decreasing_by exact sizeOf_child_lt (by assumption)

theorem toBotLeaf_leaf (b : Bool) : toBotLeaf (X := X) (.leaf b) = .leaf true := by
  rw [toBotLeaf]

theorem toBotLeaf_node (cs : List (X × LTree X)) :
    toBotLeaf (.node cs) = .node (cs.map fun p ↦ (p.1, toBotLeaf p.2)) := by
  rw [toBotLeaf]
  congr 1
  simp [List.map_attach_eq_pmap]

/-- `EdgeOrdering T ≃ EdgeOrdering (toBotLeaf T)` preserving `leavesVisited`. -/
def edgeOrderingToBotLeaf : (T : LTree X) → EdgeOrdering T ≃ EdgeOrdering (toBotLeaf T)
  | .leaf b =>
    let eLeaf : EdgeOrdering (X := X) (.leaf b) ≃ EdgeOrdering (X := X) (.leaf true) :=
      { toFun := fun _ ↦ EdgeOrdering.leaf true
        invFun := fun _ ↦ EdgeOrdering.leaf b
        left_inv := fun π ↦ by cases π; rfl
        right_inv := fun π ↦ by cases π; rfl }
    eLeaf.trans (Equiv.cast (by rw [toBotLeaf_leaf]))
  | .node cs =>
    let cs' := cs.map fun p ↦ (p.1, toBotLeaf p.2)
    have hlen : cs'.length = cs.length := List.length_map _
    let eNode : EdgeOrdering (.node cs) ≃ EdgeOrdering (.node cs') :=
      (edgeOrderingNodeEquiv cs).trans
        ((Equiv.prodCongr (Equiv.permCongr (finCongr hlen.symm))
          (Equiv.piCongr (finCongr hlen.symm) fun i ↦ by
            have hget : (cs'.get ((finCongr hlen.symm) i)).2 = toBotLeaf (cs.get i).2 := by
              simp [cs']
            exact (edgeOrderingToBotLeaf (cs.get i).2).trans
              (Equiv.cast (by rw [hget])))).trans
          (edgeOrderingNodeEquiv cs').symm)
    eNode.trans (Equiv.cast (by rw [toBotLeaf_node]))
termination_by T => sizeOf T
decreasing_by exact sizeOf_child_lt (List.get_mem cs i)

private lemma leavesVisitedAux_toBotLeaf [DecidableEq X] (T : LTree X) (π : EdgeOrdering T)
    (forbidden : Finset X) :
    leavesVisitedAux (toBotLeaf T) (edgeOrderingToBotLeaf T π) forbidden =
      leavesVisitedAux T π forbidden := by
  induction T using LTree.ind generalizing forbidden with
  | hleaf b =>
    cases π
    have hcast : ∀ (T₁ T₂ : LTree X) (h : T₁ = T₂) (π₁ : EdgeOrdering T₁),
        leavesVisitedAux T₂ (Equiv.cast (congrArg EdgeOrdering h) π₁) forbidden =
          leavesVisitedAux T₁ π₁ forbidden := by
      intro T₁ T₂ h π₁; subst h; rfl
    rw [edgeOrderingToBotLeaf]
    dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk]
    rw [hcast (.leaf true) (toBotLeaf (.leaf b)) (@toBotLeaf_leaf X b).symm (.leaf true),
      leavesVisitedAux_leaf, leavesVisitedAux_leaf]
  | hnode cs ih =>
    cases π with
    | node σ subπ =>
      set cs' := cs.map fun p ↦ (p.1, toBotLeaf p.2)
      have hlen : cs'.length = cs.length := List.length_map _
      have hT : toBotLeaf (.node cs) = .node cs' := toBotLeaf_node cs
      -- Compare via `Equiv.cast`: transport `leavesVisitedAux` along `hT`.
      have hcast : ∀ (T₁ T₂ : LTree X) (h : T₁ = T₂) (π₁ : EdgeOrdering T₁) (forb : Finset X),
          leavesVisitedAux T₂ (Equiv.cast (congrArg EdgeOrdering h) π₁) forb =
            leavesVisitedAux T₁ π₁ forb := by
        intro T₁ T₂ h π₁ forb; subst h; rfl
      rw [edgeOrderingToBotLeaf]
      dsimp only [Equiv.trans_apply]
      rw [hcast (.node cs') (toBotLeaf (.node cs)) hT.symm _ forbidden]
      simp only [edgeOrderingNodeEquiv_apply, Equiv.prodCongr_apply, Prod.map_apply,
        edgeOrderingNodeEquiv_symm_apply]
      rw [leavesVisitedAux_node, leavesVisitedAux_node]
      refine Finset.sum_bij (fun i _ ↦ i.cast hlen) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ ↦ ⟨i.cast hlen.symm, Finset.mem_univ _, by ext; simp⟩) ?_
      intro i _
      have hlab_eq : (cs'.get i).1 = (cs.get (i.cast hlen)).1 := by simp [cs']
      have hleft_eq : leftLabels cs' (Equiv.permCongr (finCongr hlen.symm) σ) i =
          leftLabels cs σ (i.cast hlen) := by
        ext x
        simp only [mem_leftLabels, Equiv.permCongr_apply, finCongr_apply, finCongr_symm]
        constructor
        · rintro ⟨j, hjlt, rfl⟩
          refine ⟨j.cast hlen, ?_, by simp [cs']⟩
          simpa using hjlt
        · rintro ⟨j, hjlt, rfl⟩
          refine ⟨j.cast hlen.symm, ?_, by simp [cs']⟩
          simpa using hjlt
      rw [hlab_eq, hleft_eq]
      split_ifs with hf
      · rfl
      · have hget2 : (cs'.get i).2 = toBotLeaf (cs.get (i.cast hlen)).2 := by simp [cs']
        have heq_sub : leavesVisitedAux (cs'.get i).2
            (Equiv.cast (by rw [hget2])
              (edgeOrderingToBotLeaf (cs.get (i.cast hlen)).2 (subπ (i.cast hlen))))
            (forbidden ∪ leftLabels cs σ (i.cast hlen)) =
            leavesVisitedAux (toBotLeaf (cs.get (i.cast hlen)).2)
              (edgeOrderingToBotLeaf (cs.get (i.cast hlen)).2 (subπ (i.cast hlen)))
              (forbidden ∪ leftLabels cs σ (i.cast hlen)) :=
          hcast _ _ hget2.symm _ _
        have hstep := ih (cs.get (i.cast hlen)) (List.get_mem cs (i.cast hlen))
          (subπ (i.cast hlen)) (forbidden ∪ leftLabels cs σ (i.cast hlen))
        rw [← hstep, ← heq_sub]
        rfl

theorem expectedLeavesVisited_toBotLeaf [DecidableEq X] (T : LTree X) :
    expectedLeavesVisited (toBotLeaf T) = expectedLeavesVisited T := by
  rw [expectedLeavesVisited_eq, expectedLeavesVisited_eq]
  have hcard : Fintype.card (EdgeOrdering (toBotLeaf T)) = Fintype.card (EdgeOrdering T) :=
    Fintype.card_congr (edgeOrderingToBotLeaf T).symm
  rw [hcard]
  congr 1
  refine Finset.sum_equiv (edgeOrderingToBotLeaf T).symm (by simp) fun π' _ ↦ ?_
  rw [leavesVisited_eq, leavesVisited_eq]
  have h := leavesVisitedAux_toBotLeaf T ((edgeOrderingToBotLeaf T).symm π') ∅
  simp only [Equiv.apply_symm_apply] at h
  rw [h]

private lemma toBotLeaf_buildTransversalTreeAux_isKXTree [DecidableEq X] {k : ℕ} {F : CNF X}
    (hPos : HasBoundedPosLiterals k F) (d : ℕ) (shoot : List (List X)) (pathVars : Finset X) :
    IsKXTreeAux k
      (toBotLeaf (buildTransversalTreeAux F firstMonotoneSelector true d shoot pathVars))
      pathVars d := by
  induction d generalizing shoot pathVars with
  | zero =>
    rw [buildTransversalTreeAux_zero]
    split_ifs <;> simp [toBotLeaf_leaf, isKXTreeAux_leaf_true]
  | succ d ih =>
    rw [buildTransversalTreeAux_succ]
    by_cases hnil : [] ∈ simplifyCNF pathVars F
    · simp only [hnil, ↓reduceIte, toBotLeaf_leaf, isKXTreeAux_leaf_true]
    · simp only [hnil, ↓reduceIte]
      by_cases hstop : (true && F.eval (assignmentOfFinset pathVars)) = true
      · simp only [hstop, ↓reduceIte, toBotLeaf_leaf, isKXTreeAux_leaf_true]
      · simp only [hstop]
        cases hsel : firstMonotoneSelector shoot pathVars (simplifyCNF pathVars F) with
        | none => simp [toBotLeaf_leaf, isKXTreeAux_leaf_true]
        | some c =>
          dsimp only
          have hcF' : c ∈ simplifyCNF pathVars F := List.mem_of_find?_eq_some hsel
          have hpred := List.find?_some hsel
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
            List.all_eq_true] at hpred
          obtain ⟨hcne, hM⟩ := hpred
          set vars := (c.map Prod.fst).dedup
          have hvars_ne : vars ≠ [] := by
            intro hemp
            obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c hcne
            have hmem : l.1 ∈ vars := List.mem_dedup.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
            rw [hemp] at hmem
            exact List.not_mem_nil hmem
          have hnot_empty : vars.isEmpty = false := List.isEmpty_eq_false_iff.mpr hvars_ne
          change IsKXTreeAux k (toBotLeaf (if vars.isEmpty = true then _ else _)) pathVars (d + 1)
          simp only [hnot_empty, Bool.false_eq_true, ↓reduceIte, toBotLeaf_node, List.map_map,
            Function.comp_def]
          have hvars_len : vars.length ≤ k := by
            rw [mem_simplifyCNF] at hcF'
            obtain ⟨c₀, hc₀F, hsc⟩ := hcF'
            have hsub : c.Sublist (c₀.filter fun l ↦ l.2) :=
              simplifyClause_sublist_pos_of_monotone hsc hM
            calc
              vars.length ≤ (c.map Prod.fst).length :=
                List.Sublist.length_le (List.dedup_sublist _)
              _ = c.length := List.length_map _
              _ ≤ (c₀.filter fun l ↦ l.2).length := hsub.length_le
              _ ≤ k := hPos c₀ hc₀F
          have hvars_disj : ∀ a ∈ vars, a ∉ pathVars := by
            intro a ha
            have ha' : a ∈ c.map Prod.fst := List.mem_dedup.mp ha
            rw [List.mem_map] at ha'
            obtain ⟨l, hl, rfl⟩ := ha'
            rw [mem_simplifyCNF] at hcF'
            obtain ⟨_, _, hsc⟩ := hcF'
            exact simplifyClause_vars_disjoint hsc hl
          rw [isKXTreeAux_node]
          refine ⟨?_, ?_, ?_, Nat.zero_lt_succ d, ?_⟩
          · rw [List.length_map]; exact List.length_pos_of_ne_nil hvars_ne
          · rw [List.length_map]; exact hvars_len
          · rw [List.map_map]; simpa [Function.comp_def] using List.nodup_dedup (c.map Prod.fst)
          · intro p hp
            rw [List.mem_map] at hp
            obtain ⟨a, ha, rfl⟩ := hp
            exact ⟨hvars_disj a ha, ih (shoot ++ [vars]) (insert a pathVars)⟩

private lemma treeSearchAux_count_eq_one_of_minimal [DecidableEq X] {F : CNF X}
    (d : ℕ) (shoot : List (List X)) (pathVars forbidden : Finset X)
    (π : EdgeOrdering (buildTransversalTreeAux F firstMonotoneSelector true d shoot pathVars))
    {Y : Finset X} (hY : IsMinimalTransversal F Y)
    (hsub : pathVars ⊆ Y) (hcard : Y.card ≤ pathVars.card + d)
    (hdisj : Disjoint forbidden (Y \ pathVars)) :
    (treeSearchAux F (buildTransversalTreeAux F firstMonotoneSelector true d shoot pathVars)
      π forbidden pathVars).count Y = 1 := by
  induction d generalizing shoot pathVars forbidden with
  | zero =>
    have heq : pathVars = Y := Finset.eq_of_subset_of_card_le hsub (by omega)
    subst heq
    have hnonil : [] ∉ simplifyCNF pathVars F := fun hnil ↦
      not_isTransversal_of_nil_mem_simplifyCNF (Finset.Subset.refl pathVars) hnil hY.1
    have hT : buildTransversalTreeAux F firstMonotoneSelector true 0 shoot pathVars =
        .leaf false := by
      rw [buildTransversalTreeAux_zero]; simp [hnonil]
    have hcast : ∀ (T₁ T₂ : LTree X) (h : T₁ = T₂) (π₁ : EdgeOrdering T₁),
        treeSearchAux F T₁ π₁ forbidden pathVars =
          treeSearchAux F T₂ (Equiv.cast (congrArg EdgeOrdering h) π₁) forbidden pathVars := by
      intro T₁ T₂ h π₁; subst h; rfl
    rw [hcast _ _ hT π]
    generalize Equiv.cast (congrArg EdgeOrdering hT) π = π'
    cases π'
    rw [treeSearchAux_leaf_false]
    have hTr : F.eval (assignmentOfFinset pathVars) = true := hY.1
    simp [hTr]
  | succ d ih =>
    have hnonil : [] ∉ simplifyCNF pathVars F := fun hnil ↦
      not_isTransversal_of_nil_mem_simplifyCNF hsub hnil hY.1
    by_cases hTrPV : IsTransversal F pathVars
    · have heq : pathVars = Y := by
        by_contra hne
        exact (isMinimalTransversal_iff F Y).mp hY |>.2 pathVars
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) hTrPV
      subst heq
      have hT : buildTransversalTreeAux F firstMonotoneSelector true (d + 1) shoot pathVars =
          .leaf false := by
        rw [buildTransversalTreeAux_succ]
        have htr : F.eval (assignmentOfFinset pathVars) = true := hTrPV
        simp [hnonil, htr]
      have hcast : ∀ (T₁ T₂ : LTree X) (h : T₁ = T₂) (π₁ : EdgeOrdering T₁),
          treeSearchAux F T₁ π₁ forbidden pathVars =
            treeSearchAux F T₂ (Equiv.cast (congrArg EdgeOrdering h) π₁) forbidden pathVars := by
        intro T₁ T₂ h π₁; subst h; rfl
      rw [hcast _ _ hT π]
      generalize Equiv.cast (congrArg EdgeOrdering hT) π = π'
      cases π'
      rw [treeSearchAux_leaf_false]
      have htr : F.eval (assignmentOfFinset pathVars) = true := hTrPV
      simp [htr]
    · have hex := exists_monotone_clause_of_not_transversal hTrPV hnonil
      obtain ⟨c, hsel_eq, hcF', hcne, hM⟩ :=
        validSelector_firstMonotone F shoot pathVars hnonil hex
      set vars := (c.map Prod.fst).dedup
      have hvars_ne : vars ≠ [] := by
        intro hemp
        obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c hcne
        have hmem : l.1 ∈ vars := List.mem_dedup.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
        rw [hemp] at hmem
        exact List.not_mem_nil hmem
      have hnot_empty : vars.isEmpty = false := List.isEmpty_eq_false_iff.mpr hvars_ne
      set cs := vars.map fun a ↦
        (a, buildTransversalTreeAux F firstMonotoneSelector true d (shoot ++ [vars])
          (insert a pathVars))
      have hTnode : buildTransversalTreeAux F firstMonotoneSelector true (d + 1) shoot pathVars =
          .node cs := by
        conv_lhs => rw [buildTransversalTreeAux_succ]
        have htr : F.eval (assignmentOfFinset pathVars) = false :=
          Bool.eq_false_iff.mpr hTrPV
        simp only [hnonil, htr, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hsel_eq]
        change (if vars.isEmpty = true then _ else _) = _
        simp only [hnot_empty, Bool.false_eq_true, ↓reduceIte]
        rfl
      have hcast : ∀ (T₁ T₂ : LTree X) (h : T₁ = T₂) (π₁ : EdgeOrdering T₁),
          treeSearchAux F T₁ π₁ forbidden pathVars =
            treeSearchAux F T₂ (Equiv.cast (congrArg EdgeOrdering h) π₁) forbidden pathVars := by
        intro T₁ T₂ h π₁; subst h; rfl
      rw [hcast _ _ hTnode π]
      generalize Equiv.cast (congrArg EdgeOrdering hTnode) π = π'
      cases π' with
      | node σ subπ =>
        have hcs_map : cs.map Prod.fst = vars := by simp [cs, List.map_map, Function.comp_def]
        have hnd : (cs.map Prod.fst).Nodup := hcs_map ▸ List.nodup_dedup _
        have hvars_disj : ∀ a ∈ vars, a ∉ pathVars := by
          intro a ha
          have ha' : a ∈ c.map Prod.fst := List.mem_dedup.mp ha
          rw [List.mem_map] at ha'
          obtain ⟨l, hl, rfl⟩ := ha'
          rw [mem_simplifyCNF] at hcF'
          obtain ⟨_, _, hsc⟩ := hcF'
          exact simplifyClause_vars_disjoint hsc hl
        -- `Y` satisfies `simplifyCNF pathVars F`, hence hits `c` at some `a ∈ vars`.
        have hY_hits : ∃ i : Fin cs.length, (cs.get i).1 ∈ Y := by
          have hsimpY := eval_simplifyCNF_of_subset (F := F) hsub
          have hYtr : (simplifyCNF pathVars F).eval (assignmentOfFinset Y) = true :=
            hsimpY.trans hY.1
          have hcsat := (CNF.eval_eq_true_iff _ _).mp hYtr c hcF'
          rw [Clause.eval_eq_true_iff] at hcsat
          obtain ⟨l, hl, hval⟩ := hcsat
          have hpol : l.2 = true := hM l hl
          have hlY : l.1 ∈ Y := by
            simp only [hpol, assignmentOfFinset_apply, decide_eq_true_eq] at hval
            exact hval
          have hl_vars : l.1 ∈ vars := List.mem_dedup.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
          rw [← hcs_map] at hl_vars
          rw [List.mem_map] at hl_vars
          obtain ⟨p, hpcs, hp1⟩ := hl_vars
          obtain ⟨i, hi⟩ := List.get_of_mem hpcs
          exact ⟨i, by rw [hi, hp1]; exact hlY⟩
        let S_hit : Finset (Fin cs.length) := Finset.univ.filter fun i ↦ (cs.get i).1 ∈ Y
        have hne : S_hit.Nonempty := by
          obtain ⟨i, hi⟩ := hY_hits
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image S_hit σ hne
        have hi₀_inY : (cs.get i₀).1 ∈ Y := (Finset.mem_filter.mp hi₀_mem).2
        have hi₀_vars : (cs.get i₀).1 ∈ vars := by
          rw [← hcs_map]; exact List.mem_map.mpr ⟨cs.get i₀, List.get_mem cs i₀, rfl⟩
        have hi₀_notPV : (cs.get i₀).1 ∉ pathVars := hvars_disj _ hi₀_vars
        have hi₀_notForb : (cs.get i₀).1 ∉ forbidden :=
          Finset.disjoint_right.mp hdisj (Finset.mem_sdiff.mpr ⟨hi₀_inY, hi₀_notPV⟩)
        rw [treeSearchAux_node, List.count_flatMap, List.map_map]
        have hsum_eq : (((List.finRange cs.length).map
            ((List.count Y ∘ fun i ↦
              if (cs.get i).1 ∈ forbidden then []
              else treeSearchAux F (cs.get i).2 (subπ i) (forbidden ∪ leftLabels cs σ i)
                (insert (cs.get i).1 pathVars)) ∘ fun r ↦ σ.symm r)).sum) =
            ∑ i : Fin cs.length,
              (if (cs.get i).1 ∈ forbidden then []
                else treeSearchAux F (cs.get i).2 (subπ i) (forbidden ∪ leftLabels cs σ i)
                  (insert (cs.get i).1 pathVars)).count Y := by
          have hfin : ∀ g : Fin cs.length → ℕ,
              ((List.finRange cs.length).map g).sum = ∑ r : Fin cs.length, g r := fun g ↦ by
            rw [← Fin.sum_univ_def]
          rw [hfin]
          exact Equiv.sum_comp σ.symm (fun i ↦
            (if (cs.get i).1 ∈ forbidden then []
              else treeSearchAux F (cs.get i).2 (subπ i) (forbidden ∪ leftLabels cs σ i)
                (insert (cs.get i).1 pathVars)).count Y)
        rw [hsum_eq, Finset.sum_eq_single i₀]
        · simp only [hi₀_notForb, ↓reduceIte]
          have hsub' : insert (cs.get i₀).1 pathVars ⊆ Y := Finset.insert_subset hi₀_inY hsub
          have hcard' : Y.card ≤ (insert (cs.get i₀).1 pathVars).card + d := by
            rw [Finset.card_insert_of_notMem hi₀_notPV]; omega
          have hdisj' : Disjoint (forbidden ∪ leftLabels cs σ i₀)
              (Y \ insert (cs.get i₀).1 pathVars) := by
            rw [Finset.disjoint_union_left]
            refine ⟨hdisj.mono_right (Finset.sdiff_subset_sdiff (Finset.Subset.refl Y)
              (Finset.subset_insert _ _)), ?_⟩
            rw [Finset.disjoint_left]
            intro x hxL hxY
            rw [mem_leftLabels] at hxL
            obtain ⟨j, hjlt, rfl⟩ := hxL
            have hjY : (cs.get j).1 ∈ Y := (Finset.mem_sdiff.mp hxY).1
            have hj_mem : j ∈ S_hit := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjY⟩
            have hle := hi₀_min j hj_mem
            exact not_lt_of_ge hle hjlt
          have hget_eq : (cs.get i₀).2 = buildTransversalTreeAux F firstMonotoneSelector true d
              (shoot ++ [vars]) (insert (cs.get i₀).1 pathVars) := by
            simp [cs]
          have hcast2 : ∀ (T₁ T₂ : LTree X) (h : T₁ = T₂) (π₁ : EdgeOrdering T₁),
              treeSearchAux F T₁ π₁ (forbidden ∪ leftLabels cs σ i₀)
                (insert (cs.get i₀).1 pathVars) =
              treeSearchAux F T₂ (Equiv.cast (congrArg EdgeOrdering h) π₁)
                (forbidden ∪ leftLabels cs σ i₀) (insert (cs.get i₀).1 pathVars) := by
            intro T₁ T₂ h π₁; subst h; rfl
          rw [hcast2 _ _ hget_eq (subπ i₀)]
          exact ih (shoot ++ [vars]) (insert (cs.get i₀).1 pathVars)
            (forbidden ∪ leftLabels cs σ i₀) _ hsub' hcard' hdisj'
        · intro i _ hne_i
          split_ifs with hf
          · simp
          · rw [List.count_eq_zero]
            intro hmem
            obtain ⟨hsub_i, hdisj_i, _⟩ := mem_treeSearchAux_subset hmem
            by_cases hiY : (cs.get i).1 ∈ Y
            · have hi_mem : i ∈ S_hit := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiY⟩
              have hle : σ i₀ ≤ σ i := hi₀_min i hi_mem
              have hlt : σ i₀ < σ i := lt_of_le_of_ne hle (fun h ↦ hne_i (σ.injective h).symm)
              have hleft : (cs.get i₀).1 ∈ leftLabels cs σ i :=
                Finset.mem_image.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hlt⟩, rfl⟩
              have hneq_lab : (cs.get i₀).1 ≠ (cs.get i).1 := by
                intro heq
                have hlen : (cs.map Prod.fst).length = cs.length := List.length_map _
                have ha' : (cs.map Prod.fst)[i₀.val]'(by omega) = (cs.get i₀).1 := by simp
                have hb' : (cs.map Prod.fst)[i.val]'(by omega) = (cs.get i).1 := by simp
                have heq' : (cs.map Prod.fst)[i₀.val]'(by omega) =
                    (cs.map Prod.fst)[i.val]'(by omega) := by rw [ha', hb', heq]
                exact hne_i (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq')).symm
              exact Finset.disjoint_left.mp hdisj_i (Finset.mem_union_right _ hleft)
                (Finset.mem_sdiff.mpr ⟨hi₀_inY, by
                  rw [Finset.mem_insert]
                  rintro (h1 | h2)
                  · exact hneq_lab h1
                  · exact hi₀_notPV h2⟩)
            · exact hiY (hsub_i (Finset.mem_insert_self _ _))
        · intro h; exact (h (Finset.mem_univ i₀)).elim

/-- Truncated transversal tree of depth `boundedPosCutoff n` for CNFs with at most 3 positive
literals per clause (`sections/3positivesat.tex:14-27`). -/
def boundedPosTree {n : ℕ} (F : CNF (Fin n)) : LTree (Fin n) :=
  buildTransversalTreeAux F firstMonotoneSelector true (boundedPosCutoff n) [] ∅

/-- Combined enumeration algorithm for CNFs with at most 3 positive literals per clause:
run `treeSearch` on `boundedPosTree F` for minimal solutions of weight `≤ d(n)` and exhaustively
check all assignments of weight `> d(n)`. -/
noncomputable def boundedPosEnum {n : ℕ} (F : CNF (Fin n))
    (π : EdgeOrdering (boundedPosTree F)) : List (BitString n) :=
  let low : List (Finset (Fin n)) :=
    ((treeSearch F (boundedPosTree F) π).filter fun S ↦
      decide (IsMinimalTransversal F S)).dedup
  let high : List (Finset (Fin n)) :=
    ((Finset.univ : Finset (Finset (Fin n))).filter fun S ↦
      boundedPosCutoff n < S.card ∧ IsMinimalTransversal F S).toList
  (low ++ high).map assignmentOfFinset

/-- **Theorem 2, positive-bounded half (`thm:enum3negate`, `sections/introduction.tex:271-274`,
`sections/3positivesat.tex:11-29`)**:
For every arbitrary-width CNF `F` on `Fin n` with at most 3 positive literals per clause:
1. For every edge ordering `π`, `boundedPosEnum F π` outputs every minimal satisfying assignment
   of `F` (`IsMinimalSat F α`) with no duplicates.
2. The expected leaves visited by `boundedPosTree F` plus the number of exhaustively checked
   assignments of weight `> d(n)` is at most `2 * 1.8204 ^ n`.
3. In particular, the total number of minimal satisfying assignments of `F` is at most
   `2 * 1.8204 ^ n`. -/
theorem thm_enum3negate_pos {n : ℕ} {F : CNF (Fin n)} (hPos : HasBoundedPosLiterals 3 F) :
    (∀ π : EdgeOrdering (boundedPosTree F),
      (boundedPosEnum F π).Nodup ∧
      ∀ α : BitString n, α ∈ boundedPosEnum F π ↔ IsMinimalSat F α) ∧
    expectedLeavesVisited (boundedPosTree F) +
      (#{S : Finset (Fin n) | boundedPosCutoff n < S.card} : ℝ) ≤ 2 * (1.8204 : ℝ) ^ n ∧
    (#{α : BitString n | IsMinimalSat F α} : ℝ) ≤ 2 * (1.8204 : ℝ) ^ n := by
  have hTreeBound : expectedLeavesVisited (boundedPosTree F) ≤ (1.8204 : ℝ) ^ n := by
    rw [← expectedLeavesVisited_toBotLeaf, expectedLeavesVisited_eq_treeSurvivalVal]
    have hKX : IsKXTree 3 (boundedPosCutoff n) (toBotLeaf (boundedPosTree F)) :=
      toBotLeaf_buildTransversalTreeAux_isKXTree hPos (boundedPosCutoff n) [] ∅
    have h1 := treeSurvivalVal_le_singleMarkedSurvivalVal (toBotLeaf (boundedPosTree F)) hKX
    rw [singleMarkedSurvivalVal_eq_singleMarkedValFrom] at h1
    have h2 : singleMarkedValFrom (toBotLeaf (boundedPosTree F)) ∅ ≤
        FMin ((3 * boundedPosCutoff n - n : ℕ) : ℤ) ((boundedPosCutoff n : ℕ) : ℤ) := by
      refine singleMarkedValFrom_le_FMin hKX fun p hp ↦ ?_
      have hbound := shootEdgeCount_le_shootWeight_add hKX (ValidPath.of_isLeafPath hp)
      rw [Fintype.card_fin] at hbound
      rw [shootWeight_eq] at hbound
      simp only [Finset.toList_empty]
      omega
    exact h1.trans (h2.trans (fmin_bounded_pos_le n))
  have hExhCard : (#{S : Finset (Fin n) | boundedPosCutoff n < S.card} : ℝ) ≤ (1.8204 : ℝ) ^ n := by
    have hcard_eq : #{S : Finset (Fin n) | boundedPosCutoff n < S.card} =
        ∑ i ∈ Finset.Icc (boundedPosCutoff n + 1) n, n.choose i := by
      have hpart : (Finset.univ.filter fun S : Finset (Fin n) ↦ boundedPosCutoff n < S.card) =
          (Finset.Icc (boundedPosCutoff n + 1) n).biUnion fun i ↦
            (Finset.univ : Finset (Fin n)).powersetCard i := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · intro hlt
          exact ⟨S.card, ⟨by omega, by simpa [Fintype.card_fin] using Finset.card_le_univ S⟩, rfl⟩
        · rintro ⟨i, ⟨hlo, _⟩, hcard⟩; omega
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro S hSi hSj
        have h1 := (Finset.mem_powersetCard.mp hSi).2
        have h2 := (Finset.mem_powersetCard.mp hSj).2
        exact hij (h1.symm.trans h2)
    rw [hcard_eq, Nat.cast_sum]
    exact sum_choose_upper_tail_le n
  have hAlg : ∀ π : EdgeOrdering (boundedPosTree F),
      (boundedPosEnum F π).Nodup ∧
      ∀ α : BitString n, α ∈ boundedPosEnum F π ↔ IsMinimalSat F α := by
    intro π
    set low := ((treeSearch F (boundedPosTree F) π).filter fun S ↦
      decide (IsMinimalTransversal F S)).dedup
    set high := ((Finset.univ : Finset (Finset (Fin n))).filter fun S ↦
      boundedPosCutoff n < S.card ∧ IsMinimalTransversal F S).toList
    have hlow_card : ∀ S ∈ low, S.card ≤ boundedPosCutoff n := by
      intro S hS
      have hS' := List.mem_dedup.mp hS
      have hS_ts := (List.mem_filter.mp hS').1
      have hcard_aux : ∀ (d : ℕ) (shoot : List (List (Fin n))) (pv forb : Finset (Fin n))
          (π' : EdgeOrdering (buildTransversalTreeAux F firstMonotoneSelector true d shoot pv)),
          S ∈ treeSearchAux F (buildTransversalTreeAux F firstMonotoneSelector true d shoot pv)
            π' forb pv → S.card ≤ pv.card + d := by
        intro d
        induction d with
        | zero =>
          intro shoot pv forb π' hmem
          have hT : ∀ b, buildTransversalTreeAux F firstMonotoneSelector true 0 shoot pv = .leaf b →
              S.card ≤ pv.card := by
            intro b hEq
            have hcast : ∀ (T₁ T₂ : LTree (Fin n)) (h : T₁ = T₂) (π₁ : EdgeOrdering T₁),
                treeSearchAux F T₁ π₁ forb pv =
                  treeSearchAux F T₂ (Equiv.cast (congrArg EdgeOrdering h) π₁) forb pv := by
              intro T₁ T₂ h π₁; subst h; rfl
            rw [hcast _ _ hEq π'] at hmem
            generalize Equiv.cast (congrArg EdgeOrdering hEq) π' = π'' at hmem
            cases π''
            cases b with
            | true => simp [treeSearchAux_leaf_true] at hmem
            | false =>
              rw [treeSearchAux_leaf_false] at hmem
              split_ifs at hmem
              · simp only [List.mem_singleton] at hmem; subst hmem; exact le_rfl
              · simp at hmem
          by_cases hnil : [] ∈ simplifyCNF pv F
          · exact hT true (by rw [buildTransversalTreeAux_zero]; simp [hnil])
          · exact hT false (by rw [buildTransversalTreeAux_zero]; simp [hnil])
        | succ d ih =>
          intro shoot pv forb π' hmem
          have hcast : ∀ (T₁ T₂ : LTree (Fin n)) (h : T₁ = T₂) (π₁ : EdgeOrdering T₁),
              treeSearchAux F T₁ π₁ forb pv =
                treeSearchAux F T₂ (Equiv.cast (congrArg EdgeOrdering h) π₁) forb pv := by
            intro T₁ T₂ h π₁; subst h; rfl
          have hLeaf : ∀ b, buildTransversalTreeAux F firstMonotoneSelector true (d + 1) shoot pv =
              .leaf b → S.card ≤ pv.card + (d + 1) := by
            intro b hEq
            rw [hcast _ _ hEq π'] at hmem
            generalize Equiv.cast (congrArg EdgeOrdering hEq) π' = π'' at hmem
            cases π''
            cases b with
            | true => simp [treeSearchAux_leaf_true] at hmem
            | false =>
              rw [treeSearchAux_leaf_false] at hmem
              split_ifs at hmem
              · simp only [List.mem_singleton] at hmem; subst hmem; omega
              · simp at hmem
          by_cases hnil : [] ∈ simplifyCNF pv F
          · exact hLeaf true (by rw [buildTransversalTreeAux_succ]; simp [hnil])
          · by_cases hstop : (true && F.eval (assignmentOfFinset pv)) = true
            · exact hLeaf false (by rw [buildTransversalTreeAux_succ]; simp [hnil, hstop])
            · cases hsel : firstMonotoneSelector shoot pv (simplifyCNF pv F) with
              | none =>
                exact hLeaf false (by rw [buildTransversalTreeAux_succ]; simp [hnil, hstop, hsel])
              | some c =>
                set vars := (c.map Prod.fst).dedup
                by_cases hemp : vars.isEmpty = true
                · exact hLeaf true (by
                    rw [buildTransversalTreeAux_succ]; simp [hnil, hstop, hsel, vars, hemp])
                · set cs := vars.map fun a ↦
                    (a, buildTransversalTreeAux F firstMonotoneSelector true d
                      (shoot ++ [vars]) (insert a pv))
                  have hTnode : buildTransversalTreeAux F firstMonotoneSelector true (d + 1)
                      shoot pv = .node cs := by
                    conv_lhs => rw [buildTransversalTreeAux_succ]
                    simp only [hnil, hstop, ↓reduceIte, hsel]
                    change (if vars.isEmpty = true then _ else _) = _
                    simp only [hemp]; rfl
                  rw [hcast _ _ hTnode π'] at hmem
                  generalize Equiv.cast (congrArg EdgeOrdering hTnode) π' = π'' at hmem
                  cases π'' with
                  | node σ subπ =>
                    rw [treeSearchAux_node, List.mem_flatMap] at hmem
                    obtain ⟨i, _, hmi⟩ := hmem
                    split_ifs at hmi
                    · simp at hmi
                    · have hget2 : (cs.get i).2 = buildTransversalTreeAux F firstMonotoneSelector
                          true d (shoot ++ [vars]) (insert (cs.get i).1 pv) := by simp [cs]
                      have hcast2 : ∀ (T₁ T₂ : LTree (Fin n)) (h : T₁ = T₂) (π₁ : EdgeOrdering T₁),
                          treeSearchAux F T₁ π₁ (forb ∪ leftLabels cs σ i)
                              (insert (cs.get i).1 pv) =
                            treeSearchAux F T₂ (Equiv.cast (congrArg EdgeOrdering h) π₁)
                              (forb ∪ leftLabels cs σ i) (insert (cs.get i).1 pv) := by
                        intro T₁ T₂ h π₁; subst h; rfl
                      rw [hcast2 _ _ hget2 (subπ i)] at hmi
                      have hrec := ih (shoot ++ [vars]) (insert (cs.get i).1 pv) _ _ hmi
                      have hci : (insert (cs.get i).1 pv).card ≤ pv.card + 1 :=
                        Finset.card_insert_le _ _
                      omega
      have h := hcard_aux (boundedPosCutoff n) [] ∅ ∅ π
        (by rw [treeSearch_eq] at hS_ts; exact hS_ts)
      simpa using h
    have hdisj_lh : ∀ S ∈ low, S ∉ high := by
      intro S hSlow hShigh
      have hle := hlow_card S hSlow
      have hgt := (Finset.mem_filter.mp (Finset.mem_toList.mp hShigh)).2.1
      omega
    have hnd_lh : (low ++ high).Nodup :=
      List.nodup_append.mpr ⟨List.nodup_dedup _, Finset.nodup_toList _,
        fun S hS₁ T hT₂ heq ↦ hdisj_lh S hS₁ (heq ▸ hT₂)⟩
    have hinj : Function.Injective (assignmentOfFinset (V := Fin n)) := by
      intro S₁ S₂ h
      have := congrArg finsetOfAssignment h
      simpa [finsetOfAssignment_assignmentOfFinset] using this
    unfold boundedPosEnum
    refine ⟨by simpa [low, high] using hnd_lh.map hinj, fun α ↦ ?_⟩
    change α ∈ (low ++ high).map assignmentOfFinset ↔ IsMinimalSat F α
    rw [List.mem_map]
    constructor
    · rintro ⟨S, hS, rfl⟩
      rw [IsMinimalSat, finsetOfAssignment_assignmentOfFinset]
      rcases List.mem_append.mp hS with hSl | hSh
      · exact of_decide_eq_true (List.mem_filter.mp (List.mem_dedup.mp hSl)).2
      · exact (Finset.mem_filter.mp (Finset.mem_toList.mp hSh)).2.2
    · intro hMin
      refine ⟨finsetOfAssignment α, ?_, assignmentOfFinset_finsetOfAssignment α⟩
      rw [List.mem_append]
      by_cases hle : (finsetOfAssignment α).card ≤ boundedPosCutoff n
      · left
        rw [List.mem_dedup, List.mem_filter]
        refine ⟨?_, decide_eq_true hMin⟩
        have hcnt : (treeSearch F (boundedPosTree F) π).count (finsetOfAssignment α) = 1 :=
          treeSearchAux_count_eq_one_of_minimal (F := F) (boundedPosCutoff n)
            [] ∅ ∅ π hMin (Finset.empty_subset _) (by simpa using hle)
            (Finset.disjoint_empty_left _)
        exact List.count_pos_iff.mp (by rw [hcnt]; omega)
      · right
        rw [Finset.mem_toList, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by omega, hMin⟩
  have hTotalCard : (#{α : BitString n | IsMinimalSat F α} : ℝ) ≤ 2 * (1.8204 : ℝ) ^ n := by
    have hlow_bound :
        (#{S : Finset (Fin n) | S.card ≤ boundedPosCutoff n ∧ IsMinimalTransversal F S} : ℝ) ≤
          expectedLeavesVisited (boundedPosTree F) := by
      rw [expectedLeavesVisited_eq]
      have hpos : (0 : ℝ) < (Fintype.card (EdgeOrdering (boundedPosTree F)) : ℝ) := by
        exact_mod_cast card_edgeOrdering_pos (boundedPosTree F)
      rw [le_div_iff₀ hpos]
      calc
        (#{S : Finset (Fin n) | S.card ≤ boundedPosCutoff n ∧ IsMinimalTransversal F S} : ℝ) *
            (Fintype.card (EdgeOrdering (boundedPosTree F)) : ℝ)
          = ∑ _π : EdgeOrdering (boundedPosTree F),
              (#{S : Finset (Fin n) | S.card ≤ boundedPosCutoff n ∧
                IsMinimalTransversal F S} : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ π : EdgeOrdering (boundedPosTree F), (leavesVisited (boundedPosTree F) π : ℝ) := by
              refine Finset.sum_le_sum fun π _ ↦ ?_
              have hsub_fin : (Finset.univ.filter fun S : Finset (Fin n) ↦
                  S.card ≤ boundedPosCutoff n ∧ IsMinimalTransversal F S) ⊆
                  (treeSearch F (boundedPosTree F) π).toFinset := by
                intro S hS
                rw [List.mem_toFinset]
                obtain ⟨hcle, hMin⟩ := (Finset.mem_filter.mp hS).2
                have hcnt : (treeSearch F (boundedPosTree F) π).count S = 1 :=
                  treeSearchAux_count_eq_one_of_minimal (F := F) (boundedPosCutoff n)
                    [] ∅ ∅ π hMin (Finset.empty_subset _) (by simpa using hcle)
                    (Finset.disjoint_empty_left _)
                exact List.count_pos_iff.mp (by rw [hcnt]; omega)
              have hnat : #{S : Finset (Fin n) | S.card ≤ boundedPosCutoff n ∧
                  IsMinimalTransversal F S} ≤ leavesVisited (boundedPosTree F) π :=
                ((Finset.card_le_card hsub_fin).trans (List.toFinset_card_le _)).trans
                  (length_treeSearchAux_le_leavesVisitedAux F (boundedPosTree F) π ∅ ∅)
              exact_mod_cast hnat
    have hbij : #{α : BitString n | IsMinimalSat F α} =
        #{S : Finset (Fin n) | IsMinimalTransversal F S} := by
      refine Finset.card_nbij' finsetOfAssignment assignmentOfFinset ?_ ?_ ?_ ?_
      · intro α hα; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
        exact hα
      · intro S hS; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        simpa [IsMinimalSat, finsetOfAssignment_assignmentOfFinset] using hS
      · intro α _; exact assignmentOfFinset_finsetOfAssignment α
      · intro S _; exact finsetOfAssignment_assignmentOfFinset S
    have hsplit : #{S : Finset (Fin n) | IsMinimalTransversal F S} ≤
        #{S : Finset (Fin n) | S.card ≤ boundedPosCutoff n ∧ IsMinimalTransversal F S} +
        #{S : Finset (Fin n) | boundedPosCutoff n < S.card} := by
      have hss : (Finset.univ.filter fun S : Finset (Fin n) ↦ IsMinimalTransversal F S) ⊆
          (Finset.univ.filter fun S : Finset (Fin n) ↦
            S.card ≤ boundedPosCutoff n ∧ IsMinimalTransversal F S) ∪
          (Finset.univ.filter fun S : Finset (Fin n) ↦ boundedPosCutoff n < S.card) := by
        intro S hS
        have hM := (Finset.mem_filter.mp hS).2
        by_cases hle : S.card ≤ boundedPosCutoff n
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, hM⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      exact (Finset.card_le_card hss).trans (Finset.card_union_le _ _)
    rw [hbij]
    have hsplit_r : (#{S : Finset (Fin n) | IsMinimalTransversal F S} : ℝ) ≤
        (#{S : Finset (Fin n) | S.card ≤ boundedPosCutoff n ∧ IsMinimalTransversal F S} : ℝ) +
        (#{S : Finset (Fin n) | boundedPosCutoff n < S.card} : ℝ) := by
      exact_mod_cast hsplit
    linarith
  exact ⟨hAlg, by linarith, hTotalCard⟩

/-- **Theorem 2, sharp repair for bounded negative literals (`sections/3positivesat.tex:11-29`)**:
For every arbitrary-width CNF `F` on `Fin n` with at most 3 negative literals per clause,
negating all literals reduces to `HasBoundedPosLiterals 3 (flipCNF (fun _ ↦ true) F)`, yielding
an algorithm that enumerates all **maximal** satisfying assignments of `F` (and decides
satisfiability) within `≤ 2 * 1.8204 ^ n` expected leaves plus exhaustive checks. -/
theorem thm_enum3negate_neg_repaired {n : ℕ} {F : CNF (Fin n)} (hNeg : HasBoundedNegLiterals 3 F) :
    let F' := flipCNF (fun _ ↦ true) F
    (∀ π : EdgeOrdering (boundedPosTree F'),
      let out := (boundedPosEnum F' π).map fun β v ↦ !β v
      out.Nodup ∧
      (∀ α : BitString n, α ∈ out ↔ IsMaximalSat F α) ∧
      (out ≠ [] ↔ F.Satisfiable)) ∧
    expectedLeavesVisited (boundedPosTree F') +
      (#{S : Finset (Fin n) | boundedPosCutoff n < S.card} : ℝ) ≤ 2 * (1.8204 : ℝ) ^ n ∧
    (#{α : BitString n | IsMaximalSat F α} : ℝ) ≤ 2 * (1.8204 : ℝ) ^ n := by
  set F' := flipCNF (fun _ ↦ true) F
  have hPos' : HasBoundedPosLiterals 3 F' := hasBoundedPosLiterals_flipAll_of_neg hNeg
  obtain ⟨hAlg', hWork', hCard'⟩ := thm_enum3negate_pos hPos'
  have hinj_not : Function.Injective (fun (β : BitString n) (v : Fin n) ↦ !β v) := by
    intro β₁ β₂ h
    funext v
    have hv := congrFun h v
    cases h1 : β₁ v <;> cases h2 : β₂ v <;> simp [h1, h2] at hv ⊢
  refine ⟨fun π ↦ ?_, hWork', ?_⟩
  · obtain ⟨hnd', hmem'⟩ := hAlg' π
    have hiff : ∀ α : BitString n,
        α ∈ ((boundedPosEnum F' π).map fun β v ↦ !β v) ↔ IsMaximalSat F α := by
      intro α
      rw [List.mem_map]
      constructor
      · rintro ⟨β, hβ, rfl⟩
        have hM := (hmem' β).mp hβ
        unfold IsMaximalSat
        have hnot : (fun v ↦ !(!β v)) = β := by funext v; simp
        rwa [hnot]
      · intro hMax
        exact ⟨fun v ↦ !α v, (hmem' _).mpr hMax, by funext v; simp⟩
    refine ⟨hnd'.map hinj_not, hiff, ?_⟩
    constructor
    · intro hne
      obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil _ hne
      have hMax : IsMaximalSat F α := (hiff α).mp hα
      have hTr' : F'.eval (fun v ↦ !α v) = true := by
        have h := hMax.1
        rwa [isTransversal_iff_eval, assignmentOfFinset_finsetOfAssignment] at h
      have hsat : F.eval α = true := by
        have hx := eval_flipCNF (fun _ ↦ true) (fun v ↦ !α v) F
        rw [xorAssign_not_true] at hx
        exact hx.symm.trans hTr'
      exact ⟨α, hsat⟩
    · rintro ⟨α, hα⟩
      have hSat' : F'.Satisfiable := ⟨fun v ↦ !α v, by
        rw [eval_flipCNF, xorAssign_not_true]
        exact hα⟩
      obtain ⟨S, hS, hScard⟩ := exists_transversal_card_eq_transversalNumber hSat'
      have hMinS : IsMinimalTransversal F' S :=
        isMinimalTransversal_of_mem_minTransversals (mem_minTransversals.mpr ⟨hS, hScard⟩)
      have hMax_a : IsMaximalSat F (fun v ↦ !(assignmentOfFinset S v)) := by
        unfold IsMaximalSat IsMinimalSat
        have hnot : (fun v ↦ !(!(assignmentOfFinset S v))) = assignmentOfFinset S := by
          funext v; simp
        rwa [hnot, finsetOfAssignment_assignmentOfFinset]
      exact List.ne_nil_of_mem ((hiff _).mpr hMax_a)
  · have hbij : #{α : BitString n | IsMaximalSat F α} = #{β : BitString n | IsMinimalSat F' β} := by
      refine Finset.card_nbij' (fun α v ↦ !α v) (fun β v ↦ !β v) ?_ ?_ ?_ ?_
      · intro α hα
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
        exact hα
      · intro β hβ
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
        unfold IsMaximalSat
        have hnot : (fun v ↦ !(!β v)) = β := by funext v; simp
        rwa [hnot]
      · intro α _; funext v; simp
      · intro β _; funext v; simp
    rw [hbij]
    exact hCard'

/-- Threshold monotone CNF on `Fin n`: all positive clauses of width `n - k + 1` (0 negative
literals per clause), whose minimal satisfying assignments are precisely all weight-`k` strings. -/
noncomputable def thresholdCNF (n k : ℕ) : CNF (Fin n) :=
  ((Finset.univ : Finset (Fin n)).powersetCard (n - k + 1)).toList.map fun A ↦
    A.toList.map fun v ↦ (v, true)

theorem hasBoundedNegLiterals_thresholdCNF (n k : ℕ) :
    HasBoundedNegLiterals 3 (thresholdCNF n k) := by
  intro c hc
  simp only [thresholdCNF, List.mem_map, Finset.mem_toList] at hc
  obtain ⟨A, _, rfl⟩ := hc
  have hemp : ((A.toList.map fun v ↦ (v, true)).filter fun l ↦ !l.2) = [] := by
    rw [List.filter_eq_nil_iff]
    intro l hl
    rw [List.mem_map] at hl
    obtain ⟨_, _, rfl⟩ := hl
    simp
  rw [hemp]; simp

private lemma isTransversal_thresholdCNF_iff {n k : ℕ} (hkn : k ≤ n)
    (S : Finset (Fin n)) :
    IsTransversal (thresholdCNF n k) S ↔ k ≤ S.card := by
  have hMono : IsMonotoneCNF (thresholdCNF n k) := by
    intro c hc l hl
    simp only [thresholdCNF, List.mem_map, Finset.mem_toList] at hc
    obtain ⟨A, _, rfl⟩ := hc
    rw [List.mem_map] at hl
    obtain ⟨_, _, rfl⟩ := hl
    rfl
  rw [isTransversal_monotone_iff hMono]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hcomp : n - k + 1 ≤ (Finset.univ \ S).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hcomp
    have hc : (A.toList.map fun v ↦ (v, true)) ∈ thresholdCNF n k := by
      simp only [thresholdCNF, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard]
      exact ⟨A, ⟨Finset.subset_univ A, hAcard⟩, rfl⟩
    obtain ⟨v, hvmem, hvS⟩ := h _ hc
    rw [List.mem_map] at hvmem
    obtain ⟨w, hwA, heq⟩ := hvmem
    have hvw : w = v := (Prod.mk.inj heq).1
    subst hvw
    exact (Finset.mem_sdiff.mp (hAsub (Finset.mem_toList.mp hwA))).2 hvS
  · intro h c hc
    simp only [thresholdCNF, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard] at hc
    obtain ⟨A, ⟨_, hAcard⟩, rfl⟩ := hc
    have hne : (A ∩ S).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hle := Finset.card_le_univ (A ∪ S)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hempty),
        hAcard, Fintype.card_fin] at hle
      omega
    obtain ⟨v, hv⟩ := hne
    rw [Finset.mem_inter] at hv
    exact ⟨v, List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv.1, rfl⟩, hv.2⟩

/-- **Counterexample to the negative-bounded minimal-assignment claim of Theorem 2
(`sections/introduction.tex:271-274`, `sections/3positivesat.tex:11-29`)**:
The monotone threshold CNF `thresholdCNF n ((n + 1) / 2)` has `0 ≤ 3` negative literals per clause,
yet has `n.choose ((n + 1) / 2)` minimal satisfying assignments, strictly exceeding
`C * 1.8204 ^ n` for every constant `C` and all sufficiently large `n`. -/
theorem thm_enum3negate_neg_counterexample (C : ℝ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      HasBoundedNegLiterals 3 (thresholdCNF n ((n + 1) / 2)) ∧
      #{α : BitString n | IsMinimalSat (thresholdCNF n ((n + 1) / 2)) α} =
        n.choose ((n + 1) / 2) ∧
      C * (1.8204 : ℝ) ^ n <
        (#{α : BitString n | IsMinimalSat (thresholdCNF n ((n + 1) / 2)) α} : ℝ) := by
  have hcard_eq : ∀ n : ℕ,
      #{α : BitString n | IsMinimalSat (thresholdCNF n ((n + 1) / 2)) α} =
        n.choose ((n + 1) / 2) := by
    intro n
    set k := (n + 1) / 2
    have hkn : k ≤ n := by omega
    have hset : (Finset.univ.filter fun α : BitString n ↦ IsMinimalSat (thresholdCNF n k) α) =
        weightLayer n k := by
      ext α
      rw [Finset.mem_filter, mem_weightLayer]
      simp only [Finset.mem_univ, true_and, IsMinimalSat, isMinimalTransversal_iff,
        isTransversal_thresholdCNF_iff hkn, card_finsetOfAssignment_eq_weight]
      constructor
      · rintro ⟨hge, hmin⟩
        by_contra hne
        have hgt : k < weight α := lt_of_le_of_ne hge (Ne.symm hne)
        have hneS : (finsetOfAssignment α).Nonempty :=
          Finset.card_pos.mp (by rw [card_finsetOfAssignment_eq_weight]; omega)
        obtain ⟨v, hv⟩ := hneS
        have hss : (finsetOfAssignment α).erase v ⊂ finsetOfAssignment α :=
          Finset.erase_ssubset hv
        have hcard_er : ((finsetOfAssignment α).erase v).card = weight α - 1 := by
          rw [Finset.card_erase_of_mem hv, card_finsetOfAssignment_eq_weight]
        exact hmin _ hss (by omega)
      · intro hwt
        refine ⟨hwt.ge, fun T hT hTge ↦ ?_⟩
        have hlt := Finset.card_lt_card hT
        rw [card_finsetOfAssignment_eq_weight] at hlt
        omega
    rw [hset, card_weightLayer]
  have hpow2 : ∀ n : ℕ, 2 ^ n ≤ (n + 1) * n.choose ((n + 1) / 2) := by
    intro n
    have hsum := Nat.sum_range_choose n
    rw [← hsum]
    calc
      ∑ i ∈ Finset.range (n + 1), n.choose i
        ≤ ∑ _i ∈ Finset.range (n + 1), n.choose ((n + 1) / 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hmid := Nat.choose_le_middle i n
          by_cases heven : n % 2 = 0
          · rwa [show (n + 1) / 2 = n / 2 by omega]
          · have hsym : n.choose (n / 2) = n.choose ((n + 1) / 2) := by
              have h1 := Nat.choose_symm (by omega : n / 2 ≤ n)
              rw [show n - n / 2 = (n + 1) / 2 by omega] at h1
              exact h1.symm
            rwa [← hsym]
      _ = (n + 1) * n.choose ((n + 1) / 2) := by simp
  have hquad : ∀ n : ℕ, 1 + (n : ℝ) * 0.09 + ((n : ℝ) * ((n : ℝ) - 1) / 2) * (0.09 : ℝ) ^ 2 ≤
      (1.09 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ (1.09 : ℝ) k, Nat.cast_succ]
      have htri : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by
        cases k with
        | zero => norm_num
        | succ m => rw [Nat.cast_succ, add_sub_cancel_right]; positivity
      have hmul := mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 1.09)
      nlinarith
  set M : ℕ := max 2000 (Nat.ceil (max C 1) * 2000)
  refine ⟨M, fun n hn ↦ ?_⟩
  have hcnt := hcard_eq n
  refine ⟨hasBoundedNegLiterals_thresholdCNF n ((n + 1) / 2), hcnt, ?_⟩
  rw [hcnt]
  have hC_le : C ≤ (Nat.ceil (max C 1) : ℝ) :=
    (le_max_left C 1).trans (Nat.le_ceil _)
  have hceil_pos : (1 : ℝ) ≤ (Nat.ceil (max C 1) : ℝ) :=
    (le_max_right C 1).trans (Nat.le_ceil _)
  have hn_r : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hn)
  have hn_C : (Nat.ceil (max C 1) : ℝ) * 2000 ≤ (n : ℝ) := by
    have h1 : Nat.ceil (max C 1) * 2000 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast h1
  have hratio : (1.8204 : ℝ) * 1.09 ≤ 2 := by norm_num
  have hpow_le : (1.8204 : ℝ) ^ n * (1.09 : ℝ) ^ n ≤ (2 : ℝ) ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) hratio n
  have hpoly : C * ((n : ℝ) + 1) < (1.09 : ℝ) ^ n := by
    have h1 : C * ((n : ℝ) + 1) <
        1 + (n : ℝ) * 0.09 + ((n : ℝ) * ((n : ℝ) - 1) / 2) * (0.09 : ℝ) ^ 2 := by
      nlinarith
    exact lt_of_lt_of_le h1 (hquad n)
  have h2_le : (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) * (n.choose ((n + 1) / 2) : ℝ) := by
    exact_mod_cast hpow2 n
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h18204_pos : (0 : ℝ) < (1.8204 : ℝ) ^ n := by positivity
  nlinarith

end BoundedLiterals

end Papers.arxiv_2403_09134
