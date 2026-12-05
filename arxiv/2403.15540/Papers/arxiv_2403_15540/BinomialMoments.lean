module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Campos, Daniil Rabinovich, Alexey
   Uvarov, "Depth scaling of unstructured search via quantum approximate optimization",
   arXiv:2403.15540, https://arxiv.org/abs/2403.15540, DOI:
   https://doi.org/10.1103/PhysRevA.110.012428. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2403_15540.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial Inverse-Moment Asymptotics (`arXiv:2403.15540`, Eq. 2 & Appendix A–B)

This module establishes exact central moments of `Bin(n, 1/2)` and non-asymptotic bounds for the
inverse moments `S_p(n) = ∑_{k=1}^n P_k / k^p` with `P_k = C(n, k) / 2^n`. These yield the
asymptotic expansions in Section II.A (Eq. 2) and Appendix A–B (Eqs. A15 and B10–B12), together
with a counterexample showing that the literal expression `(1 / 2^n) ∑_{k=1}^n C(n, k) / k` in
Eq. (2) omits the factor `1 / 2` present in Appendix A Eq. (A10).

## Main definitions

- `invMoment`: the `p`-th inverse binomial moment `S_p(n) = ∑_{k=1}^n P_k / k^p`.
- `unscaledAlphaEq2`: the literal unscaled sum `(1 / 2^n) ∑_{k=1}^n C(n, k) / k` from Eq. (2).

## Main results

- `abs_invMoment_one_sub_le`, `invMoment_one_asymptotic`: `S_1(n) = 2 / n + O(1 / n^2)`.
- `abs_alphaStar_sub_inv_le`, `alphaStar_asymptotic`: `α*(n) = 1 / n + O(1 / n^2)`.
- `abs_invMoment_two_sub_le`, `invMoment_two_asymptotic`: `S_2(n) = 4 / n^2 + O(1 / n^3)`.
- `invMoment_one_div_sqrt_invMoment_two_sub_one_isBigO`: `S_1(n) / √S_2(n) = 1 + O(1 / n)`
  (Appendix B, Eq. B12).
- `unscaledAlphaEq2_not_isBigO`: refutation of `unscaledAlphaEq2 n = 1 / n + O(1 / n^2)`
  (Formalization Note for Eq. 2 vs. Eq. A10).
-/

public section

namespace Papers.arxiv_2403_15540

open Finset Filter Asymptotics

/-- The `p`-th inverse binomial moment `S_p(n) = ∑_{k=1}^n P_k / k^p` (Appendix A–B). -/
noncomputable def invMoment (n p : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, binomProb n k / (k : ℝ) ^ p

/-- Formula for `invMoment`. -/
lemma invMoment_eq (n p : ℕ) :
    invMoment n p = ∑ k ∈ Finset.Icc 1 n, binomProb n k / (k : ℝ) ^ p := by rfl

/-- Relation between `α*(n)` (Appendix A Eq. A10) and `S_1(n)`. -/
theorem alphaStar_eq_half_invMoment_one (n : ℕ) :
    alphaStar n = (1 / 2 : ℝ) * invMoment n 1 := by
  rw [alphaStar_eq, invMoment_eq]
  simp only [pow_one]

/-- For `n ≥ 1`, every inverse binomial moment `S_p(n)` is strictly positive. -/
theorem invMoment_pos {n p : ℕ} (hn : 1 ≤ n) : 0 < invMoment n p := by
  rw [invMoment_eq]
  refine Finset.sum_pos (fun k hk ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  rw [Finset.mem_Icc] at hk
  have hp := binomProb_pos hk.2
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
  positivity

/-- Pascal recursion for sums weighted by binomial coefficients. -/
private lemma sum_choose_succ (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) * f k =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (f k + f (k + 1)) := by
  rw [Finset.sum_range_succ']
  have h1 :
      ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ℝ) * f (k + 1) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * f (k + 1) +
        ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℝ) * f (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  have h2 :
      ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℝ) * f (k + 1) +
          ((n + 1).choose 0 : ℝ) * f 0 =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * f k := by
    have hlast : (n.choose (n + 1) : ℝ) * f (n + 1) = 0 := by
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp
    have hsplit := Finset.sum_range_succ' (fun k ↦ (n.choose k : ℝ) * f k) (n + 1)
    rw [Finset.sum_range_succ (fun k ↦ (n.choose k : ℝ) * f k) (n + 1), hlast, add_zero] at hsplit
    simpa [Nat.choose_zero_right] using hsplit.symm
  rw [h1]
  have h3 :
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (f k + f (k + 1)) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * f k +
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * f (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h3, ← h2]
  ring

private lemma binom_scaled_moment_zero (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = (2 : ℝ) ^ n := by
  exact_mod_cast Nat.sum_range_choose n

private lemma binom_scaled_moment_one (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_choose_succ n (fun k ↦ 2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ))]
    have hstep :
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) *
            ((2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) + (2 * ((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ))) =
        2 * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; ring
    rw [hstep, ih, mul_zero]

private lemma binom_scaled_moment_two (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - n) ^ 2 =
      (n : ℝ) * (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_choose_succ n (fun k ↦ (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2)]
    have hstep :
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) *
            ((2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2 +
              (2 * ((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2) =
        2 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - n) ^ 2) +
          2 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; ring
    rw [hstep, ih, binom_scaled_moment_zero]
    push_cast; ring

private lemma binom_scaled_moment_four (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - n) ^ 4 =
      (3 * (n : ℝ) ^ 2 - 2 * n) * (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_choose_succ n (fun k ↦ (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 4)]
    have hstep :
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) *
            ((2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 4 +
              (2 * ((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 4) =
        2 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - n) ^ 4) +
          12 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - n) ^ 2) +
          2 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; ring
    rw [hstep, ih, binom_scaled_moment_two, binom_scaled_moment_zero]
    push_cast; ring

private lemma binom_scaled_moment_six (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - n) ^ 6 =
      (15 * (n : ℝ) ^ 3 - 30 * (n : ℝ) ^ 2 + 16 * n) * (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_choose_succ n (fun k ↦ (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 6)]
    have hstep :
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) *
            ((2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 6 +
              (2 * ((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 6) =
        2 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - n) ^ 6) +
          30 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - n) ^ 4) +
          30 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - n) ^ 2) +
          2 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; ring
    rw [hstep, ih, binom_scaled_moment_four, binom_scaled_moment_two, binom_scaled_moment_zero]
    push_cast; ring

/-- First centered moment `∑_{k=0}^n P_k (k - n/2) = 0`. -/
theorem sum_binomProb_centered_one (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), binomProb n k * ((k : ℝ) - (n : ℝ) / 2) = 0 := by
  have h :
      ∑ k ∈ Finset.range (n + 1), binomProb n k * ((k : ℝ) - (n : ℝ) / 2) =
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - n)) /
          (2 * (2 : ℝ) ^ n) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [binomProb_eq]; ring
  rw [h, binom_scaled_moment_one, zero_div]

/-- Second centered moment `∑_{k=0}^n P_k (k - n/2)^2 = n / 4`. -/
theorem sum_binomProb_centered_two (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), binomProb n k * ((k : ℝ) - (n : ℝ) / 2) ^ 2 = (n : ℝ) / 4 := by
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h :
      ∑ k ∈ Finset.range (n + 1), binomProb n k * ((k : ℝ) - (n : ℝ) / 2) ^ 2 =
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - n) ^ 2) /
          (4 * (2 : ℝ) ^ n) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [binomProb_eq]; ring
  rw [h, binom_scaled_moment_two]
  field_simp [h2n]

/-- Fourth centered moment upper bound `∑_{k=0}^n P_k (k - n/2)^4 ≤ (3/16) n^2`. -/
theorem sum_binomProb_centered_four_le (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), binomProb n k * ((k : ℝ) - (n : ℝ) / 2) ^ 4 ≤
      3 * (n : ℝ) ^ 2 / 16 := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h :
      ∑ k ∈ Finset.range (n + 1), binomProb n k * ((k : ℝ) - (n : ℝ) / 2) ^ 4 =
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - n) ^ 4) /
          (16 * (2 : ℝ) ^ n) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [binomProb_eq]; ring
  rw [h, binom_scaled_moment_four, mul_div_mul_right _ _ h2n.ne']
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- Sixth centered moment upper bound `∑_{k=0}^n P_k (k - n/2)^6 ≤ (15/64) n^3` for `n ≥ 1`. -/
theorem sum_binomProb_centered_six_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), binomProb n k * ((k : ℝ) - (n : ℝ) / 2) ^ 6 ≤
      15 * (n : ℝ) ^ 3 / 64 := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h :
      ∑ k ∈ Finset.range (n + 1), binomProb n k * ((k : ℝ) - (n : ℝ) / 2) ^ 6 =
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - n) ^ 6) /
          (64 * (2 : ℝ) ^ n) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [binomProb_eq]; ring
  rw [h, binom_scaled_moment_six, mul_div_mul_right _ _ h2n.ne']
  have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hquad : 16 * (n : ℝ) ≤ 30 * (n : ℝ) ^ 2 := by nlinarith
  linarith

private lemma sum_Icc_eq_sum_range_sub_zero (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 n, f k = (∑ k ∈ Finset.range (n + 1), f k) - f 0 := by
  have hsplit :
      ∑ k ∈ Finset.range (n + 1), f k = f 0 + ∑ k ∈ Finset.Icc 1 n, f k := by
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      exact Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
    · intro a _ b _ hab; omega
    · intro b hb
      rw [Finset.mem_Icc] at hb
      refine ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  linarith

private lemma sum_Icc_le_sum_range (n : ℕ) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    ∑ k ∈ Finset.Icc 1 n, f k ≤ ∑ k ∈ Finset.range (n + 1), f k := by
  rw [sum_Icc_eq_sum_range_sub_zero]
  linarith [hf 0]

private lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  have h : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  exact_mod_cast h

private lemma linear_term_one_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        binomProb n k * (1 / ((n : ℝ) / 2) - ((k : ℝ) - (n : ℝ) / 2) / ((n : ℝ) / 2) ^ 2) =
      2 / (n : ℝ) - 4 / ((n : ℝ) * (2 : ℝ) ^ n) := by
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set m : ℝ := (n : ℝ) / 2
  rw [sum_Icc_eq_sum_range_sub_zero]
  have h0 :
      ∑ k ∈ Finset.range (n + 1), binomProb n k * (1 / m - ((k : ℝ) - m) / m ^ 2) = 1 / m := by
    have hsplit :
        ∑ k ∈ Finset.range (n + 1), binomProb n k * (1 / m - ((k : ℝ) - m) / m ^ 2) =
          (1 / m) * (∑ k ∈ Finset.range (n + 1), binomProb n k) -
            (1 / m ^ 2) * (∑ k ∈ Finset.range (n + 1), binomProb n k * ((k : ℝ) - m)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, sum_binomProb, sum_binomProb_centered_one]
    ring
  rw [h0, binomProb_eq]
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_sub, m]
  field_simp [hnr.ne']
  ring

private lemma linear_term_two_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        binomProb n k *
          (1 / ((n : ℝ) / 2) ^ 2 - 2 * ((k : ℝ) - (n : ℝ) / 2) / ((n : ℝ) / 2) ^ 3) =
      4 / (n : ℝ) ^ 2 - 12 / ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) := by
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set m : ℝ := (n : ℝ) / 2
  rw [sum_Icc_eq_sum_range_sub_zero]
  have h0 :
      ∑ k ∈ Finset.range (n + 1),
        binomProb n k * (1 / m ^ 2 - 2 * ((k : ℝ) - m) / m ^ 3) = 1 / m ^ 2 := by
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
          binomProb n k * (1 / m ^ 2 - 2 * ((k : ℝ) - m) / m ^ 3) =
        (1 / m ^ 2) * (∑ k ∈ Finset.range (n + 1), binomProb n k) -
          (2 / m ^ 3) * (∑ k ∈ Finset.range (n + 1), binomProb n k * ((k : ℝ) - m)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, sum_binomProb, sum_binomProb_centered_one]
    ring
  rw [h0, binomProb_eq]
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_sub, m]
  field_simp [hnr.ne']
  ring

/-! ### Explicit bounds on `S_1(n)`, `α*(n)`, `S_2(n)`, and `S_3(n)` -/

/-- Lower bound `S_1(n) ≥ 2/n - 4/(n · 2^n)` for all `n ≥ 1`. -/
theorem invMoment_one_ge {n : ℕ} (hn : 1 ≤ n) :
    2 / (n : ℝ) - 4 / ((n : ℝ) * (2 : ℝ) ^ n) ≤ invMoment n 1 := by
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set m : ℝ := (n : ℝ) / 2
  have hm : 0 < m := by positivity
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      binomProb n k * (1 / m - ((k : ℝ) - m) / m ^ 2) ≤ binomProb n k / (k : ℝ) ^ 1 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
    have hdiff :
        1 / (k : ℝ) - (1 / m - ((k : ℝ) - m) / m ^ 2) =
          ((k : ℝ) - m) ^ 2 / (m ^ 2 * (k : ℝ)) := by
      field_simp [hkpos.ne', hm.ne']; ring
    have hnonneg : 0 ≤ ((k : ℝ) - m) ^ 2 / (m ^ 2 * (k : ℝ)) := by positivity
    have hrewrite : binomProb n k / (k : ℝ) ^ 1 = binomProb n k * (1 / (k : ℝ)) := by ring
    rw [hrewrite]
    refine mul_le_mul_of_nonneg_left ?_ (binomProb_nonneg n k)
    linarith [hdiff, hnonneg]
  rw [invMoment_eq, ← linear_term_one_eq hn]
  exact Finset.sum_le_sum hterm

/-- Upper bound `S_1(n) ≤ 2/n + 16/n^2` for all `n ≥ 1`. -/
theorem invMoment_one_le {n : ℕ} (hn : 1 ≤ n) :
    invMoment n 1 ≤ 2 / (n : ℝ) + 16 / (n : ℝ) ^ 2 := by
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set m : ℝ := (n : ℝ) / 2
  have hm : 0 < m := by positivity
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      binomProb n k / (k : ℝ) ^ 1 ≤
        binomProb n k * (1 / m - ((k : ℝ) - m) / m ^ 2) +
          binomProb n k * (16 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 3 +
            64 * ((k : ℝ) - m) ^ 4 / (n : ℝ) ^ 4) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    have hdiff :
        1 / (k : ℝ) - (1 / m - ((k : ℝ) - m) / m ^ 2) =
          ((k : ℝ) - m) ^ 2 / (m ^ 2 * (k : ℝ)) := by
      field_simp [hkpos.ne', hm.ne']; ring
    have hrem :
        ((k : ℝ) - m) ^ 2 / (m ^ 2 * (k : ℝ)) ≤
          16 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 3 + 64 * ((k : ℝ) - m) ^ 4 / (n : ℝ) ^ 4 := by
      by_cases hbig : (n : ℝ) / 4 ≤ (k : ℝ)
      · have h1 : ((k : ℝ) - m) ^ 2 / (m ^ 2 * (k : ℝ)) ≤
            16 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 3 := by
          have hm2 : m ^ 2 = (n : ℝ) ^ 2 / 4 := by simp [m]; ring
          have hden : (n : ℝ) ^ 3 / 16 ≤ m ^ 2 * (k : ℝ) := by
            rw [hm2]
            have hmul := mul_le_mul_of_nonneg_left hbig
              (show (0 : ℝ) ≤ (n : ℝ) ^ 2 / 4 by positivity)
            linarith [show (n : ℝ) ^ 2 / 4 * ((n : ℝ) / 4) = (n : ℝ) ^ 3 / 16 by ring]
          calc
            ((k : ℝ) - m) ^ 2 / (m ^ 2 * (k : ℝ))
                ≤ ((k : ℝ) - m) ^ 2 / ((n : ℝ) ^ 3 / 16) :=
                  div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
            _ = 16 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 3 := by ring
        linarith [show (0 : ℝ) ≤ 64 * ((k : ℝ) - m) ^ 4 / (n : ℝ) ^ 4 by positivity]
      · push Not at hbig
        have hgap : (n : ℝ) / 4 ≤ m - (k : ℝ) := by simp only [m]; linarith
        have hsq : (n : ℝ) ^ 2 / 16 ≤ ((k : ℝ) - m) ^ 2 := by nlinarith
        have h2 : ((k : ℝ) - m) ^ 2 / (m ^ 2 * (k : ℝ)) ≤
            64 * ((k : ℝ) - m) ^ 4 / (n : ℝ) ^ 4 := by
          have hdiv1 : ((k : ℝ) - m) ^ 2 / (m ^ 2 * (k : ℝ)) ≤
              ((k : ℝ) - m) ^ 2 / m ^ 2 := by
            refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
            nlinarith [sq_nonneg m]
          have hdiv2 : ((k : ℝ) - m) ^ 2 / m ^ 2 = 4 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 2 := by
            simp only [m]; field_simp [hnr.ne']; ring
          rw [hdiv2] at hdiv1
          have hmul : 4 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 2 ≤
              64 * ((k : ℝ) - m) ^ 4 / (n : ℝ) ^ 4 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h16 := mul_le_mul_of_nonneg_left hsq (sq_nonneg ((k : ℝ) - m))
            have hstep : 4 * ((k : ℝ) - m) ^ 2 * (n : ℝ) ^ 4 ≤
                64 * ((k : ℝ) - m) ^ 4 * (n : ℝ) ^ 2 := by
              have h1 := mul_le_mul_of_nonneg_right h16 (sq_nonneg (n : ℝ))
              linarith [show ((k : ℝ) - m) ^ 2 * ((n : ℝ) ^ 2 / 16) * (n : ℝ) ^ 2 =
                  ((k : ℝ) - m) ^ 2 * (n : ℝ) ^ 4 / 16 by ring,
                show ((k : ℝ) - m) ^ 2 * ((k : ℝ) - m) ^ 2 * (n : ℝ) ^ 2 =
                  ((k : ℝ) - m) ^ 4 * (n : ℝ) ^ 2 by ring]
            exact hstep
          exact hdiv1.trans hmul
        linarith [show (0 : ℝ) ≤ 16 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 3 by positivity]
    have hrewrite : binomProb n k / (k : ℝ) ^ 1 = binomProb n k * (1 / (k : ℝ)) := by ring
    rw [hrewrite, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (binomProb_nonneg n k)
    linarith [hdiff, hrem]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← invMoment_eq, linear_term_one_eq hn] at hsum
  have hrem_sum :
      ∑ k ∈ Finset.Icc 1 n,
        binomProb n k * (16 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 3 +
          64 * ((k : ℝ) - m) ^ 4 / (n : ℝ) ^ 4) ≤ 16 / (n : ℝ) ^ 2 := by
    have hle1 := sum_Icc_le_sum_range n
      (f := fun k ↦ binomProb n k * (16 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 3 +
        64 * ((k : ℝ) - m) ^ 4 / (n : ℝ) ^ 4))
      (fun k ↦ mul_nonneg (binomProb_nonneg n k) (by positivity))
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
          binomProb n k * (16 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 3 +
            64 * ((k : ℝ) - m) ^ 4 / (n : ℝ) ^ 4) =
          (16 / (n : ℝ) ^ 3) * (∑ k ∈ Finset.range (n + 1), binomProb n k * ((k : ℝ) - m) ^ 2) +
          (64 / (n : ℝ) ^ 4) * (∑ k ∈ Finset.range (n + 1), binomProb n k * ((k : ℝ) - m) ^ 4) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, sum_binomProb_centered_two] at hle1
    have h4 := sum_binomProb_centered_four_le n
    have hbound :
        (16 / (n : ℝ) ^ 3) * ((n : ℝ) / 4) +
          (64 / (n : ℝ) ^ 4) * (3 * (n : ℝ) ^ 2 / 16) = 16 / (n : ℝ) ^ 2 := by
      field_simp [hnr.ne']; ring
    have h4mul :
        (64 / (n : ℝ) ^ 4) * (∑ k ∈ Finset.range (n + 1), binomProb n k * ((k : ℝ) - m) ^ 4) ≤
          (64 / (n : ℝ) ^ 4) * (3 * (n : ℝ) ^ 2 / 16) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  have hneg : 0 ≤ 4 / ((n : ℝ) * (2 : ℝ) ^ n) := by positivity
  linarith

/-- Explicit error bound `|S_1(n) - 2/n| ≤ 16/n^2` for all `n ≥ 1`. -/
theorem abs_invMoment_one_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |invMoment n 1 - 2 / (n : ℝ)| ≤ 16 / (n : ℝ) ^ 2 := by
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlo := invMoment_one_ge hn
  have hhi := invMoment_one_le hn
  have hpow : 4 / ((n : ℝ) * (2 : ℝ) ^ n) ≤ 4 / (n : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := nat_le_two_pow n
    nlinarith
  have h416 : 4 / (n : ℝ) ^ 2 ≤ 16 / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  rw [abs_le]
  constructor <;> linarith

/-- Explicit error bound `|α*(n) - 1/n| ≤ 8/n^2` for all `n ≥ 1`. -/
theorem abs_alphaStar_sub_inv_le {n : ℕ} (hn : 1 ≤ n) :
    |alphaStar n - 1 / (n : ℝ)| ≤ 8 / (n : ℝ) ^ 2 := by
  rw [alphaStar_eq_half_invMoment_one]
  have h := abs_invMoment_one_sub_le hn
  have heq : (1 / 2 : ℝ) * invMoment n 1 - 1 / (n : ℝ) =
      (1 / 2 : ℝ) * (invMoment n 1 - 2 / (n : ℝ)) := by ring
  rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h8 : (1 / 2 : ℝ) * (16 / (n : ℝ) ^ 2) = 8 / (n : ℝ) ^ 2 := by ring
  linarith

/-- Lower bound `S_2(n) ≥ 4/n^2 - 12/(n^2 · 2^n)` for all `n ≥ 1`. -/
theorem invMoment_two_ge {n : ℕ} (hn : 1 ≤ n) :
    4 / (n : ℝ) ^ 2 - 12 / ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) ≤ invMoment n 2 := by
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set m : ℝ := (n : ℝ) / 2
  have hm : 0 < m := by positivity
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      binomProb n k * (1 / m ^ 2 - 2 * ((k : ℝ) - m) / m ^ 3) ≤ binomProb n k / (k : ℝ) ^ 2 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
    have hdiff :
        1 / (k : ℝ) ^ 2 - (1 / m ^ 2 - 2 * ((k : ℝ) - m) / m ^ 3) =
          ((k : ℝ) - m) ^ 2 * (2 * (k : ℝ) + m) / (m ^ 3 * (k : ℝ) ^ 2) := by
      field_simp [hkpos.ne', hm.ne']; ring
    have hnonneg : 0 ≤ ((k : ℝ) - m) ^ 2 * (2 * (k : ℝ) + m) / (m ^ 3 * (k : ℝ) ^ 2) := by
      positivity
    have hrewrite : binomProb n k / (k : ℝ) ^ 2 = binomProb n k * (1 / (k : ℝ) ^ 2) := by ring
    rw [hrewrite]
    refine mul_le_mul_of_nonneg_left ?_ (binomProb_nonneg n k)
    linarith [hdiff, hnonneg]
  rw [invMoment_eq, ← linear_term_two_eq hn]
  exact Finset.sum_le_sum hterm

/-- Upper bound `S_2(n) ≤ 4/n^2 + 560/n^3` for all `n ≥ 1`. -/
theorem invMoment_two_le {n : ℕ} (hn : 1 ≤ n) :
    invMoment n 2 ≤ 4 / (n : ℝ) ^ 2 + 560 / (n : ℝ) ^ 3 := by
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set m : ℝ := (n : ℝ) / 2
  have hm : 0 < m := by positivity
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      binomProb n k / (k : ℝ) ^ 2 ≤
        binomProb n k * (1 / m ^ 2 - 2 * ((k : ℝ) - m) / m ^ 3) +
          binomProb n k * (320 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 4 +
            2048 * ((k : ℝ) - m) ^ 6 / (n : ℝ) ^ 6) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    have hdiff :
        1 / (k : ℝ) ^ 2 - (1 / m ^ 2 - 2 * ((k : ℝ) - m) / m ^ 3) =
          ((k : ℝ) - m) ^ 2 * (2 * (k : ℝ) + m) / (m ^ 3 * (k : ℝ) ^ 2) := by
      field_simp [hkpos.ne', hm.ne']; ring
    have hrem :
        ((k : ℝ) - m) ^ 2 * (2 * (k : ℝ) + m) / (m ^ 3 * (k : ℝ) ^ 2) ≤
          320 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 4 + 2048 * ((k : ℝ) - m) ^ 6 / (n : ℝ) ^ 6 := by
      have h2km : 2 * (k : ℝ) + m ≤ 5 * (n : ℝ) / 2 := by simp only [m]; linarith
      by_cases hbig : (n : ℝ) / 4 ≤ (k : ℝ)
      · have h1 :
            ((k : ℝ) - m) ^ 2 * (2 * (k : ℝ) + m) / (m ^ 3 * (k : ℝ) ^ 2) ≤
              320 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 4 := by
          have hk2 : (n : ℝ) ^ 2 / 16 ≤ (k : ℝ) ^ 2 := by nlinarith
          have hm3 : m ^ 3 = (n : ℝ) ^ 3 / 8 := by simp [m]; ring
          have hden : (n : ℝ) ^ 5 / 128 ≤ m ^ 3 * (k : ℝ) ^ 2 := by
            rw [hm3]
            have hmul := mul_le_mul_of_nonneg_left hk2
              (show (0 : ℝ) ≤ (n : ℝ) ^ 3 / 8 by positivity)
            linarith [show (n : ℝ) ^ 3 / 8 * ((n : ℝ) ^ 2 / 16) = (n : ℝ) ^ 5 / 128 by ring]
          have hnum :
              ((k : ℝ) - m) ^ 2 * (2 * (k : ℝ) + m) ≤
                ((k : ℝ) - m) ^ 2 * (5 * (n : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left h2km (sq_nonneg _)
          calc
            ((k : ℝ) - m) ^ 2 * (2 * (k : ℝ) + m) / (m ^ 3 * (k : ℝ) ^ 2)
                ≤ ((k : ℝ) - m) ^ 2 * (5 * (n : ℝ) / 2) / ((n : ℝ) ^ 5 / 128) :=
                  (div_le_div_of_nonneg_right hnum (by positivity)).trans
                    (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
            _ = 320 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 4 := by
                  field_simp [hnr.ne']; ring
        linarith [show (0 : ℝ) ≤ 2048 * ((k : ℝ) - m) ^ 6 / (n : ℝ) ^ 6 by positivity]
      · push Not at hbig
        have hgap : (n : ℝ) / 4 ≤ m - (k : ℝ) := by simp only [m]; linarith
        have hsq : (n : ℝ) ^ 2 / 16 ≤ ((k : ℝ) - m) ^ 2 := by nlinarith
        have h2km_small : 2 * (k : ℝ) + m ≤ (n : ℝ) := by simp only [m]; linarith
        have h2 :
            ((k : ℝ) - m) ^ 2 * (2 * (k : ℝ) + m) / (m ^ 3 * (k : ℝ) ^ 2) ≤
              2048 * ((k : ℝ) - m) ^ 6 / (n : ℝ) ^ 6 := by
          have hk2ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
          have hm3 : m ^ 3 = (n : ℝ) ^ 3 / 8 := by simp [m]; ring
          have hstep1 :
              ((k : ℝ) - m) ^ 2 * (2 * (k : ℝ) + m) / (m ^ 3 * (k : ℝ) ^ 2) ≤
                8 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 2 := by
            have hnum : ((k : ℝ) - m) ^ 2 * (2 * (k : ℝ) + m) ≤ ((k : ℝ) - m) ^ 2 * (n : ℝ) :=
              mul_le_mul_of_nonneg_left h2km_small (sq_nonneg _)
            have hden : (n : ℝ) ^ 3 / 8 ≤ m ^ 3 * (k : ℝ) ^ 2 := by
              rw [hm3]
              have hmul := mul_le_mul_of_nonneg_left hk2ge1
                (show (0 : ℝ) ≤ (n : ℝ) ^ 3 / 8 by positivity)
              linarith
            calc
              ((k : ℝ) - m) ^ 2 * (2 * (k : ℝ) + m) / (m ^ 3 * (k : ℝ) ^ 2)
                  ≤ ((k : ℝ) - m) ^ 2 * (n : ℝ) / ((n : ℝ) ^ 3 / 8) :=
                    (div_le_div_of_nonneg_right hnum (by positivity)).trans
                      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
              _ = 8 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 2 := by
                    field_simp [hnr.ne']
          have hstep2 :
              8 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 2 ≤
                2048 * ((k : ℝ) - m) ^ 6 / (n : ℝ) ^ 6 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h4 : (n : ℝ) ^ 4 / 256 ≤ ((k : ℝ) - m) ^ 4 := by
              have hmul := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 16) hsq
              linarith [show ((n : ℝ) ^ 2 / 16) * ((n : ℝ) ^ 2 / 16) = (n : ℝ) ^ 4 / 256 by ring,
                show ((k : ℝ) - m) ^ 2 * ((k : ℝ) - m) ^ 2 = ((k : ℝ) - m) ^ 4 by ring]
            have h6 : (n : ℝ) ^ 4 * ((k : ℝ) - m) ^ 2 ≤ 256 * ((k : ℝ) - m) ^ 6 := by
              have hmul := mul_le_mul_of_nonneg_right h4 (sq_nonneg ((k : ℝ) - m))
              linarith [show ((k : ℝ) - m) ^ 4 * ((k : ℝ) - m) ^ 2 = ((k : ℝ) - m) ^ 6 by ring]
            have h8 := mul_le_mul_of_nonneg_right h6 (sq_nonneg (n : ℝ))
            linarith [show (n : ℝ) ^ 4 * ((k : ℝ) - m) ^ 2 * (n : ℝ) ^ 2 =
                ((k : ℝ) - m) ^ 2 * (n : ℝ) ^ 6 by ring]
          exact hstep1.trans hstep2
        linarith [show (0 : ℝ) ≤ 320 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 4 by positivity]
    have hrewrite : binomProb n k / (k : ℝ) ^ 2 = binomProb n k * (1 / (k : ℝ) ^ 2) := by ring
    rw [hrewrite, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (binomProb_nonneg n k)
    linarith [hdiff, hrem]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← invMoment_eq, linear_term_two_eq hn] at hsum
  have hrem_sum :
      ∑ k ∈ Finset.Icc 1 n,
        binomProb n k * (320 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 4 +
          2048 * ((k : ℝ) - m) ^ 6 / (n : ℝ) ^ 6) ≤ 560 / (n : ℝ) ^ 3 := by
    have hle1 := sum_Icc_le_sum_range n
      (f := fun k ↦ binomProb n k * (320 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 4 +
        2048 * ((k : ℝ) - m) ^ 6 / (n : ℝ) ^ 6))
      (fun k ↦ mul_nonneg (binomProb_nonneg n k) (by positivity))
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
          binomProb n k * (320 * ((k : ℝ) - m) ^ 2 / (n : ℝ) ^ 4 +
            2048 * ((k : ℝ) - m) ^ 6 / (n : ℝ) ^ 6) =
          (320 / (n : ℝ) ^ 4) * (∑ k ∈ Finset.range (n + 1), binomProb n k * ((k : ℝ) - m) ^ 2) +
          (2048 / (n : ℝ) ^ 6) *
            (∑ k ∈ Finset.range (n + 1), binomProb n k * ((k : ℝ) - m) ^ 6) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, sum_binomProb_centered_two] at hle1
    have h6 := sum_binomProb_centered_six_le hn
    have hbound :
        (320 / (n : ℝ) ^ 4) * ((n : ℝ) / 4) +
          (2048 / (n : ℝ) ^ 6) * (15 * (n : ℝ) ^ 3 / 64) = 560 / (n : ℝ) ^ 3 := by
      field_simp [hnr.ne']; ring
    have h6mul :
        (2048 / (n : ℝ) ^ 6) * (∑ k ∈ Finset.range (n + 1), binomProb n k * ((k : ℝ) - m) ^ 6) ≤
          (2048 / (n : ℝ) ^ 6) * (15 * (n : ℝ) ^ 3 / 64) :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    linarith
  have hneg : 0 ≤ 12 / ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) := by positivity
  linarith

/-- Explicit error bound `|S_2(n) - 4/n^2| ≤ 560/n^3` for all `n ≥ 1`. -/
theorem abs_invMoment_two_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |invMoment n 2 - 4 / (n : ℝ) ^ 2| ≤ 560 / (n : ℝ) ^ 3 := by
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlo := invMoment_two_ge hn
  have hhi := invMoment_two_le hn
  have hpow : 12 / ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) ≤ 12 / (n : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 := nat_le_two_pow n
    have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg (n : ℝ))
    linarith [show (n : ℝ) ^ 2 * (n : ℝ) = (n : ℝ) ^ 3 by ring]
  have h12 : 12 / (n : ℝ) ^ 3 ≤ 560 / (n : ℝ) ^ 3 :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rw [abs_le]
  constructor <;> linarith

/-- Upper bound `S_3(n) ≤ 1024 / n^3` for all `n ≥ 1`. -/
theorem invMoment_three_le {n : ℕ} (hn : 1 ≤ n) :
    invMoment n 3 ≤ 1024 / (n : ℝ) ^ 3 := by
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set m : ℝ := (n : ℝ) / 2
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      binomProb n k / (k : ℝ) ^ 3 ≤
        binomProb n k * (64 / (n : ℝ) ^ 3 + 4096 * ((k : ℝ) - m) ^ 6 / (n : ℝ) ^ 6) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (binomProb_nonneg n k)
    by_cases hbig : (n : ℝ) / 4 ≤ (k : ℝ)
    · have hk3 : (n : ℝ) ^ 3 / 64 ≤ (k : ℝ) ^ 3 := by
        have hsq : (n : ℝ) ^ 2 / 16 ≤ (k : ℝ) ^ 2 := by nlinarith
        have hmul := mul_le_mul hsq hbig (by positivity) (by positivity)
        linarith [show (n : ℝ) ^ 2 / 16 * ((n : ℝ) / 4) = (n : ℝ) ^ 3 / 64 by ring,
          show (k : ℝ) ^ 2 * (k : ℝ) = (k : ℝ) ^ 3 by ring]
      have h1 : ((k : ℝ) ^ 3)⁻¹ ≤ 64 / (n : ℝ) ^ 3 := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith [show (0 : ℝ) ≤ 4096 * ((k : ℝ) - m) ^ 6 / (n : ℝ) ^ 6 by positivity]
    · push Not at hbig
      have hgap : (n : ℝ) / 4 ≤ m - (k : ℝ) := by simp only [m]; linarith
      have hsq : (n : ℝ) ^ 2 / 16 ≤ ((k : ℝ) - m) ^ 2 := by nlinarith
      have h6 : (n : ℝ) ^ 6 / 4096 ≤ ((k : ℝ) - m) ^ 6 := by
        have h4 : (n : ℝ) ^ 4 / 256 ≤ ((k : ℝ) - m) ^ 4 := by
          have hmul := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 16) hsq
          linarith [show ((n : ℝ) ^ 2 / 16) * ((n : ℝ) ^ 2 / 16) = (n : ℝ) ^ 4 / 256 by ring,
            show ((k : ℝ) - m) ^ 2 * ((k : ℝ) - m) ^ 2 = ((k : ℝ) - m) ^ 4 by ring]
        have hmul := mul_le_mul h4 hsq (by positivity) (by positivity)
        linarith [show (n : ℝ) ^ 4 / 256 * ((n : ℝ) ^ 2 / 16) = (n : ℝ) ^ 6 / 4096 by ring,
          show ((k : ℝ) - m) ^ 4 * ((k : ℝ) - m) ^ 2 = ((k : ℝ) - m) ^ 6 by ring]
      have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1
      have h1 : ((k : ℝ) ^ 3)⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right; exact hk3
      have h2 : 1 ≤ 4096 * ((k : ℝ) - m) ^ 6 / (n : ℝ) ^ 6 := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith [show (0 : ℝ) ≤ 64 / (n : ℝ) ^ 3 by positivity]
  have hsum := Finset.sum_le_sum hterm
  have hle1 := sum_Icc_le_sum_range n
    (f := fun k ↦ binomProb n k * (64 / (n : ℝ) ^ 3 + 4096 * ((k : ℝ) - m) ^ 6 / (n : ℝ) ^ 6))
    (fun k ↦ mul_nonneg (binomProb_nonneg n k) (by positivity))
  have hsplit :
      ∑ k ∈ Finset.range (n + 1),
        binomProb n k * (64 / (n : ℝ) ^ 3 + 4096 * ((k : ℝ) - m) ^ 6 / (n : ℝ) ^ 6) =
      (64 / (n : ℝ) ^ 3) * (∑ k ∈ Finset.range (n + 1), binomProb n k) +
      (4096 / (n : ℝ) ^ 6) * (∑ k ∈ Finset.range (n + 1), binomProb n k * ((k : ℝ) - m) ^ 6) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, sum_binomProb] at hle1
  have h6 := sum_binomProb_centered_six_le hn
  have h6mul :
      (4096 / (n : ℝ) ^ 6) * (∑ k ∈ Finset.range (n + 1), binomProb n k * ((k : ℝ) - m) ^ 6) ≤
        (4096 / (n : ℝ) ^ 6) * (15 * (n : ℝ) ^ 3 / 64) :=
    mul_le_mul_of_nonneg_left h6 (by positivity)
  have hbound :
      (64 / (n : ℝ) ^ 3) * 1 + (4096 / (n : ℝ) ^ 6) * (15 * (n : ℝ) ^ 3 / 64) =
        1024 / (n : ℝ) ^ 3 := by
    field_simp [hnr.ne']; ring
  rw [invMoment_eq]
  linarith [hsum.trans hle1]

/-- Lower bound `S_3(n) ≥ 1 / (2 n^3)` for all `n ≥ 1`. -/
theorem invMoment_three_ge {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * (n : ℝ) ^ 3) ≤ invMoment n 3 := by
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hterm : ∀ k ∈ Finset.Icc 1 n, binomProb n k / (n : ℝ) ^ 3 ≤ binomProb n k / (k : ℝ) ^ 3 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
    have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
    have hpow : (k : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ hkpos.le hkn 3
    exact div_le_div_of_nonneg_left (binomProb_nonneg n k) (by positivity) hpow
  have hsum := Finset.sum_le_sum hterm
  have hprob : 1 / 2 ≤ ∑ k ∈ Finset.Icc 1 n, binomProb n k := by
    rw [sum_Icc_eq_sum_range_sub_zero, sum_binomProb, binomProb_eq]
    simp only [Nat.choose_zero_right, Nat.cast_one]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      exact_mod_cast this
    have hinv : 1 / (2 : ℝ) ^ n ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
    linarith
  rw [invMoment_eq]
  calc
    1 / (2 * (n : ℝ) ^ 3) = (1 / 2) / (n : ℝ) ^ 3 := by ring
    _ ≤ (∑ k ∈ Finset.Icc 1 n, binomProb n k) / (n : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right hprob (by positivity)
    _ = ∑ k ∈ Finset.Icc 1 n, binomProb n k / (n : ℝ) ^ 3 := Finset.sum_div _ _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 n, binomProb n k / (k : ℝ) ^ 3 := hsum

/-! ### Cauchy-Schwarz ratio `S_1(n) / √S_2(n)` and variance lower bound (Appendix B) -/

/-- By Cauchy-Schwarz, `S_1(n)^2 ≤ S_2(n)`. -/
theorem invMoment_one_sq_le_invMoment_two (n : ℕ) :
    invMoment n 1 ^ 2 ≤ invMoment n 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 n)
    (fun k ↦ Real.sqrt (binomProb n k))
    (fun k ↦ Real.sqrt (binomProb n k) / (k : ℝ))
  have hL :
      ∑ k ∈ Finset.Icc 1 n,
          Real.sqrt (binomProb n k) * (Real.sqrt (binomProb n k) / (k : ℝ)) =
        invMoment n 1 := by
    rw [invMoment_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_one, mul_div_assoc', Real.mul_self_sqrt (binomProb_nonneg n k)]
  have hR1 :
      ∑ k ∈ Finset.Icc 1 n, Real.sqrt (binomProb n k) ^ 2 ≤ 1 := by
    have heq : ∑ k ∈ Finset.Icc 1 n, Real.sqrt (binomProb n k) ^ 2 =
        ∑ k ∈ Finset.Icc 1 n, binomProb n k :=
      Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (binomProb_nonneg n k)
    rw [heq]
    calc
      ∑ k ∈ Finset.Icc 1 n, binomProb n k
          ≤ ∑ k ∈ Finset.range (n + 1), binomProb n k :=
            sum_Icc_le_sum_range n (binomProb_nonneg n)
      _ = 1 := sum_binomProb n
  have hR2 :
      ∑ k ∈ Finset.Icc 1 n, (Real.sqrt (binomProb n k) / (k : ℝ)) ^ 2 = invMoment n 2 := by
    rw [invMoment_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_pow, Real.sq_sqrt (binomProb_nonneg n k)]
  rw [hL, hR2] at hcs
  have h2nonneg : 0 ≤ invMoment n 2 :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (binomProb_nonneg n k) (by positivity)
  calc
    invMoment n 1 ^ 2
        ≤ (∑ k ∈ Finset.Icc 1 n, Real.sqrt (binomProb n k) ^ 2) * invMoment n 2 := hcs
    _ ≤ 1 * invMoment n 2 := mul_le_mul_of_nonneg_right hR1 h2nonneg
    _ = invMoment n 2 := one_mul _

/-- For `n ≥ 1`, `S_1(n) / √S_2(n) ≤ 1`. -/
theorem invMoment_one_div_sqrt_invMoment_two_le_one {n : ℕ} (hn : 1 ≤ n) :
    invMoment n 1 / Real.sqrt (invMoment n 2) ≤ 1 := by
  have h2pos := invMoment_pos (p := 2) hn
  rw [div_le_one (Real.sqrt_pos.mpr h2pos)]
  exact Real.le_sqrt_of_sq_le (invMoment_one_sq_le_invMoment_two n)

/-- Lower bound on `S_2(n) - S_1(n)^2 ≥ 1 / (2 n^3)` for large `n` (sharpness of Eq. 3). -/
theorem invMoment_two_sub_sq_invMoment_one_ge {n : ℕ} (hn : 600 ≤ n) :
    1 / (2 * (n : ℝ) ^ 3) ≤ invMoment n 2 - invMoment n 1 ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hvar :
      ∑ k ∈ Finset.Icc 1 n, binomProb n k * (1 / (k : ℝ) - 2 / (n : ℝ)) ^ 2 ≤
        invMoment n 2 - invMoment n 1 ^ 2 + (invMoment n 1 - 2 / (n : ℝ)) ^ 2 := by
    have hexp :
        ∑ k ∈ Finset.Icc 1 n, binomProb n k * (1 / (k : ℝ) - 2 / (n : ℝ)) ^ 2 =
          invMoment n 2 - 4 / (n : ℝ) * invMoment n 1 +
            (4 / (n : ℝ) ^ 2) * (∑ k ∈ Finset.Icc 1 n, binomProb n k) := by
      rw [invMoment_eq, invMoment_eq, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_one]; ring
    have hprob_le : ∑ k ∈ Finset.Icc 1 n, binomProb n k ≤ 1 := by
      calc
        ∑ k ∈ Finset.Icc 1 n, binomProb n k
            ≤ ∑ k ∈ Finset.range (n + 1), binomProb n k :=
              sum_Icc_le_sum_range n (binomProb_nonneg n)
        _ = 1 := sum_binomProb n
    rw [hexp]
    have h1 : (4 / (n : ℝ) ^ 2) * (∑ k ∈ Finset.Icc 1 n, binomProb n k) ≤ 4 / (n : ℝ) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ 4 / (n : ℝ) ^ 2 by positivity]
    have hid :
        invMoment n 2 - invMoment n 1 ^ 2 + (invMoment n 1 - 2 / (n : ℝ)) ^ 2 =
          invMoment n 2 - 4 / (n : ℝ) * invMoment n 1 + 4 / (n : ℝ) ^ 2 := by ring
    linarith
  have hquad_lo :
      1 / (n : ℝ) ^ 3 - 1 / ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) ≤
        ∑ k ∈ Finset.Icc 1 n, binomProb n k * (1 / (k : ℝ) - 2 / (n : ℝ)) ^ 2 := by
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        binomProb n k * (4 * ((k : ℝ) - (n : ℝ) / 2) ^ 2 / (n : ℝ) ^ 4) ≤
          binomProb n k * (1 / (k : ℝ) - 2 / (n : ℝ)) ^ 2 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
      have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
      refine mul_le_mul_of_nonneg_left ?_ (binomProb_nonneg n k)
      have hid : (1 / (k : ℝ) - 2 / (n : ℝ)) ^ 2 =
          4 * ((k : ℝ) - (n : ℝ) / 2) ^ 2 / ((n : ℝ) ^ 2 * (k : ℝ) ^ 2) := by
        field_simp [hkpos.ne', hpos.ne']; ring
      rw [hid]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have hk2 : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hk2 (sq_nonneg (n : ℝ))
      linarith [show (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = (n : ℝ) ^ 4 by ring]
    have hsum := Finset.sum_le_sum hterm
    have heval :
        ∑ k ∈ Finset.Icc 1 n, binomProb n k * (4 * ((k : ℝ) - (n : ℝ) / 2) ^ 2 / (n : ℝ) ^ 4) =
          1 / (n : ℝ) ^ 3 - 1 / ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) := by
      rw [sum_Icc_eq_sum_range_sub_zero]
      have h0 :
          ∑ k ∈ Finset.range (n + 1),
              binomProb n k * (4 * ((k : ℝ) - (n : ℝ) / 2) ^ 2 / (n : ℝ) ^ 4) =
            1 / (n : ℝ) ^ 3 := by
        have hpull :
            ∑ k ∈ Finset.range (n + 1),
                binomProb n k * (4 * ((k : ℝ) - (n : ℝ) / 2) ^ 2 / (n : ℝ) ^ 4) =
              (4 / (n : ℝ) ^ 4) *
                ∑ k ∈ Finset.range (n + 1), binomProb n k * ((k : ℝ) - (n : ℝ) / 2) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hpull, sum_binomProb_centered_two]
        field_simp [hpos.ne']
      rw [h0, binomProb_eq]
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_sub]
      field_simp [hpos.ne']; ring
    rw [heval] at hsum
    exact hsum
  have herr_sq : (invMoment n 1 - 2 / (n : ℝ)) ^ 2 ≤ 256 / (n : ℝ) ^ 4 := by
    have habs := abs_invMoment_one_sub_le hn1
    have hsq : (invMoment n 1 - 2 / (n : ℝ)) ^ 2 ≤ (16 / (n : ℝ) ^ 2) ^ 2 := by
      rw [← sq_abs (invMoment n 1 - 2 / (n : ℝ))]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith [show (16 / (n : ℝ) ^ 2) ^ 2 = 256 / (n : ℝ) ^ 4 by ring]
  have h2pow : 1 / ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) ≤ 1 / (n : ℝ) ^ 4 := by
    have hsq2 : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by
      have hnat : n ^ 2 ≤ 2 ^ n := by
        have h4 : 4 ≤ n := by omega
        clear hpos hnr hn1 hvar hquad_lo herr_sq hn
        induction n, h4 using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have h2m : 2 * m + 1 ≤ m ^ 2 := by nlinarith
          have : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
          calc (m + 1) ^ 2 ≤ 2 * m ^ 2 := this
            _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (m + 1) := by ring
      exact_mod_cast hnat
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hsq2 (sq_nonneg (n : ℝ))
    linarith [show (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = (n : ℝ) ^ 4 by ring]
  have hsmall : 257 / (n : ℝ) ^ 4 ≤ 1 / (2 * (n : ℝ) ^ 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right (show (514 : ℝ) ≤ (n : ℝ) by linarith)
      (pow_nonneg hpos.le 3)
    linarith [show (n : ℝ) * (n : ℝ) ^ 3 = (n : ℝ) ^ 4 by ring]
  have h257 : 256 / (n : ℝ) ^ 4 + 1 / (n : ℝ) ^ 4 = 257 / (n : ℝ) ^ 4 := by ring
  have hhalf : 1 / (n : ℝ) ^ 3 - 1 / (2 * (n : ℝ) ^ 3) = 1 / (2 * (n : ℝ) ^ 3) := by ring
  linarith

/-! ### Asymptotic theorems (Eq. 2, Appendix A Eq. A15, Appendix B Eq. B12) -/

/-- `S_1(n) = 2 / n + O(1 / n^2)` (Appendix A, Eq. A15). -/
theorem invMoment_one_asymptotic :
    (fun n : ℕ ↦ invMoment n 1 - 2 / (n : ℝ)) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨16, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg zero_le_one (sq_nonneg (n : ℝ)))]
  have h := abs_invMoment_one_sub_le hn
  linarith [show 16 * (1 / (n : ℝ) ^ 2) = 16 / (n : ℝ) ^ 2 by ring]

/-- `α*(n) = 1 / n + O(1 / n^2)` (Eq. 2 repaired via Appendix A Eq. A10). -/
theorem alphaStar_asymptotic :
    (fun n : ℕ ↦ alphaStar n - 1 / (n : ℝ)) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨8, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg zero_le_one (sq_nonneg (n : ℝ)))]
  have h := abs_alphaStar_sub_inv_le hn
  linarith [show 8 * (1 / (n : ℝ) ^ 2) = 8 / (n : ℝ) ^ 2 by ring]

/-- `S_2(n) = 4 / n^2 + O(1 / n^3)` (Appendix A, Eq. A15). -/
theorem invMoment_two_asymptotic :
    (fun n : ℕ ↦ invMoment n 2 - 4 / (n : ℝ) ^ 2) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨560, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hR : ‖1 / (n : ℝ) ^ 3‖ = 1 / (n : ℝ) ^ 3 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [Real.norm_eq_abs, hR]
  have h := abs_invMoment_two_sub_le hn
  linarith [show 560 * (1 / (n : ℝ) ^ 3) = 560 / (n : ℝ) ^ 3 by ring]

/-- `S_1(n) / √S_2(n) = 1 + O(1 / n)` (Appendix B, Eq. B12). -/
theorem invMoment_one_div_sqrt_invMoment_two_sub_one_isBigO :
    (fun n : ℕ ↦ invMoment n 1 / Real.sqrt (invMoment n 2) - 1) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨100, Filter.eventually_atTop.mpr ⟨300, fun n hn ↦ ?_⟩⟩
  have hn1 : 1 ≤ n := by omega
  have hnr : (300 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hle1 := invMoment_one_div_sqrt_invMoment_two_le_one hn1
  have h1lo : 2 / (n : ℝ) - 16 / (n : ℝ) ^ 2 ≤ invMoment n 1 := by
    have := abs_invMoment_one_sub_le hn1
    rw [abs_le] at this; linarith
  have h2hi : invMoment n 2 ≤ 4 / (n : ℝ) ^ 2 + 560 / (n : ℝ) ^ 3 := invMoment_two_le hn1
  have h2pos := invMoment_pos (p := 2) hn1
  have hsqrt_le : Real.sqrt (invMoment n 2) ≤ 2 / (n : ℝ) + 140 / (n : ℝ) ^ 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hexp : (2 / (n : ℝ) + 140 / (n : ℝ) ^ 2) ^ 2 =
        4 / (n : ℝ) ^ 2 + 560 / (n : ℝ) ^ 3 + 19600 / (n : ℝ) ^ 4 := by ring
    linarith [h2hi, hexp, show (0 : ℝ) ≤ 19600 / (n : ℝ) ^ 4 by positivity]
  have hratio_ge : 1 - 100 / (n : ℝ) ≤ invMoment n 1 / Real.sqrt (invMoment n 2) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr h2pos)]
    have hmul : (1 - 100 / (n : ℝ)) * Real.sqrt (invMoment n 2) ≤
        (1 - 100 / (n : ℝ)) * (2 / (n : ℝ) + 140 / (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by
        have : 100 / (n : ℝ) ≤ 1 := by rw [div_le_one hpos]; linarith
        linarith)
    have hquad : (1 - 100 / (n : ℝ)) * (2 / (n : ℝ) + 140 / (n : ℝ) ^ 2) ≤
        2 / (n : ℝ) - 16 / (n : ℝ) ^ 2 := by
      have hdiff :
          (2 / (n : ℝ) - 16 / (n : ℝ) ^ 2) -
            (1 - 100 / (n : ℝ)) * (2 / (n : ℝ) + 140 / (n : ℝ) ^ 2) =
          (44 * (n : ℝ) + 14000) / (n : ℝ) ^ 3 := by
        field_simp [hpos.ne']; ring
      linarith [hdiff, show (0 : ℝ) ≤ (44 * (n : ℝ) + 14000) / (n : ℝ) ^ 3 by positivity]
    linarith
  have hR : ‖1 / (n : ℝ)‖ = 1 / (n : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [Real.norm_eq_abs, hR, abs_le]
  constructor
  · linarith [show 100 * (1 / (n : ℝ)) = 100 / (n : ℝ) by ring]
  · linarith [show (0 : ℝ) ≤ 100 * (1 / (n : ℝ)) by positivity]

/-- Sharp lower bound `1 - S_1(n) / √S_2(n) ≥ 1 / (40 n)` for `n ≥ 600`. -/
theorem one_sub_invMoment_ratio_ge {n : ℕ} (hn : 600 ≤ n) :
    1 / (40 * (n : ℝ)) ≤ 1 - invMoment n 1 / Real.sqrt (invMoment n 2) := by
  have hn1 : 1 ≤ n := by omega
  have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2pos := invMoment_pos (p := 2) hn1
  have h1pos := invMoment_pos (p := 1) hn1
  have hvar := invMoment_two_sub_sq_invMoment_one_ge hn
  have h2hi : invMoment n 2 ≤ 5 / (n : ℝ) ^ 2 := by
    have h := invMoment_two_le hn1
    have h560 : 560 / (n : ℝ) ^ 3 ≤ 1 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right (show (560 : ℝ) ≤ (n : ℝ) by linarith)
        (sq_nonneg (n : ℝ))
      linarith [show (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 by ring]
    linarith [show 4 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 = 5 / (n : ℝ) ^ 2 by ring]
  have hsqrt2_le : Real.sqrt (invMoment n 2) ≤ 3 / (n : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq : (3 / (n : ℝ)) ^ 2 = 9 / (n : ℝ) ^ 2 := by ring
    have h59 : 5 / (n : ℝ) ^ 2 ≤ 9 / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    linarith
  have h1le : invMoment n 1 ≤ 3 / (n : ℝ) := by
    have h := invMoment_one_le hn1
    have h16 : 16 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith [show 2 / (n : ℝ) + 1 / (n : ℝ) = 3 / (n : ℝ) by ring]
  have hid :
      1 - invMoment n 1 / Real.sqrt (invMoment n 2) =
        (invMoment n 2 - invMoment n 1 ^ 2) /
          (Real.sqrt (invMoment n 2) * (Real.sqrt (invMoment n 2) + invMoment n 1)) := by
    have hs : Real.sqrt (invMoment n 2) ≠ 0 := (Real.sqrt_pos.mpr h2pos).ne'
    have hsum : Real.sqrt (invMoment n 2) + invMoment n 1 ≠ 0 := by positivity
    field_simp [hs, hsum]
    have hdiff : (Real.sqrt (invMoment n 2) - invMoment n 1) *
        (Real.sqrt (invMoment n 2) + invMoment n 1) =
        Real.sqrt (invMoment n 2) ^ 2 - invMoment n 1 ^ 2 := by ring
    rw [hdiff, Real.sq_sqrt h2pos.le]
  rw [hid]
  have hden_le :
      Real.sqrt (invMoment n 2) * (Real.sqrt (invMoment n 2) + invMoment n 1) ≤
        18 / (n : ℝ) ^ 2 := by
    have hsum_le : Real.sqrt (invMoment n 2) + invMoment n 1 ≤ 6 / (n : ℝ) := by
      linarith [show 3 / (n : ℝ) + 3 / (n : ℝ) = 6 / (n : ℝ) by ring]
    calc
      Real.sqrt (invMoment n 2) * (Real.sqrt (invMoment n 2) + invMoment n 1)
          ≤ (3 / (n : ℝ)) * (6 / (n : ℝ)) :=
            mul_le_mul hsqrt2_le hsum_le (by positivity) (by positivity)
      _ = 18 / (n : ℝ) ^ 2 := by ring
  calc
    1 / (40 * (n : ℝ)) ≤ (1 / (2 * (n : ℝ) ^ 3)) / (18 / (n : ℝ) ^ 2) := by
      have heq : (1 / (2 * (n : ℝ) ^ 3)) / (18 / (n : ℝ) ^ 2) = 1 / (36 * (n : ℝ)) := by
        field_simp [hpos.ne']; ring
      rw [heq]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    _ ≤ (invMoment n 2 - invMoment n 1 ^ 2) /
          (Real.sqrt (invMoment n 2) * (Real.sqrt (invMoment n 2) + invMoment n 1)) :=
      (div_le_div_of_nonneg_right hvar (by positivity)).trans
        (div_le_div_of_nonneg_left
          (by linarith [show (0 : ℝ) < 1 / (2 * (n : ℝ) ^ 3) by positivity])
          (by positivity) hden_le)

/-! ### Formalization Note: Eq. (2) missing factor `1 / 2` -/

/-- The literal unscaled sum `(1 / 2^n) ∑_{k=1}^n C(n, k) / k` printed in Eq. (2)
(`main.tex:152`), which omits the factor `1 / 2` present in Appendix A Eq. (A10). -/
noncomputable def unscaledAlphaEq2 (n : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ k ∈ Finset.Icc 1 n, (Nat.choose n k : ℝ) / (k : ℝ)

/-- The unscaled sum in Eq. (2) equals `2 α*(n) = S_1(n)`. -/
theorem unscaledAlphaEq2_eq_two_mul_alphaStar (n : ℕ) :
    unscaledAlphaEq2 n = 2 * alphaStar n := by
  rw [unscaledAlphaEq2, alphaStar_eq_half_invMoment_one, invMoment_eq, Finset.mul_sum]
  have h1 : 2 * ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, binomProb n k / (k : ℝ) ^ 1) =
      ∑ k ∈ Finset.Icc 1 n, binomProb n k / (k : ℝ) := by
    simp [pow_one]
  rw [h1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [binomProb_eq]; ring

/-- Disproof of the literal Eq. (2) asymptotic claim: `(1 / 2^n) ∑_{k=1}^n C(n, k) / k` is
`2 / n + O(1 / n^2)`, not `1 / n + O(1 / n^2)` (`main.tex:152`). -/
theorem unscaledAlphaEq2_not_isBigO :
    ¬ ((fun n : ℕ ↦ unscaledAlphaEq2 n - 1 / (n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)) := by
  intro h
  rw [Asymptotics.isBigO_iff] at h
  rcases h with ⟨C, hC⟩
  rw [Filter.eventually_atTop] at hC
  rcases hC with ⟨N, hN⟩
  let n : ℕ := max (max N 1) (Nat.ceil (|C| + 17))
  have hnN : N ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnC : |C| + 17 ≤ (n : ℝ) := by
    have h1 : Nat.ceil (|C| + 17) ≤ n := le_max_right _ _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hbound := hN n hnN
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg zero_le_one (sq_nonneg (n : ℝ)))] at hbound
  have heq : unscaledAlphaEq2 n = invMoment n 1 := by
    rw [unscaledAlphaEq2_eq_two_mul_alphaStar, alphaStar_eq_half_invMoment_one]; ring
  rw [heq] at hbound
  have hlo : 2 / (n : ℝ) - 16 / (n : ℝ) ^ 2 ≤ invMoment n 1 := by
    have habs := abs_invMoment_one_sub_le hn1
    rw [abs_le] at habs; linarith
  have h1 : 1 / (n : ℝ) - 16 / (n : ℝ) ^ 2 ≤ |invMoment n 1 - 1 / (n : ℝ)| := by
    have hsub : 1 / (n : ℝ) - 16 / (n : ℝ) ^ 2 ≤ invMoment n 1 - 1 / (n : ℝ) := by
      linarith [show 2 / (n : ℝ) - 1 / (n : ℝ) = 1 / (n : ℝ) by ring]
    exact hsub.trans (le_abs_self _)
  have h2 : 1 / (n : ℝ) - 16 / (n : ℝ) ^ 2 ≤ |C| / (n : ℝ) ^ 2 := by
    have hCabs : C * (1 / (n : ℝ) ^ 2) ≤ |C| / (n : ℝ) ^ 2 := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
    linarith
  have h3 : (n : ℝ) ≤ |C| + 16 := by
    have hmul := mul_le_mul_of_nonneg_right h2 (sq_nonneg (n : ℝ))
    have hL : (1 / (n : ℝ) - 16 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 = (n : ℝ) - 16 := by
      field_simp [hpos.ne']
    have hR : (|C| / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 = |C| := by
      field_simp [hpos.ne']
    linarith
  linarith

end Papers.arxiv_2403_15540
