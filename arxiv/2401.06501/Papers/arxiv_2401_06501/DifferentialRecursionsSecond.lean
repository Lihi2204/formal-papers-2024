module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravi Dwivedi, Vivek Sahai, "On the discrete analogues of Appell function $F_2$",
arXiv:2401.06501 (arXiv:2401.06501v1), https://arxiv.org/abs/2401.06501.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06501.Operators

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Multi-Step Contiguous Recursions and Differential Relations for `ℱ₂⁽²⁾`

Multi-step contiguous parameter recursions and first- and second-order Euler `(θ, φ)`
differential recursion relations for the second discrete Appell function `ℱ₂⁽²⁾`
(`arXiv:2401.06501v1`), proved under standard Lean axioms.

## Main declarations

- **Multi-step contiguous recursions**: `discreteAppellF2₂_recursion_add_a`,
  `discreteAppellF2₂_recursion_sub_a`, `discreteAppellF2₂_recursion_add_b₁`,
  `discreteAppellF2₂_recursion_sub_b₁`, `discreteAppellF2₂_recursion_sub_c₁`,
  `discreteAppellF2₂_printed_recursion_sub_c₁_counterexample`.
- **First-order `(θ, φ)` differential relations**: `discreteAppellF2₂_diff_rel_a_add`,
  `discreteAppellF2₂_diff_rel_a_sub`, `discreteAppellF2₂_diff_rel_b₁_add`,
  `discreteAppellF2₂_diff_rel_b₁_sub`, `discreteAppellF2₂_diff_rel_b₂_add`,
  `discreteAppellF2₂_diff_rel_b₂_sub`, `discreteAppellF2₂_diff_rel_c₁_sub`,
  `discreteAppellF2₂_diff_rel_c₁_add`, `discreteAppellF2₂_diff_rel_c₂_sub`,
  `discreteAppellF2₂_diff_rel_c₂_add`.
- **Combined `(θ, φ)` differential recursion relations**:
  all 45 pairwise differential recursions `discreteAppellF2₂_diff_rec_*`.

## Source correspondence

- Section 6, `main.tex` lines 737–806: 5 multi-step contiguous recursions, 10 first-order
  `(θ, φ)` differential relations, and 45 combined differential recursion relations for `ℱ₂⁽²⁾`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators
open Polynomial

/-! ### Section 1: Multi-Step Contiguous Recursions -/

private lemma poch_add_mul_left (c : ℂ) (n : ℕ) :
    c * (ascPochhammer ℂ n).eval (c + 1) = (c + n) * (ascPochhammer ℂ n).eval c := by
  rw [← ascPochhammer_eval_succ_left, ascPochhammer_succ_eval, mul_comm]

private lemma poch_div_sub_one {c : ℂ} (hc : ∀ n : ℕ, c - 1 + (n : ℂ) ≠ 0) (n : ℕ) :
    (c - 1) / (ascPochhammer ℂ n).eval (c - 1) = (c - 1 + n) / (ascPochhammer ℂ n).eval c := by
  rcases n with _ | n'
  · simp
  · have hc0 : c - 1 ≠ 0 := by simpa using hc 0
    have hc' : ∀ j : ℕ, c + (j : ℂ) ≠ 0 := fun j h ↦ hc (j + 1) (by push_cast; linear_combination h)
    have hcm : c + (n' : ℂ) ≠ 0 := hc' n'
    have hpm : (ascPochhammer ℂ n').eval c ≠ 0 := ascPochhammer_eval_ne_zero hc' n'
    rw [ascPochhammer_eval_succ_left (c - 1) n', sub_add_cancel, ascPochhammer_succ_eval]
    push_cast; field_simp [hc0, hcm, hpm]; ring

private def f22Core (b₂ c₂ t : ℂ) (k : ℕ) (x y : ℂ) (m n : ℕ) : ℂ :=
  ((ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-t))) /
    ((ascPochhammer ℂ n).eval c₂ * (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n

private lemma f22Term_eq_core (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) (m n : ℕ) :
    discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k x y (m, n) =
      ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ /
        (ascPochhammer ℂ m).eval c₁) * f22Core b₂ c₂ t k x y m n := by
  simp only [discreteAppellF2₂Term_def, f22Core]; ring

private lemma f22_eq_sum_core (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y =
      ∑ m ∈ Finset.range (t + 1), ∑ n ∈ Finset.range (t + 1),
        ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ /
          (ascPochhammer ℂ m).eval c₁) * f22Core b₂ c₂ (t : ℂ) k x y m n := by
  rw [discreteAppellF2₂_eq_sum_range a b₁ b₂ c₁ c₂ t k hk x y]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
    f22Term_eq_core a b₁ b₂ c₁ c₂ (t : ℂ) k x y m n

private lemma fall_shift_div (t N r k : ℕ) :
    (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) *
        ((-1 : ℂ) ^ (N * k) * (ascPochhammer ℂ (N * k)).eval (-((t : ℂ) - k))) /
        (r.factorial : ℂ) =
      (r + 1 : ℂ) * ((-1 : ℂ) ^ ((N + 1) * k) *
        (ascPochhammer ℂ ((N + 1) * k)).eval (-(t : ℂ))) / ((r + 1).factorial : ℂ) := by
  have h1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (N * k) = (-1 : ℂ) ^ ((N + 1) * k) := by
    rw [← pow_add]; ring_nf
  have h2 : (ascPochhammer ℂ k).eval (-(t : ℂ)) *
      (ascPochhammer ℂ (N * k)).eval (-((t : ℂ) - k)) =
      (ascPochhammer ℂ ((N + 1) * k)).eval (-(t : ℂ)) := by
    rw [show -((t : ℂ) - k) = -(t : ℂ) + k by ring, show (N + 1) * k = k + N * k by ring,
      ascPochhammer_eval_add_nat]
  rw [show (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) *
      ((-1 : ℂ) ^ (N * k) * (ascPochhammer ℂ (N * k)).eval (-((t : ℂ) - k))) =
      ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (N * k)) * ((ascPochhammer ℂ k).eval (-(t : ℂ)) *
        (ascPochhammer ℂ (N * k)).eval (-((t : ℂ) - k))) by ring, h1, h2, Nat.factorial_succ]
  push_cast; field_simp [Nat.cast_add_one_ne_zero r]

private lemma f22_shift_x_sum (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y pref : ℂ) :
    ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * x) * pref *
        discreteAppellF2₂ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ ((t : ℂ) - k) k x y =
      ∑ m ∈ Finset.range (t + 1), ∑ n ∈ Finset.range (t + 1),
        (m : ℂ) * (pref * (ascPochhammer ℂ (m - 1 + n)).eval (a + 1) *
          (ascPochhammer ℂ (m - 1)).eval (b₁ + 1) / (ascPochhammer ℂ (m - 1)).eval (c₁ + 1)) *
          f22Core b₂ c₂ (t : ℂ) k x y m n := by
  by_cases ht : k ≤ t
  · have hsub : ((t : ℂ) - (k : ℂ)) = ((t - k : ℕ) : ℂ) := by rw [Nat.cast_sub ht]
    rw [hsub, discreteAppellF2₂_eq_sum_box _ _ _ _ _ (t - k) k t t hk (Nat.sub_le t k)
      (Nat.sub_le t k) x y, ← hsub, Finset.sum_range_succ]
    have hlast : (∑ n ∈ Finset.range (t + 1), discreteAppellF2₂Term (a + 1) (b₁ + 1) b₂
        (c₁ + 1) c₂ ((t : ℂ) - k) k x y (t, n)) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by
        rw [discreteAppellF2₂Term_def, hsub, ascPochhammer_neg_natCast_mul_eq_zero hk
          (lt_of_lt_of_le (Nat.sub_lt (lt_of_lt_of_le hk ht) hk)
            (le_trans (Nat.le_add_right t n) (Nat.le_mul_of_pos_right (t + n) hk)))]
        simp
    rw [hlast, add_zero, Finset.mul_sum]
    have hrew : (∑ m ∈ Finset.range t, ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * x) *
        pref * ∑ n ∈ Finset.range (t + 1), discreteAppellF2₂Term (a + 1) (b₁ + 1) b₂
          (c₁ + 1) c₂ ((t : ℂ) - k) k x y (m, n)) =
        ∑ m ∈ Finset.range t, ∑ n ∈ Finset.range (t + 1),
          ((m + 1 : ℂ) * (pref * (ascPochhammer ℂ (m + n)).eval (a + 1) *
            (ascPochhammer ℂ m).eval (b₁ + 1) / (ascPochhammer ℂ m).eval (c₁ + 1)) *
            f22Core b₂ c₂ (t : ℂ) k x y (m + 1) n) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [f22Term_eq_core]; have hsh := fall_shift_div t (m + n) m k
      rw [show m + n + 1 = m + 1 + n by ring] at hsh
      simp only [f22Core, pow_succ' x m]
      calc
        _ = (pref * (ascPochhammer ℂ (m + n)).eval (a + 1) * (ascPochhammer ℂ m).eval (b₁ + 1) /
              (ascPochhammer ℂ m).eval (c₁ + 1)) * ((ascPochhammer ℂ n).eval b₂ /
              ((ascPochhammer ℂ n).eval c₂ * (n.factorial : ℂ)) * (x * x ^ m) * y ^ n) *
            (((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * ((-1 : ℂ) ^ ((m + n) * k) *
              (ascPochhammer ℂ ((m + n) * k)).eval (-((t : ℂ) - k)))) / (m.factorial : ℂ)) := by
              ring
        _ = _ := by rw [hsh]; ring
    rw [hrew]; symm; rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Nat.add_sub_cancel]; push_cast; ring
  · have hz : (ascPochhammer ℂ k).eval (-(t : ℂ)) = 0 := by
      simpa using ascPochhammer_neg_natCast_mul_eq_zero (t := t) (m := 1) hk
        (by simpa using lt_of_not_ge ht)
    rw [hz]; simp only [mul_zero, zero_mul]
    symm; rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
    have hzmn : (ascPochhammer ℂ ((m + 1 + n) * k)).eval (-(t : ℂ)) = 0 :=
      ascPochhammer_neg_natCast_mul_eq_zero hk
        (lt_of_lt_of_le (lt_of_not_ge ht)
          (Nat.le_mul_of_pos_left k (Nat.add_pos_left (Nat.succ_pos m) n)))
    simp only [f22Core, hzmn]; ring

private lemma f22_y_sum_core (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * b₂ * y / c₂) *
        discreteAppellF2₂ (a + 1) b₁ (b₂ + 1) c₁ (c₂ + 1) ((t : ℂ) - k) k x y =
      ∑ m ∈ Finset.range (t + 1), ∑ n ∈ Finset.range (t + 1),
        (n : ℂ) * ((ascPochhammer ℂ (m + (n - 1))).eval (a + 1) *
          (ascPochhammer ℂ m).eval b₁ / (ascPochhammer ℂ m).eval c₁) *
          f22Core b₂ c₂ (t : ℂ) k x y m n := by
  by_cases ht : k ≤ t
  · have hsub : ((t : ℂ) - (k : ℂ)) = ((t - k : ℕ) : ℂ) := by rw [Nat.cast_sub ht]
    rw [hsub, discreteAppellF2₂_eq_sum_box _ _ _ _ _ (t - k) k t t hk (Nat.sub_le t k)
      (Nat.sub_le t k) x y, ← hsub, Finset.mul_sum]
    have hrew : (∑ m ∈ Finset.range (t + 1), ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) *
        b₂ * y / c₂) * ∑ n ∈ Finset.range (t + 1), discreteAppellF2₂Term (a + 1) b₁ (b₂ + 1) c₁
          (c₂ + 1) ((t : ℂ) - k) k x y (m, n)) =
        ∑ m ∈ Finset.range (t + 1), ∑ n ∈ Finset.range t,
          ((n + 1 : ℂ) * ((ascPochhammer ℂ (m + n)).eval (a + 1) *
            (ascPochhammer ℂ m).eval b₁ / (ascPochhammer ℂ m).eval c₁) *
            f22Core b₂ c₂ (t : ℂ) k x y m (n + 1)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_range_succ]
      have hlast : discreteAppellF2₂Term (a + 1) b₁ (b₂ + 1) c₁ (c₂ + 1)
          ((t : ℂ) - k) k x y (m, t) = 0 := by
        rw [discreteAppellF2₂Term_def, hsub, ascPochhammer_neg_natCast_mul_eq_zero hk
          (lt_of_lt_of_le (Nat.sub_lt (lt_of_lt_of_le hk ht) hk)
            (le_trans (Nat.le_add_left t m) (Nat.le_mul_of_pos_right (m + t) hk)))]
        simp
      rw [hlast, add_zero, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [f22Term_eq_core]; have hsh := fall_shift_div t (m + n) n k
      rw [show m + n + 1 = m + (n + 1) by ring] at hsh
      have hb := (ascPochhammer_eval_succ_left b₂ n).symm
      have hc := (ascPochhammer_eval_succ_left c₂ n).symm
      simp only [f22Core, pow_succ' y n]
      calc
        _ = ((ascPochhammer ℂ (m + n)).eval (a + 1) * (ascPochhammer ℂ m).eval b₁ /
              (ascPochhammer ℂ m).eval c₁) * ((b₂ * (ascPochhammer ℂ n).eval (b₂ + 1)) /
              ((c₂ * (ascPochhammer ℂ n).eval (c₂ + 1)) * (m.factorial : ℂ)) * x ^ m *
              (y * y ^ n)) * (((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) *
              ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-((t : ℂ) - k)))) /
              (n.factorial : ℂ)) := by ring
        _ = _ := by rw [hsh, hb, hc]; ring
    rw [hrew]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    symm; rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; simp only [Nat.add_sub_cancel]; push_cast; ring
  · have hz : (ascPochhammer ℂ k).eval (-(t : ℂ)) = 0 := by
      simpa using ascPochhammer_neg_natCast_mul_eq_zero (t := t) (m := 1) hk
        (by simpa using lt_of_not_ge ht)
    rw [hz]; simp only [mul_zero, zero_mul, zero_div]
    symm; refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hzmn : (ascPochhammer ℂ ((m + (n + 1)) * k)).eval (-(t : ℂ)) = 0 :=
      ascPochhammer_neg_natCast_mul_eq_zero hk
        (lt_of_lt_of_le (lt_of_not_ge ht)
          (Nat.le_mul_of_pos_left k (Nat.add_pos_right m (Nat.succ_pos n))))
    simp only [f22Core, hzmn]; ring

private lemma f22_step_add_a (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k x y =
      discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y +
        ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * b₁ * x / c₁) *
          discreteAppellF2₂ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ ((t : ℂ) - k) k x y +
        ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * b₂ * y / c₂) *
          discreteAppellF2₂ (a + 1) b₁ (b₂ + 1) c₁ (c₂ + 1) ((t : ℂ) - k) k x y := by
  have hx := f22_shift_x_sum a b₁ b₂ c₁ c₂ t k hk x y (b₁ / c₁)
  have hy := f22_y_sum_core a b₁ b₂ c₁ c₂ t k hk x y
  rw [add_assoc, show ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * b₁ * x / c₁) *
      discreteAppellF2₂ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ ((t : ℂ) - k) k x y =
      ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * x) * (b₁ / c₁) *
        discreteAppellF2₂ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ ((t : ℂ) - k) k x y by ring,
    hx, hy, f22_eq_sum_core (a + 1) b₁ b₂ c₁ c₂ t k hk x y,
    f22_eq_sum_core a b₁ b₂ c₁ c₂ t k hk x y, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hdiff : ∀ j : ℕ, (ascPochhammer ℂ (j + 1)).eval (a + 1) =
      (ascPochhammer ℂ (j + 1)).eval a + (j + 1 : ℂ) * (ascPochhammer ℂ j).eval (a + 1) :=
    fun j ↦ by rw [ascPochhammer_succ_eval, ascPochhammer_eval_succ_left]; ring
  rcases m with _ | m' <;> rcases n with _ | n'
  · simp
  · simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_sub_cancel]
    rw [hdiff n']; push_cast; ring
  · simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    rw [hdiff m', ascPochhammer_eval_succ_left b₁ m', ascPochhammer_eval_succ_left c₁ m']
    push_cast; ring
  · simp only [Nat.add_sub_cancel]
    rw [show m' + 1 + (n' + 1) = (m' + 1 + n') + 1 by ring, hdiff (m' + 1 + n'),
      show m' + (n' + 1) = m' + 1 + n' by ring,
      ascPochhammer_eval_succ_left b₁ m', ascPochhammer_eval_succ_left c₁ m']
    push_cast; ring

/-- First multi-step contiguous recursion for `ℱ₂⁽²⁾`: shifting `a` to `a + s`. -/
theorem discreteAppellF2₂_recursion_add_a (s : ℕ) (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    discreteAppellF2₂ (a + s) b₁ b₂ c₁ c₂ (t : ℂ) k x y =
      discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y +
        ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * b₁ * x / c₁) *
          ∑ r ∈ Finset.Icc 1 s, discreteAppellF2₂ (a + r) (b₁ + 1) b₂ (c₁ + 1) c₂
            ((t : ℂ) - k) k x y +
        ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * b₂ * y / c₂) *
          ∑ r ∈ Finset.Icc 1 s, discreteAppellF2₂ (a + r) b₁ (b₂ + 1) c₁ (c₂ + 1)
            ((t : ℂ) - k) k x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      f22_step_add_a (a + s) b₁ b₂ c₁ c₂ t k hk x y, ih,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 s),
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 s)]
    push_cast; ring

/-- Second multi-step contiguous recursion for `ℱ₂⁽²⁾`: shifting `a` to `a - s`. -/
theorem discreteAppellF2₂_recursion_sub_a (s : ℕ) (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    discreteAppellF2₂ (a - s) b₁ b₂ c₁ c₂ (t : ℂ) k x y =
      discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y -
        ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * b₁ * x / c₁) *
          ∑ r ∈ Finset.range s, discreteAppellF2₂ (a - r) (b₁ + 1) b₂ (c₁ + 1) c₂
            ((t : ℂ) - k) k x y -
        ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * b₂ * y / c₂) *
          ∑ r ∈ Finset.range s, discreteAppellF2₂ (a - r) b₁ (b₂ + 1) c₁ (c₂ + 1)
            ((t : ℂ) - k) k x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := f22_step_add_a (a - (s + 1 : ℕ)) b₁ b₂ c₁ c₂ t k hk x y
    rw [show a - ((s + 1 : ℕ) : ℂ) + 1 = a - (s : ℂ) by push_cast; ring] at hstep
    rw [Finset.sum_range_succ, Finset.sum_range_succ]; linear_combination ih - hstep

private lemma f22_step_add_b₁ (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    discreteAppellF2₂ a (b₁ + 1) b₂ c₁ c₂ (t : ℂ) k x y =
      discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y +
        ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * a * x / c₁) *
          discreteAppellF2₂ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ ((t : ℂ) - k) k x y := by
  have hx := f22_shift_x_sum a b₁ b₂ c₁ c₂ t k hk x y (a / c₁)
  rw [show ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * a * x / c₁) *
      discreteAppellF2₂ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ ((t : ℂ) - k) k x y =
      ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * x) * (a / c₁) *
        discreteAppellF2₂ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ ((t : ℂ) - k) k x y by ring,
    hx, f22_eq_sum_core a (b₁ + 1) b₂ c₁ c₂ t k hk x y,
    f22_eq_sum_core a b₁ b₂ c₁ c₂ t k hk x y, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rcases m with _ | m'
  · simp
  · have hb : (ascPochhammer ℂ (m' + 1)).eval (b₁ + 1) = (ascPochhammer ℂ (m' + 1)).eval b₁ +
        (m' + 1 : ℂ) * (ascPochhammer ℂ m').eval (b₁ + 1) := by
      rw [ascPochhammer_succ_eval, ascPochhammer_eval_succ_left]; ring
    simp only [Nat.add_sub_cancel]
    rw [hb, show m' + 1 + n = m' + n + 1 by ring, ascPochhammer_eval_succ_left a (m' + n),
      ascPochhammer_eval_succ_left c₁ m']; push_cast; ring

/-- Third multi-step contiguous recursion for `ℱ₂⁽²⁾`: shifting `b₁` to `b₁ + s`. -/
theorem discreteAppellF2₂_recursion_add_b₁ (s : ℕ) (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    discreteAppellF2₂ a (b₁ + s) b₂ c₁ c₂ (t : ℂ) k x y =
      discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y +
        ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * a * x / c₁) *
          ∑ r ∈ Finset.Icc 1 s, discreteAppellF2₂ (a + 1) (b₁ + r) b₂ (c₁ + 1) c₂
            ((t : ℂ) - k) k x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      f22_step_add_b₁ a (b₁ + s) b₂ c₁ c₂ t k hk x y, ih,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 s)]
    push_cast; ring

/-- Fourth multi-step contiguous recursion for `ℱ₂⁽²⁾`: shifting `b₁` to `b₁ - s`. -/
theorem discreteAppellF2₂_recursion_sub_b₁ (s : ℕ) (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    discreteAppellF2₂ a (b₁ - s) b₂ c₁ c₂ (t : ℂ) k x y =
      discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y -
        ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * a * x / c₁) *
          ∑ r ∈ Finset.range s, discreteAppellF2₂ (a + 1) (b₁ - r) b₂ (c₁ + 1) c₂
            ((t : ℂ) - k) k x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := f22_step_add_b₁ a (b₁ - (s + 1 : ℕ)) b₂ c₁ c₂ t k hk x y
    rw [show b₁ - ((s + 1 : ℕ) : ℂ) + 1 = b₁ - (s : ℂ) by push_cast; ring] at hstep
    rw [Finset.sum_range_succ]; linear_combination ih - hstep

private lemma f22_step_sub_c₁ (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    discreteAppellF2₂ a b₁ b₂ (c₁ - 1) c₂ (t : ℂ) k x y =
      discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y +
        (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * a * b₁ * x *
          discreteAppellF2₂ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ ((t : ℂ) - k) k x y /
            ((c₁ - 1) * c₁) := by
  have hx := f22_shift_x_sum a b₁ b₂ c₁ c₂ t k hk x y (a * b₁ / ((c₁ - 1) * c₁))
  rw [show (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * a * b₁ * x *
      discreteAppellF2₂ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ ((t : ℂ) - k) k x y / ((c₁ - 1) * c₁) =
      ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * x) * (a * b₁ / ((c₁ - 1) * c₁)) *
        discreteAppellF2₂ (a + 1) (b₁ + 1) b₂ (c₁ + 1) c₂ ((t : ℂ) - k) k x y by ring,
    hx, f22_eq_sum_core a b₁ b₂ (c₁ - 1) c₂ t k hk x y,
    f22_eq_sum_core a b₁ b₂ c₁ c₂ t k hk x y, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rcases m with _ | m'
  · simp
  · have hc0 : c₁ - 1 ≠ 0 := by simpa using hc₁ 0
    have hinv : 1 / (ascPochhammer ℂ (m' + 1)).eval (c₁ - 1) =
        1 / (ascPochhammer ℂ (m' + 1)).eval c₁ +
          (m' + 1 : ℂ) / ((c₁ - 1) * (ascPochhammer ℂ (m' + 1)).eval c₁) := by
      refine mul_left_cancel₀ hc0 ?_
      calc
        _ = (c₁ - 1) / (ascPochhammer ℂ (m' + 1)).eval (c₁ - 1) := by ring
        _ = (c₁ - 1 + ↑(m' + 1)) / (ascPochhammer ℂ (m' + 1)).eval c₁ :=
          poch_div_sub_one hc₁ (m' + 1)
        _ = (c₁ - 1) / (ascPochhammer ℂ (m' + 1)).eval c₁ +
              (↑m' + 1) / (ascPochhammer ℂ (m' + 1)).eval c₁ := by push_cast; rw [add_div]
        _ = _ := by rw [mul_add, mul_one_div, mul_div_assoc', mul_div_mul_left _ _ hc0]
    simp only [Nat.add_sub_cancel]
    calc
      _ = ((ascPochhammer ℂ (m' + 1 + n)).eval a * (ascPochhammer ℂ (m' + 1)).eval b₁) *
            (1 / (ascPochhammer ℂ (m' + 1)).eval (c₁ - 1)) *
            f22Core b₂ c₂ (t : ℂ) k x y (m' + 1) n := by ring
      _ = _ := by
        rw [hinv, show m' + 1 + n = m' + n + 1 by ring, ascPochhammer_eval_succ_left a (m' + n),
          ascPochhammer_eval_succ_left b₁ m', ascPochhammer_eval_succ_left c₁ m']
        simp only [div_eq_mul_inv, mul_inv]; push_cast; ring

/-- Repaired fifth multi-step contiguous recursion for `ℱ₂⁽²⁾`: shifting `c₁` to `c₁ - s`
(omitting the spurious `y`-sum printed in the source). -/
theorem discreteAppellF2₂_recursion_sub_c₁ (s : ℕ) (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ - (s : ℂ) + (m : ℂ) ≠ 0) (x y : ℂ) :
    discreteAppellF2₂ a b₁ b₂ (c₁ - s) c₂ (t : ℂ) k x y =
      discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y +
        (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * a * b₁ * x *
          ∑ r ∈ Finset.Icc 1 s, discreteAppellF2₂ (a + 1) (b₁ + 1) b₂ (c₁ + 2 - r) c₂
            ((t : ℂ) - k) k x y / ((c₁ - r) * (c₁ - r + 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hc_prev : ∀ m : ℕ, c₁ - (s : ℂ) + (m : ℂ) ≠ 0 := fun m h ↦
      hc₁ (m + 1) (by push_cast; linear_combination h)
    have hc_step : ∀ m : ℕ, (c₁ - (s : ℂ)) - 1 + (m : ℂ) ≠ 0 := fun m h ↦
      hc₁ m (by push_cast; linear_combination h)
    have hstep := f22_step_sub_c₁ a b₁ b₂ (c₁ - s) c₂ t k hk hc_step x y
    rw [show c₁ - ((s + 1 : ℕ) : ℂ) = (c₁ - (s : ℂ)) - 1 by push_cast; ring, hstep, ih hc_prev,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 s),
      show c₁ - (s : ℂ) + 1 = c₁ + 2 - ((s + 1 : ℕ) : ℂ) by push_cast; ring,
      show ((c₁ - (s : ℂ)) - 1) * (c₁ - (s : ℂ)) =
        (c₁ - ((s + 1 : ℕ) : ℂ)) * (c₁ - ((s + 1 : ℕ) : ℂ) + 1) by push_cast; ring]
    ring

/-- Explicit counterexample showing that the printed `y`-sum makes the fifth recursion for
`ℱ₂⁽²⁾` false under all standing assumptions (`‖x‖ + ‖y‖ < 1`). -/
theorem discreteAppellF2₂_printed_recursion_sub_c₁_counterexample :
    (∀ m : ℕ, (3 : ℂ) - (1 : ℕ) + (m : ℂ) ≠ 0) ∧
      ‖(0 : ℂ)‖ + ‖(1 / 4 : ℂ)‖ < 1 ∧
      discreteAppellF2₂ 1 1 1 (3 - (1 : ℕ)) 1 (1 : ℕ) 1 0 (1 / 4) ≠
        discreteAppellF2₂ 1 1 1 3 1 (1 : ℕ) 1 0 (1 / 4) +
          (-1 : ℂ) ^ 1 * (ascPochhammer ℂ 1).eval (-((1 : ℕ) : ℂ)) * 1 * 1 * 0 *
            (∑ r ∈ Finset.Icc (1 : ℕ) 1,
              discreteAppellF2₂ (1 + 1) (1 + 1) 1 (3 + 2 - (r : ℂ)) 1
                (((1 : ℕ) : ℂ) - 1) 1 0 (1 / 4) / ((3 - (r : ℂ)) * (3 - (r : ℂ) + 1))) +
          (-1 : ℂ) ^ 1 * (ascPochhammer ℂ 1).eval (-((1 : ℕ) : ℂ)) * 1 * 1 * (1 / 4) *
            (∑ r ∈ Finset.Icc (1 : ℕ) 1,
              discreteAppellF2₂ (1 + 1) 1 (1 + 1) (3 + 2 - (r : ℂ)) 1
                (((1 : ℕ) : ℂ) - 1) 1 0 (1 / 4) / ((3 - (r : ℂ)) * (3 - (r : ℂ) + 1))) := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro m hm
    have hre := congrArg Complex.re hm
    simp only [Complex.sub_re, Complex.natCast_re, Complex.add_re, Complex.zero_re] at hre
    norm_num at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  · have heval : ∀ c : ℂ, discreteAppellF2₂ 1 1 1 c 1 (1 : ℕ) 1 0 (1 / 4) = 5 / 4 := by
      intro c
      rw [discreteAppellF2₂_eq_sum_range _ _ _ _ _ 1 1 le_rfl 0 (1 / 4)]
      simp [Finset.sum_range_succ, discreteAppellF2₂Term_def]; norm_num
    have hzero : discreteAppellF2₂ 2 1 2 4 1 (0 : ℕ) 1 0 (1 / 4) = 1 := by
      rw [discreteAppellF2₂_eq_sum_range _ _ _ _ _ 0 1 le_rfl 0 (1 / 4)]
      simp [discreteAppellF2₂Term_def]
    rw [heval (3 - (1 : ℕ)), heval 3]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, mul_zero, zero_mul, add_zero]
    rw [show (1 : ℂ) - 1 = ((0 : ℕ) : ℂ) by norm_num,
      show discreteAppellF2₂ (1 + 1) 1 (1 + 1) (3 + 2 - 1) 1 ((0 : ℕ) : ℂ) 1 0 (1 / 4) = 1
        from by convert hzero using 2 <;> norm_num]
    norm_num

/-! ### Section 2: First-Order `(θ, φ)` Differential Relations -/

private def linOp (α β γ : ℂ) (G : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  α * G x y + β * eulerThetaX G x y + γ * eulerPhiY G x y

private lemma rw_tp (c : ℂ) (G : ℂ → ℂ → ℂ) : eulerShiftThetaPhi c G = linOp c 1 1 G :=
  funext fun _ ↦ funext fun _ ↦ by simp only [eulerShiftThetaPhi_apply, linOp, one_mul]

private lemma rw_t (c : ℂ) (G : ℂ → ℂ → ℂ) : eulerShiftTheta c G = linOp c 1 0 G :=
  funext fun _ ↦ funext fun _ ↦ by
    simp only [eulerShiftTheta_apply, linOp, one_mul, zero_mul, add_zero]

private lemma rw_p (c : ℂ) (G : ℂ → ℂ → ℂ) : eulerShiftPhi c G = linOp c 0 1 G :=
  funext fun _ ↦ funext fun _ ↦ by
    simp only [eulerShiftPhi_apply, linOp, one_mul, zero_mul, add_zero]

private lemma linOp_const_mul (α β γ c : ℂ) (G : ℂ → ℂ → ℂ) (x y : ℂ) :
    linOp α β γ (fun u v ↦ c * G u v) x y = c * linOp α β γ G x y := by
  simp only [linOp, eulerThetaX_const_mul, eulerPhiY_const_mul]; ring

private lemma linOp_sum_pow (α β γ : ℂ) (s₁ s₂ : Finset ℕ) (C : ℕ → ℕ → ℂ) (x y : ℂ) :
    linOp α β γ (fun u v ↦ ∑ m ∈ s₁, ∑ n ∈ s₂, C m n * u ^ m * v ^ n) x y =
      ∑ m ∈ s₁, ∑ n ∈ s₂, ((α + β * m + γ * n) * C m n) * x ^ m * y ^ n := by
  rw [linOp, eulerThetaX_sum_pow, eulerPhiY_sum_pow, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; ring

private lemma f22_eq_sum_pow (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) :
    (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u v) =
      fun u v ↦ ∑ m ∈ Finset.range (t + 1), ∑ n ∈ Finset.range (t + 1),
        (discreteAppellF2₂Term a b₁ b₂ c₁ c₂ (t : ℂ) k 1 1 (m, n)) * u ^ m * v ^ n := by
  ext u v
  rw [discreteAppellF2₂_eq_sum_range a b₁ b₂ c₁ c₂ t k hk u v]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [discreteAppellF2₂Term_def, one_pow, mul_one]

private lemma f22_linOp_comm (α₁ β₁ γ₁ α₂ β₂ γ₂ a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    linOp α₁ β₁ γ₁ (fun u v ↦ linOp α₂ β₂ γ₂
        (fun p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k p q) u v) x y =
      linOp α₂ β₂ γ₂ (fun u v ↦ linOp α₁ β₁ γ₁
        (fun p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k p q) u v) x y := by
  rw [f22_eq_sum_pow a b₁ b₂ c₁ c₂ t k hk]
  have h1 : ∀ c₁' c₂' c₃', (fun u v ↦ linOp c₁' c₂' c₃' (fun p q ↦ ∑ m ∈ Finset.range (t + 1),
      ∑ n ∈ Finset.range (t + 1),
        discreteAppellF2₂Term a b₁ b₂ c₁ c₂ (t : ℂ) k 1 1 (m, n) * p ^ m * q ^ n) u v) =
      fun u v ↦ ∑ m ∈ Finset.range (t + 1), ∑ n ∈ Finset.range (t + 1),
        ((c₁' + c₂' * m + c₃' * n) *
          discreteAppellF2₂Term a b₁ b₂ c₁ c₂ (t : ℂ) k 1 1 (m, n)) * u ^ m * v ^ n :=
    fun _ _ _ ↦ funext fun u ↦ funext fun v ↦ linOp_sum_pow _ _ _ _ _ _ u v
  rw [h1 α₂ β₂ γ₂, h1 α₁ β₁ γ₁, linOp_sum_pow, linOp_sum_pow]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring

private lemma f22_mul_eq_linOp_of {s α β γ a₁ b₁₁ b₂₁ c₁₁ c₂₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ : ℂ}
    {t k : ℕ} (hk : 1 ≤ k) (x y : ℂ)
    (h : ∀ m n : ℕ,
      s * discreteAppellF2₂Term a₁ b₁₁ b₂₁ c₁₁ c₂₁ (t : ℂ) k x y (m, n) =
        (α + β * (m : ℂ) + γ * (n : ℂ)) *
          discreteAppellF2₂Term a₂ b₁₂ b₂₂ c₁₂ c₂₂ (t : ℂ) k x y (m, n)) :
    s * discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ (t : ℂ) k x y =
      linOp α β γ (fun u v ↦
        discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ (t : ℂ) k u v) x y := by
  rw [f22_eq_sum_pow a₂ b₁₂ b₂₂ c₁₂ c₂₂ t k hk, linOp_sum_pow,
    discreteAppellF2₂_eq_sum_range a₁ b₁₁ b₂₁ c₁₁ c₂₁ t k hk x y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [h m n]; simp only [discreteAppellF2₂Term_def, one_pow, mul_one]; ring

/-- First-order differential relation `a ℱ₂⁽²⁾(a + 1) = (a + θ + φ) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rel_a_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    a * discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k x y =
      eulerShiftThetaPhi a (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u v) x y := by
  rw [rw_tp]
  refine f22_mul_eq_linOp_of hk x y fun m n ↦ ?_
  have hp := poch_add_mul_left a (m + n)
  simp only [f22Term_eq_core]
  rw [show a * ((ascPochhammer ℂ (m + n)).eval (a + 1) * (ascPochhammer ℂ m).eval b₁ /
      (ascPochhammer ℂ m).eval c₁ * f22Core b₂ c₂ (t : ℂ) k x y m n) =
      (a * (ascPochhammer ℂ (m + n)).eval (a + 1)) * (ascPochhammer ℂ m).eval b₁ /
      (ascPochhammer ℂ m).eval c₁ * f22Core b₂ c₂ (t : ℂ) k x y m n by ring, hp]
  push_cast; ring

/-- First-order differential relation `(a - 1 + θ + φ) ℱ₂⁽²⁾(a - 1) = (a - 1) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rel_a_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    eulerShiftThetaPhi (a - 1)
        (fun u v ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ (t : ℂ) k u v) x y =
      (a - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y := by
  simpa [sub_add_cancel] using
    (discreteAppellF2₂_diff_rel_a_add (a - 1) b₁ b₂ c₁ c₂ t k hk x y).symm

/-- First-order differential relation `b₁ ℱ₂⁽²⁾(b₁ + 1) = (b₁ + θ) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rel_b₁_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    b₁ * discreteAppellF2₂ a (b₁ + 1) b₂ c₁ c₂ (t : ℂ) k x y =
      eulerShiftTheta b₁ (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u v) x y := by
  rw [rw_t]
  refine f22_mul_eq_linOp_of hk x y fun m n ↦ ?_
  have hp := poch_add_mul_left b₁ m
  simp only [f22Term_eq_core]
  rw [show b₁ * ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval (b₁ + 1) /
      (ascPochhammer ℂ m).eval c₁ * f22Core b₂ c₂ (t : ℂ) k x y m n) =
      ((ascPochhammer ℂ (m + n)).eval a * (b₁ * (ascPochhammer ℂ m).eval (b₁ + 1)) /
      (ascPochhammer ℂ m).eval c₁ * f22Core b₂ c₂ (t : ℂ) k x y m n) by ring, hp]
  ring

/-- First-order differential relation `(b₁ - 1 + θ) ℱ₂⁽²⁾(b₁ - 1) = (b₁ - 1) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rel_b₁_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    eulerShiftTheta (b₁ - 1)
        (fun u v ↦ discreteAppellF2₂ a (b₁ - 1) b₂ c₁ c₂ (t : ℂ) k u v) x y =
      (b₁ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y := by
  simpa [sub_add_cancel] using
    (discreteAppellF2₂_diff_rel_b₁_add a (b₁ - 1) b₂ c₁ c₂ t k hk x y).symm

/-- First-order differential relation `b₂ ℱ₂⁽²⁾(b₂ + 1) = (b₂ + φ) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rel_b₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    b₂ * discreteAppellF2₂ a b₁ (b₂ + 1) c₁ c₂ (t : ℂ) k x y =
      eulerShiftPhi b₂ (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u v) x y := by
  rw [rw_p]
  refine f22_mul_eq_linOp_of hk x y fun m n ↦ ?_
  have hp := poch_add_mul_left b₂ n
  simp only [f22Term_eq_core, f22Core]
  rw [show b₂ * ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ /
      (ascPochhammer ℂ m).eval c₁ * ((ascPochhammer ℂ n).eval (b₂ + 1) *
      ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-(t : ℂ))) /
      ((ascPochhammer ℂ n).eval c₂ * (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)) =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ /
      (ascPochhammer ℂ m).eval c₁ * ((b₂ * (ascPochhammer ℂ n).eval (b₂ + 1)) *
      ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-(t : ℂ))) /
      ((ascPochhammer ℂ n).eval c₂ * (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    by ring, hp]
  ring

/-- First-order differential relation `(b₂ - 1 + φ) ℱ₂⁽²⁾(b₂ - 1) = (b₂ - 1) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rel_b₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    eulerShiftPhi (b₂ - 1)
        (fun u v ↦ discreteAppellF2₂ a b₁ (b₂ - 1) c₁ c₂ (t : ℂ) k u v) x y =
      (b₂ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y := by
  simpa [sub_add_cancel] using
    (discreteAppellF2₂_diff_rel_b₂_add a b₁ (b₂ - 1) c₁ c₂ t k hk x y).symm

/-- First-order differential relation `(c₁ - 1) ℱ₂⁽²⁾(c₁ - 1) = (c₁ - 1 + θ) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rel_c₁_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    (c₁ - 1) * discreteAppellF2₂ a b₁ b₂ (c₁ - 1) c₂ (t : ℂ) k x y =
      eulerShiftTheta (c₁ - 1)
        (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u v) x y := by
  rw [rw_t]
  refine f22_mul_eq_linOp_of hk x y fun m n ↦ ?_
  have hp := poch_div_sub_one hc₁ m
  simp only [f22Term_eq_core]
  rw [show (c₁ - 1) * ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ /
      (ascPochhammer ℂ m).eval (c₁ - 1) * f22Core b₂ c₂ (t : ℂ) k x y m n) =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      ((c₁ - 1) / (ascPochhammer ℂ m).eval (c₁ - 1)) * f22Core b₂ c₂ (t : ℂ) k x y m n by ring,
    hp]
  ring

/-- First-order differential relation `(c₁ + θ) ℱ₂⁽²⁾(c₁ + 1) = c₁ ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rel_c₁_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftTheta c₁
        (fun u v ↦ discreteAppellF2₂ a b₁ b₂ (c₁ + 1) c₂ (t : ℂ) k u v) x y =
      c₁ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y := by
  simpa [add_sub_cancel_right] using
    (discreteAppellF2₂_diff_rel_c₁_sub a b₁ b₂ (c₁ + 1) c₂ t k hk
      (fun m ↦ by simpa [add_sub_cancel_right] using hc₁ m) x y).symm

/-- First-order differential relation `(c₂ - 1) ℱ₂⁽²⁾(c₂ - 1) = (c₂ - 1 + φ) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rel_c₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    (c₂ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ (c₂ - 1) (t : ℂ) k x y =
      eulerShiftPhi (c₂ - 1)
        (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u v) x y := by
  rw [rw_p]
  refine f22_mul_eq_linOp_of hk x y fun m n ↦ ?_
  have hp := poch_div_sub_one hc₂ n
  simp only [f22Term_eq_core, f22Core]
  rw [show (c₂ - 1) * ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ /
      (ascPochhammer ℂ m).eval c₁ * ((ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-(t : ℂ))) /
      ((ascPochhammer ℂ n).eval (c₂ - 1) * (m.factorial : ℂ) * (n.factorial : ℂ)) *
      x ^ m * y ^ n)) =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ /
      (ascPochhammer ℂ m).eval c₁ * ((ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-(t : ℂ))) *
      ((c₂ - 1) / (ascPochhammer ℂ n).eval (c₂ - 1)) /
      ((m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n) by ring, hp]
  ring

/-- First-order differential relation `(c₂ + φ) ℱ₂⁽²⁾(c₂ + 1) = c₂ ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rel_c₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftPhi c₂
        (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ (c₂ + 1) (t : ℂ) k u v) x y =
      c₂ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y := by
  simpa [add_sub_cancel_right] using
    (discreteAppellF2₂_diff_rel_c₂_sub a b₁ b₂ c₁ (c₂ + 1) t k hk
      (fun n ↦ by simpa [add_sub_cancel_right] using hc₂ n) x y).symm

/-! ### Section 3: Combined `(θ, φ)` Differential Recursion Relations -/

private lemma rel_a_add {a b₁ b₂ c₁ c₂ : ℂ} {t k : ℕ} (hk : 1 ≤ k) (u v : ℂ) :
    a * discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k u v =
      linOp a 1 1 (fun s w ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k s w) u v := by
  rw [← rw_tp]; exact discreteAppellF2₂_diff_rel_a_add a b₁ b₂ c₁ c₂ t k hk u v

private lemma rel_a_sub {a b₁ b₂ c₁ c₂ : ℂ} {t k : ℕ} (hk : 1 ≤ k) (u v : ℂ) :
    linOp (a - 1) 1 1 (fun s w ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ (t : ℂ) k s w) u v =
      (a - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u v := by
  rw [← rw_tp]; exact discreteAppellF2₂_diff_rel_a_sub a b₁ b₂ c₁ c₂ t k hk u v

private lemma rel_b₁_add {a b₁ b₂ c₁ c₂ : ℂ} {t k : ℕ} (hk : 1 ≤ k) (u v : ℂ) :
    b₁ * discreteAppellF2₂ a (b₁ + 1) b₂ c₁ c₂ (t : ℂ) k u v =
      linOp b₁ 1 0 (fun s w ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k s w) u v := by
  rw [← rw_t]; exact discreteAppellF2₂_diff_rel_b₁_add a b₁ b₂ c₁ c₂ t k hk u v

private lemma rel_b₁_sub {a b₁ b₂ c₁ c₂ : ℂ} {t k : ℕ} (hk : 1 ≤ k) (u v : ℂ) :
    linOp (b₁ - 1) 1 0 (fun s w ↦ discreteAppellF2₂ a (b₁ - 1) b₂ c₁ c₂ (t : ℂ) k s w) u v =
      (b₁ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u v := by
  rw [← rw_t]; exact discreteAppellF2₂_diff_rel_b₁_sub a b₁ b₂ c₁ c₂ t k hk u v

private lemma rel_b₂_add {a b₁ b₂ c₁ c₂ : ℂ} {t k : ℕ} (hk : 1 ≤ k) (u v : ℂ) :
    b₂ * discreteAppellF2₂ a b₁ (b₂ + 1) c₁ c₂ (t : ℂ) k u v =
      linOp b₂ 0 1 (fun s w ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k s w) u v := by
  rw [← rw_p]; exact discreteAppellF2₂_diff_rel_b₂_add a b₁ b₂ c₁ c₂ t k hk u v

private lemma rel_b₂_sub {a b₁ b₂ c₁ c₂ : ℂ} {t k : ℕ} (hk : 1 ≤ k) (u v : ℂ) :
    linOp (b₂ - 1) 0 1 (fun s w ↦ discreteAppellF2₂ a b₁ (b₂ - 1) c₁ c₂ (t : ℂ) k s w) u v =
      (b₂ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u v := by
  rw [← rw_p]; exact discreteAppellF2₂_diff_rel_b₂_sub a b₁ b₂ c₁ c₂ t k hk u v

private lemma rel_c₁_sub {a b₁ b₂ c₁ c₂ : ℂ} {t k : ℕ} (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (u v : ℂ) :
    (c₁ - 1) * discreteAppellF2₂ a b₁ b₂ (c₁ - 1) c₂ (t : ℂ) k u v =
      linOp (c₁ - 1) 1 0 (fun s w ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k s w) u v := by
  rw [← rw_t]; exact discreteAppellF2₂_diff_rel_c₁_sub a b₁ b₂ c₁ c₂ t k hk hc₁ u v

private lemma rel_c₁_add {a b₁ b₂ c₁ c₂ : ℂ} {t k : ℕ} (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (u v : ℂ) :
    linOp c₁ 1 0 (fun s w ↦ discreteAppellF2₂ a b₁ b₂ (c₁ + 1) c₂ (t : ℂ) k s w) u v =
      c₁ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u v := by
  rw [← rw_t]; exact discreteAppellF2₂_diff_rel_c₁_add a b₁ b₂ c₁ c₂ t k hk hc₁ u v

private lemma rel_c₂_sub {a b₁ b₂ c₁ c₂ : ℂ} {t k : ℕ} (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (u v : ℂ) :
    (c₂ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ (c₂ - 1) (t : ℂ) k u v =
      linOp (c₂ - 1) 0 1 (fun s w ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k s w) u v := by
  rw [← rw_p]; exact discreteAppellF2₂_diff_rel_c₂_sub a b₁ b₂ c₁ c₂ t k hk hc₂ u v

private lemma rel_c₂_add {a b₁ b₂ c₁ c₂ : ℂ} {t k : ℕ} (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (u v : ℂ) :
    linOp c₂ 0 1 (fun s w ↦ discreteAppellF2₂ a b₁ b₂ c₁ (c₂ + 1) (t : ℂ) k s w) u v =
      c₂ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u v := by
  rw [← rw_p]; exact discreteAppellF2₂_diff_rel_c₂_add a b₁ b₂ c₁ c₂ t k hk hc₂ u v

private lemma diff_rec_rr {p₁ p₂ α₁ β₁ γ₁ α₂ β₂ γ₂ a b₁ b₂ c₁ c₂ : ℂ} {t k : ℕ}
    (hk : 1 ≤ k) {G₁ G₂ : ℂ → ℂ → ℂ} {x y : ℂ}
    (h1 : ∀ u v, p₁ * G₁ u v =
      linOp α₁ β₁ γ₁ (fun s w ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k s w) u v)
    (h2 : ∀ u v, p₂ * G₂ u v =
      linOp α₂ β₂ γ₂ (fun s w ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k s w) u v) :
    p₁ * linOp α₂ β₂ γ₂ G₁ x y - p₂ * linOp α₁ β₁ γ₁ G₂ x y = 0 := by
  have hc := f22_linOp_comm α₁ β₁ γ₁ α₂ β₂ γ₂ a b₁ b₂ c₁ c₂ t k hk x y
  rw [← linOp_const_mul, show (fun u v ↦ p₁ * G₁ u v) = _ from funext fun u ↦ funext fun v ↦
    h1 u v, ← linOp_const_mul, show (fun u v ↦ p₂ * G₂ u v) = _ from funext fun u ↦ funext fun v ↦
    h2 u v, hc, sub_self]

private lemma diff_rec_rl {p p₁ p₂ α₁ β₁ γ₁ α₂ β₂ γ₂ a b₁ b₂ c₁ c₂ : ℂ} {t k : ℕ}
    {G₁ G₂ : ℂ → ℂ → ℂ} {x y : ℂ} (hp : p = p₁ * p₂)
    (h1 : ∀ u v, p₁ * G₁ u v =
      linOp α₁ β₁ γ₁ (fun s w ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k s w) u v)
    (h2 : ∀ u v, linOp α₂ β₂ γ₂ G₂ u v =
      p₂ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u v) :
    p * G₁ x y - linOp α₁ β₁ γ₁ (fun u v ↦ linOp α₂ β₂ γ₂ G₂ u v) x y = 0 := by
  rw [show (fun u v ↦ linOp α₂ β₂ γ₂ G₂ u v) = _ from funext fun u ↦ funext fun v ↦ h2 u v,
    linOp_const_mul, ← h1 x y, hp]; ring

private lemma diff_rec_rl_swap {p p₁ p₂ α₁ β₁ γ₁ α₂ β₂ γ₂ a b₁ b₂ c₁ c₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ : ℂ}
    {t k : ℕ} (hk : 1 ≤ k) {G₁ : ℂ → ℂ → ℂ} {x y : ℂ} (hp : p = p₁ * p₂)
    (h1 : ∀ u v, p₁ * G₁ u v =
      linOp α₁ β₁ γ₁ (fun s w ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k s w) u v)
    (h2 : ∀ u v, linOp α₂ β₂ γ₂ (fun s w ↦
      discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ (t : ℂ) k s w) u v =
      p₂ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u v) :
    p * G₁ x y - linOp α₂ β₂ γ₂ (fun u v ↦ linOp α₁ β₁ γ₁ (fun s w ↦
      discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ (t : ℂ) k s w) u v) x y = 0 := by
  rw [← f22_linOp_comm α₁ β₁ γ₁ α₂ β₂ γ₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ t k hk x y]
  exact diff_rec_rl hp h1 h2

private lemma diff_rec_lr_swap {p p₁ p₂ α₁ β₁ γ₁ α₂ β₂ γ₂ a b₁ b₂ c₁ c₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ : ℂ}
    {t k : ℕ} (hk : 1 ≤ k) {G₂ : ℂ → ℂ → ℂ} {x y : ℂ} (hp : p = p₂ * p₁)
    (h1 : ∀ u v, linOp α₁ β₁ γ₁ (fun s w ↦
      discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ (t : ℂ) k s w) u v =
      p₁ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u v)
    (h2 : ∀ u v, p₂ * G₂ u v =
      linOp α₂ β₂ γ₂ (fun s w ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k s w) u v) :
    linOp α₁ β₁ γ₁ (fun u v ↦ linOp α₂ β₂ γ₂ (fun s w ↦
      discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ (t : ℂ) k s w) u v) x y - p * G₂ x y = 0 := by
  have h := diff_rec_rl_swap (x := x) (y := y) hk hp h2 h1
  linear_combination -h

private lemma diff_rec_ll {p₁ p₂ α₁ β₁ γ₁ α₂ β₂ γ₂ a b₁ b₂ c₁ c₂ : ℂ} {t k : ℕ}
    {G₁ G₂ : ℂ → ℂ → ℂ} {x y : ℂ}
    (h1 : linOp α₁ β₁ γ₁ G₁ x y = p₁ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y)
    (h2 : linOp α₂ β₂ γ₂ G₂ x y = p₂ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y) :
    p₂ * linOp α₁ β₁ γ₁ G₁ x y - p₁ * linOp α₂ β₂ γ₂ G₂ x y = 0 := by
  rw [h1, h2]; ring

private lemma hc_sub_to_add {c : ℂ} (hc : ∀ m : ℕ, c - 1 + (m : ℂ) ≠ 0) :
    ∀ m : ℕ, c + (m : ℂ) ≠ 0 :=
  fun m h ↦ hc (m + 1) (by push_cast; linear_combination h)

/-- Combined differential recursion pairing `(a + 1)` and `(a - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_a_add_a_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    a * (a - 1) * discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k x y -
      eulerShiftThetaPhi a (fun u v ↦ eulerShiftThetaPhi (a - 1) (fun p q ↦
        discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ (t : ℂ) k p q) u v) x y = 0 := by
  simp only [rw_tp]; exact diff_rec_rl rfl (rel_a_add hk) (rel_a_sub hk)

/-- Combined differential recursion pairing `(a + 1)` and `(b₁ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_a_add_b₁_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    a * (b₁ - 1) * discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k x y -
      eulerShiftThetaPhi a (fun u v ↦ eulerShiftTheta (b₁ - 1) (fun p q ↦
        discreteAppellF2₂ a (b₁ - 1) b₂ c₁ c₂ (t : ℂ) k p q) u v) x y = 0 := by
  simp only [rw_tp, rw_t]; exact diff_rec_rl rfl (rel_a_add hk) (rel_b₁_sub hk)

/-- Combined differential recursion pairing `(a + 1)` and `(b₂ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_a_add_b₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    a * (b₂ - 1) * discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k x y -
      eulerShiftThetaPhi a (fun u v ↦ eulerShiftPhi (b₂ - 1) (fun p q ↦
        discreteAppellF2₂ a b₁ (b₂ - 1) c₁ c₂ (t : ℂ) k p q) u v) x y = 0 := by
  simp only [rw_tp, rw_p]; exact diff_rec_rl rfl (rel_a_add hk) (rel_b₂_sub hk)

/-- Combined differential recursion pairing `(a + 1)` and `(c₁ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_a_add_c₁_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    a * c₁ * discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k x y -
      eulerShiftThetaPhi a (fun u v ↦ eulerShiftTheta c₁ (fun p q ↦
        discreteAppellF2₂ a b₁ b₂ (c₁ + 1) c₂ (t : ℂ) k p q) u v) x y = 0 := by
  simp only [rw_tp, rw_t]; exact diff_rec_rl rfl (rel_a_add hk) (rel_c₁_add hk hc₁)

/-- Combined differential recursion pairing `(a + 1)` and `(c₂ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_a_add_c₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    a * c₂ * discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k x y -
      eulerShiftThetaPhi a (fun u v ↦ eulerShiftPhi c₂ (fun p q ↦
        discreteAppellF2₂ a b₁ b₂ c₁ (c₂ + 1) (t : ℂ) k p q) u v) x y = 0 := by
  simp only [rw_tp, rw_p]; exact diff_rec_rl rfl (rel_a_add hk) (rel_c₂_add hk hc₂)

/-- Combined differential recursion pairing `(a + 1)` and `(b₁ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_a_add_b₁_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    a * eulerShiftTheta b₁ (fun u v ↦
        discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k u v) x y -
      b₁ * eulerShiftThetaPhi a (fun u v ↦
        discreteAppellF2₂ a (b₁ + 1) b₂ c₁ c₂ (t : ℂ) k u v) x y = 0 := by
  simp only [rw_tp, rw_t]; exact diff_rec_rr hk (rel_a_add hk) (rel_b₁_add hk)

/-- Combined differential recursion pairing `(a + 1)` and `(b₂ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_a_add_b₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    a * eulerShiftPhi b₂ (fun u v ↦
        discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k u v) x y -
      b₂ * eulerShiftThetaPhi a (fun u v ↦
        discreteAppellF2₂ a b₁ (b₂ + 1) c₁ c₂ (t : ℂ) k u v) x y = 0 := by
  simp only [rw_tp, rw_p]; exact diff_rec_rr hk (rel_a_add hk) (rel_b₂_add hk)

/-- Combined differential recursion pairing `(a + 1)` and `(c₁ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_a_add_c₁_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    a * eulerShiftTheta (c₁ - 1) (fun u v ↦
        discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k u v) x y -
      (c₁ - 1) * eulerShiftThetaPhi a (fun u v ↦
        discreteAppellF2₂ a b₁ b₂ (c₁ - 1) c₂ (t : ℂ) k u v) x y = 0 := by
  simp only [rw_tp, rw_t]; exact diff_rec_rr hk (rel_a_add hk) (rel_c₁_sub hk hc₁)

/-- Combined differential recursion pairing `(a + 1)` and `(c₂ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_a_add_c₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    a * eulerShiftPhi (c₂ - 1) (fun u v ↦
        discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k u v) x y -
      (c₂ - 1) * eulerShiftThetaPhi a (fun u v ↦
        discreteAppellF2₂ a b₁ b₂ c₁ (c₂ - 1) (t : ℂ) k u v) x y = 0 := by
  simp only [rw_tp, rw_p]; exact diff_rec_rr hk (rel_a_add hk) (rel_c₂_sub hk hc₂)

/-- Combined differential recursion pairing `(a - 1)` and `(b₁ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_a_sub_b₁_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    eulerShiftThetaPhi (a - 1) (fun u v ↦ eulerShiftTheta b₁ (fun p q ↦
        discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ (t : ℂ) k p q) u v) x y -
      b₁ * (a - 1) * discreteAppellF2₂ a (b₁ + 1) b₂ c₁ c₂ (t : ℂ) k x y = 0 := by
  simp only [rw_tp, rw_t]; exact diff_rec_lr_swap hk rfl (rel_a_sub hk) (rel_b₁_add hk)

/-- Combined differential recursion pairing `(a - 1)` and `(b₂ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_a_sub_b₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    eulerShiftThetaPhi (a - 1) (fun u v ↦ eulerShiftPhi b₂ (fun p q ↦
        discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ (t : ℂ) k p q) u v) x y -
      b₂ * (a - 1) * discreteAppellF2₂ a b₁ (b₂ + 1) c₁ c₂ (t : ℂ) k x y = 0 := by
  simp only [rw_tp, rw_p]; exact diff_rec_lr_swap hk rfl (rel_a_sub hk) (rel_b₂_add hk)

/-- Combined differential recursion pairing `(a - 1)` and `(c₁ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_a_sub_c₁_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftThetaPhi (a - 1) (fun u v ↦ eulerShiftTheta (c₁ - 1) (fun p q ↦
        discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ (t : ℂ) k p q) u v) x y -
      (c₁ - 1) * (a - 1) * discreteAppellF2₂ a b₁ b₂ (c₁ - 1) c₂ (t : ℂ) k x y = 0 := by
  simp only [rw_tp, rw_t]; exact diff_rec_lr_swap hk rfl (rel_a_sub hk) (rel_c₁_sub hk hc₁)

/-- Combined differential recursion pairing `(a - 1)` and `(c₂ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_a_sub_c₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftThetaPhi (a - 1) (fun u v ↦ eulerShiftPhi (c₂ - 1) (fun p q ↦
        discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ (t : ℂ) k p q) u v) x y -
      (c₂ - 1) * (a - 1) * discreteAppellF2₂ a b₁ b₂ c₁ (c₂ - 1) (t : ℂ) k x y = 0 := by
  simp only [rw_tp, rw_p]; exact diff_rec_lr_swap hk rfl (rel_a_sub hk) (rel_c₂_sub hk hc₂)

/-- Combined differential recursion pairing `(a - 1)` and `(b₁ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_a_sub_b₁_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    (b₁ - 1) * eulerShiftThetaPhi (a - 1) (fun u v ↦
        discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ (t : ℂ) k u v) x y -
      (a - 1) * eulerShiftTheta (b₁ - 1) (fun u v ↦
        discreteAppellF2₂ a (b₁ - 1) b₂ c₁ c₂ (t : ℂ) k u v) x y = 0 := by
  simp only [rw_tp, rw_t]; exact diff_rec_ll (rel_a_sub hk x y) (rel_b₁_sub hk x y)

/-- Combined differential recursion pairing `(a - 1)` and `(b₂ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_a_sub_b₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    (b₂ - 1) * eulerShiftThetaPhi (a - 1) (fun u v ↦
        discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ (t : ℂ) k u v) x y -
      (a - 1) * eulerShiftPhi (b₂ - 1) (fun u v ↦
        discreteAppellF2₂ a b₁ (b₂ - 1) c₁ c₂ (t : ℂ) k u v) x y = 0 := by
  simp only [rw_tp, rw_p]; exact diff_rec_ll (rel_a_sub hk x y) (rel_b₂_sub hk x y)

/-- Combined differential recursion pairing `(a - 1)` and `(c₁ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_a_sub_c₁_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    c₁ * eulerShiftThetaPhi (a - 1) (fun u v ↦
        discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ (t : ℂ) k u v) x y -
      (a - 1) * eulerShiftTheta c₁ (fun u v ↦
        discreteAppellF2₂ a b₁ b₂ (c₁ + 1) c₂ (t : ℂ) k u v) x y = 0 := by
  simp only [rw_tp, rw_t]; exact diff_rec_ll (rel_a_sub hk x y) (rel_c₁_add hk hc₁ x y)

/-- Combined differential recursion pairing `(a - 1)` and `(c₂ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_a_sub_c₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * eulerShiftThetaPhi (a - 1) (fun u v ↦
        discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ (t : ℂ) k u v) x y -
      (a - 1) * eulerShiftPhi c₂ (fun u v ↦
        discreteAppellF2₂ a b₁ b₂ c₁ (c₂ + 1) (t : ℂ) k u v) x y = 0 := by
  simp only [rw_tp, rw_p]; exact diff_rec_ll (rel_a_sub hk x y) (rel_c₂_add hk hc₂ x y)

/-- Combined differential recursion pairing `(b₁ + 1)` and `(b₁ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₁_add_b₁_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    b₁ * (b₁ - 1) * discreteAppellF2₂ a (b₁ + 1) b₂ c₁ c₂ (t : ℂ) k x y -
      eulerShiftTheta b₁ (fun u v ↦ eulerShiftTheta (b₁ - 1) (fun p q ↦
        discreteAppellF2₂ a (b₁ - 1) b₂ c₁ c₂ (t : ℂ) k p q) u v) x y = 0 := by
  simp only [rw_t]; exact diff_rec_rl rfl (rel_b₁_add hk) (rel_b₁_sub hk)

/-- Combined differential recursion pairing `(b₁ + 1)` and `(b₂ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₁_add_b₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    b₁ * eulerShiftPhi b₂ (fun u v ↦
        discreteAppellF2₂ a (b₁ + 1) b₂ c₁ c₂ (t : ℂ) k u v) x y -
      b₂ * eulerShiftTheta b₁ (fun u v ↦
        discreteAppellF2₂ a b₁ (b₂ + 1) c₁ c₂ (t : ℂ) k u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_rr hk (rel_b₁_add hk) (rel_b₂_add hk)

/-- Combined differential recursion pairing `(b₁ + 1)` and `(b₂ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₁_add_b₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    b₁ * (b₂ - 1) * discreteAppellF2₂ a (b₁ + 1) b₂ c₁ c₂ (t : ℂ) k x y -
      eulerShiftTheta b₁ (fun u v ↦ eulerShiftPhi (b₂ - 1) (fun p q ↦
        discreteAppellF2₂ a b₁ (b₂ - 1) c₁ c₂ (t : ℂ) k p q) u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_rl rfl (rel_b₁_add hk) (rel_b₂_sub hk)

/-- Combined differential recursion pairing `(b₁ + 1)` and `(c₁ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₁_add_c₁_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    b₁ * eulerShiftTheta (c₁ - 1) (fun u v ↦
        discreteAppellF2₂ a (b₁ + 1) b₂ c₁ c₂ (t : ℂ) k u v) x y -
      (c₁ - 1) * eulerShiftTheta b₁ (fun u v ↦
        discreteAppellF2₂ a b₁ b₂ (c₁ - 1) c₂ (t : ℂ) k u v) x y = 0 := by
  simp only [rw_t]; exact diff_rec_rr hk (rel_b₁_add hk) (rel_c₁_sub hk hc₁)

/-- Combined differential recursion pairing `(b₁ + 1)` and `(c₂ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₁_add_c₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    b₁ * eulerShiftPhi (c₂ - 1) (fun u v ↦
        discreteAppellF2₂ a (b₁ + 1) b₂ c₁ c₂ (t : ℂ) k u v) x y -
      (c₂ - 1) * eulerShiftTheta b₁ (fun u v ↦
        discreteAppellF2₂ a b₁ b₂ c₁ (c₂ - 1) (t : ℂ) k u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_rr hk (rel_b₁_add hk) (rel_c₂_sub hk hc₂)

/-- Combined differential recursion pairing `(b₁ + 1)` and `(c₁ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₁_add_c₁_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    b₁ * c₁ * discreteAppellF2₂ a (b₁ + 1) b₂ c₁ c₂ (t : ℂ) k x y -
      eulerShiftTheta c₁ (fun u v ↦ eulerShiftTheta b₁ (fun p q ↦
        discreteAppellF2₂ a b₁ b₂ (c₁ + 1) c₂ (t : ℂ) k p q) u v) x y = 0 := by
  simp only [rw_t]; exact diff_rec_rl_swap hk rfl (rel_b₁_add hk) (rel_c₁_add hk hc₁)

/-- Combined differential recursion pairing `(b₁ + 1)` and `(c₂ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₁_add_c₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    b₁ * c₂ * discreteAppellF2₂ a (b₁ + 1) b₂ c₁ c₂ (t : ℂ) k x y -
      eulerShiftPhi c₂ (fun u v ↦ eulerShiftTheta b₁ (fun p q ↦
        discreteAppellF2₂ a b₁ b₂ c₁ (c₂ + 1) (t : ℂ) k p q) u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_rl_swap hk rfl (rel_b₁_add hk) (rel_c₂_add hk hc₂)

/-- Combined differential recursion pairing `(b₂ + 1)` and `(b₁ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₂_add_b₁_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    b₂ * (b₁ - 1) * discreteAppellF2₂ a b₁ (b₂ + 1) c₁ c₂ (t : ℂ) k x y -
      eulerShiftPhi b₂ (fun u v ↦ eulerShiftTheta (b₁ - 1) (fun p q ↦
        discreteAppellF2₂ a (b₁ - 1) b₂ c₁ c₂ (t : ℂ) k p q) u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_rl rfl (rel_b₂_add hk) (rel_b₁_sub hk)

/-- Combined differential recursion pairing `(b₂ + 1)` and `(b₂ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₂_add_b₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    b₂ * (b₂ - 1) * discreteAppellF2₂ a b₁ (b₂ + 1) c₁ c₂ (t : ℂ) k x y -
      eulerShiftPhi b₂ (fun u v ↦ eulerShiftPhi (b₂ - 1) (fun p q ↦
        discreteAppellF2₂ a b₁ (b₂ - 1) c₁ c₂ (t : ℂ) k p q) u v) x y = 0 := by
  simp only [rw_p]; exact diff_rec_rl rfl (rel_b₂_add hk) (rel_b₂_sub hk)

/-- Combined differential recursion pairing `(b₂ + 1)` and `(c₁ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₂_add_c₁_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    b₂ * eulerShiftTheta (c₁ - 1) (fun u v ↦
        discreteAppellF2₂ a b₁ (b₂ + 1) c₁ c₂ (t : ℂ) k u v) x y -
      (c₁ - 1) * eulerShiftPhi b₂ (fun u v ↦
        discreteAppellF2₂ a b₁ b₂ (c₁ - 1) c₂ (t : ℂ) k u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_rr hk (rel_b₂_add hk) (rel_c₁_sub hk hc₁)

/-- Combined differential recursion pairing `(b₂ + 1)` and `(c₂ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₂_add_c₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    b₂ * eulerShiftPhi (c₂ - 1) (fun u v ↦
        discreteAppellF2₂ a b₁ (b₂ + 1) c₁ c₂ (t : ℂ) k u v) x y -
      (c₂ - 1) * eulerShiftPhi b₂ (fun u v ↦
        discreteAppellF2₂ a b₁ b₂ c₁ (c₂ - 1) (t : ℂ) k u v) x y = 0 := by
  simp only [rw_p]; exact diff_rec_rr hk (rel_b₂_add hk) (rel_c₂_sub hk hc₂)

/-- Combined differential recursion pairing `(b₂ + 1)` and `(c₁ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₂_add_c₁_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    b₂ * c₁ * discreteAppellF2₂ a b₁ (b₂ + 1) c₁ c₂ (t : ℂ) k x y -
      eulerShiftTheta c₁ (fun u v ↦ eulerShiftPhi b₂ (fun p q ↦
        discreteAppellF2₂ a b₁ b₂ (c₁ + 1) c₂ (t : ℂ) k p q) u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_rl_swap hk rfl (rel_b₂_add hk) (rel_c₁_add hk hc₁)

/-- Combined differential recursion pairing `(b₂ + 1)` and `(c₂ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₂_add_c₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    b₂ * c₂ * discreteAppellF2₂ a b₁ (b₂ + 1) c₁ c₂ (t : ℂ) k x y -
      eulerShiftPhi c₂ (fun u v ↦ eulerShiftPhi b₂ (fun p q ↦
        discreteAppellF2₂ a b₁ b₂ c₁ (c₂ + 1) (t : ℂ) k p q) u v) x y = 0 := by
  simp only [rw_p]; exact diff_rec_rl_swap hk rfl (rel_b₂_add hk) (rel_c₂_add hk hc₂)

/-- Combined differential recursion pairing `(b₁ - 1)` and `(b₂ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₁_sub_b₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    (b₂ - 1) * eulerShiftTheta (b₁ - 1) (fun u v ↦
        discreteAppellF2₂ a (b₁ - 1) b₂ c₁ c₂ (t : ℂ) k u v) x y -
      (b₁ - 1) * eulerShiftPhi (b₂ - 1) (fun u v ↦
        discreteAppellF2₂ a b₁ (b₂ - 1) c₁ c₂ (t : ℂ) k u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_ll (rel_b₁_sub hk x y) (rel_b₂_sub hk x y)

/-- Combined differential recursion pairing `(b₁ - 1)` and `(c₁ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₁_sub_c₁_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftTheta (b₁ - 1) (fun u v ↦ eulerShiftTheta (c₁ - 1) (fun p q ↦
        discreteAppellF2₂ a (b₁ - 1) b₂ c₁ c₂ (t : ℂ) k p q) u v) x y -
      (c₁ - 1) * (b₁ - 1) * discreteAppellF2₂ a b₁ b₂ (c₁ - 1) c₂ (t : ℂ) k x y = 0 := by
  simp only [rw_t]; exact diff_rec_lr_swap hk rfl (rel_b₁_sub hk) (rel_c₁_sub hk hc₁)

/-- Combined differential recursion pairing `(b₁ - 1)` and `(c₂ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₁_sub_c₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftTheta (b₁ - 1) (fun u v ↦ eulerShiftPhi (c₂ - 1) (fun p q ↦
        discreteAppellF2₂ a (b₁ - 1) b₂ c₁ c₂ (t : ℂ) k p q) u v) x y -
      (c₂ - 1) * (b₁ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ (c₂ - 1) (t : ℂ) k x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_lr_swap hk rfl (rel_b₁_sub hk) (rel_c₂_sub hk hc₂)

/-- Combined differential recursion pairing `(b₁ - 1)` and `(c₁ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₁_sub_c₁_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    c₁ * eulerShiftTheta (b₁ - 1) (fun u v ↦
        discreteAppellF2₂ a (b₁ - 1) b₂ c₁ c₂ (t : ℂ) k u v) x y -
      (b₁ - 1) * eulerShiftTheta c₁ (fun u v ↦
        discreteAppellF2₂ a b₁ b₂ (c₁ + 1) c₂ (t : ℂ) k u v) x y = 0 := by
  simp only [rw_t]; exact diff_rec_ll (rel_b₁_sub hk x y) (rel_c₁_add hk hc₁ x y)

/-- Combined differential recursion pairing `(b₁ - 1)` and `(c₂ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₁_sub_c₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * eulerShiftTheta (b₁ - 1) (fun u v ↦
        discreteAppellF2₂ a (b₁ - 1) b₂ c₁ c₂ (t : ℂ) k u v) x y -
      (b₁ - 1) * eulerShiftPhi c₂ (fun u v ↦
        discreteAppellF2₂ a b₁ b₂ c₁ (c₂ + 1) (t : ℂ) k u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_ll (rel_b₁_sub hk x y) (rel_c₂_add hk hc₂ x y)

/-- Combined differential recursion pairing `(b₂ - 1)` and `(c₁ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₂_sub_c₁_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftPhi (b₂ - 1) (fun u v ↦ eulerShiftTheta (c₁ - 1) (fun p q ↦
        discreteAppellF2₂ a b₁ (b₂ - 1) c₁ c₂ (t : ℂ) k p q) u v) x y -
      (c₁ - 1) * (b₂ - 1) * discreteAppellF2₂ a b₁ b₂ (c₁ - 1) c₂ (t : ℂ) k x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_lr_swap hk rfl (rel_b₂_sub hk) (rel_c₁_sub hk hc₁)

/-- Combined differential recursion pairing `(b₂ - 1)` and `(c₂ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₂_sub_c₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftPhi (b₂ - 1) (fun u v ↦ eulerShiftPhi (c₂ - 1) (fun p q ↦
        discreteAppellF2₂ a b₁ (b₂ - 1) c₁ c₂ (t : ℂ) k p q) u v) x y -
      (c₂ - 1) * (b₂ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ (c₂ - 1) (t : ℂ) k x y = 0 := by
  simp only [rw_p]; exact diff_rec_lr_swap hk rfl (rel_b₂_sub hk) (rel_c₂_sub hk hc₂)

/-- Combined differential recursion pairing `(b₂ - 1)` and `(c₁ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₂_sub_c₁_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    c₁ * eulerShiftPhi (b₂ - 1) (fun u v ↦
        discreteAppellF2₂ a b₁ (b₂ - 1) c₁ c₂ (t : ℂ) k u v) x y -
      (b₂ - 1) * eulerShiftTheta c₁ (fun u v ↦
        discreteAppellF2₂ a b₁ b₂ (c₁ + 1) c₂ (t : ℂ) k u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_ll (rel_b₂_sub hk x y) (rel_c₁_add hk hc₁ x y)

/-- Combined differential recursion pairing `(b₂ - 1)` and `(c₂ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_b₂_sub_c₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * eulerShiftPhi (b₂ - 1) (fun u v ↦
        discreteAppellF2₂ a b₁ (b₂ - 1) c₁ c₂ (t : ℂ) k u v) x y -
      (b₂ - 1) * eulerShiftPhi c₂ (fun u v ↦
        discreteAppellF2₂ a b₁ b₂ c₁ (c₂ + 1) (t : ℂ) k u v) x y = 0 := by
  simp only [rw_p]; exact diff_rec_ll (rel_b₂_sub hk x y) (rel_c₂_add hk hc₂ x y)

/-- Combined differential recursion pairing `(c₁ - 1)` and `(c₁ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_c₁_sub_c₁_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    c₁ * (c₁ - 1) * discreteAppellF2₂ a b₁ b₂ (c₁ - 1) c₂ (t : ℂ) k x y -
      eulerShiftTheta (c₁ - 1) (fun u v ↦ eulerShiftTheta c₁ (fun p q ↦
        discreteAppellF2₂ a b₁ b₂ (c₁ + 1) c₂ (t : ℂ) k p q) u v) x y = 0 := by
  simp only [rw_t]
  exact diff_rec_rl (mul_comm _ _) (rel_c₁_sub hk hc₁) (rel_c₁_add hk (hc_sub_to_add hc₁))

/-- Combined differential recursion pairing `(c₁ - 1)` and `(c₂ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_c₁_sub_c₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    (c₁ - 1) * eulerShiftPhi (c₂ - 1) (fun u v ↦
        discreteAppellF2₂ a b₁ b₂ (c₁ - 1) c₂ (t : ℂ) k u v) x y -
      (c₂ - 1) * eulerShiftTheta (c₁ - 1) (fun u v ↦
        discreteAppellF2₂ a b₁ b₂ c₁ (c₂ - 1) (t : ℂ) k u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_rr hk (rel_c₁_sub hk hc₁) (rel_c₂_sub hk hc₂)

/-- Combined differential recursion pairing `(c₁ - 1)` and `(c₂ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_c₁_sub_c₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * (c₁ - 1) * discreteAppellF2₂ a b₁ b₂ (c₁ - 1) c₂ (t : ℂ) k x y -
      eulerShiftTheta (c₁ - 1) (fun u v ↦ eulerShiftPhi c₂ (fun p q ↦
        discreteAppellF2₂ a b₁ b₂ c₁ (c₂ + 1) (t : ℂ) k p q) u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rl (mul_comm _ _) (rel_c₁_sub hk hc₁) (rel_c₂_add hk hc₂)

/-- Combined differential recursion pairing `(c₁ + 1)` and `(c₂ - 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_c₁_add_c₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftTheta c₁ (fun u v ↦ eulerShiftPhi (c₂ - 1) (fun p q ↦
        discreteAppellF2₂ a b₁ b₂ (c₁ + 1) c₂ (t : ℂ) k p q) u v) x y -
      c₁ * (c₂ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ (c₂ - 1) (t : ℂ) k x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_lr_swap hk (mul_comm _ _) (rel_c₁_add hk hc₁) (rel_c₂_sub hk hc₂)

/-- Combined differential recursion pairing `(c₁ + 1)` and `(c₂ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_c₁_add_c₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * eulerShiftTheta c₁ (fun u v ↦
        discreteAppellF2₂ a b₁ b₂ (c₁ + 1) c₂ (t : ℂ) k u v) x y -
      c₁ * eulerShiftPhi c₂ (fun u v ↦
        discreteAppellF2₂ a b₁ b₂ c₁ (c₂ + 1) (t : ℂ) k u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_ll (rel_c₁_add hk hc₁ x y) (rel_c₂_add hk hc₂ x y)

/-- Combined differential recursion pairing `(c₂ - 1)` and `(c₂ + 1)` for `ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_diff_rec_c₂_sub_c₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * (c₂ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ (c₂ - 1) (t : ℂ) k x y -
      eulerShiftPhi (c₂ - 1) (fun u v ↦ eulerShiftPhi c₂ (fun p q ↦
        discreteAppellF2₂ a b₁ b₂ c₁ (c₂ + 1) (t : ℂ) k p q) u v) x y = 0 := by
  simp only [rw_p]
  exact diff_rec_rl (mul_comm _ _) (rel_c₂_sub hk hc₂) (rel_c₂_add hk (hc_sub_to_add hc₂))

end Papers.arxiv_2401_06501

end
