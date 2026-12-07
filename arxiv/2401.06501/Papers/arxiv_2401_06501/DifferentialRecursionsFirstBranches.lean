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
import Papers.arxiv_2401_06501.BranchHelpers

/-!
# Terminating Differential-Recursion Branches for `ℱ₂⁽¹⁾`

Extension of `DifferentialRecursionsFirst.lean` covering the valid terminating `-ℕ` branches
(`a ∈ -ℕ` and `b₁, b₂ ∈ -ℕ`) with arbitrary complex discrete parameters `t₁, t₂ : ℂ` and
arbitrary steps `k₁, k₂ : ℕ` across the 5 multi-step contiguous recursions and 10 first-order
`(θ, φ)` differential relations for `discreteAppellF2₁` (`arXiv:2401.06501v1`), proved under
standard Lean axioms (combined second-order recursions are in
`DifferentialRecursionsFirstCombinedBranches.lean`).

## Source correspondence

- Section 5, `main.tex` lines 415–535: terminating `-ℕ` branches of the multi-step contiguous
  recursions and first-order `(θ, φ)` differential relations for `ℱ₂⁽¹⁾`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators
open Polynomial

/-! ### Section 1: Internal Pochhammer, Core, and Box-Sum Helpers -/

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

private lemma ascPochhammer_neg_nat_lt_zero {L n : ℕ} (h : L < n) :
    (ascPochhammer ℂ n).eval (-(L : ℂ)) = 0 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
  rw [hd, show L + d + 1 = L + (d + 1) by omega, ascPochhammer_eval_add_nat]
  rw [show -(L : ℂ) + (L : ℂ) = 0 by ring, ascPochhammer_eval_succ_left]
  simp

private def f21Core (b₂ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) (m n : ℕ) : ℂ :=
  ((ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
    ((ascPochhammer ℂ n).eval c₂ * (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n

private lemma f21Term_eq_core (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) (m n : ℕ) :
    discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y (m, n) =
      ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ /
        (ascPochhammer ℂ m).eval c₁) * f21Core b₂ c₂ t₁ t₂ k₁ k₂ x y m n := by
  simp only [discreteAppellF2₁Term_def, f21Core]; ring

private lemma fall_shift_complex (t : ℂ) (m k : ℕ) :
    (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) *
        ((-1 : ℂ) ^ (m * k) * (ascPochhammer ℂ (m * k)).eval (-(t - k))) /
        (m.factorial : ℂ) =
      (m + 1 : ℂ) * ((-1 : ℂ) ^ ((m + 1) * k) *
        (ascPochhammer ℂ ((m + 1) * k)).eval (-t)) / ((m + 1).factorial : ℂ) := by
  have h1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (m * k) = (-1 : ℂ) ^ ((m + 1) * k) := by
    rw [← pow_add]; congr 1; ring
  have h2 : (ascPochhammer ℂ k).eval (-t) * (ascPochhammer ℂ (m * k)).eval (-(t - k)) =
      (ascPochhammer ℂ ((m + 1) * k)).eval (-t) := by
    rw [show -(t - k) = -t + k by ring, show (m + 1) * k = k + m * k by ring,
      ascPochhammer_eval_add_nat]
  rw [show (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) *
      ((-1 : ℂ) ^ (m * k) * (ascPochhammer ℂ (m * k)).eval (-(t - k))) =
      ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (m * k)) * ((ascPochhammer ℂ k).eval (-t) *
        (ascPochhammer ℂ (m * k)).eval (-(t - k))) by ring, h1, h2, Nat.factorial_succ]
  push_cast; field_simp [Nat.cast_add_one_ne_zero m]

private lemma f21_eq_sum_box_neg_nat_a (L M : ℕ) (hLM : L ≤ M) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (M + 1),
        discreteAppellF2₁Term (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y (m, n) := by
  refine discreteAppellF2₁_eq_sum_of_box (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ M M x y fun p hp ↦ ?_
  have hlt : L < p.1 + p.2 := by omega
  simp [discreteAppellF2₁Term_def, ascPochhammer_neg_nat_lt_zero hlt]

private lemma f21_eq_sum_box_neg_nat_b (M₀ N₀ M N : ℕ) (hM : M₀ ≤ M) (hN : N₀ ≤ N)
    (a c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ a (-(M₀ : ℂ)) (-(N₀ : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₁Term a (-(M₀ : ℂ)) (-(N₀ : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y (m, n) := by
  refine discreteAppellF2₁_eq_sum_of_box a (-(M₀ : ℂ)) (-(N₀ : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ M N x y
    fun p hp ↦ ?_
  rcases hp with hm | hn
  · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ a M₀ (-(N₀ : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y
      (lt_of_le_of_lt hM hm)
  · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₂ a (-(M₀ : ℂ)) N₀ c₁ c₂ t₁ t₂ k₁ k₂ x y
      (lt_of_le_of_lt hN hn)

private lemma f21_shift_x_sum_na (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y pref : ℂ) :
    ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x) * pref *
        discreteAppellF2₁ (-(L : ℂ)) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y =
      ∑ m ∈ Finset.range (L + 2), ∑ n ∈ Finset.range (L + 2),
        (m : ℂ) * (pref * (ascPochhammer ℂ (m - 1 + n)).eval (-(L : ℂ)) *
          (ascPochhammer ℂ (m - 1)).eval (b₁ + 1) / (ascPochhammer ℂ (m - 1)).eval (c₁ + 1)) *
          f21Core b₂ c₂ t₁ t₂ k₁ k₂ x y m n := by
  rw [discreteAppellF2₁_eq_sum_of_neg_nat_a L (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y,
    Finset.mul_sum]
  have hrew : (∑ m ∈ Finset.range (L + 1),
      ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x) * pref *
        ∑ n ∈ Finset.range (L + 1), discreteAppellF2₁Term (-(L : ℂ)) (b₁ + 1) b₂ (c₁ + 1) c₂
          (t₁ - k₁) t₂ k₁ k₂ x y (m, n)) =
      ∑ m ∈ Finset.range (L + 1), ∑ n ∈ Finset.range (L + 1),
        ((m + 1 : ℂ) * (pref * (ascPochhammer ℂ (m + n)).eval (-(L : ℂ)) *
          (ascPochhammer ℂ m).eval (b₁ + 1) / (ascPochhammer ℂ m).eval (c₁ + 1)) *
          f21Core b₂ c₂ t₁ t₂ k₁ k₂ x y (m + 1) n) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [f21Term_eq_core]; have hsh := fall_shift_complex t₁ m k₁
    simp only [f21Core, pow_succ' x m]
    calc
      _ = (pref * (ascPochhammer ℂ (m + n)).eval (-(L : ℂ)) * (ascPochhammer ℂ m).eval (b₁ + 1) /
            (ascPochhammer ℂ m).eval (c₁ + 1)) * ((ascPochhammer ℂ n).eval b₂ *
            ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) /
            ((ascPochhammer ℂ n).eval c₂ * (n.factorial : ℂ)) * (x * x ^ m) * y ^ n) *
          (((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * ((-1 : ℂ) ^ (m * k₁) *
            (ascPochhammer ℂ (m * k₁)).eval (-(t₁ - k₁)))) / (m.factorial : ℂ)) := by ring
      _ = _ := by rw [hsh]; ring
  rw [hrew]; symm; rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range_succ, Nat.add_sub_cancel]
  have hz : ((m + 1 : ℕ) : ℂ) * (pref * (ascPochhammer ℂ (m + (L + 1))).eval (-(L : ℂ)) *
      (ascPochhammer ℂ m).eval (b₁ + 1) / (ascPochhammer ℂ m).eval (c₁ + 1)) *
      f21Core b₂ c₂ t₁ t₂ k₁ k₂ x y (m + 1) (L + 1) = 0 := by
    rw [ascPochhammer_neg_nat_lt_zero (by omega)]; ring
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun n _ ↦ by push_cast; ring

private lemma f21_y_sum_core_na (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * b₂ * y / c₂) *
        discreteAppellF2₁ (-(L : ℂ)) b₁ (b₂ + 1) c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂ x y =
      ∑ m ∈ Finset.range (L + 2), ∑ n ∈ Finset.range (L + 2),
        (n : ℂ) * ((ascPochhammer ℂ (m + (n - 1))).eval (-(L : ℂ)) *
          (ascPochhammer ℂ m).eval b₁ / (ascPochhammer ℂ m).eval c₁) *
          f21Core b₂ c₂ t₁ t₂ k₁ k₂ x y m n := by
  rw [discreteAppellF2₁_eq_sum_of_neg_nat_a L b₁ (b₂ + 1) c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂ x y,
    Finset.mul_sum]
  have hrew : (∑ m ∈ Finset.range (L + 1),
      ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * b₂ * y / c₂) *
        ∑ n ∈ Finset.range (L + 1), discreteAppellF2₁Term (-(L : ℂ)) b₁ (b₂ + 1) c₁ (c₂ + 1)
          t₁ (t₂ - k₂) k₁ k₂ x y (m, n)) =
      ∑ m ∈ Finset.range (L + 1), ∑ n ∈ Finset.range (L + 1),
        ((n + 1 : ℂ) * ((ascPochhammer ℂ (m + n)).eval (-(L : ℂ)) *
          (ascPochhammer ℂ m).eval b₁ / (ascPochhammer ℂ m).eval c₁) *
          f21Core b₂ c₂ t₁ t₂ k₁ k₂ x y m (n + 1)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [f21Term_eq_core]; have hsh := fall_shift_complex t₂ n k₂
    have hb := (ascPochhammer_eval_succ_left b₂ n).symm
    have hc := (ascPochhammer_eval_succ_left c₂ n).symm
    simp only [f21Core, pow_succ' y n]
    calc
      _ = ((ascPochhammer ℂ (m + n)).eval (-(L : ℂ)) * (ascPochhammer ℂ m).eval b₁ /
            (ascPochhammer ℂ m).eval c₁) * ((b₂ * (ascPochhammer ℂ n).eval (b₂ + 1)) *
            ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) /
            ((c₂ * (ascPochhammer ℂ n).eval (c₂ + 1)) * (m.factorial : ℂ)) * x ^ m *
            (y * y ^ n)) * (((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) *
            ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ - k₂)))) /
            (n.factorial : ℂ)) := by ring
      _ = _ := by rw [hsh, hb, hc]; ring
  rw [hrew]; symm; rw [Finset.sum_range_succ]
  have hlast : (∑ n ∈ Finset.range (L + 2), (n : ℂ) * ((ascPochhammer ℂ (L + 1 + (n - 1))).eval
      (-(L : ℂ)) * (ascPochhammer ℂ (L + 1)).eval b₁ / (ascPochhammer ℂ (L + 1)).eval c₁) *
      f21Core b₂ c₂ t₁ t₂ k₁ k₂ x y (L + 1) n) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by
      rcases n with _ | n'
      · simp
      · simp only [Nat.add_sub_cancel]; rw [ascPochhammer_neg_nat_lt_zero (by omega)]; ring
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Nat.add_sub_cancel]; push_cast; ring

private lemma f21_shift_x_sum_nb (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (x y pref : ℂ) :
    ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x) * pref *
        discreteAppellF2₁ (a + 1) (-(M : ℂ)) (-(N : ℂ)) (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y =
      ∑ m ∈ Finset.range (M + 2), ∑ n ∈ Finset.range (N + 1),
        (m : ℂ) * (pref * (ascPochhammer ℂ (m - 1 + n)).eval (a + 1) *
          (ascPochhammer ℂ (m - 1)).eval (-(M : ℂ)) / (ascPochhammer ℂ (m - 1)).eval (c₁ + 1)) *
          f21Core (-(N : ℂ)) c₂ t₁ t₂ k₁ k₂ x y m n := by
  rw [discreteAppellF2₁_eq_sum_of_neg_nat_b (a + 1) M N (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y,
    Finset.mul_sum]
  have hrew : (∑ m ∈ Finset.range (M + 1),
      ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x) * pref *
        ∑ n ∈ Finset.range (N + 1), discreteAppellF2₁Term (a + 1) (-(M : ℂ)) (-(N : ℂ))
          (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y (m, n)) =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        ((m + 1 : ℂ) * (pref * (ascPochhammer ℂ (m + n)).eval (a + 1) *
          (ascPochhammer ℂ m).eval (-(M : ℂ)) / (ascPochhammer ℂ m).eval (c₁ + 1)) *
          f21Core (-(N : ℂ)) c₂ t₁ t₂ k₁ k₂ x y (m + 1) n) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [f21Term_eq_core]; have hsh := fall_shift_complex t₁ m k₁
    simp only [f21Core, pow_succ' x m]
    calc
      _ = (pref * (ascPochhammer ℂ (m + n)).eval (a + 1) * (ascPochhammer ℂ m).eval (-(M : ℂ)) /
            (ascPochhammer ℂ m).eval (c₁ + 1)) * ((ascPochhammer ℂ n).eval (-(N : ℂ)) *
            ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) /
            ((ascPochhammer ℂ n).eval c₂ * (n.factorial : ℂ)) * (x * x ^ m) * y ^ n) *
          (((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * ((-1 : ℂ) ^ (m * k₁) *
            (ascPochhammer ℂ (m * k₁)).eval (-(t₁ - k₁)))) / (m.factorial : ℂ)) := by ring
      _ = _ := by rw [hsh]; ring
  rw [hrew]; symm; rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Nat.add_sub_cancel]; push_cast; ring

private lemma f21_y_sum_core_nb (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * (-((N + 1 : ℕ) : ℂ)) * y / c₂) *
        discreteAppellF2₁ (a + 1) (-((M + 1 : ℕ) : ℂ)) (-(N : ℂ)) c₁ (c₂ + 1)
          t₁ (t₂ - k₂) k₁ k₂ x y =
      ∑ m ∈ Finset.range (M + 2), ∑ n ∈ Finset.range (N + 2),
        (n : ℂ) * ((ascPochhammer ℂ (m + (n - 1))).eval (a + 1) *
          (ascPochhammer ℂ m).eval (-((M + 1 : ℕ) : ℂ)) / (ascPochhammer ℂ m).eval c₁) *
          f21Core (-((N + 1 : ℕ) : ℂ)) c₂ t₁ t₂ k₁ k₂ x y m n := by
  rw [discreteAppellF2₁_eq_sum_of_neg_nat_b (a + 1) (M + 1) N c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂ x y,
    Finset.mul_sum]
  have hrew : (∑ m ∈ Finset.range (M + 2),
      ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * (-((N + 1 : ℕ) : ℂ)) * y / c₂) *
        ∑ n ∈ Finset.range (N + 1), discreteAppellF2₁Term (a + 1) (-((M + 1 : ℕ) : ℂ))
          (-(N : ℂ)) c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂ x y (m, n)) =
      ∑ m ∈ Finset.range (M + 2), ∑ n ∈ Finset.range (N + 1),
        ((n + 1 : ℂ) * ((ascPochhammer ℂ (m + n)).eval (a + 1) *
          (ascPochhammer ℂ m).eval (-((M + 1 : ℕ) : ℂ)) / (ascPochhammer ℂ m).eval c₁) *
          f21Core (-((N + 1 : ℕ) : ℂ)) c₂ t₁ t₂ k₁ k₂ x y m (n + 1)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [f21Term_eq_core]; have hsh := fall_shift_complex t₂ n k₂
    have hb : (-((N + 1 : ℕ) : ℂ)) * (ascPochhammer ℂ n).eval (-(N : ℂ)) =
        (ascPochhammer ℂ (n + 1)).eval (-((N + 1 : ℕ) : ℂ)) := by
      rw [ascPochhammer_eval_succ_left,
        show -((N + 1 : ℕ) : ℂ) + 1 = -(N : ℂ) by push_cast; ring]
    have hc := (ascPochhammer_eval_succ_left c₂ n).symm
    simp only [f21Core, pow_succ' y n]
    calc
      _ = ((ascPochhammer ℂ (m + n)).eval (a + 1) *
            (ascPochhammer ℂ m).eval (-((M + 1 : ℕ) : ℂ)) / (ascPochhammer ℂ m).eval c₁) *
            ((-((N + 1 : ℕ) : ℂ) * (ascPochhammer ℂ n).eval (-(N : ℂ))) *
            ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) /
            ((c₂ * (ascPochhammer ℂ n).eval (c₂ + 1)) * (m.factorial : ℂ)) * x ^ m *
            (y * y ^ n)) * (((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) *
            ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ - k₂)))) /
            (n.factorial : ℂ)) := by ring
      _ = _ := by rw [hsh, hb, hc]; ring
  rw [hrew]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  symm; rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; simp only [Nat.add_sub_cancel]; push_cast; ring

/-! ### Section 2: Multi-Step Contiguous Recursions on `-ℕ` Branches -/

private lemma f21_step_add_a_na (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * b₁ * x / c₁) *
          discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) (b₁ + 1) b₂ (c₁ + 1) c₂
            (t₁ - k₁) t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * b₂ * y / c₂) *
          discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ (b₂ + 1) c₁ (c₂ + 1)
            t₁ (t₂ - k₂) k₁ k₂ x y := by
  have ha1 : -((L + 1 : ℕ) : ℂ) + 1 = -(L : ℂ) := by push_cast; ring
  rw [ha1]
  have hx := f21_shift_x_sum_na L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y (b₁ / c₁)
  have hy := f21_y_sum_core_na L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y
  rw [add_assoc, show ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * b₁ * x / c₁) *
      discreteAppellF2₁ (-(L : ℂ)) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y =
      ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x) * (b₁ / c₁) *
        discreteAppellF2₁ (-(L : ℂ)) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y by ring,
    hx, hy, f21_eq_sum_box_neg_nat_a L (L + 1) (Nat.le_succ L) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y,
    discreteAppellF2₁_eq_sum_of_neg_nat_a (L + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y]
  simp_rw [f21Term_eq_core]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hdiff : ∀ k : ℕ, (ascPochhammer ℂ (k + 1)).eval (-(L : ℂ)) =
      (ascPochhammer ℂ (k + 1)).eval (-((L + 1 : ℕ) : ℂ)) +
        (k + 1 : ℂ) * (ascPochhammer ℂ k).eval (-(L : ℂ)) := fun k ↦ by
    rw [← ha1, ascPochhammer_succ_eval, ascPochhammer_eval_succ_left]; ring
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

private lemma f21_step_add_b₁_na (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * (-((L + 1 : ℕ) : ℂ)) * x / c₁) *
          discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) (b₁ + 1) b₂ (c₁ + 1) c₂
            (t₁ - k₁) t₂ k₁ k₂ x y := by
  have ha1 : -((L + 1 : ℕ) : ℂ) + 1 = -(L : ℂ) := by push_cast; ring
  rw [ha1]
  have hx := f21_shift_x_sum_na L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y (-((L + 1 : ℕ) : ℂ) / c₁)
  rw [show ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * (-((L + 1 : ℕ) : ℂ)) * x / c₁) *
      discreteAppellF2₁ (-(L : ℂ)) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y =
      ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x) * (-((L + 1 : ℕ) : ℂ) / c₁) *
        discreteAppellF2₁ (-(L : ℂ)) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y by ring,
    hx, discreteAppellF2₁_eq_sum_of_neg_nat_a (L + 1) (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y,
    discreteAppellF2₁_eq_sum_of_neg_nat_a (L + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y]
  simp_rw [f21Term_eq_core]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rcases m with _ | m'
  · simp
  · have hb : (ascPochhammer ℂ (m' + 1)).eval (b₁ + 1) = (ascPochhammer ℂ (m' + 1)).eval b₁ +
        (m' + 1 : ℂ) * (ascPochhammer ℂ m').eval (b₁ + 1) := by
      rw [ascPochhammer_succ_eval, ascPochhammer_eval_succ_left]; ring
    simp only [Nat.add_sub_cancel]
    rw [hb, show m' + 1 + n = m' + n + 1 by ring, ascPochhammer_eval_succ_left (-((L + 1 : ℕ) : ℂ))
      (m' + n), ha1, ascPochhammer_eval_succ_left c₁ m']; push_cast; ring

private lemma f21_step_sub_c₁_na (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y +
        (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * (-((L + 1 : ℕ) : ℂ)) * b₁ * x *
          discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) (b₁ + 1) b₂ (c₁ + 1) c₂
            (t₁ - k₁) t₂ k₁ k₂ x y / ((c₁ - 1) * c₁) := by
  have ha1 : -((L + 1 : ℕ) : ℂ) + 1 = -(L : ℂ) := by push_cast; ring
  rw [ha1]
  have hx := f21_shift_x_sum_na L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y
    (-((L + 1 : ℕ) : ℂ) * b₁ / ((c₁ - 1) * c₁))
  rw [show (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * (-((L + 1 : ℕ) : ℂ)) * b₁ * x *
      discreteAppellF2₁ (-(L : ℂ)) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y /
        ((c₁ - 1) * c₁) =
      ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x) *
        (-((L + 1 : ℕ) : ℂ) * b₁ / ((c₁ - 1) * c₁)) *
        discreteAppellF2₁ (-(L : ℂ)) (b₁ + 1) b₂ (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y by ring,
    hx, discreteAppellF2₁_eq_sum_of_neg_nat_a (L + 1) b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y,
    discreteAppellF2₁_eq_sum_of_neg_nat_a (L + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y]
  simp_rw [f21Term_eq_core]; rw [← Finset.sum_add_distrib]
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
      _ = ((ascPochhammer ℂ (m' + 1 + n)).eval (-((L + 1 : ℕ) : ℂ)) *
            (ascPochhammer ℂ (m' + 1)).eval b₁) *
            (1 / (ascPochhammer ℂ (m' + 1)).eval (c₁ - 1)) *
            f21Core b₂ c₂ t₁ t₂ k₁ k₂ x y (m' + 1) n := by ring
      _ = _ := by
        rw [hinv, show m' + 1 + n = m' + n + 1 by ring,
          ascPochhammer_eval_succ_left (-((L + 1 : ℕ) : ℂ)) (m' + n), ha1,
          ascPochhammer_eval_succ_left b₁ m', ascPochhammer_eval_succ_left c₁ m']
        simp only [div_eq_mul_inv, mul_inv]; push_cast; ring

/-- Multi-step contiguous recursion shifting `a` to `a + s` on `a = -((L + s : ℕ) : ℂ)` for
`ℱ₂⁽¹⁾` with arbitrary `t₁, t₂, k₁, k₂`. -/
theorem discreteAppellF2₁_recursion_add_a_of_neg_nat_a (s L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ (-((L + s : ℕ) : ℂ) + s) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ (-((L + s : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * b₁ * x / c₁) *
          ∑ r ∈ Finset.Icc 1 s, discreteAppellF2₁ (-((L + s : ℕ) : ℂ) + r) (b₁ + 1) b₂ (c₁ + 1) c₂
            (t₁ - k₁) t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * b₂ * y / c₂) *
          ∑ r ∈ Finset.Icc 1 s, discreteAppellF2₁ (-((L + s : ℕ) : ℂ) + r) b₁ (b₂ + 1) c₁ (c₂ + 1)
            t₁ (t₂ - k₂) k₁ k₂ x y := by
  induction s generalizing L with
  | zero => simp
  | succ s ih =>
    have ih' := ih (L + 1)
    have hstep := f21_step_add_a_na L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y
    have hadd : -((L + (s + 1) : ℕ) : ℂ) + (s : ℂ) = -((L + 1 : ℕ) : ℂ) := by push_cast; ring
    have hadd1 : -((L + (s + 1) : ℕ) : ℂ) + ((s + 1 : ℕ) : ℂ) = -((L + 1 : ℕ) : ℂ) + 1 := by
      push_cast; ring
    have hL1 : -((L + 1 + s : ℕ) : ℂ) = -((L + (s + 1) : ℕ) : ℂ) := by
      rw [Nat.add_assoc, Nat.add_comm 1 s]
    rw [hL1] at ih'; rw [hadd] at ih'
    rw [hadd1, hstep, ih', Finset.sum_Icc_succ_top (Nat.le_add_left 1 s),
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 s), hadd1]
    push_cast; ring

/-- Multi-step contiguous recursion shifting `a` to `a - s` on `a = -(L : ℂ)` for `ℱ₂⁽¹⁾` with
arbitrary `t₁, t₂, k₁, k₂`. -/
theorem discreteAppellF2₁_recursion_sub_a_of_neg_nat_a (s L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ (-(L : ℂ) - s) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * b₁ * x / c₁) *
          ∑ r ∈ Finset.range s, discreteAppellF2₁ (-(L : ℂ) - r) (b₁ + 1) b₂ (c₁ + 1) c₂
            (t₁ - k₁) t₂ k₁ k₂ x y -
        ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * b₂ * y / c₂) *
          ∑ r ∈ Finset.range s, discreteAppellF2₁ (-(L : ℂ) - r) b₁ (b₂ + 1) c₁ (c₂ + 1)
            t₁ (t₂ - k₂) k₁ k₂ x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := f21_step_add_a_na (L + s) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y
    rw [show -((L + s + 1 : ℕ) : ℂ) = -(L : ℂ) - ((s + 1 : ℕ) : ℂ) by push_cast; ring,
      show -(L : ℂ) - ((s + 1 : ℕ) : ℂ) + 1 = -(L : ℂ) - (s : ℂ) by push_cast; ring] at hstep
    rw [Finset.sum_range_succ, Finset.sum_range_succ]; linear_combination ih - hstep

/-- Multi-step contiguous recursion shifting `b₁` to `b₁ + s` on `a = -((L + 1 : ℕ) : ℂ)` for
`ℱ₂⁽¹⁾` with arbitrary `t₁, t₂, k₁, k₂`. -/
theorem discreteAppellF2₁_recursion_add_b₁_of_neg_nat_a (s L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + s) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * (-((L + 1 : ℕ) : ℂ)) * x / c₁) *
          ∑ r ∈ Finset.Icc 1 s, discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) (b₁ + r) b₂ (c₁ + 1) c₂
            (t₁ - k₁) t₂ k₁ k₂ x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show b₁ + ((s + 1 : ℕ) : ℂ) = (b₁ + (s : ℂ)) + 1 by push_cast; ring,
      f21_step_add_b₁_na L (b₁ + s) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y, ih,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 s)]
    push_cast; ring

/-- Multi-step contiguous recursion shifting `b₁` to `b₁ - s` on `a = -((L + 1 : ℕ) : ℂ)` for
`ℱ₂⁽¹⁾` with arbitrary `t₁, t₂, k₁, k₂`. -/
theorem discreteAppellF2₁_recursion_sub_b₁_of_neg_nat_a (s L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - s) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * (-((L + 1 : ℕ) : ℂ)) * x / c₁) *
          ∑ r ∈ Finset.range s, discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) (b₁ - r) b₂ (c₁ + 1) c₂
            (t₁ - k₁) t₂ k₁ k₂ x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := f21_step_add_b₁_na L (b₁ - (s + 1 : ℕ)) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y
    rw [show b₁ - ((s + 1 : ℕ) : ℂ) + 1 = b₁ - (s : ℂ) by push_cast; ring] at hstep
    rw [Finset.sum_range_succ]; linear_combination ih - hstep

/-- Multi-step contiguous recursion shifting `c₁` to `c₁ - s` on `a = -((L + 1 : ℕ) : ℂ)` for
`ℱ₂⁽¹⁾` with arbitrary `t₁, t₂, k₁, k₂`. -/
theorem discreteAppellF2₁_recursion_sub_c₁_of_neg_nat_a (s L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - (s : ℂ) + (m : ℂ) ≠ 0) (x y : ℂ) :
    discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - s) c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y +
        (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * (-((L + 1 : ℕ) : ℂ)) * b₁ * x *
          ∑ r ∈ Finset.Icc 1 s, discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) (b₁ + 1) b₂
            (c₁ + 2 - r) c₂ (t₁ - k₁) t₂ k₁ k₂ x y / ((c₁ - r) * (c₁ - r + 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hc_prev : ∀ m : ℕ, c₁ - (s : ℂ) + (m : ℂ) ≠ 0 := fun m h ↦
      hc₁ (m + 1) (by push_cast; linear_combination h)
    have hc_step : ∀ m : ℕ, (c₁ - (s : ℂ)) - 1 + (m : ℂ) ≠ 0 := fun m h ↦
      hc₁ m (by push_cast; linear_combination h)
    have hstep := f21_step_sub_c₁_na L b₁ b₂ (c₁ - s) c₂ t₁ t₂ k₁ k₂ hc_step x y
    rw [show c₁ - ((s + 1 : ℕ) : ℂ) = (c₁ - (s : ℂ)) - 1 by push_cast; ring, hstep, ih hc_prev,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 s),
      show c₁ - (s : ℂ) + 1 = c₁ + 2 - ((s + 1 : ℕ) : ℂ) by push_cast; ring,
      show ((c₁ - (s : ℂ)) - 1) * (c₁ - (s : ℂ)) =
        (c₁ - ((s + 1 : ℕ) : ℂ)) * (c₁ - ((s + 1 : ℕ) : ℂ) + 1) by push_cast; ring]
    ring

private lemma f21_step_add_a_nb (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ (a + 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * (-((M + 1 : ℕ) : ℂ)) * x / c₁) *
          discreteAppellF2₁ (a + 1) (-((M + 1 : ℕ) : ℂ) + 1) (-((N + 1 : ℕ) : ℂ)) (c₁ + 1) c₂
            (t₁ - k₁) t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * (-((N + 1 : ℕ) : ℂ)) * y / c₂) *
          discreteAppellF2₁ (a + 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) + 1) c₁ (c₂ + 1)
            t₁ (t₂ - k₂) k₁ k₂ x y := by
  have hm1 : -((M + 1 : ℕ) : ℂ) + 1 = -(M : ℂ) := by push_cast; ring
  have hn1 : -((N + 1 : ℕ) : ℂ) + 1 = -(N : ℂ) := by push_cast; ring
  rw [hm1, hn1]
  have hx := f21_shift_x_sum_nb a M (N + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y (-((M + 1 : ℕ) : ℂ) / c₁)
  have hy := f21_y_sum_core_nb a M N c₁ c₂ t₁ t₂ k₁ k₂ x y
  rw [add_assoc, show ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) *
      (-((M + 1 : ℕ) : ℂ)) * x / c₁) *
      discreteAppellF2₁ (a + 1) (-(M : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ + 1) c₂
        (t₁ - k₁) t₂ k₁ k₂ x y =
      ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x) * (-((M + 1 : ℕ) : ℂ) / c₁) *
        discreteAppellF2₁ (a + 1) (-(M : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ + 1) c₂
          (t₁ - k₁) t₂ k₁ k₂ x y by ring,
    hx, hy,
    discreteAppellF2₁_eq_sum_of_neg_nat_b (a + 1) (M + 1) (N + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y,
    discreteAppellF2₁_eq_sum_of_neg_nat_b a (M + 1) (N + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y]
  simp_rw [f21Term_eq_core]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hdiff : ∀ k : ℕ, (ascPochhammer ℂ (k + 1)).eval (a + 1) =
      (ascPochhammer ℂ (k + 1)).eval a + (k + 1 : ℂ) * (ascPochhammer ℂ k).eval (a + 1) :=
    fun k ↦ by rw [ascPochhammer_succ_eval, ascPochhammer_eval_succ_left]; ring
  rcases m with _ | m' <;> rcases n with _ | n'
  · simp
  · simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_sub_cancel]
    rw [hdiff n']; push_cast; ring
  · simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    rw [hdiff m', ascPochhammer_eval_succ_left (-((M + 1 : ℕ) : ℂ)) m', hm1,
      ascPochhammer_eval_succ_left c₁ m']; push_cast; ring
  · simp only [Nat.add_sub_cancel]
    rw [show m' + 1 + (n' + 1) = (m' + 1 + n') + 1 by ring, hdiff (m' + 1 + n'),
      show m' + (n' + 1) = m' + 1 + n' by ring,
      ascPochhammer_eval_succ_left (-((M + 1 : ℕ) : ℂ)) m', hm1,
      ascPochhammer_eval_succ_left c₁ m']
    push_cast; ring

private lemma f21_step_add_b₁_nb (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ) + 1) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * a * x / c₁) *
          discreteAppellF2₁ (a + 1) (-((M + 1 : ℕ) : ℂ) + 1) (-(N : ℂ)) (c₁ + 1) c₂
            (t₁ - k₁) t₂ k₁ k₂ x y := by
  have hm1 : -((M + 1 : ℕ) : ℂ) + 1 = -(M : ℂ) := by push_cast; ring
  rw [hm1]
  have hx := f21_shift_x_sum_nb a M N c₁ c₂ t₁ t₂ k₁ k₂ x y (a / c₁)
  rw [show ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * a * x / c₁) *
      discreteAppellF2₁ (a + 1) (-(M : ℂ)) (-(N : ℂ)) (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y =
      ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x) * (a / c₁) *
        discreteAppellF2₁ (a + 1) (-(M : ℂ)) (-(N : ℂ)) (c₁ + 1) c₂
          (t₁ - k₁) t₂ k₁ k₂ x y by ring,
    hx, f21_eq_sum_box_neg_nat_b M N (M + 1) N (Nat.le_succ M) le_rfl a c₁ c₂ t₁ t₂ k₁ k₂ x y,
    discreteAppellF2₁_eq_sum_of_neg_nat_b a (M + 1) N c₁ c₂ t₁ t₂ k₁ k₂ x y]
  simp_rw [f21Term_eq_core]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rcases m with _ | m'
  · simp
  · have hb : (ascPochhammer ℂ (m' + 1)).eval (-(M : ℂ)) =
        (ascPochhammer ℂ (m' + 1)).eval (-((M + 1 : ℕ) : ℂ)) +
          (m' + 1 : ℂ) * (ascPochhammer ℂ m').eval (-(M : ℂ)) := by
      rw [← hm1, ascPochhammer_succ_eval, ascPochhammer_eval_succ_left]; ring
    simp only [Nat.add_sub_cancel]
    rw [hb, show m' + 1 + n = m' + n + 1 by ring, ascPochhammer_eval_succ_left a (m' + n),
      ascPochhammer_eval_succ_left c₁ m']; push_cast; ring

private lemma f21_step_sub_c₁_nb (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-(N : ℂ)) (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y +
        (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * a * (-((M + 1 : ℕ) : ℂ)) * x *
          discreteAppellF2₁ (a + 1) (-((M + 1 : ℕ) : ℂ) + 1) (-(N : ℂ)) (c₁ + 1) c₂
            (t₁ - k₁) t₂ k₁ k₂ x y / ((c₁ - 1) * c₁) := by
  have hm1 : -((M + 1 : ℕ) : ℂ) + 1 = -(M : ℂ) := by push_cast; ring
  rw [hm1]
  have hx := f21_shift_x_sum_nb a M N c₁ c₂ t₁ t₂ k₁ k₂ x y
    (a * (-((M + 1 : ℕ) : ℂ)) / ((c₁ - 1) * c₁))
  rw [show (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * a * (-((M + 1 : ℕ) : ℂ)) * x *
      discreteAppellF2₁ (a + 1) (-(M : ℂ)) (-(N : ℂ)) (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y /
        ((c₁ - 1) * c₁) =
      ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x) *
        (a * (-((M + 1 : ℕ) : ℂ)) / ((c₁ - 1) * c₁)) *
        discreteAppellF2₁ (a + 1) (-(M : ℂ)) (-(N : ℂ)) (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y by ring,
    hx, discreteAppellF2₁_eq_sum_of_neg_nat_b a (M + 1) N (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y,
    discreteAppellF2₁_eq_sum_of_neg_nat_b a (M + 1) N c₁ c₂ t₁ t₂ k₁ k₂ x y]
  simp_rw [f21Term_eq_core]; rw [← Finset.sum_add_distrib]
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
      _ = ((ascPochhammer ℂ (m' + 1 + n)).eval a *
            (ascPochhammer ℂ (m' + 1)).eval (-((M + 1 : ℕ) : ℂ))) *
            (1 / (ascPochhammer ℂ (m' + 1)).eval (c₁ - 1)) *
            f21Core (-(N : ℂ)) c₂ t₁ t₂ k₁ k₂ x y (m' + 1) n := by ring
      _ = _ := by
        rw [hinv, show m' + 1 + n = m' + n + 1 by ring, ascPochhammer_eval_succ_left a (m' + n),
          ascPochhammer_eval_succ_left (-((M + 1 : ℕ) : ℂ)) m', hm1,
          ascPochhammer_eval_succ_left c₁ m']
        simp only [div_eq_mul_inv, mul_inv]; push_cast; ring

/-- Multi-step contiguous recursion shifting `a` to `a + s` on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾` with arbitrary `t₁, t₂, k₁, k₂`. -/
theorem discreteAppellF2₁_recursion_add_a_of_neg_nat_b (s : ℕ) (a : ℂ) (M N : ℕ)
    (c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ (a + s) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * (-((M + 1 : ℕ) : ℂ)) * x / c₁) *
          ∑ r ∈ Finset.Icc 1 s, discreteAppellF2₁ (a + r) (-((M + 1 : ℕ) : ℂ) + 1)
            (-((N + 1 : ℕ) : ℂ)) (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * (-((N + 1 : ℕ) : ℂ)) * y / c₂) *
          ∑ r ∈ Finset.Icc 1 s, discreteAppellF2₁ (a + r) (-((M + 1 : ℕ) : ℂ))
            (-((N + 1 : ℕ) : ℂ) + 1) c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂ x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      f21_step_add_a_nb (a + s) M N c₁ c₂ t₁ t₂ k₁ k₂ x y, ih,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 s),
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 s)]
    push_cast; ring

/-- Multi-step contiguous recursion shifting `a` to `a - s` on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾` with arbitrary `t₁, t₂, k₁, k₂`. -/
theorem discreteAppellF2₁_recursion_sub_a_of_neg_nat_b (s : ℕ) (a : ℂ) (M N : ℕ)
    (c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ (a - s) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y -
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * (-((M + 1 : ℕ) : ℂ)) * x / c₁) *
          ∑ r ∈ Finset.range s, discreteAppellF2₁ (a - r) (-((M + 1 : ℕ) : ℂ) + 1)
            (-((N + 1 : ℕ) : ℂ)) (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y -
        ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * (-((N + 1 : ℕ) : ℂ)) * y / c₂) *
          ∑ r ∈ Finset.range s, discreteAppellF2₁ (a - r) (-((M + 1 : ℕ) : ℂ))
            (-((N + 1 : ℕ) : ℂ) + 1) c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂ x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := f21_step_add_a_nb (a - (s + 1 : ℕ)) M N c₁ c₂ t₁ t₂ k₁ k₂ x y
    rw [show a - ((s + 1 : ℕ) : ℂ) + 1 = a - (s : ℂ) by push_cast; ring] at hstep
    rw [Finset.sum_range_succ, Finset.sum_range_succ]; linear_combination ih - hstep

/-- Multi-step contiguous recursion shifting `b₁` to `b₁ + s` on `b₁ = -((M + s : ℕ) : ℂ)`,
`b₂ = -(N : ℂ)` for `ℱ₂⁽¹⁾` with arbitrary `t₁, t₂, k₁, k₂`. -/
theorem discreteAppellF2₁_recursion_add_b₁_of_neg_nat_b (s : ℕ) (a : ℂ) (M N : ℕ)
    (c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ a (-((M + s : ℕ) : ℂ) + s) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ a (-((M + s : ℕ) : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * a * x / c₁) *
          ∑ r ∈ Finset.Icc 1 s, discreteAppellF2₁ (a + 1) (-((M + s : ℕ) : ℂ) + r) (-(N : ℂ))
            (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y := by
  induction s generalizing M with
  | zero => simp
  | succ s ih =>
    have ih' := ih (M + 1)
    have hstep := f21_step_add_b₁_nb a M N c₁ c₂ t₁ t₂ k₁ k₂ x y
    have hadd : -((M + (s + 1) : ℕ) : ℂ) + (s : ℂ) = -((M + 1 : ℕ) : ℂ) := by push_cast; ring
    have hadd1 : -((M + (s + 1) : ℕ) : ℂ) + ((s + 1 : ℕ) : ℂ) = -((M + 1 : ℕ) : ℂ) + 1 := by
      push_cast; ring
    have hM1 : -((M + 1 + s : ℕ) : ℂ) = -((M + (s + 1) : ℕ) : ℂ) := by
      rw [Nat.add_assoc, Nat.add_comm 1 s]
    rw [hM1] at ih'; rw [hadd] at ih'
    rw [hadd1, hstep, ih', Finset.sum_Icc_succ_top (Nat.le_add_left 1 s), hadd1]
    push_cast; ring

/-- Multi-step contiguous recursion shifting `b₁` to `b₁ - s` on `b₁ = -(M : ℂ)`,
`b₂ = -(N : ℂ)` for `ℱ₂⁽¹⁾` with arbitrary `t₁, t₂, k₁, k₂`. -/
theorem discreteAppellF2₁_recursion_sub_b₁_of_neg_nat_b (s : ℕ) (a : ℂ) (M N : ℕ)
    (c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ a (-(M : ℂ) - s) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y -
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * a * x / c₁) *
          ∑ r ∈ Finset.range s, discreteAppellF2₁ (a + 1) (-(M : ℂ) - r) (-(N : ℂ))
            (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := f21_step_add_b₁_nb a (M + s) N c₁ c₂ t₁ t₂ k₁ k₂ x y
    rw [show -((M + s + 1 : ℕ) : ℂ) = -(M : ℂ) - ((s + 1 : ℕ) : ℂ) by push_cast; ring,
      show -(M : ℂ) - ((s + 1 : ℕ) : ℂ) + 1 = -(M : ℂ) - (s : ℂ) by push_cast; ring] at hstep
    rw [Finset.sum_range_succ]; linear_combination ih - hstep

/-- Multi-step contiguous recursion shifting `c₁` to `c₁ - s` on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -(N : ℂ)` for `ℱ₂⁽¹⁾` with arbitrary `t₁, t₂, k₁, k₂`. -/
theorem discreteAppellF2₁_recursion_sub_c₁_of_neg_nat_b (s : ℕ) (a : ℂ) (M N : ℕ)
    (c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - (s : ℂ) + (m : ℂ) ≠ 0) (x y : ℂ) :
    discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-(N : ℂ)) (c₁ - s) c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y +
        (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * a * (-((M + 1 : ℕ) : ℂ)) * x *
          ∑ r ∈ Finset.Icc 1 s, discreteAppellF2₁ (a + 1) (-((M + 1 : ℕ) : ℂ) + 1) (-(N : ℂ))
            (c₁ + 2 - r) c₂ (t₁ - k₁) t₂ k₁ k₂ x y / ((c₁ - r) * (c₁ - r + 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hc_prev : ∀ m : ℕ, c₁ - (s : ℂ) + (m : ℂ) ≠ 0 := fun m h ↦
      hc₁ (m + 1) (by push_cast; linear_combination h)
    have hc_step : ∀ m : ℕ, (c₁ - (s : ℂ)) - 1 + (m : ℂ) ≠ 0 := fun m h ↦
      hc₁ m (by push_cast; linear_combination h)
    have hstep := f21_step_sub_c₁_nb a M N (c₁ - s) c₂ t₁ t₂ k₁ k₂ hc_step x y
    rw [show c₁ - ((s + 1 : ℕ) : ℂ) = (c₁ - (s : ℂ)) - 1 by push_cast; ring, hstep, ih hc_prev,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 s),
      show c₁ - (s : ℂ) + 1 = c₁ + 2 - ((s + 1 : ℕ) : ℂ) by push_cast; ring,
      show ((c₁ - (s : ℂ)) - 1) * (c₁ - (s : ℂ)) =
        (c₁ - ((s + 1 : ℕ) : ℂ)) * (c₁ - ((s + 1 : ℕ) : ℂ) + 1) by push_cast; ring]
    ring

/-! ### Section 3: First-Order `(θ, φ)` Differential Relations on `-ℕ` Branches -/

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

private lemma f21_eq_sum_pow_na (L M : ℕ) (hLM : L ≤ M) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) :
    (fun u v ↦ discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) =
      fun u v ↦ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (M + 1),
        discreteAppellF2₁Term (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 (m, n) * u ^ m * v ^ n := by
  ext u v
  rw [f21_eq_sum_box_neg_nat_a L M hLM b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [discreteAppellF2₁Term_def, one_pow, mul_one]

private lemma f21_eq_sum_pow_nb (M₀ N₀ M N : ℕ) (hM : M₀ ≤ M) (hN : N₀ ≤ N)
    (a c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) :
    (fun u v ↦ discreteAppellF2₁ a (-(M₀ : ℂ)) (-(N₀ : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) =
      fun u v ↦ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₁Term a (-(M₀ : ℂ)) (-(N₀ : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ 1 1 (m, n) *
          u ^ m * v ^ n := by
  ext u v
  rw [f21_eq_sum_box_neg_nat_b M₀ N₀ M N hM hN a c₁ c₂ t₁ t₂ k₁ k₂ u v]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [discreteAppellF2₁Term_def, one_pow, mul_one]

private lemma f21_mul_eq_linOp_of_box {s α β γ a₁ b₁₁ b₂₁ c₁₁ c₂₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ t₁ t₂ : ℂ}
    {k₁ k₂ M N : ℕ} (x y : ℂ)
    (h1 : discreteAppellF2₁ a₁ b₁₁ b₂₁ c₁₁ c₂₁ t₁ t₂ k₁ k₂ x y =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₁Term a₁ b₁₁ b₂₁ c₁₁ c₂₁ t₁ t₂ k₁ k₂ x y (m, n))
    (h2 : (fun u v ↦ discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ t₁ t₂ k₁ k₂ u v) =
      fun u v ↦ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₁Term a₂ b₁₂ b₂₂ c₁₂ c₂₂ t₁ t₂ k₁ k₂ 1 1 (m, n) * u ^ m * v ^ n)
    (h : ∀ m n : ℕ,
      s * discreteAppellF2₁Term a₁ b₁₁ b₂₁ c₁₁ c₂₁ t₁ t₂ k₁ k₂ x y (m, n) =
        (α + β * (m : ℂ) + γ * (n : ℂ)) *
          discreteAppellF2₁Term a₂ b₁₂ b₂₂ c₁₂ c₂₂ t₁ t₂ k₁ k₂ x y (m, n)) :
    s * discreteAppellF2₁ a₁ b₁₁ b₂₁ c₁₁ c₂₁ t₁ t₂ k₁ k₂ x y =
      linOp α β γ (fun u v ↦
        discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ t₁ t₂ k₁ k₂ u v) x y := by
  rw [h2, linOp_sum_pow, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [h m n]; simp only [discreteAppellF2₁Term_def, one_pow, mul_one]; ring

/-- First-order differential relation (1) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rel_a_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    (-((L + 1 : ℕ) : ℂ)) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂
        t₁ t₂ k₁ k₂ x y =
      eulerShiftThetaPhi (-((L + 1 : ℕ) : ℂ))
        (fun u v ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y := by
  rw [rw_tp]
  have ha1 : -((L + 1 : ℕ) : ℂ) + 1 = -(L : ℂ) := by push_cast; ring
  refine f21_mul_eq_linOp_of_box (M := L + 1) (N := L + 1) x y ?_
    (f21_eq_sum_pow_na (L + 1) (L + 1) le_rfl b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂) fun m n ↦ ?_
  · rw [ha1]; exact f21_eq_sum_box_neg_nat_a L (L + 1) (Nat.le_succ L) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y
  · simp only [discreteAppellF2₁Term_def]
    rw [show (-((L + 1 : ℕ) : ℂ)) * ((ascPochhammer ℂ (m + n)).eval (-((L + 1 : ℕ) : ℂ) + 1) *
        (ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ n).eval b₂ *
        ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n) =
        ((-((L + 1 : ℕ) : ℂ) * (ascPochhammer ℂ (m + n)).eval (-((L + 1 : ℕ) : ℂ) + 1)) *
        (ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ n).eval b₂ *
        ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n by ring, poch_add_mul_left]
    push_cast; ring

/-- First-order differential relation (2) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rel_a_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    eulerShiftThetaPhi (-((L + 1 : ℕ) : ℂ) - 1)
        (fun u v ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂
          t₁ t₂ k₁ k₂ u v) x y =
      (-((L + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  have h := discreteAppellF2₁_diff_rel_a_add_of_neg_nat_a (L + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y
  have hs : -((L + 1 + 1 : ℕ) : ℂ) = -((L + 1 : ℕ) : ℂ) - 1 := by push_cast; ring
  rw [hs, sub_add_cancel] at h; exact h.symm

/-- First-order differential relation (3) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rel_b₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    b₁ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      eulerShiftTheta b₁
        (fun u v ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y := by
  rw [rw_t]
  refine f21_mul_eq_linOp_of_box (M := L + 1) (N := L + 1) x y
    (discreteAppellF2₁_eq_sum_of_neg_nat_a (L + 1) (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y)
    (f21_eq_sum_pow_na (L + 1) (L + 1) le_rfl b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂) fun m n ↦ ?_
  simp only [discreteAppellF2₁Term_def]
  rw [show b₁ * ((ascPochhammer ℂ (m + n)).eval (-((L + 1 : ℕ) : ℂ)) *
      (ascPochhammer ℂ m).eval (b₁ + 1) * (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
      (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n) =
      ((ascPochhammer ℂ (m + n)).eval (-((L + 1 : ℕ) : ℂ)) *
      (b₁ * (ascPochhammer ℂ m).eval (b₁ + 1)) * (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
      (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n by ring, poch_add_mul_left]
  ring

/-- First-order differential relation (4) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rel_b₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    eulerShiftTheta (b₁ - 1)
        (fun u v ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v)
        x y =
      (b₁ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  simpa [sub_add_cancel] using
    (discreteAppellF2₁_diff_rel_b₁_add_of_neg_nat_a L (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y).symm

/-- First-order differential relation (5) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rel_b₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    b₂ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      eulerShiftPhi b₂
        (fun u v ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y := by
  rw [rw_p]
  refine f21_mul_eq_linOp_of_box (M := L + 1) (N := L + 1) x y
    (discreteAppellF2₁_eq_sum_of_neg_nat_a (L + 1) b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y)
    (f21_eq_sum_pow_na (L + 1) (L + 1) le_rfl b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂) fun m n ↦ ?_
  simp only [discreteAppellF2₁Term_def]
  rw [show b₂ * ((ascPochhammer ℂ (m + n)).eval (-((L + 1 : ℕ) : ℂ)) *
      (ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ n).eval (b₂ + 1) *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
      (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n) =
      ((ascPochhammer ℂ (m + n)).eval (-((L + 1 : ℕ) : ℂ)) * (ascPochhammer ℂ m).eval b₁ *
      (b₂ * (ascPochhammer ℂ n).eval (b₂ + 1)) *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
      (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n by ring, poch_add_mul_left]
  ring

/-- First-order differential relation (6) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rel_b₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    eulerShiftPhi (b₂ - 1)
        (fun u v ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ u v)
        x y =
      (b₂ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  simpa [sub_add_cancel] using
    (discreteAppellF2₁_diff_rel_b₂_add_of_neg_nat_a L b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ x y).symm

/-- First-order differential relation (7) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rel_c₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    (c₁ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y =
      eulerShiftTheta (c₁ - 1)
        (fun u v ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y := by
  rw [rw_t]
  refine f21_mul_eq_linOp_of_box (M := L + 1) (N := L + 1) x y
    (discreteAppellF2₁_eq_sum_of_neg_nat_a (L + 1) b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y)
    (f21_eq_sum_pow_na (L + 1) (L + 1) le_rfl b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂) fun m n ↦ ?_
  have hp := poch_div_sub_one hc₁ m
  simp only [discreteAppellF2₁Term_def]
  rw [show (c₁ - 1) * ((ascPochhammer ℂ (m + n)).eval (-((L + 1 : ℕ) : ℂ)) *
      (ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) /
      ((ascPochhammer ℂ m).eval (c₁ - 1) * (ascPochhammer ℂ n).eval c₂ *
      (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n) =
      (ascPochhammer ℂ (m + n)).eval (-((L + 1 : ℕ) : ℂ)) * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) *
      ((c₁ - 1) / (ascPochhammer ℂ m).eval (c₁ - 1)) /
      ((ascPochhammer ℂ n).eval c₂ * (m.factorial : ℂ) * (n.factorial : ℂ)) *
      x ^ m * y ^ n by ring, hp]
  ring

/-- First-order differential relation (8) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rel_c₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftTheta c₁
        (fun u v ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ u v)
        x y =
      c₁ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  simpa [add_sub_cancel_right] using
    (discreteAppellF2₁_diff_rel_c₁_sub_of_neg_nat_a L b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂
      (fun m ↦ by simpa [add_sub_cancel_right] using hc₁ m) x y).symm

/-- First-order differential relation (9) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rel_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    (c₂ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y =
      eulerShiftPhi (c₂ - 1)
        (fun u v ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y := by
  rw [rw_p]
  refine f21_mul_eq_linOp_of_box (M := L + 1) (N := L + 1) x y
    (discreteAppellF2₁_eq_sum_of_neg_nat_a (L + 1) b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y)
    (f21_eq_sum_pow_na (L + 1) (L + 1) le_rfl b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂) fun m n ↦ ?_
  have hp := poch_div_sub_one hc₂ n
  simp only [discreteAppellF2₁Term_def]
  rw [show (c₂ - 1) * ((ascPochhammer ℂ (m + n)).eval (-((L + 1 : ℕ) : ℂ)) *
      (ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval (c₂ - 1) *
      (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n) =
      (ascPochhammer ℂ (m + n)).eval (-((L + 1 : ℕ) : ℂ)) * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) *
      ((c₂ - 1) / (ascPochhammer ℂ n).eval (c₂ - 1)) /
      ((ascPochhammer ℂ m).eval c₁ * (m.factorial : ℂ) * (n.factorial : ℂ)) *
      x ^ m * y ^ n by ring, hp]
  ring

/-- First-order differential relation (10) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rel_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftPhi c₂
        (fun u v ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ u v)
        x y =
      c₂ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  simpa [add_sub_cancel_right] using
    (discreteAppellF2₁_diff_rel_c₂_sub_of_neg_nat_a L b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂
      (fun n ↦ by simpa [add_sub_cancel_right] using hc₂ n) x y).symm

/-- First-order differential relation (1) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rel_a_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    a * discreteAppellF2₁ (a + 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂
        t₁ t₂ k₁ k₂ x y =
      eulerShiftThetaPhi a (fun u v ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y := by
  rw [rw_tp]
  refine f21_mul_eq_linOp_of_box (M := M + 1) (N := N + 1) x y
    (discreteAppellF2₁_eq_sum_of_neg_nat_b (a + 1) (M + 1) (N + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y)
    (f21_eq_sum_pow_nb (M + 1) (N + 1) (M + 1) (N + 1) le_rfl le_rfl a c₁ c₂ t₁ t₂ k₁ k₂)
    fun m n ↦ ?_
  simp only [discreteAppellF2₁Term_def]
  rw [show a * ((ascPochhammer ℂ (m + n)).eval (a + 1) *
      (ascPochhammer ℂ m).eval (-((M + 1 : ℕ) : ℂ)) *
      (ascPochhammer ℂ n).eval (-((N + 1 : ℕ) : ℂ)) *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
      (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n) =
      ((a * (ascPochhammer ℂ (m + n)).eval (a + 1)) *
      (ascPochhammer ℂ m).eval (-((M + 1 : ℕ) : ℂ)) *
      (ascPochhammer ℂ n).eval (-((N + 1 : ℕ) : ℂ)) *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
      (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n by ring, poch_add_mul_left]
  push_cast; ring

/-- First-order differential relation (2) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rel_a_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    eulerShiftThetaPhi (a - 1) (fun u v ↦ discreteAppellF2₁ (a - 1) (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y =
      (a - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂
        t₁ t₂ k₁ k₂ x y := by
  simpa [sub_add_cancel] using
    (discreteAppellF2₁_diff_rel_a_add_of_neg_nat_b (a - 1) M N c₁ c₂ t₁ t₂ k₁ k₂ x y).symm

/-- First-order differential relation (3) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rel_b₁_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    (-((M + 1 : ℕ) : ℂ)) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ) + 1)
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      eulerShiftTheta (-((M + 1 : ℕ) : ℂ)) (fun u v ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y := by
  rw [rw_t]
  have hm1 : -((M + 1 : ℕ) : ℂ) + 1 = -(M : ℂ) := by push_cast; ring
  refine f21_mul_eq_linOp_of_box (M := M + 1) (N := N + 1) x y ?_
    (f21_eq_sum_pow_nb (M + 1) (N + 1) (M + 1) (N + 1) le_rfl le_rfl a c₁ c₂ t₁ t₂ k₁ k₂)
    fun m n ↦ ?_
  · rw [hm1]
    exact f21_eq_sum_box_neg_nat_b M (N + 1) (M + 1) (N + 1) (Nat.le_succ M) le_rfl
      a c₁ c₂ t₁ t₂ k₁ k₂ x y
  · simp only [discreteAppellF2₁Term_def]
    rw [show (-((M + 1 : ℕ) : ℂ)) * ((ascPochhammer ℂ (m + n)).eval a *
        (ascPochhammer ℂ m).eval (-((M + 1 : ℕ) : ℂ) + 1) *
        (ascPochhammer ℂ n).eval (-((N + 1 : ℕ) : ℂ)) *
        ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n) =
        ((ascPochhammer ℂ (m + n)).eval a *
        (-((M + 1 : ℕ) : ℂ) * (ascPochhammer ℂ m).eval (-((M + 1 : ℕ) : ℂ) + 1)) *
        (ascPochhammer ℂ n).eval (-((N + 1 : ℕ) : ℂ)) *
        ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n by ring, poch_add_mul_left]
    ring

/-- First-order differential relation (4) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rel_b₁_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    eulerShiftTheta (-((M + 1 : ℕ) : ℂ) - 1) (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ) - 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y =
      (-((M + 1 : ℕ) : ℂ) - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  have h := discreteAppellF2₁_diff_rel_b₁_add_of_neg_nat_b a (M + 1) N c₁ c₂ t₁ t₂ k₁ k₂ x y
  have hs : -((M + 1 + 1 : ℕ) : ℂ) = -((M + 1 : ℕ) : ℂ) - 1 := by push_cast; ring
  rw [hs, sub_add_cancel] at h; exact h.symm

/-- First-order differential relation (5) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rel_b₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    (-((N + 1 : ℕ) : ℂ)) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ) + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      eulerShiftPhi (-((N + 1 : ℕ) : ℂ)) (fun u v ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y := by
  rw [rw_p]
  have hn1 : -((N + 1 : ℕ) : ℂ) + 1 = -(N : ℂ) := by push_cast; ring
  refine f21_mul_eq_linOp_of_box (M := M + 1) (N := N + 1) x y ?_
    (f21_eq_sum_pow_nb (M + 1) (N + 1) (M + 1) (N + 1) le_rfl le_rfl a c₁ c₂ t₁ t₂ k₁ k₂)
    fun m n ↦ ?_
  · rw [hn1]
    exact f21_eq_sum_box_neg_nat_b (M + 1) N (M + 1) (N + 1) le_rfl (Nat.le_succ N)
      a c₁ c₂ t₁ t₂ k₁ k₂ x y
  · simp only [discreteAppellF2₁Term_def]
    rw [show (-((N + 1 : ℕ) : ℂ)) * ((ascPochhammer ℂ (m + n)).eval a *
        (ascPochhammer ℂ m).eval (-((M + 1 : ℕ) : ℂ)) *
        (ascPochhammer ℂ n).eval (-((N + 1 : ℕ) : ℂ) + 1) *
        ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n) =
        ((ascPochhammer ℂ (m + n)).eval a *
        (ascPochhammer ℂ m).eval (-((M + 1 : ℕ) : ℂ)) *
        (-((N + 1 : ℕ) : ℂ) * (ascPochhammer ℂ n).eval (-((N + 1 : ℕ) : ℂ) + 1)) *
        ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n by ring, poch_add_mul_left]
    ring

/-- First-order differential relation (6) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rel_b₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    eulerShiftPhi (-((N + 1 : ℕ) : ℂ) - 1) (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) - 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y =
      (-((N + 1 : ℕ) : ℂ) - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  have h := discreteAppellF2₁_diff_rel_b₂_add_of_neg_nat_b a M (N + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y
  have hs : -((N + 1 + 1 : ℕ) : ℂ) = -((N + 1 : ℕ) : ℂ) - 1 := by push_cast; ring
  rw [hs, sub_add_cancel] at h; exact h.symm

/-- First-order differential relation (7) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rel_c₁_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    (c₁ - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ - 1) c₂
        t₁ t₂ k₁ k₂ x y =
      eulerShiftTheta (c₁ - 1) (fun u v ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y := by
  rw [rw_t]
  refine f21_mul_eq_linOp_of_box (M := M + 1) (N := N + 1) x y
    (discreteAppellF2₁_eq_sum_of_neg_nat_b a (M + 1) (N + 1) (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y)
    (f21_eq_sum_pow_nb (M + 1) (N + 1) (M + 1) (N + 1) le_rfl le_rfl a c₁ c₂ t₁ t₂ k₁ k₂)
    fun m n ↦ ?_
  have hp := poch_div_sub_one hc₁ m
  simp only [discreteAppellF2₁Term_def]
  rw [show (c₁ - 1) * ((ascPochhammer ℂ (m + n)).eval a *
      (ascPochhammer ℂ m).eval (-((M + 1 : ℕ) : ℂ)) *
      (ascPochhammer ℂ n).eval (-((N + 1 : ℕ) : ℂ)) *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) /
      ((ascPochhammer ℂ m).eval (c₁ - 1) * (ascPochhammer ℂ n).eval c₂ *
      (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n) =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval (-((M + 1 : ℕ) : ℂ)) *
      (ascPochhammer ℂ n).eval (-((N + 1 : ℕ) : ℂ)) *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) *
      ((c₁ - 1) / (ascPochhammer ℂ m).eval (c₁ - 1)) /
      ((ascPochhammer ℂ n).eval c₂ * (m.factorial : ℂ) * (n.factorial : ℂ)) *
      x ^ m * y ^ n by ring, hp]
  ring

/-- First-order differential relation (8) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rel_c₁_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftTheta c₁ (fun u v ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) (c₁ + 1) c₂ t₁ t₂ k₁ k₂ u v) x y =
      c₁ * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂
        t₁ t₂ k₁ k₂ x y := by
  simpa [add_sub_cancel_right] using
    (discreteAppellF2₁_diff_rel_c₁_sub_of_neg_nat_b a M N (c₁ + 1) c₂ t₁ t₂ k₁ k₂
      (fun m ↦ by simpa [add_sub_cancel_right] using hc₁ m) x y).symm

/-- First-order differential relation (9) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rel_c₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    (c₂ - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ - 1)
        t₁ t₂ k₁ k₂ x y =
      eulerShiftPhi (c₂ - 1) (fun u v ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y := by
  rw [rw_p]
  refine f21_mul_eq_linOp_of_box (M := M + 1) (N := N + 1) x y
    (discreteAppellF2₁_eq_sum_of_neg_nat_b a (M + 1) (N + 1) c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y)
    (f21_eq_sum_pow_nb (M + 1) (N + 1) (M + 1) (N + 1) le_rfl le_rfl a c₁ c₂ t₁ t₂ k₁ k₂)
    fun m n ↦ ?_
  have hp := poch_div_sub_one hc₂ n
  simp only [discreteAppellF2₁Term_def]
  rw [show (c₂ - 1) * ((ascPochhammer ℂ (m + n)).eval a *
      (ascPochhammer ℂ m).eval (-((M + 1 : ℕ) : ℂ)) *
      (ascPochhammer ℂ n).eval (-((N + 1 : ℕ) : ℂ)) *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval (c₂ - 1) *
      (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n) =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval (-((M + 1 : ℕ) : ℂ)) *
      (ascPochhammer ℂ n).eval (-((N + 1 : ℕ) : ℂ)) *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) *
      ((c₂ - 1) / (ascPochhammer ℂ n).eval (c₂ - 1)) /
      ((ascPochhammer ℂ m).eval c₁ * (m.factorial : ℂ) * (n.factorial : ℂ)) *
      x ^ m * y ^ n by ring, hp]
  ring

/-- First-order differential relation (10) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rel_c₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftPhi c₂ (fun u v ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ + 1) t₁ t₂ k₁ k₂ u v) x y =
      c₂ * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂
        t₁ t₂ k₁ k₂ x y := by
  simpa [add_sub_cancel_right] using
    (discreteAppellF2₁_diff_rel_c₂_sub_of_neg_nat_b a M N c₁ (c₂ + 1) t₁ t₂ k₁ k₂
      (fun n ↦ by simpa [add_sub_cancel_right] using hc₂ n) x y).symm

end Papers.arxiv_2401_06501

end
