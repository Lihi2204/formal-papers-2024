module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranjal Jain, Shuo Li, "On the Partial Sum
   of Subword-Counting Sequences", arXiv:2411.09819 (v1), https://arxiv.org/abs/2411.09819.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09819.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Examples for Subword-Counting Sequences

This module formalizes the motivating examples from Section 2 (`\label{ex-01}` and
`\label{ex-011}`) and the concrete Section 3 examples (`\label{ex-brackets}` and the orbit and
matrix example for `w = 011`) of `arXiv:2411.09819`.

## Main declarations

- `Papers.arxiv_2411_09819.S01`, `Papers.arxiv_2411_09819.T01`: partial sums for `w = 01`,
  recurrences, `O(N^{1/2})` bounds, and `propertyP_01`.
- `Papers.arxiv_2411_09819.S011`, `Papers.arxiv_2411_09819.T011`,
  `Papers.arxiv_2411_09819.U011`, `Papers.arxiv_2411_09819.V011`: partial sums for `w = 011`.
- `Papers.arxiv_2411_09819.vec011`, `Papers.arxiv_2411_09819.const011`,
  `Papers.arxiv_2411_09819.mat011`, `Papers.arxiv_2411_09819.matA011`,
  `Papers.arxiv_2411_09819.matB011`: matrix-vector system for `w = 011`, eigenvalue bound
  `‖lam‖ < 2`, minimal-polynomial relation `mat011 ^ 4 = (2 : ℂ) • mat011 ^ 2`, and
  `propertyP_011`.
- `Papers.arxiv_2411_09819.ex_brackets`, `Papers.arxiv_2411_09819.orbit_011_eq`,
  `Papers.arxiv_2411_09819.orbit011Equiv`, `Papers.arxiv_2411_09819.M_011_eq_mat011`,
  `Papers.arxiv_2411_09819.partialSumVec_011_eq_vec011`: Section 3 examples.

## Source correspondence

Formalizes Section 2 and Section 3
(`\label{ex-brackets}` and the `w = 011` orbit/matrix example) of
`subwords-counting.tex`.
-/

namespace Papers.arxiv_2411_09819

public section

open Filter

/-! ### Common algebraic and analytic helpers -/

private lemma neg_one_pow_add_two_mul {R : Type*} [Ring R] (a b : ℕ) :
    (-1 : R) ^ (a + 2 * b) = (-1 : R) ^ a := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma neg_one_pow_mod_two {R : Type*} [Ring R] (k : ℕ) :
    (-1 : R) ^ (k % 2) = (-1 : R) ^ k := by
  have h : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
  conv_rhs => rw [← h, add_comm]
  exact (neg_one_pow_add_two_mul (k % 2) (k / 2)).symm

private lemma neg_one_pow_add_one {R : Type*} [Ring R] (a : ℕ) :
    (-1 : R) ^ (a + 1) = -((-1 : R) ^ a) := by
  rw [pow_succ, mul_neg_one]

private lemma s0_two_mul (k : ℕ) : s [false] (2 * (k + 1)) = s [false] (k + 1) + 1 := by
  simpa [s_nil] using s_append_false_two_mul [] (Nat.succ_pos k)

private lemma s0_two_mul_add_one (k : ℕ) : s [false] (2 * (k + 1) + 1) = s [false] (k + 1) := by
  simpa using s_append_false_two_mul_add_one [] (Nat.succ_pos k)

private lemma s01_two_mul (k : ℕ) : s [false, true] (2 * (k + 1)) = s [false, true] (k + 1) := by
  simpa using s_append_true_two_mul [false] (Nat.succ_pos k)

private lemma s01_two_mul_add_one (k : ℕ) :
    s [false, true] (2 * (k + 1) + 1) = s [false, true] (k + 1) + s [false] (k + 1) := by
  simpa using s_append_true_two_mul_add_one [false] (Nat.succ_pos k)

private lemma s011_two_mul (k : ℕ) :
    s [false, true, true] (2 * (k + 1)) = s [false, true, true] (k + 1) := by
  simpa using s_append_true_two_mul [false, true] (Nat.succ_pos k)

private lemma s011_two_mul_add_one (k : ℕ) :
    s [false, true, true] (2 * (k + 1) + 1) =
      s [false, true, true] (k + 1) + s [false, true] (k + 1) := by
  simpa using s_append_true_two_mul_add_one [false, true] (Nat.succ_pos k)

private lemma sum_range_two_mul_add_two {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) (N : ℕ) :
    ∑ n ∈ Finset.range (2 * N + 2), f n =
      f 0 + f 1 + ∑ k ∈ Finset.range N, f (2 * (k + 1)) +
        ∑ k ∈ Finset.range N, f (2 * (k + 1) + 1) := by
  induction N with
  | zero => simp [Finset.sum_range_succ]
  | succ N ih =>
    rw [show 2 * (N + 1) + 2 = (2 * N + 2) + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ,
      show 2 * N + 2 = 2 * (N + 1) by ring, show 2 * N + 2 + 1 = 2 * (N + 1) + 1 by ring]
    abel

private lemma sum_neg_one_split (f g h : ℕ → ℕ) (σ₁ σ₂ : ℝ) (N : ℕ)
    (heven : ∀ k, (-1 : ℝ) ^ f (2 * (k + 1)) = σ₁ * (-1 : ℝ) ^ g (k + 1))
    (hodd : ∀ k, (-1 : ℝ) ^ f (2 * (k + 1) + 1) = σ₂ * (-1 : ℝ) ^ h (k + 1)) :
    ∑ n ∈ Finset.range (2 * N + 2), (-1 : ℝ) ^ f n =
      (-1 : ℝ) ^ f 0 + (-1 : ℝ) ^ f 1 +
        σ₁ * ((∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ g n) - (-1 : ℝ) ^ g 0) +
        σ₂ * ((∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ h n) - (-1 : ℝ) ^ h 0) := by
  rw [sum_range_two_mul_add_two]
  have h1 : ∑ k ∈ Finset.range N, (-1 : ℝ) ^ f (2 * (k + 1)) =
      σ₁ * ((∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ g n) - (-1 : ℝ) ^ g 0) := by
    simp_rw [heven, ← Finset.mul_sum, Finset.sum_range_succ' _ N]; ring
  have h2 : ∑ k ∈ Finset.range N, (-1 : ℝ) ^ f (2 * (k + 1) + 1) =
      σ₂ * ((∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ h n) - (-1 : ℝ) ^ h 0) := by
    simp_rw [hodd, ← Finset.mul_sum, Finset.sum_range_succ' _ N]; ring
  rw [h1, h2]

private lemma abs_sum_range_add_sub_le (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (N k : ℕ) :
    |(∑ n ∈ Finset.range (N + k + 1), f n) - ∑ n ∈ Finset.range (N + 1), f n| ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show N + (k + 1) + 1 = (N + k + 1) + 1 by ring, Finset.sum_range_succ]
    have htri := abs_add_le
      ((∑ n ∈ Finset.range (N + k + 1), f n) - ∑ n ∈ Finset.range (N + 1), f n) (f (N + k + 1))
    have heq : (∑ n ∈ Finset.range (N + k + 1), f n) + f (N + k + 1) -
        ∑ n ∈ Finset.range (N + 1), f n =
        ((∑ n ∈ Finset.range (N + k + 1), f n) - ∑ n ∈ Finset.range (N + 1), f n) +
          f (N + k + 1) := by ring
    rw [heq]
    have hsucc : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    linarith [hf (N + k + 1)]

private lemma two_mul_sqrt_div_four_le (n : ℕ) : 2 * √((n / 4 : ℕ) : ℝ) ≤ √(n : ℝ) := by
  have h2 : (2 : ℝ) = √4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
  rw [h2, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  exact Real.sqrt_le_sqrt (by exact_mod_cast (show 4 * (n / 4) ≤ n by omega))

private lemma norm_le_sqrt_of_rec_four (f : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ n, 0 ≤ f n) (hrec : ∀ n, f n ≤ 2 * f (n / 4) + C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → f n ≤ K * √(n : ℝ) := by
  let K : ℝ := max (f 1 + C) (max (f 2 + C) (f 3 + C))
  have hK0 : 0 ≤ K := le_trans (add_nonneg (hf 1) hC) (le_max_left _ _)
  refine ⟨K, hK0, ?_⟩
  have hstrong : ∀ n : ℕ, 1 ≤ n → f n ≤ K * √(n : ℝ) - C := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases hn4 : n < 4
      · have hsqrt1 : (1 : ℝ) ≤ √(n : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
        have hKge : f n + C ≤ K := by
          interval_cases n
          · exact le_max_left _ _
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
        nlinarith
      · have ihq := ih (n / 4) (by omega) (by omega)
        have hmul := mul_le_mul_of_nonneg_left (two_mul_sqrt_div_four_le n) hK0
        linarith [hrec n]
  exact fun n hn ↦ by linarith [hstrong n hn]

/-! ### Example 1: `w = 01` -/

/-- Partial sum `S_N = ∑_{n=0}^N (-1)^{s_{01}(n)}` from `\label{ex-01}`. -/
def S01 (N : ℕ) : ℝ := ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ s [false, true] n

lemma S01_def (N : ℕ) :
    S01 N = ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ s [false, true] n := by rfl

/-- Auxiliary partial sum `T_N = ∑_{n=0}^N (-1)^{s_{01}(n) + s_0(n)}` from `\label{ex-01}`. -/
def T01 (N : ℕ) : ℝ := ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ (s [false, true] n + s [false] n)

lemma T01_def (N : ℕ) :
    T01 N = ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ (s [false, true] n + s [false] n) := by rfl

/-- Recurrence `\label{S_2N+1}`: `S_{2N+1} = 2 + S_N + T_N`. -/
theorem S01_two_mul_add_one (N : ℕ) : S01 (2 * N + 1) = 2 + S01 N + T01 N := by
  rw [S01_def, S01_def, T01_def, show 2 * N + 1 + 1 = 2 * N + 2 by ring]
  rw [sum_neg_one_split (fun n ↦ s [false, true] n) (fun n ↦ s [false, true] n)
    (fun n ↦ s [false, true] n + s [false] n) 1 1 N]
  · simp [s_zero_of_two_le, s_one_of_two_le, s_zero_false]; ring
  · intro k; rw [s01_two_mul k, one_mul]
  · intro k; rw [s01_two_mul_add_one k, one_mul]

/-- Recurrence `\label{T_2N+1}`: `T_{2N+1} = -2 - T_N + S_N`. -/
theorem T01_two_mul_add_one (N : ℕ) : T01 (2 * N + 1) = -2 - T01 N + S01 N := by
  rw [T01_def, T01_def, S01_def, show 2 * N + 1 + 1 = 2 * N + 2 by ring]
  rw [sum_neg_one_split (fun n ↦ s [false, true] n + s [false] n)
    (fun n ↦ s [false, true] n + s [false] n) (fun n ↦ s [false, true] n) (-1) 1 N]
  · simp [s_zero_of_two_le, s_one_of_two_le, s_zero_false, s_one_false]; ring
  · intro k; rw [s01_two_mul k, s0_two_mul k, ← add_assoc, neg_one_pow_add_one]; ring
  · intro k
    rw [s01_two_mul_add_one k, s0_two_mul_add_one k,
      show s [false, true] (k + 1) + s [false] (k + 1) + s [false] (k + 1) =
        s [false, true] (k + 1) + 2 * s [false] (k + 1) by ring,
      neg_one_pow_add_two_mul, one_mul]

/-- Sum of `\label{S_2N+1}` and `\label{T_2N+1}`: `S_{2N+1} + T_{2N+1} = 2 S_N`. -/
theorem S01_add_T01_two_mul_add_one (N : ℕ) : S01 (2 * N + 1) + T01 (2 * N + 1) = 2 * S01 N := by
  linarith [S01_two_mul_add_one N, T01_two_mul_add_one N]

/-- Difference of `\label{S_2N+1}` and `\label{T_2N+1}`: `S_{2N+1} - T_{2N+1} = 4 + 2 T_N`. -/
theorem S01_sub_T01_two_mul_add_one (N : ℕ) :
    S01 (2 * N + 1) - T01 (2 * N + 1) = 4 + 2 * T01 N := by
  linarith [S01_two_mul_add_one N, T01_two_mul_add_one N]

/-- Eliminating `T` in `\label{ex-01}` gives `S_{4N+3} = 2 + 2 S_N`. -/
theorem S01_four_mul_add_three (N : ℕ) : S01 (4 * N + 3) = 2 + 2 * S01 N := by
  rw [show 4 * N + 3 = 2 * (2 * N + 1) + 1 by ring, S01_two_mul_add_one]
  linarith [S01_add_T01_two_mul_add_one N]

/-- Submultiplicative recurrence `|S_N| ≤ 2 |S_{⌊N/4⌋}| + 5` from `\label{ex-01}`. -/
theorem abs_S01_le (N : ℕ) : |S01 N| ≤ 2 * |S01 (N / 4)| + 5 := by
  let q := N / 4
  let r := N % 4
  have hr : r < 4 := Nat.mod_lt N (by omega)
  have hN : N + (3 - r) = 4 * q + 3 := by
    have hdiv := Nat.div_add_mod N 4; change 4 * q + r = N at hdiv; omega
  have hdiff : |S01 (4 * q + 3) - S01 N| ≤ 3 := by
    rw [S01_def, S01_def, ← hN]
    exact le_trans (abs_sum_range_add_sub_le (fun n ↦ (-1 : ℝ) ^ s [false, true] n)
      (fun n ↦ by simp) N (3 - r)) (by exact_mod_cast (Nat.sub_le 3 r))
  have htri : |S01 N| ≤ |S01 (4 * q + 3)| + 3 := by
    have := abs_sub (S01 (4 * q + 3)) (S01 (4 * q + 3) - S01 N)
    rw [sub_sub_cancel] at this; linarith
  have hrec : |S01 (4 * q + 3)| ≤ 2 + 2 * |S01 q| := by
    rw [S01_four_mul_add_three]
    have h1 := abs_add_le (2 : ℝ) (2 * S01 q); rw [abs_mul] at h1; norm_num at h1; linarith
  linarith

private lemma S01_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → |S01 N| ≤ K * √(N : ℝ) :=
  norm_le_sqrt_of_rec_four (fun N ↦ |S01 N|) 5 (by norm_num) (fun _ ↦ abs_nonneg _) abs_S01_le

/-- `S_{01}(N) = O(N^{1/2})` from `\label{ex-01}`. -/
theorem S01_isBigO : S01 =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) := by
  rcases S01_bound with ⟨K, _, hK⟩
  refine Asymptotics.IsBigO.of_bound K (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _),
    ← Real.sqrt_eq_rpow]
  exact hK N hN

/-- `T_{01}(N) = O(N^{1/2})` from `\label{ex-01}`. -/
theorem T01_isBigO : T01 =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) := by
  rcases S01_bound with ⟨K, hK0, hK⟩
  refine Asymptotics.IsBigO.of_bound (3 * K + 2) (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hT : T01 N = S01 (2 * N + 1) - S01 N - 2 := by linarith [S01_two_mul_add_one N]
  have hsqrt1 : (1 : ℝ) ≤ √(N : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hsqrt2 : √((2 * N + 1 : ℕ) : ℝ) ≤ 2 * √(N : ℝ) := by
    have h2 : (2 : ℝ) = √4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
    rw [h2, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show 2 * N + 1 ≤ 4 * N by omega))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _),
    ← Real.sqrt_eq_rpow, hT]
  have h1 := abs_sub (S01 (2 * N + 1) - S01 N) 2
  have h2 := abs_sub (S01 (2 * N + 1)) (S01 N)
  norm_num at h1
  have hmul := mul_le_mul_of_nonneg_left hsqrt2 hK0
  linarith [hK (2 * N + 1) (by omega), hK N hN]

/-- The word `01` satisfies *Property P*. -/
theorem propertyP_01 : PropertyP [false, true] := by
  rw [propertyP_iff]
  refine ⟨1 / 2, by norm_num, ?_⟩
  have heq : (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ s [false, true] n) = S01 :=
    funext fun N ↦ (S01_def N).symm
  rw [heq, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  exact S01_isBigO

/-! ### Example 2: `w = 011` -/

/-- Partial sum `S_N = ∑_{n=0}^N (-1)^{s_{011}(n)}` from `\label{ex-011}`. -/
def S011 (N : ℕ) : ℝ := ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ s [false, true, true] n

lemma S011_def (N : ℕ) :
    S011 N = ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ s [false, true, true] n := by rfl

/-- Auxiliary partial sum `T_N = ∑_{n=0}^N (-1)^{s_{011}(n) + s_{01}(n)}` from `\label{ex-011}`. -/
def T011 (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ (s [false, true, true] n + s [false, true] n)

lemma T011_def (N : ℕ) :
    T011 N =
      ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ (s [false, true, true] n + s [false, true] n) := by
  rfl

/-- Auxiliary partial sum `U_N = ∑_{n=0}^N (-1)^{s_{011}(n) + s_0(n)}` from `\label{ex-011}`. -/
def U011 (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ (s [false, true, true] n + s [false] n)

lemma U011_def (N : ℕ) :
    U011 N = ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ (s [false, true, true] n + s [false] n) := by
  rfl

/-- Auxiliary partial sum `V_N = ∑_{n=0}^N (-1)^{s_{011}(n) + s_{01}(n) + s_0(n)}` from
`\label{ex-011}`. -/
def V011 (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1),
    (-1 : ℝ) ^ (s [false, true, true] n + s [false, true] n + s [false] n)

lemma V011_def (N : ℕ) :
    V011 N =
      ∑ n ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ (s [false, true, true] n + s [false, true] n + s [false] n) := by rfl

/-- Recurrence `S_{2N+1} = S_N + T_N` from `\label{ex-011}`. -/
theorem S011_two_mul_add_one (N : ℕ) : S011 (2 * N + 1) = S011 N + T011 N := by
  rw [S011_def, S011_def, T011_def, show 2 * N + 1 + 1 = 2 * N + 2 by ring]
  rw [sum_neg_one_split (fun n ↦ s [false, true, true] n) (fun n ↦ s [false, true, true] n)
    (fun n ↦ s [false, true, true] n + s [false, true] n) 1 1 N]
  · simp [s_zero_of_two_le, s_one_of_two_le]; ring
  · intro k; rw [s011_two_mul k, one_mul]
  · intro k; rw [s011_two_mul_add_one k, one_mul]

/-- Recurrence `T_{2N+1} = 2 + T_N + U_N` from `\label{ex-011}`. -/
theorem T011_two_mul_add_one (N : ℕ) : T011 (2 * N + 1) = 2 + T011 N + U011 N := by
  rw [T011_def, T011_def, U011_def, show 2 * N + 1 + 1 = 2 * N + 2 by ring]
  rw [sum_neg_one_split (fun n ↦ s [false, true, true] n + s [false, true] n)
    (fun n ↦ s [false, true, true] n + s [false, true] n)
    (fun n ↦ s [false, true, true] n + s [false] n) 1 1 N]
  · simp [s_zero_of_two_le, s_one_of_two_le, s_zero_false]; ring
  · intro k; rw [s011_two_mul k, s01_two_mul k, one_mul]
  · intro k
    rw [s011_two_mul_add_one k, s01_two_mul_add_one k,
      show s [false, true, true] (k + 1) + s [false, true] (k + 1) +
        (s [false, true] (k + 1) + s [false] (k + 1)) =
        (s [false, true, true] (k + 1) + s [false] (k + 1)) +
          2 * s [false, true] (k + 1) by ring,
      neg_one_pow_add_two_mul, one_mul]

/-- Recurrence `U_{2N+1} = -U_N + V_N` from `\label{ex-011}`. -/
theorem U011_two_mul_add_one (N : ℕ) : U011 (2 * N + 1) = -U011 N + V011 N := by
  rw [U011_def, U011_def, V011_def, show 2 * N + 1 + 1 = 2 * N + 2 by ring]
  rw [sum_neg_one_split (fun n ↦ s [false, true, true] n + s [false] n)
    (fun n ↦ s [false, true, true] n + s [false] n)
    (fun n ↦ s [false, true, true] n + s [false, true] n + s [false] n) (-1) 1 N]
  · simp [s_zero_of_two_le, s_one_of_two_le, s_zero_false, s_one_false]; ring
  · intro k; rw [s011_two_mul k, s0_two_mul k, ← add_assoc, neg_one_pow_add_one]; ring
  · intro k; rw [s011_two_mul_add_one k, s0_two_mul_add_one k, one_mul]

/-- Recurrence `V_{2N+1} = -2 - V_N + S_N` from `\label{ex-011}`. -/
theorem V011_two_mul_add_one (N : ℕ) : V011 (2 * N + 1) = -2 - V011 N + S011 N := by
  rw [V011_def, V011_def, S011_def, show 2 * N + 1 + 1 = 2 * N + 2 by ring]
  rw [sum_neg_one_split (fun n ↦ s [false, true, true] n + s [false, true] n + s [false] n)
    (fun n ↦ s [false, true, true] n + s [false, true] n + s [false] n)
    (fun n ↦ s [false, true, true] n) (-1) 1 N]
  · simp [s_zero_of_two_le, s_one_of_two_le, s_zero_false, s_one_false]; ring
  · intro k
    rw [s011_two_mul k, s01_two_mul k, s0_two_mul k, ← add_assoc, neg_one_pow_add_one]; ring
  · intro k
    rw [s011_two_mul_add_one k, s01_two_mul_add_one k, s0_two_mul_add_one k,
      show s [false, true, true] (k + 1) + s [false, true] (k + 1) +
        (s [false, true] (k + 1) + s [false] (k + 1)) + s [false] (k + 1) =
        s [false, true, true] (k + 1) +
          2 * (s [false, true] (k + 1) + s [false] (k + 1)) by ring,
      neg_one_pow_add_two_mul, one_mul]

/-- Partial-sum vector `v_N = [S_N, T_N, U_N, V_N]^T` in `EuclideanSpace ℂ (Fin 4)`. -/
noncomputable def vec011 (N : ℕ) : EuclideanSpace ℂ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℂ).symm
    ![(S011 N : ℂ), (T011 N : ℂ), (U011 N : ℂ), (V011 N : ℂ)]

lemma vec011_def (N : ℕ) :
    vec011 N = (EuclideanSpace.equiv (Fin 4) ℂ).symm
      ![(S011 N : ℂ), (T011 N : ℂ), (U011 N : ℂ), (V011 N : ℂ)] := by rfl

@[simp]
lemma vec011_apply (N : ℕ) (i : Fin 4) :
    vec011 N i = ![(S011 N : ℂ), (T011 N : ℂ), (U011 N : ℂ), (V011 N : ℂ)] i := by rfl

/-- Constant shift vector `c = [0, 2, 0, -2]^T` from `\label{ex-011}`. -/
noncomputable def const011 : EuclideanSpace ℂ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℂ).symm ![0, 2, 0, -2]

lemma const011_def : const011 = (EuclideanSpace.equiv (Fin 4) ℂ).symm ![0, 2, 0, -2] := by rfl

@[simp]
lemma const011_apply (i : Fin 4) : const011 i = ![0, 2, 0, -2] i := by rfl

/-- Transition matrix `M` for `w = 011` from `\label{ex-011}`. -/
def mat011 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, -1, 1], ![1, 0, 0, -1]]

lemma mat011_def :
    mat011 = Matrix.of ![![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, -1, 1], ![1, 0, 0, -1]] := by rfl

@[simp]
lemma mat011_apply (i j : Fin 4) :
    mat011 i j = (![![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, -1, 1], ![1, 0, 0, -1]] :
      Fin 4 → Fin 4 → ℂ) i j := by rfl

/-- Signed diagonal matrix `A` from `\label{ex-011}`. -/
def matA011 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]

lemma matA011_def :
    matA011 = Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]] := by rfl

@[simp]
lemma matA011_apply (i j : Fin 4) :
    matA011 i j = (![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]] :
      Fin 4 → Fin 4 → ℂ) i j := by rfl

/-- Cyclic permutation matrix `B` from `\label{ex-011}`. -/
def matB011 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0]]

lemma matB011_def :
    matB011 = Matrix.of ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0]] := by rfl

@[simp]
lemma matB011_apply (i j : Fin 4) :
    matB011 i j = (![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0]] :
      Fin 4 → Fin 4 → ℂ) i j := by rfl

/-- Decomposition `M = A + B` from `\label{ex-011}`. -/
theorem mat011_eq_add : mat011 = matA011 + matB011 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat011_apply, matA011_apply, matB011_apply]

private lemma toEuclideanLin_apply_eq (A : Matrix (Fin 4) (Fin 4) ℂ)
    (v : EuclideanSpace ℂ (Fin 4)) (i : Fin 4) :
    A.toEuclideanLin v i = ∑ j : Fin 4, A i j * v j := by
  rw [Matrix.toLpLin_apply]; rfl

/-- Matrix-vector recurrence `\label{matrix-vector-011}`: `v_{2N+1} = c + M v_N`. -/
theorem vec011_two_mul_add_one (N : ℕ) :
    vec011 (2 * N + 1) = const011 + mat011.toEuclideanLin (vec011 N) := by
  apply PiLp.ext; intro i
  rw [PiLp.add_apply, toEuclideanLin_apply_eq, Fin.sum_univ_four]
  fin_cases i
  · simp [vec011_apply, const011_apply, mat011_apply, S011_two_mul_add_one]
  · simp [vec011_apply, const011_apply, mat011_apply, T011_two_mul_add_one]; ring
  · simp [vec011_apply, const011_apply, mat011_apply, U011_two_mul_add_one]
  · simp [vec011_apply, const011_apply, mat011_apply, V011_two_mul_add_one]; ring

/-- Both `matA011` and `matB011` preserve the Euclidean norm on `EuclideanSpace ℂ (Fin 4)`. -/
theorem matA011_matB011_norm (v : EuclideanSpace ℂ (Fin 4)) :
    ‖matA011.toEuclideanLin v‖ = ‖v‖ ∧ ‖matB011.toEuclideanLin v‖ = ‖v‖ := by
  have hsq : ∀ (x y : EuclideanSpace ℂ (Fin 4)), ‖x‖ ^ 2 = ‖y‖ ^ 2 → ‖x‖ = ‖y‖ :=
    fun x y hxy ↦ by nlinarith [norm_nonneg x, norm_nonneg y]
  constructor
  · apply hsq
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [toEuclideanLin_apply_eq, Fin.sum_univ_four, matA011_apply, norm_neg]
  · apply hsq
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [toEuclideanLin_apply_eq, Fin.sum_univ_four, matB011_apply]; ring

/-- Every eigenvalue `λ` of `mat011.toEuclideanLin` satisfies `‖λ‖ < 2` (`\label{ex-011}` /
`\label{f_0}` via the `matA011 + matB011` eigenvector argument). -/
theorem mat011_eigenvalue_norm_lt_two {lam : ℂ}
    (h : Module.End.HasEigenvalue mat011.toEuclideanLin lam) : ‖lam‖ < 2 := by
  rcases h.exists_hasEigenvector with ⟨v, hv⟩
  have hMv : mat011.toEuclideanLin v = lam • v := hv.apply_eq_smul
  have hv0 : v ≠ 0 := hv.2
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hsplit : mat011.toEuclideanLin v =
      matA011.toEuclideanLin v + matB011.toEuclideanLin v := by
    rw [mat011_eq_add, map_add, LinearMap.add_apply]
  have hnorms := matA011_matB011_norm v
  have hle : ‖lam‖ ≤ 2 := by
    have h1 : ‖lam‖ * ‖v‖ = ‖lam • v‖ := (norm_smul lam v).symm
    have h2 : ‖lam • v‖ ≤ 2 * ‖v‖ := by
      rw [← hMv, hsplit]
      linarith [norm_add_le (matA011.toEuclideanLin v) (matB011.toEuclideanLin v),
        hnorms.1, hnorms.2]
    nlinarith
  refine lt_of_le_of_ne hle ?_
  intro hlam2
  have hpar := parallelogram_law_with_norm ℂ (matA011.toEuclideanLin v) (matB011.toEuclideanLin v)
  have hsum : ‖matA011.toEuclideanLin v + matB011.toEuclideanLin v‖ = 2 * ‖v‖ := by
    rw [← hsplit, hMv, norm_smul, hlam2]
  rw [hsum, hnorms.1, hnorms.2] at hpar
  have hsub0 : ‖matA011.toEuclideanLin v - matB011.toEuclideanLin v‖ = 0 := by nlinarith
  have hAB : matA011.toEuclideanLin v = matB011.toEuclideanLin v :=
    sub_eq_zero.mp (norm_eq_zero.mp hsub0)
  have hA : matA011.toEuclideanLin v = (lam / 2) • v := by
    have h2A : (2 : ℂ) • matA011.toEuclideanLin v = lam • v := by
      rw [two_smul]
      conv_lhs => rhs; rw [hAB]
      rw [← hsplit, hMv]
    calc
      matA011.toEuclideanLin v = (1 / 2 : ℂ) • ((2 : ℂ) • matA011.toEuclideanLin v) := by
        rw [smul_smul]; norm_num
      _ = (lam / 2) • v := by rw [h2A, smul_smul]; ring_nf
  have hB : matB011.toEuclideanLin v = (lam / 2) • v := by rw [← hAB, hA]
  have hBcoord : ∀ i : Fin 4, ∑ j : Fin 4, matB011 i j * v j = (lam / 2) * v i := fun i ↦ by
    rw [← toEuclideanLin_apply_eq, hB]; rfl
  have hB0 : v 1 = (lam / 2) * v 0 := by simpa [Fin.sum_univ_four, matB011_apply] using hBcoord 0
  have hB1 : v 2 = (lam / 2) * v 1 := by simpa [Fin.sum_univ_four, matB011_apply] using hBcoord 1
  have hB2 : v 3 = (lam / 2) * v 2 := by simpa [Fin.sum_univ_four, matB011_apply] using hBcoord 2
  have hlam0 : lam / 2 ≠ 0 := fun h0 ↦ by
    have : lam = 0 := by linear_combination 2 * h0
    rw [this, norm_zero] at hlam2; norm_num at hlam2
  have hv0_ne : v 0 ≠ 0 := fun h0 ↦ by
    have hv1 : v 1 = 0 := by rw [hB0, h0, mul_zero]
    have hv2 : v 2 = 0 := by rw [hB1, hv1, mul_zero]
    have hv3 : v 3 = 0 := by rw [hB2, hv2, mul_zero]
    exact hv0 (PiLp.ext fun i ↦ by fin_cases i <;> simp [h0, hv1, hv2, hv3])
  have hv2_ne : v 2 ≠ 0 := by rw [hB1, hB0]; exact mul_ne_zero hlam0 (mul_ne_zero hlam0 hv0_ne)
  have hAcoord : ∀ i : Fin 4, ∑ j : Fin 4, matA011 i j * v j = (lam / 2) * v i := fun i ↦ by
    rw [← toEuclideanLin_apply_eq, hA]; rfl
  have hA0 : v 0 = (lam / 2) * v 0 := by simpa [Fin.sum_univ_four, matA011_apply] using hAcoord 0
  have hA2 : -v 2 = (lam / 2) * v 2 := by
    simpa [Fin.sum_univ_four, matA011_apply] using hAcoord 2
  have hl1 : lam / 2 = 1 := mul_right_cancel₀ hv0_ne (by linear_combination -hA0)
  have hl2 : lam / 2 = -1 := mul_right_cancel₀ hv2_ne (by linear_combination -hA2)
  rw [hl1] at hl2; norm_num at hl2

/-- Minimal-polynomial power identity `mat011 ^ 4 = 2 • mat011 ^ 2` from `\label{ex-011}`. -/
theorem mat011_pow_four : mat011 ^ 4 = (2 : ℂ) • mat011 ^ 2 := by
  have h4 : mat011 ^ 4 = mat011 ^ 2 * mat011 ^ 2 := by rw [← pow_add]
  ext i j
  rw [h4, pow_two]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [mat011_apply] <;> norm_num

/-- Every eigenvalue `λ` of `mat011.toEuclideanLin` satisfies `λ = 0 ∨ λ ^ 2 = 2`. -/
theorem mat011_eigenvalue_sq_or_zero {lam : ℂ}
    (h : Module.End.HasEigenvalue mat011.toEuclideanLin lam) : lam = 0 ∨ lam ^ 2 = 2 := by
  rcases h.exists_hasEigenvector with ⟨v, hv⟩
  have hpow : ∀ k : ℕ, (mat011 ^ k).toEuclideanLin v = (lam ^ k) • v := by
    intro k
    induction k with
    | zero => simp [Matrix.toLpLin_one]
    | succ k ih =>
      rw [pow_succ', Matrix.toLpLin_mul_same, LinearMap.comp_apply, ih, map_smul,
        hv.apply_eq_smul, smul_smul, mul_comm, ← pow_succ']
  have h4 : (mat011 ^ 4).toEuclideanLin v = (2 : ℂ) • (mat011 ^ 2).toEuclideanLin v := by
    rw [mat011_pow_four, map_smul, LinearMap.smul_apply]
  rw [hpow 4, hpow 2, smul_smul] at h4
  have hdiff : (lam ^ 4 - 2 * lam ^ 2) • v = 0 := by rw [sub_smul, h4, sub_self]
  rcases smul_eq_zero.mp hdiff with hcoef | hvz
  · rcases mul_eq_zero.mp (by linear_combination hcoef : lam ^ 2 * (lam ^ 2 - 2) = 0) with h0 | h2
    · exact Or.inl (sq_eq_zero_iff.mp h0)
    · exact Or.inr (sub_eq_zero.mp h2)
  · exact absurd hvz hv.2

private lemma norm_mat011_lin_le (x : EuclideanSpace ℂ (Fin 4)) :
    ‖mat011.toEuclideanLin x‖ ≤ 2 * ‖x‖ := by
  have hnorms := matA011_matB011_norm x
  rw [mat011_eq_add, map_add, LinearMap.add_apply]
  linarith [norm_add_le (matA011.toEuclideanLin x) (matB011.toEuclideanLin x), hnorms.1, hnorms.2]

private lemma norm_const011_le : ‖const011‖ ≤ 3 := by
  have hsq : ‖const011‖ ^ 2 ≤ 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [const011_apply]; norm_num
  nlinarith [norm_nonneg const011]

private lemma norm_ofReal_sum_step (f : ℕ → ℕ) (n : ℕ) :
    ‖((∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ f k : ℝ) : ℂ) -
      ((∑ k ∈ Finset.range (n + 2), (-1 : ℝ) ^ f k : ℝ) : ℂ)‖ = 1 := by
  rw [← Complex.ofReal_sub, Complex.norm_real,
    show n + 2 = (n + 1) + 1 by rfl, Finset.sum_range_succ (fun k ↦ (-1 : ℝ) ^ f k) (n + 1)]
  simp

private lemma norm_vec011_two_mul_sub_succ_le (q : ℕ) :
    ‖vec011 (2 * q) - vec011 (2 * q + 1)‖ ≤ 2 := by
  have hc : ∀ i : Fin 4, ‖(vec011 (2 * q) - vec011 (2 * q + 1)) i‖ = 1 := fun i ↦ by
    rw [PiLp.sub_apply, vec011_apply, vec011_apply]
    fin_cases i
    · simp only [S011_def]; exact norm_ofReal_sum_step _ (2 * q)
    · simp only [T011_def]; exact norm_ofReal_sum_step _ (2 * q)
    · simp only [U011_def]; exact norm_ofReal_sum_step _ (2 * q)
    · simp only [V011_def]; exact norm_ofReal_sum_step _ (2 * q)
  have hsq : ‖vec011 (2 * q) - vec011 (2 * q + 1)‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, hc 0, hc 1, hc 2, hc 3]
    norm_num
  nlinarith [norm_nonneg (vec011 (2 * q) - vec011 (2 * q + 1))]

private noncomputable def err011 (n : ℕ) : EuclideanSpace ℂ (Fin 4) :=
  vec011 n - mat011.toEuclideanLin (vec011 (n / 2))

private lemma norm_err011_le (n : ℕ) : ‖err011 n‖ ≤ 5 := by
  rw [err011]
  rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq2 : n = 2 * q := by omega
    have hdiv : n / 2 = q := by omega
    rw [hdiv, hq2]
    have hdecomp : vec011 (2 * q) - mat011.toEuclideanLin (vec011 q) =
        (vec011 (2 * q) - vec011 (2 * q + 1)) + const011 := by
      rw [vec011_two_mul_add_one q]; abel
    rw [hdecomp]
    linarith [norm_add_le (vec011 (2 * q) - vec011 (2 * q + 1)) const011,
      norm_vec011_two_mul_sub_succ_le q, norm_const011_le]
  · have hq2 : n = 2 * q + 1 := by omega
    have hdiv : n / 2 = q := by omega
    rw [hdiv, hq2, vec011_two_mul_add_one q, add_sub_cancel_right]
    linarith [norm_const011_le]

/-- Growth step `\label{v-growth-011}`: `‖v_N‖ ≤ c' + ‖M v_{⌊N/2⌋}‖`. -/
theorem vec011_growth_step :
    ∃ c' : ℝ, ∀ N : ℕ, ‖vec011 N‖ ≤ c' + ‖mat011.toEuclideanLin (vec011 (N / 2))‖ := by
  refine ⟨5, fun N ↦ ?_⟩
  have h : vec011 N = mat011.toEuclideanLin (vec011 (N / 2)) + err011 N := by rw [err011]; abel
  rw [h]
  linarith [norm_add_le (mat011.toEuclideanLin (vec011 (N / 2))) (err011 N), norm_err011_le N]

/-- `‖v_N‖ = O(N^{1/2})` from `\label{ex-011}`. -/
theorem vec011_isBigO : vec011 =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) := by
  let M : ℕ → EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) :=
    fun k ↦ (mat011 ^ k).toEuclideanLin
  have hMstep : ∀ k x, mat011.toEuclideanLin (M k x) = M (k + 1) x := fun k x ↦ by
    simp only [M, pow_succ', Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hrec2 : ∀ n : ℕ,
      vec011 n = M 2 (vec011 (n / 4)) + M 1 (err011 (n / 2)) + err011 n := fun n ↦ by
    have h1 : vec011 n = M 1 (vec011 (n / 2)) + err011 n := by
      simp only [M, pow_one]; rw [err011]; abel
    have h2 : vec011 (n / 2) = M 1 (vec011 (n / 4)) + err011 (n / 2) := by
      simp only [M, pow_one]; rw [show n / 4 = (n / 2) / 2 by omega, err011]; abel
    rw [h1, h2, map_add]
    have hcomp : M 1 (M 1 (vec011 (n / 4))) = M 2 (vec011 (n / 4)) := by
      simpa only [M, pow_one] using hMstep 1 (vec011 (n / 4))
    rw [hcomp]
  have hM1 : ∀ x, ‖M 1 x‖ ≤ 2 * ‖x‖ := fun x ↦ by
    simpa only [M, pow_one] using norm_mat011_lin_le x
  have hM2 : ∀ x, ‖M 2 x‖ ≤ 4 * ‖x‖ := fun x ↦ by
    rw [← hMstep 1 x]; linarith [norm_mat011_lin_le (M 1 x), hM1 x]
  have hM3 : ∀ x, ‖M 3 x‖ ≤ 8 * ‖x‖ := fun x ↦ by
    rw [← hMstep 2 x]; linarith [norm_mat011_lin_le (M 2 x), hM2 x]
  have hrecM2 : ∀ n : ℕ, ‖M 2 (vec011 n)‖ ≤ 2 * ‖M 2 (vec011 (n / 4))‖ + 60 := by
    intro n
    have hstep := congrArg (fun x ↦ M 2 x) (hrec2 n)
    rw [map_add, map_add] at hstep
    have h22 : M 2 (M 2 (vec011 (n / 4))) = M 4 (vec011 (n / 4)) := by
      simp only [M, show (4 : ℕ) = 2 + 2 by rfl, pow_add, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply]
    have h21 : M 2 (M 1 (err011 (n / 2))) = M 3 (err011 (n / 2)) := by
      simp only [M, show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply]
    have hM4 : M 4 (vec011 (n / 4)) = (2 : ℂ) • M 2 (vec011 (n / 4)) := by
      simp only [M, mat011_pow_four, map_smul, LinearMap.smul_apply]
    rw [hstep, h22, h21, hM4]
    have h2smul : ‖(2 : ℂ) • M 2 (vec011 (n / 4))‖ = 2 * ‖M 2 (vec011 (n / 4))‖ := by
      rw [norm_smul]; norm_num
    have htri1 := norm_add_le ((2 : ℂ) • M 2 (vec011 (n / 4)) + M 3 (err011 (n / 2)))
      (M 2 (err011 n))
    have htri2 := norm_add_le ((2 : ℂ) • M 2 (vec011 (n / 4))) (M 3 (err011 (n / 2)))
    linarith [hM3 (err011 (n / 2)), hM2 (err011 n), norm_err011_le (n / 2), norm_err011_le n]
  rcases norm_le_sqrt_of_rec_four (fun n ↦ ‖M 2 (vec011 n)‖) 60 (by norm_num)
    (fun _ ↦ norm_nonneg _) hrecM2 with ⟨K, hK0, hK⟩
  refine Asymptotics.IsBigO.of_bound (K / 2 + 15) (eventually_atTop.mpr ⟨4, fun N hN ↦ ?_⟩)
  have hsqrtq : √((N / 4 : ℕ) : ℝ) ≤ √(N : ℝ) / 2 := by linarith [two_mul_sqrt_div_four_le N]
  have hsqrt1 : (1 : ℝ) ≤ √(N : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ N by omega))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _), ← Real.sqrt_eq_rpow, hrec2 N]
  have htri1 := norm_add_le (M 2 (vec011 (N / 4)) + M 1 (err011 (N / 2))) (err011 N)
  have htri2 := norm_add_le (M 2 (vec011 (N / 4))) (M 1 (err011 (N / 2)))
  have hmul := mul_le_mul_of_nonneg_left hsqrtq hK0
  have hKN := hK (N / 4) (by omega)
  have hbL : ‖M 1 (err011 (N / 2))‖ ≤ 10 := by
    linarith [hM1 (err011 (N / 2)), norm_err011_le (N / 2)]
  nlinarith [norm_err011_le N]

private lemma coord011_isBigO (f : ℕ → ℝ) (i : Fin 4) (hf : ∀ N, vec011 N i = (f N : ℂ)) :
    f =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) := by
  rcases Asymptotics.isBigO_iff.mp vec011_isBigO with ⟨C, hC⟩
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC] with N hN
  have hle : ‖f N‖ ≤ ‖vec011 N‖ := by
    rw [← Complex.norm_real, ← hf N]; exact PiLp.norm_apply_le (vec011 N) i
  exact le_trans hle hN

/-- `S_{011}(N) = O(N^{1/2})` from `\label{ex-011}`. -/
theorem S011_isBigO : S011 =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) :=
  coord011_isBigO S011 0 fun N ↦ by simp [vec011_apply]

/-- `T_{011}(N) = O(N^{1/2})` from `\label{ex-011}`. -/
theorem T011_isBigO : T011 =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) :=
  coord011_isBigO T011 1 fun N ↦ by simp [vec011_apply]

/-- `U_{011}(N) = O(N^{1/2})` from `\label{ex-011}`. -/
theorem U011_isBigO : U011 =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) :=
  coord011_isBigO U011 2 fun N ↦ by simp [vec011_apply]

/-- `V_{011}(N) = O(N^{1/2})` from `\label{ex-011}`. -/
theorem V011_isBigO : V011 =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) :=
  coord011_isBigO V011 3 fun N ↦ by simp [vec011_apply]

/-- The word `011` satisfies *Property P*. -/
theorem propertyP_011 : PropertyP [false, true, true] := by
  rw [propertyP_iff]
  refine ⟨1 / 2, by norm_num, ?_⟩
  have heq : (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ s [false, true, true] n) =
      S011 := funext fun N ↦ (S011_def N).symm
  rw [heq, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  exact S011_isBigO

/-! ### Section 3 concrete examples (`\label{ex-brackets}` and `011` matrix) -/

/-- Bracket example `\label{ex-brackets}`:
`\begin{bmatrix} abcd \\ 0101 \end{bmatrix}(n) = (s_{ab}(n) + s_{abcd}(n)) \bmod 2`. -/
theorem ex_brackets (a b c d : Bool) (n : ℕ) :
    bracket ![a, b, c, d] ![false, true, false, true] n =
      (s [a, b] n + s [a, b, c, d] n) % 2 := by
  rw [bracket_def, Fin.sum_univ_four]
  simp [List.ofFn_succ]

/-- The orbit of `001` under `S_0(011), S_1(011)` is `{001, 011, 101, 111}`. -/
theorem orbit_011_eq :
    orbit ![false, true, true] unitLast =
      {![false, false, true], ![false, true, true], ![true, false, true], ![true, true, true]} := by
  let w : Fin 3 → Bool := ![false, true, true]
  let u0 : Fin 3 → Bool := ![false, false, true]
  let u1 : Fin 3 → Bool := ![false, true, true]
  let u2 : Fin 3 → Bool := ![true, false, true]
  let u3 : Fin 3 → Bool := ![true, true, true]
  have hu0 : u0 = unitLast := by ext i; fin_cases i <;> simp [u0, unitLast_apply]
  have hS1_0 : S true w u0 = u1 := by ext i; fin_cases i <;> simp [S_apply, w, u0, u1]
  have hS1_1 : S true w u1 = u2 := by ext i; fin_cases i <;> simp [S_apply, w, u1, u2]
  have hS1_2 : S true w u2 = u3 := by ext i; fin_cases i <;> simp [S_apply, w, u2, u3]
  have hSWord_last : ∀ h : List Bool, SWord h w unitLast 2 = true := by
    intro h
    induction h with
    | nil => simp [SWord_nil, unitLast_apply]
    | cons a h ih => rw [SWord_cons, S_apply_last a w (SWord h w unitLast) rfl, ih]
  ext v
  simp only [mem_orbit, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, rfl⟩
    have hv2 := hSWord_last h
    cases hv0 : SWord h w unitLast 0 <;> cases hv1 : SWord h w unitLast 1
    · left; ext i; fin_cases i <;> simp [w, hv0, hv1, hv2]
    · right; left; ext i; fin_cases i <;> simp [w, hv0, hv1, hv2]
    · right; right; left; ext i; fin_cases i <;> simp [w, hv0, hv1, hv2]
    · right; right; right; ext i; fin_cases i <;> simp [w, hv0, hv1, hv2]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨[], by rw [SWord_nil, ← hu0]⟩
    · exact ⟨[true], by rw [SWord_cons, SWord_nil, ← hu0, hS1_0]⟩
    · exact ⟨[true, true], by rw [SWord_cons, SWord_cons, SWord_nil, ← hu0, hS1_0, hS1_1]⟩
    · exact ⟨[true, true, true],
        by rw [SWord_cons, SWord_cons, SWord_cons, SWord_nil, ← hu0, hS1_0, hS1_1, hS1_2]⟩

/-- The orbit of `001` for `w = 011` has cardinality `4`. -/
theorem orbit_011_card : (orbit ![false, true, true] unitLast).card = 4 := by
  rw [orbit_011_eq]
  decide

private lemma orbit011_mem (i : Fin 4) :
    (![![false, false, true], ![false, true, true],
      ![true, false, true], ![true, true, true]] : Fin 4 → Fin 3 → Bool) i ∈
      orbit ![false, true, true] unitLast := by
  rw [orbit_011_eq]; fin_cases i <;> simp

/-- Ordered-basis equivalence `Fin 4 ≃ orbit ![false, true, true] unitLast` enumerating
`001, 011, 101, 111` in order. -/
noncomputable def orbit011Equiv : Fin 4 ≃ orbit ![false, true, true] unitLast where
  toFun i :=
    ⟨(![![false, false, true], ![false, true, true],
        ![true, false, true], ![true, true, true]] : Fin 4 → Fin 3 → Bool) i,
      orbit011_mem i⟩
  invFun u' := if u'.1 0 then (if u'.1 1 then 3 else 2) else (if u'.1 1 then 1 else 0)
  left_inv i := by fin_cases i <;> simp
  right_inv u' := by
    have hu : u'.1 ∈ ({![false, false, true], ![false, true, true],
        ![true, false, true], ![true, true, true]} : Finset (Fin 3 → Bool)) := by
      rw [← orbit_011_eq]; exact u'.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h | h | h <;> exact Subtype.ext (by simp [h])

@[simp]
lemma orbit011Equiv_apply_val (i : Fin 4) :
    (orbit011Equiv i).1 =
      ![![false, false, true], ![false, true, true], ![true, false, true], ![true, true, true]] i :=
  by rfl

@[simp]
lemma orbit011Equiv_symm_apply (u' : orbit ![false, true, true] unitLast) :
    orbit011Equiv.symm u' =
      if u'.1 0 then (if u'.1 1 then 3 else 2) else (if u'.1 1 then 1 else 0) :=
  by rfl

/-- Under the ordered basis `001, 011, 101, 111`, the general matrix
`M ![false, true, true] unitLast` from Section 3 matches `mat011` from `\label{ex-011}`
entrywise. -/
theorem M_011_eq_mat011 (i j : Fin 4) :
    M ![false, true, true] unitLast (orbit011Equiv i) (orbit011Equiv j) = mat011 i j := by
  rw [M_eq, Matrix.add_apply, M₀_eq, M₁_eq, MBit_apply, MBit_apply]
  have hS0 : ∀ x, S false ![false, true, true] (orbit011Equiv x).1 = (orbit011Equiv x).1 := by
    intro x; ext k; fin_cases x <;> fin_cases k <;> simp [S_apply]
  have hS1 : ∀ x, S true ![false, true, true] (orbit011Equiv x).1 =
      (orbit011Equiv (x + 1)).1 := by
    intro x; ext k; fin_cases x <;> fin_cases k <;> simp [S_apply]
  have hT0 : ∀ x, T false ![false, true, true] (orbit011Equiv x).1 =
      (x == 2 || x == 3) := by
    intro x; fin_cases x <;> simp [T_eq_of_pos]
  have hT1 : ∀ x, T true ![false, true, true] (orbit011Equiv x).1 = false := by
    intro x; fin_cases x <;> simp [T_eq_of_pos]
  have hinj : ∀ x y : Fin 4, (orbit011Equiv x).1 = (orbit011Equiv y).1 ↔ x = y := fun x y ↦
    ⟨fun h ↦ orbit011Equiv.injective (Subtype.ext h), fun h ↦ by rw [h]⟩
  simp only [hS0 i, hS1 i, hT0 i, hT1 i, hinj i j, hinj (i + 1) j]
  fin_cases i <;> fin_cases j <;> simp [mat011_apply]

/-- Under the ordered basis `001, 011, 101, 111`, the general partial-sum vector
`partialSumVec ![false, true, true] unitLast N` from Section 3 matches `vec011 N`. -/
theorem partialSumVec_011_eq_vec011 (N : ℕ) (i : Fin 4) :
    partialSumVec ![false, true, true] unitLast N (orbit011Equiv i) = vec011 N i := by
  rw [partialSumVec_apply]
  have hpow : ∀ n : ℕ,
      (-1 : ℂ) ^ bracket ![false, true, true] (orbit011Equiv i).1 n =
        ![(-1 : ℂ) ^ s [false, true, true] n,
          (-1 : ℂ) ^ (s [false, true, true] n + s [false, true] n),
          (-1 : ℂ) ^ (s [false, true, true] n + s [false] n),
          (-1 : ℂ) ^ (s [false, true, true] n + s [false, true] n + s [false] n)] i := by
    intro n
    rw [bracket_def, Fin.sum_univ_three, neg_one_pow_mod_two]
    fin_cases i
    · simp [List.ofFn_succ]
    · simp [List.ofFn_succ, add_comm]
    · simp [List.ofFn_succ, add_comm]
    · simp [List.ofFn_succ]; ring_nf
  simp_rw [hpow]
  fin_cases i <;> simp [vec011_apply, S011_def, T011_def, U011_def, V011_def]

end

end Papers.arxiv_2411_09819
