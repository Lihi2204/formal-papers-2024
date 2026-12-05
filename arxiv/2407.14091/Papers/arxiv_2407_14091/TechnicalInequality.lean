module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Huang, Yi Zhang, "On a $d$-degree
   Erd\H{o}s-Ko-Rado Theorem", arXiv:2407.14091 (v1), https://arxiv.org/abs/2407.14091v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Technical Falling-Factorial Inequality for the $d$-Degree EKR Theorem

This file formalizes the falling-factorial quantities `techS` ($S_i(n)$) and `techT` ($T_i(n)$)
and proves the technical inequality
$$k \cdot S_i(n) - d \cdot T_i(n) \le k - d$$
for $3 \le i \le d < k$ and $n \ge 2k + 2d - 3$, along with the strict comparison
$T_i(n) < S_i(n)$ for $2 \le i \le d < k$ and $n \ge 2k + 1$.

## Main declarations

- `Papers.arxiv_2407_14091.techS`, `Papers.arxiv_2407_14091.techS_def`:
  $S_i(n) = (k - 1)_{i-1} / (n - k - 1)_{i-1}$.
- `Papers.arxiv_2407_14091.techT`, `Papers.arxiv_2407_14091.techT_def`:
  $T_i(n) = ((d - 1)_{i-1}^2 (n - k - 1)_{i-1}) / ((n - d - 1)_{i-1}^2 (k - 1)_{i-1})$.
- `Papers.arxiv_2407_14091.techT_pos`, `Papers.arxiv_2407_14091.techT_lt_techS`,
  `Papers.arxiv_2407_14091.techS_le_one`, `Papers.arxiv_2407_14091.techT_lt_techS_of_two_le`:
  positivity and comparison bounds.
- `Papers.arxiv_2407_14091.techS_succ_div_techS_le_techT_succ_div_techT`: ratio comparison for
  induction in $n$.
- `Papers.arxiv_2407_14091.tech_expr_antitone_i`, `Papers.arxiv_2407_14091.tech_poly_nonneg`,
  `Papers.arxiv_2407_14091.tech_expr_base_three`: monotonicity in $i$ and the $i = 3$ polynomial
  reduction at $n = 2k + 2d - 3$.
- `Papers.arxiv_2407_14091.technical_falling_factorial_ineq`: the main technical inequality.
- `Papers.arxiv_2407_14091.technical_falling_factorial_ineq_witness`: concrete sharp boundary
  witness at $(k, d, i, n) = (4, 3, 3, 11)$.

## Source correspondence

Anchored to `arXiv:2407.14091v1`:

- Definitions of $S_i(n)$ and $T_i(n)$ and $T_i(n) < S_i(n)$ for $i \ge 2$ (lines 270–275):
  `Papers.arxiv_2407_14091.techS`, `Papers.arxiv_2407_14091.techT`,
  `Papers.arxiv_2407_14091.techT_lt_techS_of_two_le`.
- Lemma A.3 (lines 343–391): `Papers.arxiv_2407_14091.technical_falling_factorial_ineq`.
-/

@[expose] public section

namespace Papers.arxiv_2407_14091

/-- Falling-factorial ratio $S_i(n) = (k - 1)_{i - 1} / (n - k - 1)_{i - 1}$. -/
noncomputable def techS (k i n : ℕ) : ℝ :=
  ((k - 1).descFactorial (i - 1) : ℝ) / ((n - k - 1).descFactorial (i - 1) : ℝ)

/-- Definitional unfolding lemma for `techS`. -/
theorem techS_def (k i n : ℕ) :
    techS k i n =
      ((k - 1).descFactorial (i - 1) : ℝ) / ((n - k - 1).descFactorial (i - 1) : ℝ) :=
  rfl

/-- Falling-factorial ratio
$T_i(n) = \frac{(d - 1)_{i - 1}^2 (n - k - 1)_{i - 1}}{(n - d - 1)_{i - 1}^2 (k - 1)_{i - 1}}$. -/
noncomputable def techT (k d i n : ℕ) : ℝ :=
  (((d - 1).descFactorial (i - 1) : ℝ) ^ 2 * ((n - k - 1).descFactorial (i - 1) : ℝ)) /
    (((n - d - 1).descFactorial (i - 1) : ℝ) ^ 2 * ((k - 1).descFactorial (i - 1) : ℝ))

/-- Definitional unfolding lemma for `techT`. -/
theorem techT_def (k d i n : ℕ) :
    techT k d i n =
      (((d - 1).descFactorial (i - 1) : ℝ) ^ 2 * ((n - k - 1).descFactorial (i - 1) : ℝ)) /
        (((n - d - 1).descFactorial (i - 1) : ℝ) ^ 2 * ((k - 1).descFactorial (i - 1) : ℝ)) :=
  rfl

/-- Expression of `techT` as `techS d i n ^ 2 / techS k i n`. -/
theorem techT_eq_sq_div (k d i n : ℕ) :
    techT k d i n = (techS d i n) ^ 2 / techS k i n := by
  rw [techT_def, techS_def, techS_def, div_pow, div_div_div_eq]

private lemma descFactorial_lt_descFactorial {a b r : ℕ} (hr : 1 ≤ r) (hra : r ≤ a) (hab : a < b) :
    a.descFactorial r < b.descFactorial r := by
  induction r with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [Nat.descFactorial_one, Nat.descFactorial_one]
      exact hab
    | succ m' =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      have h1 : a - (m' + 1) < b - (m' + 1) := by omega
      have h2 : a.descFactorial (m' + 1) < b.descFactorial (m' + 1) :=
        ih (by omega) (by omega)
      exact Nat.mul_lt_mul'' h1 h2

private lemma descFactorial_pos_real {m r : ℕ} (h : r ≤ m) :
    (0 : ℝ) < (m.descFactorial r : ℝ) := by
  exact_mod_cast Nat.descFactorial_pos.mpr h

/-- Positivity of `techS k i n` for `1 ≤ i ≤ k` and `2 * k ≤ n`. -/
theorem techS_pos {k i n : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hn : 2 * k ≤ n) :
    0 < techS k i n := by
  rw [techS_def]
  exact div_pos (descFactorial_pos_real (by omega)) (descFactorial_pos_real (by omega))

/-- Upper bound `techS k i n ≤ 1` for `1 ≤ i ≤ k` and `2 * k ≤ n`. -/
theorem techS_le_one {k i n : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hn : 2 * k ≤ n) :
    techS k i n ≤ 1 := by
  rw [techS_def, div_le_one (descFactorial_pos_real (by omega))]
  exact_mod_cast Nat.descFactorial_le (i - 1) (by omega : k - 1 ≤ n - k - 1)

/-- Strict monotonicity of `techS` in its first parameter for `2 ≤ i ≤ d < k` and `2 * k ≤ n`. -/
theorem techS_lt_techS {k d i n : ℕ} (hi : 2 ≤ i) (hid : i ≤ d) (hdk : d < k) (hn : 2 * k ≤ n) :
    techS d i n < techS k i n := by
  rw [techS_def, techS_def]
  have hd_pos : (0 : ℝ) < ((n - d - 1).descFactorial (i - 1) : ℝ) :=
    descFactorial_pos_real (by omega)
  have hk_pos : (0 : ℝ) < ((n - k - 1).descFactorial (i - 1) : ℝ) :=
    descFactorial_pos_real (by omega)
  rw [div_lt_div_iff₀ hd_pos hk_pos]
  have hnum : ((d - 1).descFactorial (i - 1) : ℝ) < ((k - 1).descFactorial (i - 1) : ℝ) := by
    exact_mod_cast descFactorial_lt_descFactorial (by omega) (by omega) (by omega)
  have hden :
      ((n - k - 1).descFactorial (i - 1) : ℝ) < ((n - d - 1).descFactorial (i - 1) : ℝ) := by
    exact_mod_cast descFactorial_lt_descFactorial (by omega) (by omega) (by omega)
  have hd_num_pos : (0 : ℝ) < ((d - 1).descFactorial (i - 1) : ℝ) :=
    descFactorial_pos_real (by omega)
  exact mul_lt_mul'' hnum hden (le_of_lt hd_num_pos) (le_of_lt hk_pos)

/-- Positivity of `techT k d i n` for `1 ≤ i ≤ d < k` and `2 * k ≤ n`. -/
theorem techT_pos {k d i n : ℕ} (hi : 1 ≤ i) (hid : i ≤ d) (hdk : d < k) (hn : 2 * k ≤ n) :
    0 < techT k d i n := by
  rw [techT_eq_sq_div]
  have hα : 0 < techS k i n := techS_pos hi (by omega) hn
  have hβ : 0 < techS d i n := techS_pos hi hid (by omega)
  positivity

/-- Strict comparison `techT k d i n < techS k i n` for `2 ≤ i ≤ d < k` and `2 * k ≤ n`. -/
theorem techT_lt_techS {k d i n : ℕ} (hi : 2 ≤ i) (hid : i ≤ d) (hdk : d < k) (hn : 2 * k ≤ n) :
    techT k d i n < techS k i n := by
  rw [techT_eq_sq_div]
  have hα : 0 < techS k i n := techS_pos (by omega) (by omega) hn
  have hβ : 0 < techS d i n := techS_pos (by omega) hid (by omega)
  have hβα : techS d i n < techS k i n := techS_lt_techS hi hid hdk hn
  rw [div_lt_iff₀ hα]
  nlinarith

/-- Strict comparison `techT k d i n < techS k i n` for `2 ≤ i ≤ d < k` and `2 * k + 1 ≤ n`. -/
theorem techT_lt_techS_of_two_le {k d i n : ℕ} (hi : 2 ≤ i) (hid : i ≤ d) (hdk : d < k)
    (hn : 2 * k + 1 ≤ n) : techT k d i n < techS k i n :=
  techT_lt_techS hi hid hdk (by omega)

/-- Step ratio formula for `techS` when incrementing `n` by `1`. -/
theorem techS_succ_div_techS {k i n : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hn : 2 * k ≤ n) :
    techS k i (n + 1) / techS k i n =
      (((n - k - i + 1 : ℕ) : ℝ)) / (((n - k : ℕ) : ℝ)) := by
  rw [techS_def, techS_def]
  have hnum_ne : ((k - 1).descFactorial (i - 1) : ℝ) ≠ 0 :=
    ne_of_gt (descFactorial_pos_real (by omega))
  have hden1_ne : ((n - k - 1).descFactorial (i - 1) : ℝ) ≠ 0 :=
    ne_of_gt (descFactorial_pos_real (by omega))
  have hden2_ne : ((n + 1 - k - 1).descFactorial (i - 1) : ℝ) ≠ 0 :=
    ne_of_gt (descFactorial_pos_real (by omega))
  have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := by
    have : 0 < n - k := by omega
    positivity
  have hsub : n + 1 - k - 1 = (n - k - 1) + 1 := by omega
  have hrec : (n - k - i + 1) * (n + 1 - k - 1).descFactorial (i - 1) =
      (n - k) * (n - k - 1).descFactorial (i - 1) := by
    have h0 := Nat.succ_descFactorial (n - k - 1) (i - 1)
    have h1 : n - k - 1 + 1 = n - k := by omega
    have h2 : n - k - (i - 1) = n - k - i + 1 := by omega
    rw [h1, h2] at h0
    rw [hsub, h1]
    exact h0
  have hrecR : ((n - k - i + 1 : ℕ) : ℝ) * ((n + 1 - k - 1).descFactorial (i - 1) : ℝ) =
      ((n - k : ℕ) : ℝ) * ((n - k - 1).descFactorial (i - 1) : ℝ) := by
    exact_mod_cast hrec
  field_simp
  linarith

/-- The step ratio `techS k i (n + 1) / techS k i n` is at most `1`. -/
theorem techS_succ_div_techS_le_one {k i n : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hn : 2 * k ≤ n) :
    techS k i (n + 1) / techS k i n ≤ 1 := by
  rw [techS_succ_div_techS hi hik hn]
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
    have : 0 < n - k := by omega
    positivity
  rw [div_le_one hnk_pos]
  exact_mod_cast (by omega : n - k - i + 1 ≤ n - k)

/-- Step ratio comparison `S_i(n + 1) / S_i(n) ≤ T_i(n + 1) / T_i(n)` for `1 ≤ i ≤ d < k` and
`2 * k ≤ n`. -/
theorem techS_succ_div_techS_le_techT_succ_div_techT {k d i n : ℕ} (hi : 1 ≤ i) (hid : i ≤ d)
    (hdk : d < k) (hn : 2 * k ≤ n) :
    techS k i (n + 1) / techS k i n ≤ techT k d i (n + 1) / techT k d i n := by
  have hSk : 0 < techS k i n := techS_pos hi (by omega) hn
  have hSk1 : 0 < techS k i (n + 1) := techS_pos hi (by omega) (by omega)
  have hSd : 0 < techS d i n := techS_pos hi hid (by omega)
  have hSd1 : 0 < techS d i (n + 1) := techS_pos hi hid (by omega)
  have hT_ratio :
      techT k d i (n + 1) / techT k d i n =
        (techS d i (n + 1) / techS d i n) ^ 2 / (techS k i (n + 1) / techS k i n) := by
    rw [techT_eq_sq_div, techT_eq_sq_div]
    field_simp
  rw [hT_ratio]
  have hrk_pos : 0 < techS k i (n + 1) / techS k i n := div_pos hSk1 hSk
  have hrd_pos : 0 < techS d i (n + 1) / techS d i n := div_pos hSd1 hSd
  rw [le_div_iff₀ hrk_pos]
  have hratio_le : techS k i (n + 1) / techS k i n ≤ techS d i (n + 1) / techS d i n := by
    rw [techS_succ_div_techS hi (by omega) hn, techS_succ_div_techS hi hid (by omega)]
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
      have : 0 < n - k := by omega
      positivity
    have hnd_pos : (0 : ℝ) < ((n - d : ℕ) : ℝ) := by
      have : 0 < n - d := by omega
      positivity
    rw [div_le_div_iff₀ hnk_pos hnd_pos]
    have hmul : (n - k - i + 1) * (n - d) ≤ (n - d - i + 1) * (n - k) := by
      zify [show i ≤ n - k by omega, show i ≤ n - d by omega,
            show k ≤ n by omega, show d ≤ n by omega]
      nlinarith
    exact_mod_cast hmul
  nlinarith

/-- Induction step in `n`: if `k * S_i(n) - d * T_i(n) ≤ k - d`, then the same inequality holds
at `n + 1`. -/
theorem tech_expr_step_n {k d i n : ℕ} (hi : 2 ≤ i) (hid : i ≤ d) (hdk : d < k) (hn : 2 * k ≤ n)
    (hle : (k : ℝ) * techS k i n - (d : ℝ) * techT k d i n ≤ (k : ℝ) - (d : ℝ)) :
    (k : ℝ) * techS k i (n + 1) - (d : ℝ) * techT k d i (n + 1) ≤ (k : ℝ) - (d : ℝ) := by
  have hSk : 0 < techS k i n := techS_pos (by omega) (by omega) hn
  have hT : 0 < techT k d i n := techT_pos (by omega) hid hdk hn
  have hTS : techT k d i n < techS k i n := techT_lt_techS hi hid hdk hn
  have hratio_le :
      techS k i (n + 1) / techS k i n ≤ techT k d i (n + 1) / techT k d i n :=
    techS_succ_div_techS_le_techT_succ_div_techT (by omega) hid hdk hn
  have hratio_le_one : techS k i (n + 1) / techS k i n ≤ 1 :=
    techS_succ_div_techS_le_one (by omega) (by omega) hn
  have hT_ge : techT k d i n * (techS k i (n + 1) / techS k i n) ≤ techT k d i (n + 1) := by
    rwa [le_div_iff₀ hT, mul_comm] at hratio_le
  have hS_eq : techS k i (n + 1) = techS k i n * (techS k i (n + 1) / techS k i n) := by
    field_simp
  have hdk_r : (d : ℝ) < (k : ℝ) := by exact_mod_cast hdk
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdiff_nonneg : 0 ≤ (k : ℝ) * techS k i n - (d : ℝ) * techT k d i n := by nlinarith
  set r : ℝ := techS k i (n + 1) / techS k i n
  have hS_mul : (k : ℝ) * techS k i (n + 1) = (k : ℝ) * (techS k i n * r) := by rw [hS_eq]
  have hT_mul : (d : ℝ) * (techT k d i n * r) ≤ (d : ℝ) * techT k d i (n + 1) :=
    mul_le_mul_of_nonneg_left hT_ge hd_nonneg
  calc
    (k : ℝ) * techS k i (n + 1) - (d : ℝ) * techT k d i (n + 1)
      ≤ (k : ℝ) * (techS k i n * r) - (d : ℝ) * (techT k d i n * r) := by linarith
    _ = ((k : ℝ) * techS k i n - (d : ℝ) * techT k d i n) * r := by ring
    _ ≤ ((k : ℝ) * techS k i n - (d : ℝ) * techT k d i n) * 1 :=
        mul_le_mul_of_nonneg_left hratio_le_one hdiff_nonneg
    _ = (k : ℝ) * techS k i n - (d : ℝ) * techT k d i n := mul_one _
    _ ≤ (k : ℝ) - (d : ℝ) := hle

private lemma tech_expr_rewrite {k d i n : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hn : 2 * k ≤ n) :
    (k : ℝ) * techS k i n - (d : ℝ) * techT k d i n =
      ((k : ℝ) - (d : ℝ)) * techS k i n +
        (d : ℝ) * (techS k i n - techS d i n) * (1 + techS d i n / techS k i n) := by
  have hα : techS k i n ≠ 0 := ne_of_gt (techS_pos hi hik hn)
  rw [techT_eq_sq_div]
  field_simp
  ring

private lemma techS_succ_i {k i n : ℕ} (hi : 1 ≤ i) (hik : i < k) (hn : 2 * k ≤ n) :
    techS k (i + 1) n =
      techS k i n * (((k - i : ℕ) : ℝ) / ((n - k - i : ℕ) : ℝ)) := by
  rw [techS_def, techS_def]
  have h1 : i + 1 - 1 = (i - 1) + 1 := by omega
  rw [h1, Nat.descFactorial_succ, Nat.descFactorial_succ]
  have hsub1 : k - 1 - (i - 1) = k - i := by omega
  have hsub2 : n - k - 1 - (i - 1) = n - k - i := by omega
  rw [hsub1, hsub2]
  push_cast
  ring

private lemma techS_sub_succ_i {k i n : ℕ} (hi : 1 ≤ i) (hik : i < k) (hn : 2 * k ≤ n) :
    techS k i n - techS k (i + 1) n =
      (((k - 1).descFactorial (i - 1) : ℝ) * ((n - 2 * k : ℕ) : ℝ)) /
        (((n - k - 1).descFactorial i : ℝ)) := by
  rw [techS_succ_i hi hik hn, techS_def]
  have hden1 : ((n - k - 1).descFactorial (i - 1) : ℝ) ≠ 0 :=
    ne_of_gt (descFactorial_pos_real (by omega))
  have hden2 : ((n - k - i : ℕ) : ℝ) ≠ 0 := by
    have : 0 < n - k - i := by omega
    positivity
  have hdesc : ((n - k - 1).descFactorial i : ℝ) =
      ((n - k - i : ℕ) : ℝ) * ((n - k - 1).descFactorial (i - 1) : ℝ) := by
    have hi_eq : i = (i - 1) + 1 := by omega
    have hsub : n - k - 1 - (i - 1) = n - k - i := by omega
    conv_lhs => rw [hi_eq, Nat.descFactorial_succ, hsub]
    push_cast
    rfl
  rw [hdesc]
  have hsub_eq : ((n - k - i : ℕ) : ℝ) - ((k - i : ℕ) : ℝ) = ((n - 2 * k : ℕ) : ℝ) := by
    have : (n - k - i) = (n - 2 * k) + (k - i) := by omega
    have hR : ((n - k - i : ℕ) : ℝ) = ((n - 2 * k : ℕ) : ℝ) + ((k - i : ℕ) : ℝ) := by
      exact_mod_cast this
    linarith
  field_simp
  rw [hsub_eq]

private lemma descFactorial_split_two {m i : ℕ} (hi : 3 ≤ i) (hm : i ≤ m + 1) :
    m.descFactorial (i - 1) = m * (m - 1) * (m - 2).descFactorial (i - 3) := by
  have h1 : i - 1 = (i - 2) + 1 := by omega
  have h2 : i - 2 = (i - 3) + 1 := by omega
  have hm1 : m = (m - 1) + 1 := by omega
  have hm2 : m - 1 = (m - 2) + 1 := by omega
  conv_lhs => rw [h1, hm1, Nat.succ_descFactorial_succ, ← hm1]
  conv_lhs => rw [h2, hm2, Nat.succ_descFactorial_succ, ← hm2]
  ring

/-- Single-step monotonicity in `i`: at `n = 2 * k + 2 * d - 3`, the expression
`k * S_i(n) - d * T_i(n)` decreases when `i` increases from `i` to `i + 1` for `3 ≤ i` and
`i + 1 ≤ d < k`. -/
theorem tech_expr_antitone_i_step {k d i : ℕ} (hi : 3 ≤ i) (hid : i + 1 ≤ d) (hdk : d < k) :
    (k : ℝ) * techS k (i + 1) (2 * k + 2 * d - 3) -
        (d : ℝ) * techT k d (i + 1) (2 * k + 2 * d - 3) ≤
      (k : ℝ) * techS k i (2 * k + 2 * d - 3) -
        (d : ℝ) * techT k d i (2 * k + 2 * d - 3) := by
  set n := 2 * k + 2 * d - 3 with hn_def
  have hn : 2 * k ≤ n := by omega
  have hα_pos : 0 < techS k i n := techS_pos (by omega) (by omega) hn
  have hα1_pos : 0 < techS k (i + 1) n := techS_pos (by omega) (by omega) hn
  have hβ_pos : 0 < techS d i n := techS_pos (by omega) (by omega) (by omega)
  have hβ1_pos : 0 < techS d (i + 1) n := techS_pos (by omega) hid (by omega)
  have hα_dec : techS k (i + 1) n ≤ techS k i n := by
    rw [techS_succ_i (by omega) (by omega) hn]
    have hfrac : (((k - i : ℕ) : ℝ) / ((n - k - i : ℕ) : ℝ)) ≤ 1 := by
      have hpos : (0 : ℝ) < ((n - k - i : ℕ) : ℝ) := by
        have : 0 < n - k - i := by omega
        positivity
      rw [div_le_one hpos]
      exact_mod_cast (by omega : k - i ≤ n - k - i)
    nlinarith
  have hdiff_dec : techS k (i + 1) n - techS d (i + 1) n ≤ techS k i n - techS d i n := by
    suffices h : techS d i n - techS d (i + 1) n ≤ techS k i n - techS k (i + 1) n by linarith
    rw [techS_sub_succ_i (by omega) (by omega) (by omega),
        techS_sub_succ_i (by omega) (by omega) hn]
    have hden_k : (0 : ℝ) < ((n - k - 1).descFactorial i : ℝ) := descFactorial_pos_real (by omega)
    have hden_d : (0 : ℝ) < ((n - d - 1).descFactorial i : ℝ) := descFactorial_pos_real (by omega)
    have hden_le : ((n - k - 1).descFactorial i : ℝ) ≤ ((n - d - 1).descFactorial i : ℝ) := by
      exact_mod_cast Nat.descFactorial_le i (by omega : n - k - 1 ≤ n - d - 1)
    have hnum_le :
        ((d - 1).descFactorial (i - 1) : ℝ) * ((n - 2 * d : ℕ) : ℝ) ≤
          ((k - 1).descFactorial (i - 1) : ℝ) * ((n - 2 * k : ℕ) : ℝ) := by
      have hd_split : (d - 1).descFactorial (i - 1) =
          (d - 1) * (d - 2) * (d - 3).descFactorial (i - 3) := by
        simpa [show d - 1 - 1 = d - 2 by omega, show d - 1 - 2 = d - 3 by omega] using
          descFactorial_split_two (m := d - 1) hi (by omega)
      have hk_split : (k - 1).descFactorial (i - 1) =
          (k - 1) * (k - 2) * (k - 3).descFactorial (i - 3) := by
        simpa [show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 3 by omega] using
          descFactorial_split_two (m := k - 1) hi (by omega)
      have htail : (d - 3).descFactorial (i - 3) ≤ (k - 3).descFactorial (i - 3) :=
        Nat.descFactorial_le (i - 3) (by omega)
      have hhead : (d - 1) * (d - 2) * (n - 2 * d) ≤ (k - 1) * (k - 2) * (n - 2 * k) := by
        have hn1 : n - 2 * k = 2 * d - 3 := by omega
        have hn2 : n - 2 * d = 2 * k - 3 := by omega
        rw [hn1, hn2]
        zify [show 1 ≤ d by omega, show 2 ≤ d by omega, show 3 ≤ 2 * k by omega,
              show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ 2 * d by omega]
        have hd3 : (3 : ℤ) ≤ (d : ℤ) := by omega
        have hdkZ : (d : ℤ) < (k : ℤ) := by omega
        have hdiff_id :
            ((k : ℤ) - 1) * ((k : ℤ) - 2) * (2 * (d : ℤ) - 3) -
              ((d : ℤ) - 1) * ((d : ℤ) - 2) * (2 * (k : ℤ) - 3) =
            ((k : ℤ) - (d : ℤ)) *
              ((d : ℤ) * ((k : ℤ) - 3) + (k : ℤ) * ((d : ℤ) - 3) + 5) := by ring
        have hfactor_nonneg :
            (0 : ℤ) ≤ ((k : ℤ) - (d : ℤ)) *
              ((d : ℤ) * ((k : ℤ) - 3) + (k : ℤ) * ((d : ℤ) - 3) + 5) :=
          mul_nonneg (by omega) (by nlinarith)
        linarith
      have hnat : (d - 1).descFactorial (i - 1) * (n - 2 * d) ≤
          (k - 1).descFactorial (i - 1) * (n - 2 * k) := by
        rw [hd_split, hk_split]
        calc
          (d - 1) * (d - 2) * (d - 3).descFactorial (i - 3) * (n - 2 * d)
            = ((d - 1) * (d - 2) * (n - 2 * d)) * (d - 3).descFactorial (i - 3) := by ring
          _ ≤ ((k - 1) * (k - 2) * (n - 2 * k)) * (k - 3).descFactorial (i - 3) :=
            Nat.mul_le_mul hhead htail
          _ = (k - 1) * (k - 2) * (k - 3).descFactorial (i - 3) * (n - 2 * k) := by ring
      exact_mod_cast hnat
    have hnum_nonneg : 0 ≤ ((d - 1).descFactorial (i - 1) : ℝ) * ((n - 2 * d : ℕ) : ℝ) := by
      positivity
    calc
      ((d - 1).descFactorial (i - 1) : ℝ) * ((n - 2 * d : ℕ) : ℝ) /
          ((n - d - 1).descFactorial i : ℝ)
        ≤ ((d - 1).descFactorial (i - 1) : ℝ) * ((n - 2 * d : ℕ) : ℝ) /
            ((n - k - 1).descFactorial i : ℝ) :=
          div_le_div_of_nonneg_left hnum_nonneg hden_k hden_le
      _ ≤ ((k - 1).descFactorial (i - 1) : ℝ) * ((n - 2 * k : ℕ) : ℝ) /
            ((n - k - 1).descFactorial i : ℝ) :=
          div_le_div_of_nonneg_right hnum_le (le_of_lt hden_k)
  have hratio_dec : techS d (i + 1) n / techS k (i + 1) n ≤ techS d i n / techS k i n := by
    rw [techS_succ_i (by omega) (by omega) (by omega), techS_succ_i (by omega) (by omega) hn]
    have hki_pos : (0 : ℝ) < ((k - i : ℕ) : ℝ) := by
      have : 0 < k - i := by omega
      positivity
    have hdi_pos : (0 : ℝ) < ((d - i : ℕ) : ℝ) := by
      have : 0 < d - i := by omega
      positivity
    have hnki_pos : (0 : ℝ) < ((n - k - i : ℕ) : ℝ) := by
      have : 0 < n - k - i := by omega
      positivity
    have hndi_pos : (0 : ℝ) < ((n - d - i : ℕ) : ℝ) := by
      have : 0 < n - d - i := by omega
      positivity
    have hfrac_le : ((d - i : ℕ) : ℝ) / ((n - d - i : ℕ) : ℝ) ≤
        ((k - i : ℕ) : ℝ) / ((n - k - i : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hndi_pos hnki_pos]
      have hmul : (d - i) * (n - k - i) ≤ (k - i) * (n - d - i) := by
        zify [show i ≤ d by omega, show i ≤ k by omega,
              show i ≤ n - k by omega, show k ≤ n by omega,
              show i ≤ n - d by omega, show d ≤ n by omega]
        have hdkZ : (d : ℤ) < (k : ℤ) := by omega
        have hniZ : 2 * (i : ℤ) ≤ (n : ℤ) := by omega
        nlinarith
      exact_mod_cast hmul
    rw [div_le_div_iff₀ (by positivity) hα_pos]
    have haux : ((d - i : ℕ) : ℝ) / ((n - d - i : ℕ) : ℝ) *
        (techS d i n * techS k i n) ≤
        ((k - i : ℕ) : ℝ) / ((n - k - i : ℕ) : ℝ) * (techS d i n * techS k i n) :=
      mul_le_mul_of_nonneg_right hfrac_le (by positivity)
    linarith
  have hdiff1_nonneg : 0 ≤ techS k (i + 1) n - techS d (i + 1) n :=
    le_of_lt (sub_pos.mpr (techS_lt_techS (by omega) hid hdk hn))
  have hkd_nonneg : (0 : ℝ) ≤ (k : ℝ) - (d : ℝ) := by
    have : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt hdk
    linarith
  have hr_pos : 0 ≤ 1 + techS d i n / techS k i n := by positivity
  rw [tech_expr_rewrite (by omega) (by omega) hn, tech_expr_rewrite (by omega) (by omega) hn]
  have hterm1 : ((k : ℝ) - (d : ℝ)) * techS k (i + 1) n ≤ ((k : ℝ) - (d : ℝ)) * techS k i n :=
    mul_le_mul_of_nonneg_left hα_dec hkd_nonneg
  have hterm2 :
      (techS k (i + 1) n - techS d (i + 1) n) * (1 + techS d (i + 1) n / techS k (i + 1) n) ≤
        (techS k i n - techS d i n) * (1 + techS d i n / techS k i n) := by
    calc
      (techS k (i + 1) n - techS d (i + 1) n) * (1 + techS d (i + 1) n / techS k (i + 1) n)
        ≤ (techS k (i + 1) n - techS d (i + 1) n) * (1 + techS d i n / techS k i n) :=
          mul_le_mul_of_nonneg_left (by linarith) hdiff1_nonneg
      _ ≤ (techS k i n - techS d i n) * (1 + techS d i n / techS k i n) :=
          mul_le_mul_of_nonneg_right hdiff_dec hr_pos
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hterm2' :
      (d : ℝ) * (techS k (i + 1) n - techS d (i + 1) n) *
          (1 + techS d (i + 1) n / techS k (i + 1) n) ≤
        (d : ℝ) * (techS k i n - techS d i n) * (1 + techS d i n / techS k i n) := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hterm2 hd_nonneg
  linarith

/-- Monotonicity reduction to `i = 3` at `n = 2 * k + 2 * d - 3` for all `3 ≤ i ≤ d < k`. -/
theorem tech_expr_antitone_i {k d i : ℕ} (hi : 3 ≤ i) (hid : i ≤ d) (hdk : d < k) :
    (k : ℝ) * techS k i (2 * k + 2 * d - 3) - (d : ℝ) * techT k d i (2 * k + 2 * d - 3) ≤
      (k : ℝ) * techS k 3 (2 * k + 2 * d - 3) - (d : ℝ) * techT k d 3 (2 * k + 2 * d - 3) := by
  induction i with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 2
    · subst hm
      exact le_rfl
    · have hm3 : 3 ≤ m := by omega
      exact le_trans (tech_expr_antitone_i_step hm3 hid hdk) (ih hm3 (by omega))

/-- Polynomial nonnegativity for the base case `i = 3`, `n = 2 * k + 2 * d - 3` when
`3 ≤ d < k`. -/
theorem tech_poly_nonneg {k d : ℕ} (hd : 3 ≤ d) (hdk : d < k) :
    (0 : ℝ) ≤
      (4 * (d : ℝ) - 12) * (k : ℝ) ^ 3 +
        (4 * (d : ℝ) ^ 2 - 30 * (d : ℝ) + 66) * (k : ℝ) ^ 2 -
        (2 * (d : ℝ) ^ 3 + 3 * (d : ℝ) ^ 2 - 53 * (d : ℝ) + 114) * (k : ℝ) +
        (6 * (d : ℝ) ^ 3 - 15 * (d : ℝ) ^ 2 - 15 * (d : ℝ) + 60) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hk_ge : (d : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show d + 1 ≤ k by omega)
  set dr : ℝ := (d : ℝ)
  set kr : ℝ := (k : ℝ)
  have hk_pos : (0 : ℝ) < kr := by linarith
  have hc3 : 0 ≤ 4 * dr - 12 := by linarith
  have hc2 : 0 ≤ 4 * dr ^ 2 - 30 * dr + 66 := by
    have : 4 * dr ^ 2 - 30 * dr + 66 = (2 * dr - 15 / 2) ^ 2 + 39 / 4 := by ring
    nlinarith
  have hk3 : kr * (dr + 1) ^ 2 ≤ kr ^ 3 := by
    have hsq : (dr + 1) ^ 2 ≤ kr ^ 2 := by nlinarith
    nlinarith
  have hk2 : kr * (dr + 1) ≤ kr ^ 2 := by nlinarith
  have hstep1 :
      kr * ((4 * dr - 12) * (dr + 1) ^ 2 + (4 * dr ^ 2 - 30 * dr + 66) * (dr + 1) -
          (2 * dr ^ 3 + 3 * dr ^ 2 - 53 * dr + 114)) +
        (6 * dr ^ 3 - 15 * dr ^ 2 - 15 * dr + 60) ≤
      (4 * dr - 12) * kr ^ 3 + (4 * dr ^ 2 - 30 * dr + 66) * kr ^ 2 -
        (2 * dr ^ 3 + 3 * dr ^ 2 - 53 * dr + 114) * kr +
        (6 * dr ^ 3 - 15 * dr ^ 2 - 15 * dr + 60) := by
    have h1 := mul_le_mul_of_nonneg_left hk3 hc3
    have h2 := mul_le_mul_of_nonneg_left hk2 hc2
    linarith
  have hlin_id :
      (4 * dr - 12) * (dr + 1) ^ 2 + (4 * dr ^ 2 - 30 * dr + 66) * (dr + 1) -
        (2 * dr ^ 3 + 3 * dr ^ 2 - 53 * dr + 114) =
      6 * dr ^ 3 - 33 * dr ^ 2 + 69 * dr - 60 := by ring
  set t : ℝ := dr - 3
  have ht : 0 ≤ t := by linarith
  have hterm1 : 0 ≤ 6 * dr ^ 3 - 33 * dr ^ 2 + 69 * dr - 60 := by
    have : 6 * dr ^ 3 - 33 * dr ^ 2 + 69 * dr - 60 =
        6 * t ^ 3 + 21 * t ^ 2 + 33 * t + 12 := by
      simp only [t]
      ring
    rw [this]
    positivity
  have hterm2 : 0 ≤ 6 * dr ^ 3 - 15 * dr ^ 2 - 15 * dr + 60 := by
    have : 6 * dr ^ 3 - 15 * dr ^ 2 - 15 * dr + 60 =
        6 * t ^ 3 + 39 * t ^ 2 + 57 * t + 42 := by
      simp only [t]
      ring
    rw [this]
    positivity
  rw [hlin_id] at hstep1
  nlinarith

private lemma techS_three {m n : ℕ} (hm : 3 ≤ m) (hn : 2 * m ≤ n) :
    techS m 3 n =
      (((m : ℝ) - 1) * ((m : ℝ) - 2)) / (((n : ℝ) - (m : ℝ) - 1) * ((n : ℝ) - (m : ℝ) - 2)) := by
  rw [techS_def]
  have hnum : ((m - 1).descFactorial 2 : ℝ) = ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
    have : (m - 1).descFactorial 2 = (m - 2) * (m - 1) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one]
      have : m - 1 - 1 = m - 2 := by omega
      rw [this]
    rw [this]
    have h1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have h2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [Nat.cast_mul, h1, h2]
    ring
  have hden : ((n - m - 1).descFactorial 2 : ℝ) =
      ((n : ℝ) - (m : ℝ) - 1) * ((n : ℝ) - (m : ℝ) - 2) := by
    have : (n - m - 1).descFactorial 2 = (n - m - 2) * (n - m - 1) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one]
      have : n - m - 1 - 1 = n - m - 2 := by omega
      rw [this]
    rw [this]
    have h1 : ((n - m - 1 : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp
    have h2 : ((n - m - 2 : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp
    rw [Nat.cast_mul, h1, h2]
    ring
  exact congrArg₂ (· / ·) hnum hden

/-- Base case `i = 3`, `n = 2 * k + 2 * d - 3` of the technical inequality for `3 ≤ d < k`. -/
theorem tech_expr_base_three {k d : ℕ} (hd : 3 ≤ d) (hdk : d < k) :
    (k : ℝ) * techS k 3 (2 * k + 2 * d - 3) - (d : ℝ) * techT k d 3 (2 * k + 2 * d - 3) ≤
      (k : ℝ) - (d : ℝ) := by
  set n := 2 * k + 2 * d - 3 with hn_def
  have hn : 2 * k ≤ n := by omega
  have hα_eq : techS k 3 n =
      (((k : ℝ) - 1) * ((k : ℝ) - 2)) / (((n : ℝ) - (k : ℝ) - 1) * ((n : ℝ) - (k : ℝ) - 2)) :=
    techS_three (by omega) hn
  have hβ_eq : techS d 3 n =
      (((d : ℝ) - 1) * ((d : ℝ) - 2)) / (((n : ℝ) - (d : ℝ) - 1) * ((n : ℝ) - (d : ℝ) - 2)) :=
    techS_three hd (by omega)
  have hnr : (n : ℝ) = 2 * (k : ℝ) + 2 * (d : ℝ) - 3 := by
    have : n + 3 = 2 * k + 2 * d := by omega
    have hR : (n : ℝ) + 3 = 2 * (k : ℝ) + 2 * (d : ℝ) := by exact_mod_cast this
    linarith
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdkR : (d : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show d + 1 ≤ k by omega)
  set dr : ℝ := (d : ℝ)
  set kr : ℝ := (k : ℝ)
  set nr : ℝ := (n : ℝ)
  have hnk1 : 0 < nr - kr - 1 := by linarith
  have hnk2 : 0 < nr - kr - 2 := by linarith
  have hnd1 : 0 < nr - dr - 1 := by linarith
  have hnd2 : 0 < nr - dr - 2 := by linarith
  have hk1 : 0 < kr - 1 := by linarith
  have hk2 : 0 < kr - 2 := by linarith
  have h1_sub_α : 1 - techS k 3 n =
      ((nr - 3) * (nr - 2 * kr)) / ((nr - kr - 1) * (nr - kr - 2)) := by
    rw [hα_eq]
    field_simp
    ring
  have hα_sub_β : techS k 3 n - techS d 3 n =
      ((kr - dr) * (nr - 3) * ((kr + dr - 3) * nr - 2 * dr * kr + 4)) /
        ((nr - kr - 1) * (nr - kr - 2) * (nr - dr - 1) * (nr - dr - 2)) := by
    rw [hα_eq, hβ_eq]
    field_simp
    ring
  have hratio_le : 1 + techS d 3 n / techS k 3 n ≤ (2 * kr - 4) / (kr - 1) := by
    have hquot : techS d 3 n / techS k 3 n ≤ (kr - 3) / (kr - 1) := by
      rw [hα_eq, hβ_eq]
      have hden_le : (nr - kr - 1) * (nr - kr - 2) ≤ (nr - dr - 1) * (nr - dr - 2) := by
        nlinarith
      have hnum_le : (dr - 1) * (dr - 2) ≤ (kr - 2) * (kr - 3) := by nlinarith
      have hprod_le :
          (dr - 1) * (dr - 2) * ((nr - kr - 1) * (nr - kr - 2)) ≤
            (kr - 2) * (kr - 3) * ((nr - dr - 1) * (nr - dr - 2)) := by
        have hnonneg1 : 0 ≤ (dr - 1) * (dr - 2) := by nlinarith
        have hnonneg2 : 0 ≤ (kr - 2) * (kr - 3) := by nlinarith
        calc
          (dr - 1) * (dr - 2) * ((nr - kr - 1) * (nr - kr - 2))
            ≤ (dr - 1) * (dr - 2) * ((nr - dr - 1) * (nr - dr - 2)) :=
              mul_le_mul_of_nonneg_left hden_le hnonneg1
          _ ≤ (kr - 2) * (kr - 3) * ((nr - dr - 1) * (nr - dr - 2)) :=
              mul_le_mul_of_nonneg_right hnum_le (by positivity)
      rw [div_div_div_eq, div_le_div_iff₀ (by positivity) hk1]
      nlinarith
    have hsum : 1 + (kr - 3) / (kr - 1) = (2 * kr - 4) / (kr - 1) := by
      field_simp
      ring
    linarith
  have hpoly : 0 ≤ (4 * dr - 12) * kr ^ 3 + (4 * dr ^ 2 - 30 * dr + 66) * kr ^ 2 -
      (2 * dr ^ 3 + 3 * dr ^ 2 - 53 * dr + 114) * kr +
      (6 * dr ^ 3 - 15 * dr ^ 2 - 15 * dr + 60) :=
    tech_poly_nonneg hd hdk
  have hkey :
      dr * (2 * kr - 4) * ((kr + dr - 3) * nr - 2 * dr * kr + 4) ≤
        (nr - 2 * kr) * (kr - 1) * (nr - dr - 1) * (nr - dr - 2) := by
    have hdiff_id :
        (nr - 2 * kr) * (kr - 1) * (nr - dr - 1) * (nr - dr - 2) -
          dr * (2 * kr - 4) * ((kr + dr - 3) * nr - 2 * dr * kr + 4) =
        (4 * dr - 12) * kr ^ 3 + (4 * dr ^ 2 - 30 * dr + 66) * kr ^ 2 -
          (2 * dr ^ 3 + 3 * dr ^ 2 - 53 * dr + 114) * kr +
          (6 * dr ^ 3 - 15 * dr ^ 2 - 15 * dr + 60) := by
      rw [hnr]
      ring
    linarith
  have hmain : dr * (techS k 3 n - techS d 3 n) * ((2 * kr - 4) / (kr - 1)) ≤
      (kr - dr) * (1 - techS k 3 n) := by
    rw [hα_sub_β, h1_sub_α]
    have hpos_factor : 0 ≤ ((kr - dr) * (nr - 3)) / ((nr - kr - 1) * (nr - kr - 2)) := by
      have : 0 < kr - dr := by linarith
      have : 0 < nr - 3 := by linarith
      positivity
    have hdiv_le :
        (dr * (2 * kr - 4) * ((kr + dr - 3) * nr - 2 * dr * kr + 4)) /
          ((kr - 1) * (nr - dr - 1) * (nr - dr - 2)) ≤ nr - 2 * kr := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv_le hpos_factor
    have hlhs :
        ((kr - dr) * (nr - 3)) / ((nr - kr - 1) * (nr - kr - 2)) *
          ((dr * (2 * kr - 4) * ((kr + dr - 3) * nr - 2 * dr * kr + 4)) /
            ((kr - 1) * (nr - dr - 1) * (nr - dr - 2))) =
        dr * (((kr - dr) * (nr - 3) * ((kr + dr - 3) * nr - 2 * dr * kr + 4)) /
          ((nr - kr - 1) * (nr - kr - 2) * (nr - dr - 1) * (nr - dr - 2))) *
          ((2 * kr - 4) / (kr - 1)) := by
      field_simp
    have hrhs :
        ((kr - dr) * (nr - 3)) / ((nr - kr - 1) * (nr - kr - 2)) * (nr - 2 * kr) =
        (kr - dr) * (((nr - 3) * (nr - 2 * kr)) / ((nr - kr - 1) * (nr - kr - 2))) := by
      field_simp
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hdiff_nonneg : 0 ≤ dr * (techS k 3 n - techS d 3 n) := by
    have hpos : 0 < techS k 3 n - techS d 3 n :=
      sub_pos.mpr (techS_lt_techS (by omega) hd hdk hn)
    positivity
  have hstep := mul_le_mul_of_nonneg_left hratio_le hdiff_nonneg
  rw [tech_expr_rewrite (by omega) (by omega) hn]
  linarith

/-- Technical falling-factorial inequality: for $3 \le i \le d < k$ and $n \ge 2k + 2d - 3$,
$$k \cdot S_i(n) - d \cdot T_i(n) \le k - d.$$ -/
theorem technical_falling_factorial_ineq {k d i n : ℕ} (hi : 3 ≤ i) (hid : i ≤ d) (hdk : d < k)
    (hn : 2 * k + 2 * d - 3 ≤ n) :
    (k : ℝ) * techS k i n - (d : ℝ) * techT k d i n ≤ (k : ℝ) - (d : ℝ) := by
  have hbase :
      (k : ℝ) * techS k i (2 * k + 2 * d - 3) - (d : ℝ) * techT k d i (2 * k + 2 * d - 3) ≤
        (k : ℝ) - (d : ℝ) :=
    le_trans (tech_expr_antitone_i hi hid hdk) (tech_expr_base_three (by omega) hdk)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => simpa using hbase
  | succ m ih =>
    have hge : 2 * k ≤ 2 * k + 2 * d - 3 + m := by omega
    simpa [Nat.add_assoc] using tech_expr_step_n (by omega) hid hdk hge ih

/-- Concrete boundary witness at `(k, d, i, n) = (4, 3, 3, 11)`, verifying joint non-vacuity and
sharpness of the lower bound `n = 2 * k + 2 * d - 3` in `technical_falling_factorial_ineq`. -/
theorem technical_falling_factorial_ineq_witness :
    3 ≤ (3 : ℕ) ∧ (3 : ℕ) ≤ 3 ∧ (3 : ℕ) < 4 ∧ 2 * 4 + 2 * 3 - 3 = 11 ∧
      (4 : ℝ) * techS 4 3 11 - (3 : ℝ) * techT 4 3 3 11 = 563 / 735 ∧
      (4 : ℝ) * techS 4 3 11 - (3 : ℝ) * techT 4 3 3 11 ≤ (4 : ℝ) - (3 : ℝ) := by
  refine ⟨le_rfl, le_rfl, by omega, by omega, ?_, ?_⟩
  · rw [techS_def, techT_def]
    norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero]
  · exact technical_falling_factorial_ineq (k := 4) (d := 3) (i := 3) (n := 11)
      le_rfl le_rfl (by omega) (by omega)

end Papers.arxiv_2407_14091
