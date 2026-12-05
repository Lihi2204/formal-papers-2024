module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the Squiral Tiling", arXiv:2409.09847, https://arxiv.org/abs/2409.09847v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Int.Log
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exponent Functions, Value Tables, and Closed-Form Verification

This module formalizes Section 4 part 2 of Johan Nilsson, *The Pattern Complexity of the Squiral
Tiling* (`arXiv:2409.09847v1`), in Lean with standard Lean axioms:

- the base-3 floor-log exponents $\alpha(n) := \lfloor \log_3(n - 2) \rfloor$ (`alphaExp`) and
  $\beta(n) := \lfloor \log_3((n - 2) / 2) \rfloor$ (`betaExp`), their exact `Nat.log 3`
  identities for $n \ge 4$, interval characterizations, and ternary shifts;
- all entries of `table:alphabetavalues1`–`3` and the interval decompositions for $n \ge 2$;
- `squiralClosedFormExpr` (`eq:main`), its `Real.rpow` cast (`squiralClosedFormExpr_cast_real`),
  `squiralClosedForm`, values for $n = 1, \dots, 8$, and verification of all five simplified
  recurrence equations of `eq:simprec` for $n \ge 2$;
- the IEEE-754 floating-point pitfall remark at $n = 245$ (`real_logb_three_243`, `alphaExp_245`).

## Main declarations

- `Papers.arxiv_2409_09847.alphaExp`, `Papers.arxiv_2409_09847.betaExp`,
  `Papers.arxiv_2409_09847.alphaExp_eq_natLog`,
  `Papers.arxiv_2409_09847.betaExp_eq_natLog`,
  `Papers.arxiv_2409_09847.alphaExp_eq_of_mem`,
  `Papers.arxiv_2409_09847.betaExp_eq_of_mem`,
  `Papers.arxiv_2409_09847.alphaExp_three_mul_sub_two`,
  `Papers.arxiv_2409_09847.betaExp_three_mul_sub_two`.
- `Papers.arxiv_2409_09847.alphaBeta_table1_three_pow_add_one` through
  `Papers.arxiv_2409_09847.alphaBeta_table3_three_pow`.
- `Papers.arxiv_2409_09847.squiralClosedFormExpr`,
  `Papers.arxiv_2409_09847.squiralClosedFormExpr_cast_real`,
  `Papers.arxiv_2409_09847.squiralClosedForm`,
  `Papers.arxiv_2409_09847.squiralClosedForm_initial_values`,
  `Papers.arxiv_2409_09847.squiralClosedForm_simprec`,
  `Papers.arxiv_2409_09847.real_logb_three_243`,
  `Papers.arxiv_2409_09847.alphaExp_245`.

## Source correspondence

- `squiral.tex`: Section 1
  and Section 4 (`\label{table:alphabetavalues1}`–`\label{table:alphabetavalues3}`, lines
  `1260–1407`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_09847

/-! ### Exponent functions `alphaExp` and `betaExp` -/

/-- Exponent $\alpha(n) := \lfloor \log_3 (n - 2) \rfloor$ (`squiral.tex:1263`). -/
noncomputable def alphaExp (n : ℕ) : ℤ :=
  ⌊Real.logb 3 ((n : ℝ) - 2)⌋

/-- Exponent $\beta(n) := \lfloor \log_3 ((n - 2) / 2) \rfloor$ (`squiral.tex:1265`). -/
noncomputable def betaExp (n : ℕ) : ℤ :=
  ⌊Real.logb 3 (((n : ℝ) - 2) / 2)⌋

/-- Definitional unfolding of `alphaExp`. -/
theorem alphaExp_def (n : ℕ) : alphaExp n = ⌊Real.logb 3 ((n : ℝ) - 2)⌋ := (rfl)

/-- Definitional unfolding of `betaExp`. -/
theorem betaExp_def (n : ℕ) : betaExp n = ⌊Real.logb 3 (((n : ℝ) - 2) / 2)⌋ := (rfl)

private theorem floor_logb_three_eq {x : ℝ} {k : ℕ}
    (hx : 0 < x) (hlo : (3 : ℝ) ^ k ≤ x) (hhi : x < (3 : ℝ) ^ (k + 1)) :
    ⌊Real.logb 3 x⌋ = (k : ℤ) := by
  rw [Int.floor_eq_iff]
  have h3 : (1 : ℝ) < 3 := by norm_num
  have hcast0 : ((k : ℤ) : ℝ) = (k : ℝ) := by push_cast; rfl
  have hcast1 : ((k : ℤ) : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; rfl
  refine ⟨?_, ?_⟩
  · rw [Real.le_logb_iff_rpow_le h3 hx, hcast0, Real.rpow_natCast]; exact hlo
  · rw [Real.logb_lt_iff_lt_rpow h3 hx, hcast1, Real.rpow_natCast]; exact hhi

/-- Interval characterization of `alphaExp`: if $3^k + 2 \le n < 3^{k+1} + 2$, then
$\alpha(n) = k$. -/
theorem alphaExp_eq_of_mem {n k : ℕ} (h1 : 3 ^ k + 2 ≤ n) (h2 : n < 3 ^ (k + 1) + 2) :
    alphaExp n = (k : ℤ) := by
  rw [alphaExp_def]
  have hn3 : 3 ≤ n := le_trans (by have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num); omega) h1
  have hx : (0 : ℝ) < (n : ℝ) - 2 := by
    have hr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hlo : (3 : ℝ) ^ k ≤ (n : ℝ) - 2 := by
    have hr : ((3 ^ k + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    push_cast at hr; linarith
  have hhi : (n : ℝ) - 2 < (3 : ℝ) ^ (k + 1) := by
    have hr : (n : ℝ) < ((3 ^ (k + 1) + 2 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at hr; linarith
  exact floor_logb_three_eq hx hlo hhi

/-- Interval characterization of `betaExp`: if $2 \cdot 3^k + 2 \le n < 2 \cdot 3^{k+1} + 2$, then
$\beta(n) = k$. -/
theorem betaExp_eq_of_mem {n k : ℕ} (h1 : 2 * 3 ^ k + 2 ≤ n) (h2 : n < 2 * 3 ^ (k + 1) + 2) :
    betaExp n = (k : ℤ) := by
  rw [betaExp_def]
  have hn4 : 4 ≤ n := le_trans (by have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num); omega) h1
  have hx : (0 : ℝ) < ((n : ℝ) - 2) / 2 := by
    have hr : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith
  have hlo : (3 : ℝ) ^ k ≤ ((n : ℝ) - 2) / 2 := by
    have hr : ((2 * 3 ^ k + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    push_cast at hr; linarith
  have hhi : ((n : ℝ) - 2) / 2 < (3 : ℝ) ^ (k + 1) := by
    have hr : (n : ℝ) < ((2 * 3 ^ (k + 1) + 2 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at hr; linarith
  exact floor_logb_three_eq hx hlo hhi

/-- Exact natural-logarithm formula for `alphaExp`: for $n \ge 4$,
$\alpha(n) = \mathrm{Nat.log}\, 3\, (n - 2)$. -/
theorem alphaExp_eq_natLog {n : ℕ} (hn : 4 ≤ n) : alphaExp n = (Nat.log 3 (n - 2) : ℤ) := by
  have hlo : 3 ^ Nat.log 3 (n - 2) ≤ n - 2 := Nat.pow_log_le_self 3 (by omega)
  have hhi : n - 2 < 3 ^ (Nat.log 3 (n - 2) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n - 2)
  exact alphaExp_eq_of_mem (by omega) (by omega)

/-- Exact natural-logarithm formula for `betaExp`: for $n \ge 4$,
$\beta(n) = \mathrm{Nat.log}\, 3\, ((n - 2) / 2)$. -/
theorem betaExp_eq_natLog {n : ℕ} (hn : 4 ≤ n) :
    betaExp n = (Nat.log 3 ((n - 2) / 2) : ℤ) := by
  have hlo : 3 ^ Nat.log 3 ((n - 2) / 2) ≤ (n - 2) / 2 := Nat.pow_log_le_self 3 (by omega)
  have hhi : (n - 2) / 2 < 3 ^ (Nat.log 3 ((n - 2) / 2) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) ((n - 2) / 2)
  exact betaExp_eq_of_mem (by omega) (by omega)

/-- Nonnegativity of `alphaExp n` for $n \ge 4$. -/
theorem alphaExp_nonneg {n : ℕ} (hn : 4 ≤ n) : 0 ≤ alphaExp n := by
  rw [alphaExp_eq_natLog hn]; exact Int.natCast_nonneg _

/-- Nonnegativity of `betaExp n` for $n \ge 4$. -/
theorem betaExp_nonneg {n : ℕ} (hn : 4 ≤ n) : 0 ≤ betaExp n := by
  rw [betaExp_eq_natLog hn]; exact Int.natCast_nonneg _

/-- Ternary shift identity $\alpha(3n - 2) = \alpha(n) + 1$ for $n \ge 4$. -/
theorem alphaExp_three_mul_sub_two {n : ℕ} (hn : 4 ≤ n) :
    alphaExp (3 * n - 2) = alphaExp n + 1 := by
  rw [alphaExp_eq_natLog hn]
  set k := Nat.log 3 (n - 2)
  have hlo : 3 ^ k ≤ n - 2 := Nat.pow_log_le_self 3 (by omega)
  have hhi : n - 2 < 3 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n - 2)
  have hp1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
  have hp2 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ']
  rw [alphaExp_eq_of_mem (k := k + 1) (by omega) (by omega)]; push_cast; ring

/-- Ternary shift identity $\beta(3n - 2) = \beta(n) + 1$ for $n \ge 4$. -/
theorem betaExp_three_mul_sub_two {n : ℕ} (hn : 4 ≤ n) :
    betaExp (3 * n - 2) = betaExp n + 1 := by
  rw [betaExp_eq_natLog hn]
  set k := Nat.log 3 ((n - 2) / 2)
  have hlo : 3 ^ k ≤ (n - 2) / 2 := Nat.pow_log_le_self 3 (by omega)
  have hhi : (n - 2) / 2 < 3 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) ((n - 2) / 2)
  have hp1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
  have hp2 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ']
  rw [betaExp_eq_of_mem (k := k + 1) (by omega) (by omega)]; push_cast; ring

/-! ### Interval lemmas and `table:alphabetavalues1`–`3` -/

/-- Joint values on $[3^j + 2, 2 \cdot 3^j + 2)$ for $j \ge 1$: $\alpha(m) = j$ and
$\beta(m) = j - 1$. -/
theorem alphaBeta_of_Ico_lower {m j : ℕ} (hj : 1 ≤ j)
    (h1 : 3 ^ j + 2 ≤ m) (h2 : m < 2 * 3 ^ j + 2) :
    alphaExp m = (j : ℤ) ∧ betaExp m = (j : ℤ) - 1 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hp1 : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ']
  have hp2 : 3 ^ (a + 1 + 1) = 3 * 3 ^ (a + 1) := by rw [pow_succ']
  have ha : alphaExp m = ((a + 1 : ℕ) : ℤ) := alphaExp_eq_of_mem h1 (by omega)
  have hb : betaExp m = (a : ℤ) := betaExp_eq_of_mem (by rw [hp1] at h1; omega) h2
  have hcast : ((a + 1 : ℕ) : ℤ) - 1 = (a : ℤ) := by push_cast; ring
  exact ⟨ha, hb.trans hcast.symm⟩

/-- Joint values on $[2 \cdot 3^j + 2, 3^{j+1} + 2)$: $\alpha(m) = j$ and $\beta(m) = j$. -/
theorem alphaBeta_of_Ico_upper {m j : ℕ}
    (h1 : 2 * 3 ^ j + 2 ≤ m) (h2 : m < 3 ^ (j + 1) + 2) :
    alphaExp m = (j : ℤ) ∧ betaExp m = (j : ℤ) := by
  have hu : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by norm_num)
  have hpj1 : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [pow_succ']
  exact ⟨alphaExp_eq_of_mem (by omega) h2, betaExp_eq_of_mem h1 (by omega)⟩

/-- Column $n = 3^k + 1$ ($k \ge 1$) of `table:alphabetavalues1`. -/
theorem alphaBeta_table1_three_pow_add_one {k : ℕ} (hk : 1 ≤ k) :
    alphaExp (3 * (3 ^ k + 1) - 2) = (k : ℤ) ∧ betaExp (3 * (3 ^ k + 1) - 2) = (k : ℤ) ∧
      alphaExp (3 ^ k + 1) = (k : ℤ) - 1 ∧ betaExp (3 ^ k + 1) = (k : ℤ) - 1 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hu : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by norm_num)
  have hp1 : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ']
  have hp2 : 3 ^ (a + 1 + 1) = 3 * 3 ^ (a + 1) := by rw [pow_succ']
  have hhi := alphaBeta_of_Ico_upper (m := 3 * (3 ^ (a + 1) + 1) - 2) (j := a + 1)
    (by omega) (by omega)
  have hlo := alphaBeta_of_Ico_upper (m := 3 ^ (a + 1) + 1) (j := a) (by omega) (by omega)
  have hsub : ((a + 1 : ℕ) : ℤ) - 1 = (a : ℤ) := by push_cast; ring
  exact ⟨hhi.1, hhi.2, hlo.1.trans hsub.symm, hlo.2.trans hsub.symm⟩

/-- Column $n = 3^k + 2$ ($k \ge 1$) of `table:alphabetavalues1`. -/
theorem alphaBeta_table1_three_pow_add_two {k : ℕ} (hk : 1 ≤ k) :
    alphaExp (3 * (3 ^ k + 2) - 2) = (k : ℤ) + 1 ∧ betaExp (3 * (3 ^ k + 2) - 2) = (k : ℤ) ∧
      alphaExp (3 ^ k + 2) = (k : ℤ) ∧ betaExp (3 ^ k + 2) = (k : ℤ) - 1 := by
  have hu : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
  have hpk1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
  have hhi := alphaBeta_of_Ico_lower (m := 3 * (3 ^ k + 2) - 2) (j := k + 1)
    (by omega) (by omega) (by omega)
  have hlo := alphaBeta_of_Ico_lower (m := 3 ^ k + 2) (j := k) hk (by omega) (by omega)
  push_cast at hhi; exact ⟨hhi.1, by linarith [hhi.2], hlo.1, hlo.2⟩

/-- Column $n = 2 \cdot 3^k + 1$ ($k \ge 1$) of `table:alphabetavalues1`. -/
theorem alphaBeta_table1_two_mul_three_pow_add_one {k : ℕ} (hk : 1 ≤ k) :
    alphaExp (3 * (2 * 3 ^ k + 1) - 2) = (k : ℤ) + 1 ∧
      betaExp (3 * (2 * 3 ^ k + 1) - 2) = (k : ℤ) ∧
      alphaExp (2 * 3 ^ k + 1) = (k : ℤ) ∧ betaExp (2 * 3 ^ k + 1) = (k : ℤ) - 1 := by
  have hu : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
  have hpk1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
  have hhi := alphaBeta_of_Ico_lower (m := 3 * (2 * 3 ^ k + 1) - 2) (j := k + 1)
    (by omega) (by omega) (by omega)
  have hlo := alphaBeta_of_Ico_lower (m := 2 * 3 ^ k + 1) (j := k) hk (by omega) (by omega)
  push_cast at hhi; exact ⟨hhi.1, by linarith [hhi.2], hlo.1, hlo.2⟩

/-- Column $n = 2 \cdot 3^k + 2$ of `table:alphabetavalues1`. -/
theorem alphaBeta_table1_two_mul_three_pow_add_two (k : ℕ) :
    alphaExp (3 * (2 * 3 ^ k + 2) - 2) = (k : ℤ) + 1 ∧
      betaExp (3 * (2 * 3 ^ k + 2) - 2) = (k : ℤ) + 1 ∧
      alphaExp (2 * 3 ^ k + 2) = (k : ℤ) ∧ betaExp (2 * 3 ^ k + 2) = (k : ℤ) := by
  have hu : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
  have hpk1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
  have hpk2 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ']
  have hhi := alphaBeta_of_Ico_upper (m := 3 * (2 * 3 ^ k + 2) - 2) (j := k + 1)
    (by omega) (by omega)
  have hlo := alphaBeta_of_Ico_upper (m := 2 * 3 ^ k + 2) (j := k) (by omega) (by omega)
  push_cast at hhi; exact ⟨hhi.1, hhi.2, hlo.1, hlo.2⟩

/-- First interval $3^k + 1 \le n < 2 \cdot 3^k + 1$ for `table:alphabetavalues2`
(`squiral.tex:1307`). -/
theorem alphaBeta_table2_lower_interval {n k : ℕ}
    (h1 : 3 ^ k + 1 ≤ n) (h2 : n < 2 * 3 ^ k + 1) :
    (alphaExp (9 * n - 7) = (k : ℤ) + 2 ∧ betaExp (9 * n - 7) = (k : ℤ) + 1) ∧
      (alphaExp (9 * n - 4) = (k : ℤ) + 2 ∧ betaExp (9 * n - 4) = (k : ℤ) + 1) ∧
      (alphaExp (9 * n - 1) = (k : ℤ) + 2 ∧ betaExp (9 * n - 1) = (k : ℤ) + 1) ∧
      (alphaExp (3 * n + 1) = (k : ℤ) + 1 ∧ betaExp (3 * n + 1) = (k : ℤ)) ∧
      (alphaExp (3 * n) = (k : ℤ) + 1 ∧ betaExp (3 * n) = (k : ℤ)) ∧
      (alphaExp (3 * n - 1) = (k : ℤ) + 1 ∧ betaExp (3 * n - 1) = (k : ℤ)) := by
  have hu : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
  have hp1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
  have hp2 : 3 ^ (k + 2) = 9 * 3 ^ k := by rw [pow_add]; ring
  have big {m : ℕ} (hm1 : 9 * n - 7 ≤ m) (hm2 : m ≤ 9 * n - 1) :
      alphaExp m = (k : ℤ) + 2 ∧ betaExp m = (k : ℤ) + 1 := by
    have h := alphaBeta_of_Ico_lower (m := m) (j := k + 2) (by omega) (by omega) (by omega)
    push_cast at h; exact ⟨h.1, by linarith [h.2]⟩
  have small {m : ℕ} (hm1 : 3 * n - 1 ≤ m) (hm2 : m ≤ 3 * n + 1) :
      alphaExp m = (k : ℤ) + 1 ∧ betaExp m = (k : ℤ) := by
    have h := alphaBeta_of_Ico_lower (m := m) (j := k + 1) (by omega) (by omega) (by omega)
    push_cast at h; exact ⟨h.1, by linarith [h.2]⟩
  exact ⟨big le_rfl (by omega), big (by omega) (by omega), big (by omega) le_rfl,
    small (by omega) le_rfl, small (by omega) (by omega), small le_rfl (by omega)⟩

/-- Second interval $2 \cdot 3^k + 1 \le n < 3^{k+1} + 1$ for `table:alphabetavalues2`
(`squiral.tex:1307`). -/
theorem alphaBeta_table2_upper_interval {n k : ℕ}
    (h1 : 2 * 3 ^ k + 1 ≤ n) (h2 : n < 3 ^ (k + 1) + 1) :
    (alphaExp (9 * n - 7) = (k : ℤ) + 2 ∧ betaExp (9 * n - 7) = (k : ℤ) + 2) ∧
      (alphaExp (9 * n - 4) = (k : ℤ) + 2 ∧ betaExp (9 * n - 4) = (k : ℤ) + 2) ∧
      (alphaExp (9 * n - 1) = (k : ℤ) + 2 ∧ betaExp (9 * n - 1) = (k : ℤ) + 2) ∧
      (alphaExp (3 * n + 1) = (k : ℤ) + 1 ∧ betaExp (3 * n + 1) = (k : ℤ) + 1) ∧
      (alphaExp (3 * n) = (k : ℤ) + 1 ∧ betaExp (3 * n) = (k : ℤ) + 1) ∧
      (alphaExp (3 * n - 1) = (k : ℤ) + 1 ∧ betaExp (3 * n - 1) = (k : ℤ) + 1) := by
  have hu : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
  have hp1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
  have hp2 : 3 ^ (k + 2) = 9 * 3 ^ k := by rw [pow_add]; ring
  have hp3 : 3 ^ (k + 3) = 27 * 3 ^ k := by rw [pow_add]; ring
  have big {m : ℕ} (hm1 : 9 * n - 7 ≤ m) (hm2 : m ≤ 9 * n - 1) :
      alphaExp m = (k : ℤ) + 2 ∧ betaExp m = (k : ℤ) + 2 := by
    have h := alphaBeta_of_Ico_upper (m := m) (j := k + 2) (by omega) (by omega)
    push_cast at h; exact h
  have small {m : ℕ} (hm1 : 3 * n - 1 ≤ m) (hm2 : m ≤ 3 * n + 1) :
      alphaExp m = (k : ℤ) + 1 ∧ betaExp m = (k : ℤ) + 1 := by
    have h := alphaBeta_of_Ico_upper (m := m) (j := k + 1) (by omega) (by omega)
    push_cast at h; exact h
  exact ⟨big le_rfl (by omega), big (by omega) (by omega), big (by omega) le_rfl,
    small (by omega) le_rfl, small (by omega) (by omega), small le_rfl (by omega)⟩

/-- Column $n = 3^k$ ($k \ge 1$) of `table:alphabetavalues2`. -/
theorem alphaBeta_table2_three_pow {k : ℕ} (hk : 1 ≤ k) :
    (alphaExp (9 * 3 ^ k - 7) = (k : ℤ) + 1 ∧ betaExp (9 * 3 ^ k - 7) = (k : ℤ) + 1) ∧
      (alphaExp (9 * 3 ^ k - 4) = (k : ℤ) + 1 ∧ betaExp (9 * 3 ^ k - 4) = (k : ℤ) + 1) ∧
      (alphaExp (9 * 3 ^ k - 1) = (k : ℤ) + 1 ∧ betaExp (9 * 3 ^ k - 1) = (k : ℤ) + 1) ∧
      (alphaExp (3 * 3 ^ k + 1) = (k : ℤ) ∧ betaExp (3 * 3 ^ k + 1) = (k : ℤ)) ∧
      (alphaExp (3 * 3 ^ k) = (k : ℤ) ∧ betaExp (3 * 3 ^ k) = (k : ℤ)) ∧
      (alphaExp (3 * 3 ^ k - 1) = (k : ℤ) ∧ betaExp (3 * 3 ^ k - 1) = (k : ℤ)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hu : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by norm_num)
  have hpk : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ']
  have h := alphaBeta_table2_upper_interval (n := 3 ^ (a + 1)) (k := a) (by omega) (by omega)
  push_cast; simpa only [add_assoc, one_add_one_eq_two] using h

/-- Column $n = 3^k + 1$ of `table:alphabetavalues2`. -/
theorem alphaBeta_table2_three_pow_add_one (k : ℕ) :
    (alphaExp (9 * (3 ^ k + 1) - 7) = (k : ℤ) + 2 ∧
        betaExp (9 * (3 ^ k + 1) - 7) = (k : ℤ) + 1) ∧
      (alphaExp (9 * (3 ^ k + 1) - 4) = (k : ℤ) + 2 ∧
        betaExp (9 * (3 ^ k + 1) - 4) = (k : ℤ) + 1) ∧
      (alphaExp (9 * (3 ^ k + 1) - 1) = (k : ℤ) + 2 ∧
        betaExp (9 * (3 ^ k + 1) - 1) = (k : ℤ) + 1) ∧
      (alphaExp (3 * (3 ^ k + 1) + 1) = (k : ℤ) + 1 ∧
        betaExp (3 * (3 ^ k + 1) + 1) = (k : ℤ)) ∧
      (alphaExp (3 * (3 ^ k + 1)) = (k : ℤ) + 1 ∧ betaExp (3 * (3 ^ k + 1)) = (k : ℤ)) ∧
      (alphaExp (3 * (3 ^ k + 1) - 1) = (k : ℤ) + 1 ∧
        betaExp (3 * (3 ^ k + 1) - 1) = (k : ℤ)) :=
  alphaBeta_table2_lower_interval le_rfl
    (by have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num); omega)

/-- Column $n = 3^k + 2$ ($k \ge 1$) of `table:alphabetavalues2`. -/
theorem alphaBeta_table2_three_pow_add_two {k : ℕ} (hk : 1 ≤ k) :
    (alphaExp (9 * (3 ^ k + 2) - 7) = (k : ℤ) + 2 ∧
        betaExp (9 * (3 ^ k + 2) - 7) = (k : ℤ) + 1) ∧
      (alphaExp (9 * (3 ^ k + 2) - 4) = (k : ℤ) + 2 ∧
        betaExp (9 * (3 ^ k + 2) - 4) = (k : ℤ) + 1) ∧
      (alphaExp (9 * (3 ^ k + 2) - 1) = (k : ℤ) + 2 ∧
        betaExp (9 * (3 ^ k + 2) - 1) = (k : ℤ) + 1) ∧
      (alphaExp (3 * (3 ^ k + 2) + 1) = (k : ℤ) + 1 ∧
        betaExp (3 * (3 ^ k + 2) + 1) = (k : ℤ)) ∧
      (alphaExp (3 * (3 ^ k + 2)) = (k : ℤ) + 1 ∧ betaExp (3 * (3 ^ k + 2)) = (k : ℤ)) ∧
      (alphaExp (3 * (3 ^ k + 2) - 1) = (k : ℤ) + 1 ∧
        betaExp (3 * (3 ^ k + 2) - 1) = (k : ℤ)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hu : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by norm_num)
  have hpk : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ']
  exact alphaBeta_table2_lower_interval (by omega) (by omega)

/-- Column $n = 2 \cdot 3^k$ of `table:alphabetavalues2`. -/
theorem alphaBeta_table2_two_mul_three_pow (k : ℕ) :
    (alphaExp (9 * (2 * 3 ^ k) - 7) = (k : ℤ) + 2 ∧
        betaExp (9 * (2 * 3 ^ k) - 7) = (k : ℤ) + 1) ∧
      (alphaExp (9 * (2 * 3 ^ k) - 4) = (k : ℤ) + 2 ∧
        betaExp (9 * (2 * 3 ^ k) - 4) = (k : ℤ) + 1) ∧
      (alphaExp (9 * (2 * 3 ^ k) - 1) = (k : ℤ) + 2 ∧
        betaExp (9 * (2 * 3 ^ k) - 1) = (k : ℤ) + 1) ∧
      (alphaExp (3 * (2 * 3 ^ k) + 1) = (k : ℤ) + 1 ∧
        betaExp (3 * (2 * 3 ^ k) + 1) = (k : ℤ)) ∧
      (alphaExp (3 * (2 * 3 ^ k)) = (k : ℤ) + 1 ∧ betaExp (3 * (2 * 3 ^ k)) = (k : ℤ)) ∧
      (alphaExp (3 * (2 * 3 ^ k) - 1) = (k : ℤ) + 1 ∧
        betaExp (3 * (2 * 3 ^ k) - 1) = (k : ℤ)) :=
  alphaBeta_table2_lower_interval
    (by have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num); omega) (by omega)

/-- Column $n = 2 \cdot 3^k + 1$ of `table:alphabetavalues2`. -/
theorem alphaBeta_table2_two_mul_three_pow_add_one (k : ℕ) :
    (alphaExp (9 * (2 * 3 ^ k + 1) - 7) = (k : ℤ) + 2 ∧
        betaExp (9 * (2 * 3 ^ k + 1) - 7) = (k : ℤ) + 2) ∧
      (alphaExp (9 * (2 * 3 ^ k + 1) - 4) = (k : ℤ) + 2 ∧
        betaExp (9 * (2 * 3 ^ k + 1) - 4) = (k : ℤ) + 2) ∧
      (alphaExp (9 * (2 * 3 ^ k + 1) - 1) = (k : ℤ) + 2 ∧
        betaExp (9 * (2 * 3 ^ k + 1) - 1) = (k : ℤ) + 2) ∧
      (alphaExp (3 * (2 * 3 ^ k + 1) + 1) = (k : ℤ) + 1 ∧
        betaExp (3 * (2 * 3 ^ k + 1) + 1) = (k : ℤ) + 1) ∧
      (alphaExp (3 * (2 * 3 ^ k + 1)) = (k : ℤ) + 1 ∧
        betaExp (3 * (2 * 3 ^ k + 1)) = (k : ℤ) + 1) ∧
      (alphaExp (3 * (2 * 3 ^ k + 1) - 1) = (k : ℤ) + 1 ∧
        betaExp (3 * (2 * 3 ^ k + 1) - 1) = (k : ℤ) + 1) :=
  alphaBeta_table2_upper_interval le_rfl
    (by have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num); rw [pow_succ']; omega)

/-- Column $n = 2 \cdot 3^k + 2$ ($k \ge 1$) of `table:alphabetavalues2`. -/
theorem alphaBeta_table2_two_mul_three_pow_add_two {k : ℕ} (hk : 1 ≤ k) :
    (alphaExp (9 * (2 * 3 ^ k + 2) - 7) = (k : ℤ) + 2 ∧
        betaExp (9 * (2 * 3 ^ k + 2) - 7) = (k : ℤ) + 2) ∧
      (alphaExp (9 * (2 * 3 ^ k + 2) - 4) = (k : ℤ) + 2 ∧
        betaExp (9 * (2 * 3 ^ k + 2) - 4) = (k : ℤ) + 2) ∧
      (alphaExp (9 * (2 * 3 ^ k + 2) - 1) = (k : ℤ) + 2 ∧
        betaExp (9 * (2 * 3 ^ k + 2) - 1) = (k : ℤ) + 2) ∧
      (alphaExp (3 * (2 * 3 ^ k + 2) + 1) = (k : ℤ) + 1 ∧
        betaExp (3 * (2 * 3 ^ k + 2) + 1) = (k : ℤ) + 1) ∧
      (alphaExp (3 * (2 * 3 ^ k + 2)) = (k : ℤ) + 1 ∧
        betaExp (3 * (2 * 3 ^ k + 2)) = (k : ℤ) + 1) ∧
      (alphaExp (3 * (2 * 3 ^ k + 2) - 1) = (k : ℤ) + 1 ∧
        betaExp (3 * (2 * 3 ^ k + 2) - 1) = (k : ℤ) + 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hu : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by norm_num)
  have hpk : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ']
  have hpk1 : 3 ^ (a + 1 + 1) = 3 * 3 ^ (a + 1) := by rw [pow_succ']
  exact alphaBeta_table2_upper_interval (by omega) (by omega)

/-- Case 1 ($n = 3^k + 1$, $k \ge 1$) of `table:alphabetavalues3` (`squiral.tex:1363`). -/
theorem alphaBeta_table3_three_pow_add_one {k : ℕ} (hk : 1 ≤ k) :
    (alphaExp (3 * (3 ^ k + 1)) = (k : ℤ) + 1 ∧ betaExp (3 * (3 ^ k + 1)) = (k : ℤ)) ∧
      (alphaExp (3 * (3 ^ k + 1) - 1) = (k : ℤ) + 1 ∧
        betaExp (3 * (3 ^ k + 1) - 1) = (k : ℤ)) ∧
      (alphaExp (3 ^ k + 1 + 1) = (k : ℤ) ∧ betaExp (3 ^ k + 1 + 1) = (k : ℤ) - 1) ∧
      (alphaExp (3 ^ k + 1) = (k : ℤ) - 1 ∧ betaExp (3 ^ k + 1) = (k : ℤ) - 1) := by
  have ht2 := alphaBeta_table2_three_pow_add_one k
  have ht1 := alphaBeta_table1_three_pow_add_one hk
  have hu : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
  have hnp1 := alphaBeta_of_Ico_lower (m := 3 ^ k + 1 + 1) (j := k) hk (by omega) (by omega)
  exact ⟨ht2.2.2.2.2.1, ht2.2.2.2.2.2, hnp1, ⟨ht1.2.2.1, ht1.2.2.2⟩⟩

/-- Case 2 ($3^k + 2 \le n < 2 \cdot 3^k + 1$, $k \ge 1$) of `table:alphabetavalues3`
(`squiral.tex:1365`). -/
theorem alphaBeta_table3_lower_open {n k : ℕ} (hk : 1 ≤ k)
    (h1 : 3 ^ k + 2 ≤ n) (h2 : n < 2 * 3 ^ k + 1) :
    (alphaExp (3 * n) = (k : ℤ) + 1 ∧ betaExp (3 * n) = (k : ℤ)) ∧
      (alphaExp (3 * n - 1) = (k : ℤ) + 1 ∧ betaExp (3 * n - 1) = (k : ℤ)) ∧
      (alphaExp (n + 1) = (k : ℤ) ∧ betaExp (n + 1) = (k : ℤ) - 1) ∧
      (alphaExp n = (k : ℤ) ∧ betaExp n = (k : ℤ) - 1) := by
  have ht2 := alphaBeta_table2_lower_interval (n := n) (k := k) (by omega) h2
  have hnp1 := alphaBeta_of_Ico_lower (m := n + 1) (j := k) hk (by omega) (by omega)
  have hn := alphaBeta_of_Ico_lower (m := n) (j := k) hk h1 (by omega)
  exact ⟨ht2.2.2.2.2.1, ht2.2.2.2.2.2, hnp1, hn⟩

/-- Column $n = 3^k + 2$ ($k \ge 1$) of `table:alphabetavalues3`. -/
theorem alphaBeta_table3_three_pow_add_two {k : ℕ} (hk : 1 ≤ k) :
    (alphaExp (3 * (3 ^ k + 2)) = (k : ℤ) + 1 ∧ betaExp (3 * (3 ^ k + 2)) = (k : ℤ)) ∧
      (alphaExp (3 * (3 ^ k + 2) - 1) = (k : ℤ) + 1 ∧
        betaExp (3 * (3 ^ k + 2) - 1) = (k : ℤ)) ∧
      (alphaExp (3 ^ k + 2 + 1) = (k : ℤ) ∧ betaExp (3 ^ k + 2 + 1) = (k : ℤ) - 1) ∧
      (alphaExp (3 ^ k + 2) = (k : ℤ) ∧ betaExp (3 ^ k + 2) = (k : ℤ) - 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hu : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by norm_num)
  have hpk : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ']
  exact alphaBeta_table3_lower_open hk le_rfl (by omega)

/-- Column $n = 2 \cdot 3^k$ ($k \ge 1$) of `table:alphabetavalues3`. -/
theorem alphaBeta_table3_two_mul_three_pow {k : ℕ} (hk : 1 ≤ k) :
    (alphaExp (3 * (2 * 3 ^ k)) = (k : ℤ) + 1 ∧ betaExp (3 * (2 * 3 ^ k)) = (k : ℤ)) ∧
      (alphaExp (3 * (2 * 3 ^ k) - 1) = (k : ℤ) + 1 ∧
        betaExp (3 * (2 * 3 ^ k) - 1) = (k : ℤ)) ∧
      (alphaExp (2 * 3 ^ k + 1) = (k : ℤ) ∧ betaExp (2 * 3 ^ k + 1) = (k : ℤ) - 1) ∧
      (alphaExp (2 * 3 ^ k) = (k : ℤ) ∧ betaExp (2 * 3 ^ k) = (k : ℤ) - 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hu : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by norm_num)
  have hpk : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ']
  exact alphaBeta_table3_lower_open hk (by omega) (by omega)

/-- Case 3 ($n = 2 \cdot 3^k + 1$, $k \ge 1$) of `table:alphabetavalues3` (`squiral.tex:1363`). -/
theorem alphaBeta_table3_two_mul_three_pow_add_one {k : ℕ} (hk : 1 ≤ k) :
    (alphaExp (3 * (2 * 3 ^ k + 1)) = (k : ℤ) + 1 ∧
        betaExp (3 * (2 * 3 ^ k + 1)) = (k : ℤ) + 1) ∧
      (alphaExp (3 * (2 * 3 ^ k + 1) - 1) = (k : ℤ) + 1 ∧
        betaExp (3 * (2 * 3 ^ k + 1) - 1) = (k : ℤ) + 1) ∧
      (alphaExp (2 * 3 ^ k + 1 + 1) = (k : ℤ) ∧ betaExp (2 * 3 ^ k + 1 + 1) = (k : ℤ)) ∧
      (alphaExp (2 * 3 ^ k + 1) = (k : ℤ) ∧ betaExp (2 * 3 ^ k + 1) = (k : ℤ) - 1) := by
  have ht2 := alphaBeta_table2_two_mul_three_pow_add_one k
  have ht1 := alphaBeta_table1_two_mul_three_pow_add_one hk
  exact ⟨ht2.2.2.2.2.1, ht2.2.2.2.2.2,
    (alphaBeta_table1_two_mul_three_pow_add_two k).2.2, ⟨ht1.2.2.1, ht1.2.2.2⟩⟩

/-- Case 4 ($2 \cdot 3^k + 2 \le n < 3^{k+1} + 1$, $k \ge 1$) of `table:alphabetavalues3`
(`squiral.tex:1365`). -/
theorem alphaBeta_table3_upper_open {n k : ℕ} (hk : 1 ≤ k)
    (h1 : 2 * 3 ^ k + 2 ≤ n) (h2 : n < 3 ^ (k + 1) + 1) :
    (alphaExp (3 * n) = (k : ℤ) + 1 ∧ betaExp (3 * n) = (k : ℤ) + 1) ∧
      (alphaExp (3 * n - 1) = (k : ℤ) + 1 ∧ betaExp (3 * n - 1) = (k : ℤ) + 1) ∧
      (alphaExp (n + 1) = (k : ℤ) ∧ betaExp (n + 1) = (k : ℤ)) ∧
      (alphaExp n = (k : ℤ) ∧ betaExp n = (k : ℤ)) := by
  have ht2 := alphaBeta_table2_upper_interval (n := n) (k := k) (by omega) h2
  have hk0 : 1 ≤ k := hk
  have hnp1 := alphaBeta_of_Ico_upper (m := n + 1) (j := k) (by omega) (by omega)
  have hn := alphaBeta_of_Ico_upper (m := n) (j := k) h1 (by omega)
  exact ⟨ht2.2.2.2.2.1, ht2.2.2.2.2.2, hnp1, hn⟩

/-- Column $n = 2 \cdot 3^k + 2$ ($k \ge 1$) of `table:alphabetavalues3`. -/
theorem alphaBeta_table3_two_mul_three_pow_add_two {k : ℕ} (hk : 1 ≤ k) :
    (alphaExp (3 * (2 * 3 ^ k + 2)) = (k : ℤ) + 1 ∧
        betaExp (3 * (2 * 3 ^ k + 2)) = (k : ℤ) + 1) ∧
      (alphaExp (3 * (2 * 3 ^ k + 2) - 1) = (k : ℤ) + 1 ∧
        betaExp (3 * (2 * 3 ^ k + 2) - 1) = (k : ℤ) + 1) ∧
      (alphaExp (2 * 3 ^ k + 2 + 1) = (k : ℤ) ∧ betaExp (2 * 3 ^ k + 2 + 1) = (k : ℤ)) ∧
      (alphaExp (2 * 3 ^ k + 2) = (k : ℤ) ∧ betaExp (2 * 3 ^ k + 2) = (k : ℤ)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hu : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by norm_num)
  have hpk : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ']
  have hpk1 : 3 ^ (a + 1 + 1) = 3 * 3 ^ (a + 1) := by rw [pow_succ']
  exact alphaBeta_table3_upper_open hk le_rfl (by omega)

/-- Column $n = 3^k$ ($k \ge 2$) of `table:alphabetavalues3`. -/
theorem alphaBeta_table3_three_pow {k : ℕ} (hk : 2 ≤ k) :
    (alphaExp (3 * 3 ^ k) = (k : ℤ) ∧ betaExp (3 * 3 ^ k) = (k : ℤ)) ∧
      (alphaExp (3 * 3 ^ k - 1) = (k : ℤ) ∧ betaExp (3 * 3 ^ k - 1) = (k : ℤ)) ∧
      (alphaExp (3 ^ k + 1) = (k : ℤ) - 1 ∧ betaExp (3 ^ k + 1) = (k : ℤ) - 1) ∧
      (alphaExp (3 ^ k) = (k : ℤ) - 1 ∧ betaExp (3 ^ k) = (k : ℤ) - 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hu : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by norm_num)
  have hp1 : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ']
  have hp2 : 3 ^ (a + 2) = 3 * 3 ^ (a + 1) := by rw [pow_succ']
  have h := alphaBeta_table3_upper_open (n := 3 ^ (a + 2)) (k := a + 1)
    (by omega) (by omega) (by omega)
  push_cast at h ⊢
  refine ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
    ⟨by linarith [h.2.1.1], by linarith [h.2.1.2]⟩,
    ⟨by linarith [h.2.2.1.1], by linarith [h.2.2.1.2]⟩,
    ⟨by linarith [h.2.2.2.1], by linarith [h.2.2.2.2]⟩⟩

/-! ### Closed-form expression `squiralClosedForm` and verification of `eq:simprec` -/

/-- Closed-form integer expression (`eq:main`) for $n \ge 4$:
$(4 + 8\alpha - 8\beta)(n - 1)^2 + (12 \cdot 3^{\alpha} + 24 \cdot 3^{\beta})(n - 1)
- 18 \cdot 9^{\alpha}$. -/
noncomputable def squiralClosedFormExpr (n : ℕ) : ℤ :=
  (4 + 8 * alphaExp n - 8 * betaExp n) * ((n : ℤ) - 1) ^ 2 +
    (12 * (3 : ℤ) ^ (alphaExp n).toNat + 24 * (3 : ℤ) ^ (betaExp n).toNat) * ((n : ℤ) - 1) -
    18 * (9 : ℤ) ^ (alphaExp n).toNat

/-- Definitional unfolding of `squiralClosedFormExpr`. -/
theorem squiralClosedFormExpr_def (n : ℕ) :
    squiralClosedFormExpr n =
      (4 + 8 * alphaExp n - 8 * betaExp n) * ((n : ℤ) - 1) ^ 2 +
        (12 * (3 : ℤ) ^ (alphaExp n).toNat + 24 * (3 : ℤ) ^ (betaExp n).toNat) *
          ((n : ℤ) - 1) -
        18 * (9 : ℤ) ^ (alphaExp n).toNat := (rfl)

/-- Real-cast equivalence for `squiralClosedFormExpr` at $n \ge 4$, relating `.toNat` integer powers
to `Real.rpow`. -/
theorem squiralClosedFormExpr_cast_real {n : ℕ} (hn : 4 ≤ n) :
    (squiralClosedFormExpr n : ℝ) =
      (4 + 8 * (alphaExp n : ℝ) - 8 * (betaExp n : ℝ)) * ((n : ℝ) - 1) ^ 2 +
        (12 * (3 : ℝ) ^ (alphaExp n : ℝ) + 24 * (3 : ℝ) ^ (betaExp n : ℝ)) * ((n : ℝ) - 1) -
        18 * (9 : ℝ) ^ (alphaExp n : ℝ) := by
  have ha : ((alphaExp n).toNat : ℝ) = (alphaExp n : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (alphaExp_nonneg hn)
  have hb : ((betaExp n).toNat : ℝ) = (betaExp n : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (betaExp_nonneg hn)
  rw [squiralClosedFormExpr_def]
  push_cast
  rw [← ha, ← hb, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]

/-- Piecewise closed-form complexity sequence from Theorem `thm:main`: $2, 14, 70$ for
$n = 1, 2, 3$ and `squiralClosedFormExpr n` for $n \ge 4$. -/
noncomputable def squiralClosedForm (n : ℕ) : ℤ :=
  if n = 1 then 2 else if n = 2 then 14 else if n = 3 then 70 else squiralClosedFormExpr n

/-- Definitional unfolding of `squiralClosedForm`. -/
theorem squiralClosedForm_def (n : ℕ) :
    squiralClosedForm n =
      if n = 1 then 2 else if n = 2 then 14 else if n = 3 then 70 else squiralClosedFormExpr n :=
  (rfl)

/-- For $n \ge 4$, `squiralClosedForm n` reduces to `squiralClosedFormExpr n`. -/
theorem squiralClosedForm_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    squiralClosedForm n = squiralClosedFormExpr n := by
  rw [squiralClosedForm_def]
  split_ifs <;> omega

private def squiralPoly (a b : ℕ) (m : ℤ) : ℤ :=
  (4 + 8 * (a : ℤ) - 8 * (b : ℤ)) * (m - 1) ^ 2 +
    (12 * (3 : ℤ) ^ a + 24 * (3 : ℤ) ^ b) * (m - 1) - 18 * (9 : ℤ) ^ a

private theorem squiralClosedForm_eq_poly {m a b : ℕ} (hm : 4 ≤ m)
    (ha : alphaExp m = (a : ℤ)) (hb : betaExp m = (b : ℤ)) :
    squiralClosedForm m = squiralPoly a b (m : ℤ) := by
  rw [squiralClosedForm_of_four_le hm, squiralClosedFormExpr_def, ha, hb]
  simp [squiralPoly]

private theorem squiralClosedForm_eval {m a b v : ℕ} (hm : 4 ≤ m)
    (ha1 : 3 ^ a + 2 ≤ m) (ha2 : m < 3 ^ (a + 1) + 2)
    (hb1 : 2 * 3 ^ b + 2 ≤ m) (hb2 : m < 2 * 3 ^ (b + 1) + 2)
    (hv : squiralPoly a b (m : ℤ) = (v : ℤ)) :
    squiralClosedForm m = (v : ℤ) :=
  (squiralClosedForm_eq_poly hm (alphaExp_eq_of_mem ha1 ha2) (betaExp_eq_of_mem hb1 hb2)).trans hv

/-- Exact values of `squiralClosedForm` for $n = 1, \dots, 8$, matching `table:initialvalues`. -/
theorem squiralClosedForm_initial_values :
    squiralClosedForm 1 = 2 ∧ squiralClosedForm 2 = 14 ∧ squiralClosedForm 3 = 70 ∧
      squiralClosedForm 4 = 126 ∧ squiralClosedForm 5 = 270 ∧ squiralClosedForm 6 = 438 ∧
      squiralClosedForm 7 = 630 ∧ squiralClosedForm 8 = 790 := by
  have h1 : squiralClosedForm 1 = 2 := by rw [squiralClosedForm_def]; norm_num
  have h2 : squiralClosedForm 2 = 14 := by rw [squiralClosedForm_def]; norm_num
  have h3 : squiralClosedForm 3 = 70 := by rw [squiralClosedForm_def]; norm_num
  have h4 : squiralClosedForm 4 = 126 := squiralClosedForm_eval (m := 4) (a := 0) (b := 0)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [squiralPoly])
  have h5 : squiralClosedForm 5 = 270 := squiralClosedForm_eval (m := 5) (a := 1) (b := 0)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [squiralPoly])
  have h6 : squiralClosedForm 6 = 438 := squiralClosedForm_eval (m := 6) (a := 1) (b := 0)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [squiralPoly])
  have h7 : squiralClosedForm 7 = 630 := squiralClosedForm_eval (m := 7) (a := 1) (b := 0)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [squiralPoly])
  have h8 : squiralClosedForm 8 = 790 := squiralClosedForm_eval (m := 8) (a := 1) (b := 1)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [squiralPoly])
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

private theorem squiralClosedForm_nine : squiralClosedForm 9 = 958 :=
  squiralClosedForm_eval (m := 9) (a := 1) (b := 1) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [squiralPoly])

/-- First equation of `eq:simprec`: `squiralClosedForm (3 * n - 2) = 9 * squiralClosedForm n`
for $n \ge 2$. -/
theorem squiralClosedForm_three_mul_sub_two {n : ℕ} (hn : 2 ≤ n) :
    squiralClosedForm (3 * n - 2) = 9 * squiralClosedForm n := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have h2 := squiralClosedForm_initial_values.2.1
    have h4 := squiralClosedForm_initial_values.2.2.2.1
    norm_num at *; linarith
  rcases eq_or_lt_of_le (show 3 ≤ n by omega) with rfl | hn4
  · have h3 := squiralClosedForm_initial_values.2.2.1
    have h7 := squiralClosedForm_initial_values.2.2.2.2.2.2.1
    norm_num at *; linarith
  set a := (alphaExp n).toNat
  set b := (betaExp n).toNat
  have ha : alphaExp n = (a : ℤ) := (Int.toNat_of_nonneg (alphaExp_nonneg hn4)).symm
  have hb : betaExp n = (b : ℤ) := (Int.toNat_of_nonneg (betaExp_nonneg hn4)).symm
  have has : alphaExp (3 * n - 2) = ((a + 1 : ℕ) : ℤ) := by
    rw [alphaExp_three_mul_sub_two hn4, ha]; push_cast; rfl
  have hbs : betaExp (3 * n - 2) = ((b + 1 : ℕ) : ℤ) := by
    rw [betaExp_three_mul_sub_two hn4, hb]; push_cast; rfl
  rw [squiralClosedForm_eq_poly (by omega) has hbs, squiralClosedForm_eq_poly hn4 ha hb,
    show ((3 * n - 2 : ℕ) : ℤ) = 3 * (n : ℤ) - 2 by omega]
  simp only [squiralPoly, pow_succ]; push_cast; ring

private theorem table2_exponents_exist {n : ℕ} (hn : 2 ≤ n) :
    ∃ a b : ℕ,
      (alphaExp (9 * n - 7) = ((a + 1 : ℕ) : ℤ) ∧ betaExp (9 * n - 7) = ((b + 1 : ℕ) : ℤ)) ∧
      (alphaExp (9 * n - 4) = ((a + 1 : ℕ) : ℤ) ∧ betaExp (9 * n - 4) = ((b + 1 : ℕ) : ℤ)) ∧
      (alphaExp (9 * n - 1) = ((a + 1 : ℕ) : ℤ) ∧ betaExp (9 * n - 1) = ((b + 1 : ℕ) : ℤ)) ∧
      (alphaExp (3 * n + 1) = (a : ℤ) ∧ betaExp (3 * n + 1) = (b : ℤ)) ∧
      (alphaExp (3 * n) = (a : ℤ) ∧ betaExp (3 * n) = (b : ℤ)) ∧
      (alphaExp (3 * n - 1) = (a : ℤ) ∧ betaExp (3 * n - 1) = (b : ℤ)) := by
  set k := Nat.log 3 (n - 1)
  have hlo : 3 ^ k ≤ n - 1 := Nat.pow_log_le_self 3 (by omega)
  have hhi : n - 1 < 3 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n - 1)
  rcases lt_or_ge n (2 * 3 ^ k + 1) with hlt | hge
  · refine ⟨k + 1, k, ?_⟩
    have ht := alphaBeta_table2_lower_interval (n := n) (k := k) (by omega) hlt
    push_cast; exact ht
  · refine ⟨k + 1, k + 1, ?_⟩
    have ht := alphaBeta_table2_upper_interval (n := n) (k := k) hge (by omega)
    push_cast; exact ht

private theorem squiralClosedForm_nine_combo {n d : ℕ} (hn : 2 ≤ n) (hd : d ≤ 7) (c1 c2 c3 : ℤ)
    (hex : ∃ a b : ℕ,
      (alphaExp (9 * n - d) = ((a + 1 : ℕ) : ℤ) ∧ betaExp (9 * n - d) = ((b + 1 : ℕ) : ℤ)) ∧
      (alphaExp (3 * n + 1) = (a : ℤ) ∧ betaExp (3 * n + 1) = (b : ℤ)) ∧
      (alphaExp (3 * n) = (a : ℤ) ∧ betaExp (3 * n) = (b : ℤ)) ∧
      (alphaExp (3 * n - 1) = (a : ℤ) ∧ betaExp (3 * n - 1) = (b : ℤ)))
    (hpoly : ∀ a b : ℕ, ∀ m : ℤ,
      squiralPoly (a + 1) (b + 1) (9 * m - (d : ℤ)) =
        c1 * squiralPoly a b (3 * m + 1) + c2 * squiralPoly a b (3 * m) +
          c3 * squiralPoly a b (3 * m - 1)) :
    squiralClosedForm (9 * n - d) =
      c1 * squiralClosedForm (3 * n + 1) + c2 * squiralClosedForm (3 * n) +
        c3 * squiralClosedForm (3 * n - 1) := by
  obtain ⟨a, b, h9, h3p, h3, h3m⟩ := hex
  rw [squiralClosedForm_eq_poly (by omega) h9.1 h9.2,
    squiralClosedForm_eq_poly (by omega) h3p.1 h3p.2,
    squiralClosedForm_eq_poly (by omega) h3.1 h3.2,
    squiralClosedForm_eq_poly (by omega) h3m.1 h3m.2,
    show ((9 * n - d : ℕ) : ℤ) = 9 * (n : ℤ) - (d : ℤ) by omega,
    show ((3 * n - 1 : ℕ) : ℤ) = 3 * (n : ℤ) - 1 by omega]
  exact hpoly a b (n : ℤ)

/-- Second equation of `eq:simprec`: `A_{9n-7} = 5 A_{3n+1} - 16 A_{3n} + 20 A_{3n-1}`
for $n \ge 2$. -/
theorem squiralClosedForm_nine_mul_sub_seven {n : ℕ} (hn : 2 ≤ n) :
    squiralClosedForm (9 * n - 7) =
      5 * squiralClosedForm (3 * n + 1) - 16 * squiralClosedForm (3 * n) +
        20 * squiralClosedForm (3 * n - 1) := by
  obtain ⟨a, b, h97, h94, h91, h3p, h3, h3m⟩ := table2_exponents_exist hn
  have h := squiralClosedForm_nine_combo hn le_rfl 5 (-16) 20 ⟨a, b, h97, h3p, h3, h3m⟩
    (fun a b m => by simp only [squiralPoly, pow_succ]; push_cast; ring)
  linarith

/-- Third equation of `eq:simprec`: `A_{9n-4} = - A_{3n+1} + 5 A_{3n} + 5 A_{3n-1}`
for $n \ge 2$. -/
theorem squiralClosedForm_nine_mul_sub_four {n : ℕ} (hn : 2 ≤ n) :
    squiralClosedForm (9 * n - 4) =
      -squiralClosedForm (3 * n + 1) + 5 * squiralClosedForm (3 * n) +
        5 * squiralClosedForm (3 * n - 1) := by
  obtain ⟨a, b, h97, h94, h91, h3p, h3, h3m⟩ := table2_exponents_exist hn
  have h := squiralClosedForm_nine_combo hn (by omega) (-1) 5 5 ⟨a, b, h94, h3p, h3, h3m⟩
    (fun a b m => by simp only [squiralPoly, pow_succ]; push_cast; ring)
  linarith

/-- Fourth equation of `eq:simprec`: `A_{9n-1} = 2 A_{3n+1} + 8 A_{3n} - A_{3n-1}`
for $n \ge 2$. -/
theorem squiralClosedForm_nine_mul_sub_one {n : ℕ} (hn : 2 ≤ n) :
    squiralClosedForm (9 * n - 1) =
      2 * squiralClosedForm (3 * n + 1) + 8 * squiralClosedForm (3 * n) -
        squiralClosedForm (3 * n - 1) := by
  obtain ⟨a, b, h97, h94, h91, h3p, h3, h3m⟩ := table2_exponents_exist hn
  have h := squiralClosedForm_nine_combo hn (by omega) 2 8 (-1) ⟨a, b, h91, h3p, h3, h3m⟩
    (fun a b m => by simp only [squiralPoly, pow_succ]; push_cast; ring)
  linarith

private theorem squiralClosedForm_three_mul_reduce {n a₁ b₁ a₀ b₀ a' b' : ℕ} (hn : 4 ≤ n)
    (h1 : alphaExp (3 * n) = (a₁ : ℤ)) (h2 : betaExp (3 * n) = (b₁ : ℤ))
    (h3 : alphaExp (3 * n - 1) = (a₁ : ℤ)) (h4 : betaExp (3 * n - 1) = (b₁ : ℤ))
    (h5 : alphaExp (n + 1) = (a₀ : ℤ)) (h6 : betaExp (n + 1) = (b₀ : ℤ))
    (h7 : alphaExp n = (a' : ℤ)) (h8 : betaExp n = (b' : ℤ))
    (hpoly : squiralPoly a₁ b₁ (3 * (n : ℤ)) =
      squiralPoly a₁ b₁ (3 * (n : ℤ) - 1) +
        3 * (squiralPoly a₀ b₀ ((n : ℤ) + 1) - squiralPoly a' b' (n : ℤ))) :
    squiralClosedForm (3 * n) =
      squiralClosedForm (3 * n - 1) + 3 * (squiralClosedForm (n + 1) - squiralClosedForm n) := by
  rw [squiralClosedForm_eq_poly (by omega) h1 h2,
    squiralClosedForm_eq_poly (by omega) h3 h4,
    squiralClosedForm_eq_poly (by omega) h5 h6,
    squiralClosedForm_eq_poly hn h7 h8,
    show ((3 * n - 1 : ℕ) : ℤ) = 3 * (n : ℤ) - 1 by omega]
  push_cast; exact hpoly

private theorem squiralPoly_three_mul_uniform (a b : ℕ) (m : ℤ) :
    squiralPoly (a + 1) (b + 1) (3 * m) =
      squiralPoly (a + 1) (b + 1) (3 * m - 1) +
        3 * (squiralPoly a b (m + 1) - squiralPoly a b m) := by
  simp only [squiralPoly, pow_succ]; push_cast; ring

/-- Fifth equation of `eq:simprec`: `A_{3n} = A_{3n-1} + 3 (A_{n+1} - A_n)` for $n \ge 2$. -/
theorem squiralClosedForm_three_mul {n : ℕ} (hn : 2 ≤ n) :
    squiralClosedForm (3 * n) =
      squiralClosedForm (3 * n - 1) + 3 * (squiralClosedForm (n + 1) - squiralClosedForm n) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have h2 := squiralClosedForm_initial_values.2.1
    have h3 := squiralClosedForm_initial_values.2.2.1
    have h5 := squiralClosedForm_initial_values.2.2.2.2.1
    have h6 := squiralClosedForm_initial_values.2.2.2.2.2.1
    norm_num at *; linarith
  rcases eq_or_lt_of_le (show 3 ≤ n by omega) with rfl | hn4
  · have h3 := squiralClosedForm_initial_values.2.2.1
    have h4 := squiralClosedForm_initial_values.2.2.2.1
    have h8 := squiralClosedForm_initial_values.2.2.2.2.2.2.2
    have h9 := squiralClosedForm_nine
    norm_num at *; linarith
  set k := Nat.log 3 (n - 1)
  have hk : 1 ≤ k := by change Nat.log 3 3 ≤ Nat.log 3 (n - 1); exact Nat.log_mono_right (by omega)
  have hlo : 3 ^ k ≤ n - 1 := Nat.pow_log_le_self 3 (by omega)
  have hhi : n - 1 < 3 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n - 1)
  obtain ⟨a, ha_eq⟩ := Nat.exists_eq_add_of_le' hk
  rcases eq_or_lt_of_le (show 3 ^ k + 1 ≤ n by omega) with hn_eq | hgt1
  · have ht := alphaBeta_table3_three_pow_add_one hk
    rw [← hn_eq, ha_eq] at hn4 ⊢
    rw [ha_eq] at ht; push_cast at ht
    refine squiralClosedForm_three_mul_reduce hn4 ht.1.1 ht.1.2
      (by push_cast; exact ht.2.1.1) (by push_cast; exact ht.2.1.2)
      ht.2.2.1.1 (by linarith [ht.2.2.1.2])
      (by linarith [ht.2.2.2.1]) (by linarith [ht.2.2.2.2]) ?_
    have h9 : (9 : ℤ) ^ a = ((3 : ℤ) ^ a) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    simp only [squiralPoly, pow_succ, h9]; push_cast; ring
  rcases lt_or_ge n (2 * 3 ^ k + 1) with hlt2 | hge2
  · have ht := alphaBeta_table3_lower_open hk (by omega) hlt2
    rw [ha_eq] at ht; push_cast at ht
    refine squiralClosedForm_three_mul_reduce hn4 ht.1.1 ht.1.2
      (by push_cast; exact ht.2.1.1) (by push_cast; exact ht.2.1.2)
      ht.2.2.1.1 (by linarith [ht.2.2.1.2])
      ht.2.2.2.1 (by linarith [ht.2.2.2.2]) ?_
    exact squiralPoly_three_mul_uniform (a + 1) a (n : ℤ)
  rcases eq_or_lt_of_le hge2 with hn_eq | hgt2
  · have ht := alphaBeta_table3_two_mul_three_pow_add_one hk
    rw [← hn_eq, ha_eq] at hn4 ⊢
    rw [ha_eq] at ht; push_cast at ht
    refine squiralClosedForm_three_mul_reduce hn4 ht.1.1 ht.1.2
      (by push_cast; exact ht.2.1.1) (by push_cast; exact ht.2.1.2)
      ht.2.2.1.1 ht.2.2.1.2
      ht.2.2.2.1 (by linarith [ht.2.2.2.2]) ?_
    have h9 : (9 : ℤ) ^ a = ((3 : ℤ) ^ a) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    simp only [squiralPoly, pow_succ, h9]; push_cast; ring
  · have ht := alphaBeta_table3_upper_open hk hgt2 (by omega)
    refine squiralClosedForm_three_mul_reduce hn4 ht.1.1 ht.1.2
      (by push_cast; exact ht.2.1.1) (by push_cast; exact ht.2.1.2)
      ht.2.2.1.1 ht.2.2.1.2 ht.2.2.2.1 ht.2.2.2.2 ?_
    exact squiralPoly_three_mul_uniform k k (n : ℤ)

/-- Combined verification that `squiralClosedForm` satisfies all five simplified recurrence
equations of `eq:simprec` for $n \ge 2$. -/
theorem squiralClosedForm_simprec {n : ℕ} (hn : 2 ≤ n) :
    squiralClosedForm (3 * n - 2) = 9 * squiralClosedForm n ∧
      squiralClosedForm (9 * n - 7) =
        5 * squiralClosedForm (3 * n + 1) - 16 * squiralClosedForm (3 * n) +
          20 * squiralClosedForm (3 * n - 1) ∧
      squiralClosedForm (9 * n - 4) =
        -squiralClosedForm (3 * n + 1) + 5 * squiralClosedForm (3 * n) +
          5 * squiralClosedForm (3 * n - 1) ∧
      squiralClosedForm (9 * n - 1) =
        2 * squiralClosedForm (3 * n + 1) + 8 * squiralClosedForm (3 * n) -
          squiralClosedForm (3 * n - 1) ∧
      squiralClosedForm (3 * n) =
        squiralClosedForm (3 * n - 1) + 3 * (squiralClosedForm (n + 1) - squiralClosedForm n) :=
  ⟨squiralClosedForm_three_mul_sub_two hn, squiralClosedForm_nine_mul_sub_seven hn,
    squiralClosedForm_nine_mul_sub_four hn, squiralClosedForm_nine_mul_sub_one hn,
    squiralClosedForm_three_mul hn⟩

/-! ### IEEE-754 floating-point pitfall remark at $n = 245$ -/

/-- Exact logarithm identity $\log_3(243) = \frac{\ln 243}{\ln 3} = 5$
(`squiral.tex:1402–1406`). -/
theorem real_logb_three_243 : Real.logb 3 243 = 5 := by
  have h243 : (243 : ℝ) = (3 : ℝ) ^ (5 : ℕ) := by norm_num
  rw [h243, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- Exact value $\alpha(245) = \alpha(243 + 2) = 5$ (`squiral.tex:1406`), contrasted with the
IEEE-754 double-precision approximation $\ln 243 / \ln 3 \approx 4.999999999999999$. -/
theorem alphaExp_245 : alphaExp 245 = 5 := by
  rw [alphaExp_def, show ((245 : ℕ) : ℝ) - 2 = 243 by norm_num, real_logb_three_243]
  norm_num

end Papers.arxiv_2409_09847
