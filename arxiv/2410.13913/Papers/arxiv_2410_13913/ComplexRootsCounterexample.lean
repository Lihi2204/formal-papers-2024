/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuqi Hu, Changyu Ren, Ziyi Wang,
   "Newton-Maclaurin type inequalities for linear combinations of elementary symmetric
   functions", arXiv:2410.13913, https://arxiv.org/abs/2410.13913, DOI:
   https://doi.org/10.1017/prm.2025.26. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13913.Operators

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex-Root Counterexamples to Newton-Maclaurin Inequalities for `quadSymmMean`

This module formalizes the Section 2 counterexample analysis from Shuqi Hu, Changyu Ren, and
Ziyi Wang, *Newton-Maclaurin type inequalities for linear combinations of elementary symmetric
functions* (`arXiv:2410.13913`), showing that when $t^2 + a t + b$ has non-real complex conjugate
roots $-c \pm i d$ ($d \neq 0$, i.e., $a^2 < 4 b$), the Newton-type inequality
$[S_3'(x)]^2 \ge S_2'(x) S_4'(x)$ fails in $\mathbb{R}^n$ for every $n \ge 4$.

## Main declarations

* **Complex-root parameterization and two-top-coordinate family**:
  `Papers.arxiv_2410_13913.quadSymmMean_complex_roots_eq`,
  `Papers.arxiv_2410_13913.twoTopWitness`,
  `Papers.arxiv_2410_13913.twoTopWitness_def`,
  `Papers.arxiv_2410_13913.twoTopWitness_apply`,
  `Papers.arxiv_2410_13913.elemSymmMean_one_twoTopWitness`,
  `Papers.arxiv_2410_13913.elemSymmMean_two_twoTopWitness`,
  `Papers.arxiv_2410_13913.elemSymmMean_three_twoTopWitness`,
  `Papers.arxiv_2410_13913.elemSymmMean_four_twoTopWitness`,
  `Papers.arxiv_2410_13913.elemSymmMean_five_twoTopWitness`,
  `Papers.arxiv_2410_13913.elemSymmMean_six_twoTopWitness`,
  `Papers.arxiv_2410_13913.elemSymmMean_one_twoTopWitness_three`,
  `Papers.arxiv_2410_13913.elemSymmMean_two_twoTopWitness_three`,
  `Papers.arxiv_2410_13913.elemSymmMean_three_twoTopWitness_three`,
  `Papers.arxiv_2410_13913.elemSymmMean_four_twoTopWitness_three`.
* **Case 1 ($|c| \ge |d|$) and Case 2 ($|c| < |d|$) counterexamples for $k = 3$**:
  `Papers.arxiv_2410_13913.quadSymmMean_complex_counterexample_case1_formula`,
  `Papers.arxiv_2410_13913.quadSymmMean_complex_counterexample_case1`,
  `Papers.arxiv_2410_13913.quadSymmMean_complex_counterexample_case2_formula`,
  `Papers.arxiv_2410_13913.quadSymmMean_complex_counterexample_case2_of_mul_nonneg`,
  `Papers.arxiv_2410_13913.quadSymmMean_complex_counterexample_case2_neg_prod_counterexample`,
  `Papers.arxiv_2410_13913.exists_quadSymmMean_complex_counterexample`.
* **Higher-degree counterexamples for $k = 4$ ($n \ge 5$) and $k = 5$ ($6 \le n \le 9$)**:
  `Papers.arxiv_2410_13913.quadSymmMean_complex_counterexample_k4`,
  `Papers.arxiv_2410_13913.quadSymmMean_complex_counterexample_k5`.

## Source correspondence

Read against `main.tex` (`arXiv:2410.13913`):

* Section 2 (`lines 601–616`): complex-root parameterization $p = 2 c$, $q = c^2 + d^2$
  (`Papers.arxiv_2410_13913.quadSymmMean_complex_roots_eq`).
* Section 2 (`lines 625–647`): Case 1 ($|c| \ge |d|$) evaluation on
  `((n - 3) c, (n - 3) c, -c, ..., -c)`
  (`Papers.arxiv_2410_13913.quadSymmMean_complex_counterexample_case1_formula`,
  `Papers.arxiv_2410_13913.quadSymmMean_complex_counterexample_case1`).
* Section 2 (`lines 651–674`): Case 2 ($|c| < |d|$) evaluation on
  `((n - 3) d, (n - 3) d, -d, ..., -d)`
  (`Papers.arxiv_2410_13913.quadSymmMean_complex_counterexample_case2_formula`,
  `Papers.arxiv_2410_13913.quadSymmMean_complex_counterexample_case2_of_mul_nonneg`,
  `Papers.arxiv_2410_13913.exists_quadSymmMean_complex_counterexample`).
* Section 2 (`\label{e2.8}`, `lines 678–691`): remark on
  `((n - k) c, (n - k) c, -c, ..., -c)` for $k = 4$ ($n \ge 5$) and $k = 5$ ($6 \le n \le 9$)
  (`Papers.arxiv_2410_13913.quadSymmMean_complex_counterexample_k4`,
  `Papers.arxiv_2410_13913.quadSymmMean_complex_counterexample_k5`).

## Formalization Notes

* In Section 2 (`lines 651–674`), Case 2 chooses $z_0 = ((n - 3) d, (n - 3) d, -d, \dots, -d)$
  under $|c| < |d|$ and bounds
  $(n - 1) c^4 + 2 (n - 4) c^2 d^2 - 4 (n - 4) c d^3 - 4 d^4 \le
   (n - 1) c^4 - 2 (n - 4) c d^3 - 4 d^4 < 0$.
  Both steps require $c d \ge 0$; for $n = 5$, $c = -99/100$, $d = 1$ (where $|c| < |d|$ but
  $c d < 0$), $[S_3'(z_0)]^2 > S_2'(z_0) S_4'(z_0)$
  (`Papers.arxiv_2410_13913.quadSymmMean_complex_counterexample_case2_neg_prod_counterexample`).
  Replacing $d$ by $-d$ when $c d < 0$ restores $c (-d) > 0$ with the same quadratic
  coefficients $(2 c, c^2 + d^2)$
  (`Papers.arxiv_2410_13913.exists_quadSymmMean_complex_counterexample`).
-/

public section

namespace Papers.arxiv_2410_13913

/-! ### 1. Complex-root parameterization and two-top-coordinate witness family -/

/-- Expansion of `quadSymmMean (2 * c) (c ^ 2 + d ^ 2) k x` when $t^2 + a t + b$ has complex
conjugate roots $-c \pm i d$. -/
theorem quadSymmMean_complex_roots_eq (c d : ℝ) (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    quadSymmMean (2 * c) (c ^ 2 + d ^ 2) k x =
      if k = 0 then 1
      else if k = 1 then elemSymmMean 1 x + 2 * c
      else elemSymmMean k x + 2 * c * elemSymmMean (k - 1) x +
        (c ^ 2 + d ^ 2) * elemSymmMean (k - 2) x :=
  quadSymmMean_def (2 * c) (c ^ 2 + d ^ 2) k x

/-- Two-top-coordinate test vector `((n - k) * w, (n - k) * w, -w, ..., -w)` in `Fin n → ℝ`. -/
def twoTopWitness (n k : ℕ) (w : ℝ) : Fin n → ℝ :=
  fun i ↦ if i.val < 2 then ((n : ℝ) - (k : ℝ)) * w else -w

theorem twoTopWitness_def (n k : ℕ) (w : ℝ) :
    twoTopWitness n k w = fun i ↦ if i.val < 2 then ((n : ℝ) - (k : ℝ)) * w else -w := by
  unfold twoTopWitness; rfl

@[simp]
theorem twoTopWitness_apply (n k : ℕ) (w : ℝ) (i : Fin n) :
    twoTopWitness n k w i = if i.val < 2 then ((n : ℝ) - (k : ℝ)) * w else -w := by
  rw [twoTopWitness_def]

private lemma cast_choose_one (m : ℕ) : (Nat.choose m 1 : ℝ) = (m : ℝ) := by
  simp

private lemma cast_choose_two (m : ℕ) :
    (Nat.choose m 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, cast_choose_one, ih, Nat.cast_succ]
    ring

private lemma cast_choose_three (m : ℕ) :
    (Nat.choose m 3 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, cast_choose_two, ih, Nat.cast_succ]
    ring

private lemma cast_choose_four (m : ℕ) :
    (Nat.choose m 4 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) / 24 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, cast_choose_three, ih, Nat.cast_succ]
    ring

private lemma cast_choose_five (m : ℕ) :
    (Nat.choose m 5 : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * ((m : ℝ) - 4) / 120 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, cast_choose_four, ih, Nat.cast_succ]
    ring

private lemma cast_choose_six (m : ℕ) :
    (Nat.choose m 6 : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * ((m : ℝ) - 4) *
        ((m : ℝ) - 5) / 720 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, cast_choose_five, ih, Nat.cast_succ]
    ring

private lemma elemSymm_twoTopWitness_of_two_le {j n : ℕ} (hj : 2 ≤ j) (hn : 2 ≤ n)
    (k : ℕ) (w : ℝ) :
    elemSymm j (twoTopWitness n k w) =
      ((Nat.choose (n - 2) j : ℝ) * (-1) ^ j +
        2 * ((n : ℝ) - (k : ℝ)) * (Nat.choose (n - 2) (j - 1) : ℝ) * (-1) ^ (j - 1) +
        ((n : ℝ) - (k : ℝ)) ^ 2 * (Nat.choose (n - 2) (j - 2) : ℝ) * (-1) ^ (j - 2)) *
        w ^ j := by
  set m : ℕ := n - 2
  have hm : m + 2 = n := by omega
  let e : Fin (m + 2) ≃ Fin n := finCongr hm
  let y : Fin (m + 2) → ℝ := twoTopWitness n k w ∘ e
  have hy0 : y 0 = ((n : ℝ) - (k : ℝ)) * w := by
    simp [y, e]
  have hy1 : y 1 = ((n : ℝ) - (k : ℝ)) * w := by
    simp [y, e]
  have hytail : (fun i : Fin m ↦ y i.succ.succ) = fun _ : Fin m ↦ -w := by
    ext i
    simp [y, e]
  rw [← elemSymm_comp_equiv j (twoTopWitness n k w) e]
  change elemSymm j y = _
  rw [elemSymm_pair_tail hj y, hytail, hy0, hy1,
    elemSymm_const j (-w), elemSymm_const (j - 1) (-w), elemSymm_const (j - 2) (-w)]
  have hp0 : (-w) ^ j = (-1) ^ j * w ^ j := by
    rw [show -w = (-1 : ℝ) * w by ring, mul_pow]
  have hp1 : (-w) ^ (j - 1) = (-1) ^ (j - 1) * w ^ (j - 1) := by
    rw [show -w = (-1 : ℝ) * w by ring, mul_pow]
  have hp2 : (-w) ^ (j - 2) = (-1) ^ (j - 2) * w ^ (j - 2) := by
    rw [show -w = (-1 : ℝ) * w by ring, mul_pow]
  have hw1 : w * w ^ (j - 1) = w ^ j := by
    conv_rhs => rw [show j = (j - 1) + 1 by omega]
    ring
  have hw2 : w ^ 2 * w ^ (j - 2) = w ^ j := by
    conv_rhs => rw [show j = (j - 2) + 2 by omega]
    ring
  rw [hp0, hp1, hp2]
  calc
    (Nat.choose m j : ℝ) * ((-1) ^ j * w ^ j) +
      (((n : ℝ) - (k : ℝ)) * w + ((n : ℝ) - (k : ℝ)) * w) *
        ((Nat.choose m (j - 1) : ℝ) * ((-1) ^ (j - 1) * w ^ (j - 1))) +
      ((n : ℝ) - (k : ℝ)) * w * (((n : ℝ) - (k : ℝ)) * w) *
        ((Nat.choose m (j - 2) : ℝ) * ((-1) ^ (j - 2) * w ^ (j - 2)))
      = (Nat.choose m j : ℝ) * (-1) ^ j * w ^ j +
          2 * ((n : ℝ) - (k : ℝ)) * (Nat.choose m (j - 1) : ℝ) * (-1) ^ (j - 1) *
            (w * w ^ (j - 1)) +
          ((n : ℝ) - (k : ℝ)) ^ 2 * (Nat.choose m (j - 2) : ℝ) * (-1) ^ (j - 2) *
            (w ^ 2 * w ^ (j - 2)) := by ring
    _ = ((Nat.choose m j : ℝ) * (-1) ^ j +
          2 * ((n : ℝ) - (k : ℝ)) * (Nat.choose m (j - 1) : ℝ) * (-1) ^ (j - 1) +
          ((n : ℝ) - (k : ℝ)) ^ 2 * (Nat.choose m (j - 2) : ℝ) * (-1) ^ (j - 2)) *
          w ^ j := by
        rw [hw1, hw2]
        ring

/-- Evaluation of `elemSymmMean 1 (twoTopWitness n k w)` for `2 ≤ n`. -/
theorem elemSymmMean_one_twoTopWitness {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (w : ℝ) :
    elemSymmMean 1 (twoTopWitness n k w) = ((n : ℝ) - 2 * (k : ℝ) + 2) * w / (n : ℝ) := by
  set m : ℕ := n - 2
  have hm : m + 2 = n := by omega
  let e : Fin (m + 2) ≃ Fin n := finCongr hm
  let y : Fin (m + 2) → ℝ := twoTopWitness n k w ∘ e
  have hy0 : y 0 = ((n : ℝ) - (k : ℝ)) * w := by simp [y, e]
  have hy1 : y 1 = ((n : ℝ) - (k : ℝ)) * w := by simp [y, e]
  have hytail : (fun i : Fin m ↦ y i.succ.succ) = fun _ : Fin m ↦ -w := by
    ext i
    simp [y, e]
  have hm_cast : (m : ℝ) = (n : ℝ) - 2 := by
    have : (m : ℝ) + 2 = (n : ℝ) := by exact_mod_cast hm
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [elemSymmMean_def, Nat.choose_one_right, div_eq_iff hn_ne,
    ← elemSymm_comp_equiv 1 (twoTopWitness n k w) e]
  change elemSymm 1 y = _
  rw [elemSymm_one_pair_tail y, hytail, elemSymm_const, hy0, hy1, cast_choose_one, pow_one,
    hm_cast]
  field_simp
  ring

/-- Evaluation of `elemSymmMean 2 (twoTopWitness n k w)` for `2 ≤ n`. -/
theorem elemSymmMean_two_twoTopWitness {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (w : ℝ) :
    elemSymmMean 2 (twoTopWitness n k w) =
      (-(n : ℝ) ^ 2 + 3 * (n : ℝ) + 2 * (k : ℝ) ^ 2 - 8 * (k : ℝ) + 6) * w ^ 2 /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hch_pos : (0 : ℝ) < Nat.choose n 2 := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hn_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [elemSymmMean_def, div_eq_iff hch_pos.ne', elemSymm_twoTopWitness_of_two_le le_rfl hn k w]
  norm_num [cast_choose_one, cast_choose_two, hn_cast]
  field_simp
  ring

/-- Evaluation of `elemSymmMean 3 (twoTopWitness n k w)` for `3 ≤ n`. -/
theorem elemSymmMean_three_twoTopWitness {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (w : ℝ) :
    elemSymmMean 3 (twoTopWitness n k w) =
      (-(n : ℝ) ^ 2 + (6 * (k : ℝ) - 11) * (n : ℝ) - 6 * (k : ℝ) ^ 2 + 18 * (k : ℝ) - 12) *
        w ^ 3 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hch_pos : (0 : ℝ) < Nat.choose n 3 := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hn2 : 2 ≤ n := by omega
  have hn_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub hn2
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [elemSymmMean_def, div_eq_iff hch_pos.ne',
    elemSymm_twoTopWitness_of_two_le (by omega : 2 ≤ 3) hn2 k w]
  norm_num [cast_choose_one, cast_choose_two, cast_choose_three, hn_cast]
  field_simp
  ring

/-- Evaluation of `elemSymmMean 4 (twoTopWitness n k w)` for `4 ≤ n`. -/
theorem elemSymmMean_four_twoTopWitness {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (w : ℝ) :
    elemSymmMean 4 (twoTopWitness n k w) =
      (5 * (n : ℝ) ^ 2 + (23 - 16 * (k : ℝ)) * (n : ℝ) + 12 * (k : ℝ) ^ 2 - 32 * (k : ℝ) + 20) *
        w ^ 4 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hch_pos : (0 : ℝ) < Nat.choose n 4 := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hn2 : 2 ≤ n := by omega
  have hn_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub hn2
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [elemSymmMean_def, div_eq_iff hch_pos.ne',
    elemSymm_twoTopWitness_of_two_le (by omega : 2 ≤ 4) hn2 k w]
  norm_num [cast_choose_two, cast_choose_three, cast_choose_four, hn_cast]
  field_simp
  ring

/-- Evaluation of `elemSymmMean 5 (twoTopWitness n k w)` for `5 ≤ n`. -/
theorem elemSymmMean_five_twoTopWitness {n : ℕ} (hn : 5 ≤ n) (k : ℕ) (w : ℝ) :
    elemSymmMean 5 (twoTopWitness n k w) =
      (-11 * (n : ℝ) ^ 2 + (30 * (k : ℝ) - 39) * (n : ℝ) - 20 * (k : ℝ) ^ 2 + 50 * (k : ℝ) - 30) *
        w ^ 5 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hch_pos : (0 : ℝ) < Nat.choose n 5 := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hn2 : 2 ≤ n := by omega
  have hn_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub hn2
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [elemSymmMean_def, div_eq_iff hch_pos.ne',
    elemSymm_twoTopWitness_of_two_le (by omega : 2 ≤ 5) hn2 k w]
  norm_num [cast_choose_three, cast_choose_four, cast_choose_five, hn_cast]
  field_simp
  ring

/-- Evaluation of `elemSymmMean 6 (twoTopWitness n k w)` for `6 ≤ n`. -/
theorem elemSymmMean_six_twoTopWitness {n : ℕ} (hn : 6 ≤ n) (k : ℕ) (w : ℝ) :
    elemSymmMean 6 (twoTopWitness n k w) =
      (19 * (n : ℝ) ^ 2 + (59 - 48 * (k : ℝ)) * (n : ℝ) + 30 * (k : ℝ) ^ 2 - 72 * (k : ℝ) + 42) *
        w ^ 6 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hch_pos : (0 : ℝ) < Nat.choose n 6 := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hn2 : 2 ≤ n := by omega
  have hn_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub hn2
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [elemSymmMean_def, div_eq_iff hch_pos.ne',
    elemSymm_twoTopWitness_of_two_le (by omega : 2 ≤ 6) hn2 k w]
  norm_num [cast_choose_four, cast_choose_five, cast_choose_six, hn_cast]
  field_simp
  ring

/-- Evaluation of `elemSymmMean 1 (twoTopWitness n 3 w)` for `4 ≤ n`. -/
theorem elemSymmMean_one_twoTopWitness_three {n : ℕ} (hn : 4 ≤ n) (w : ℝ) :
    elemSymmMean 1 (twoTopWitness n 3 w) = ((n : ℝ) - 4) * w / (n : ℝ) := by
  rw [elemSymmMean_one_twoTopWitness (by omega : 2 ≤ n) 3 w]
  norm_num
  ring

/-- Evaluation of `elemSymmMean 2 (twoTopWitness n 3 w)` for `4 ≤ n`. -/
theorem elemSymmMean_two_twoTopWitness_three {n : ℕ} (hn : 4 ≤ n) (w : ℝ) :
    elemSymmMean 2 (twoTopWitness n 3 w) = -((n : ℝ) - 3) * w ^ 2 / ((n : ℝ) - 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [elemSymmMean_two_twoTopWitness (by omega : 2 ≤ n) 3 w]
  norm_num
  field_simp
  ring

/-- Evaluation of `elemSymmMean 3 (twoTopWitness n 3 w)` for `4 ≤ n`. -/
theorem elemSymmMean_three_twoTopWitness_three {n : ℕ} (hn : 4 ≤ n) (w : ℝ) :
    elemSymmMean 3 (twoTopWitness n 3 w) =
      -((n : ℝ) - 3) * ((n : ℝ) - 4) * w ^ 3 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [elemSymmMean_three_twoTopWitness (by omega : 3 ≤ n) 3 w]
  norm_num
  ring

/-- Evaluation of `elemSymmMean 4 (twoTopWitness n 3 w)` for `4 ≤ n`. -/
theorem elemSymmMean_four_twoTopWitness_three {n : ℕ} (hn : 4 ≤ n) (w : ℝ) :
    elemSymmMean 4 (twoTopWitness n 3 w) =
      (5 * (n : ℝ) ^ 2 - 25 * (n : ℝ) + 32) * w ^ 4 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [elemSymmMean_four_twoTopWitness hn 3 w]
  norm_num
  ring

/-! ### 2. Case 1 (`|d| ≤ |c|`) and Case 2 (`|c| < |d|`) counterexamples for `k = 3` -/

private lemma quadSymmMean_twoTopWitness_three_vals {n : ℕ} (hn : 4 ≤ n) (c d w : ℝ) :
    quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 2 (twoTopWitness n 3 w) =
      (-((n : ℝ) - 3) * w ^ 2 / ((n : ℝ) - 1)) +
        2 * c * (((n : ℝ) - 4) * w / (n : ℝ)) + (c ^ 2 + d ^ 2) ∧
    quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 3 (twoTopWitness n 3 w) =
      (-((n : ℝ) - 3) * ((n : ℝ) - 4) * w ^ 3 / ((n : ℝ) * ((n : ℝ) - 1))) +
        2 * c * (-((n : ℝ) - 3) * w ^ 2 / ((n : ℝ) - 1)) +
        (c ^ 2 + d ^ 2) * (((n : ℝ) - 4) * w / (n : ℝ)) ∧
    quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 4 (twoTopWitness n 3 w) =
      ((5 * (n : ℝ) ^ 2 - 25 * (n : ℝ) + 32) * w ^ 4 / ((n : ℝ) * ((n : ℝ) - 1))) +
        2 * c * (-((n : ℝ) - 3) * ((n : ℝ) - 4) * w ^ 3 / ((n : ℝ) * ((n : ℝ) - 1))) +
        (c ^ 2 + d ^ 2) * (-((n : ℝ) - 3) * w ^ 2 / ((n : ℝ) - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [quadSymmMean_of_two_le (2 * c) (c ^ 2 + d ^ 2) (by omega : 2 ≤ 2),
      elemSymmMean_two_twoTopWitness_three hn w, elemSymmMean_one_twoTopWitness_three hn w,
      elemSymmMean_zero, mul_one]
  · rw [quadSymmMean_of_two_le (2 * c) (c ^ 2 + d ^ 2) (by omega : 2 ≤ 3),
      elemSymmMean_three_twoTopWitness_three hn w, elemSymmMean_two_twoTopWitness_three hn w,
      elemSymmMean_one_twoTopWitness_three hn w]
  · rw [quadSymmMean_of_two_le (2 * c) (c ^ 2 + d ^ 2) (by omega : 2 ≤ 4),
      elemSymmMean_four_twoTopWitness_three hn w, elemSymmMean_three_twoTopWitness_three hn w,
      elemSymmMean_two_twoTopWitness_three hn w]

/-- Closed-form algebraic identity for $[S_3'(z_0)]^2 - S_2'(z_0) S_4'(z_0)$ on the Case 1
witness $z_0 = ((n - 3) c, (n - 3) c, -c, \dots, -c)$ when `4 ≤ n`. -/
theorem quadSymmMean_complex_counterexample_case1_formula {n : ℕ} (hn : 4 ≤ n) (c d : ℝ) :
    quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 3 (twoTopWitness n 3 c) ^ 2 -
      quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 2 (twoTopWitness n 3 c) *
        quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 4 (twoTopWitness n 3 c) =
      2 * ((n : ℝ) - 2) ^ 3 * c ^ 2 * d ^ 2 *
        (-2 * ((n : ℝ) - 2) * c ^ 2 + ((n : ℝ) - 1) * d ^ 2) /
        ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) := by
  obtain ⟨h2, h3, h4⟩ := quadSymmMean_twoTopWitness_three_vals hn c d c
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [h2, h3, h4]
  field_simp
  ring

/-- Case 1 (`|d| ≤ |c|`, `d ≠ 0`, `4 ≤ n`): the quadratic combination $S_k'(x)$ with complex roots
$-c \pm i d$ violates $[S_3'(z_0)]^2 \ge S_2'(z_0) S_4'(z_0)$ at
`z₀ = twoTopWitness n 3 c`. -/
theorem quadSymmMean_complex_counterexample_case1 {n : ℕ} (hn : 4 ≤ n) {c d : ℝ}
    (hd : d ≠ 0) (hcd : |d| ≤ |c|) :
    quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 3 (twoTopWitness n 3 c) ^ 2 <
      quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 2 (twoTopWitness n 3 c) *
        quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 4 (twoTopWitness n 3 c) := by
  rw [← sub_neg, quadSymmMean_complex_counterexample_case1_formula hn c d]
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : 0 < (n : ℝ) - 2 := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
  have hsq : d ^ 2 ≤ c ^ 2 := sq_le_sq.mpr hcd
  have hc2 : 0 < c ^ 2 := lt_of_lt_of_le hd2 hsq
  have hnum_pos : 0 < 2 * ((n : ℝ) - 2) ^ 3 * c ^ 2 * d ^ 2 := by positivity
  have hlin_neg : -2 * ((n : ℝ) - 2) * c ^ 2 + ((n : ℝ) - 1) * d ^ 2 < 0 := by nlinarith
  have hden_pos : 0 < (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hnum_pos hlin_neg) hden_pos

/-- Closed-form algebraic identity for $[S_3'(z_0)]^2 - S_2'(z_0) S_4'(z_0)$ on the Case 2
witness $z_0 = ((n - 3) d, (n - 3) d, -d, \dots, -d)$ when `4 ≤ n`. -/
theorem quadSymmMean_complex_counterexample_case2_formula {n : ℕ} (hn : 4 ≤ n) (c d : ℝ) :
    quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 3 (twoTopWitness n 3 d) ^ 2 -
      quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 2 (twoTopWitness n 3 d) *
        quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 4 (twoTopWitness n 3 d) =
      2 * ((n : ℝ) - 2) ^ 3 * d ^ 2 *
        (((n : ℝ) - 1) * c ^ 4 + 2 * ((n : ℝ) - 4) * c ^ 2 * d ^ 2 -
          4 * ((n : ℝ) - 4) * c * d ^ 3 - 4 * d ^ 4) /
        ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) := by
  obtain ⟨h2, h3, h4⟩ := quadSymmMean_twoTopWitness_three_vals hn c d d
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [h2, h3, h4]
  field_simp
  ring

/-- Case 2 (`|c| < |d|`, `0 ≤ c * d`, `4 ≤ n`): when $c$ and $d$ have matching signs (`0 ≤ c * d`),
the witness `z₀ = twoTopWitness n 3 d` satisfies $[S_3'(z_0)]^2 < S_2'(z_0) S_4'(z_0)$. -/
theorem quadSymmMean_complex_counterexample_case2_of_mul_nonneg {n : ℕ} (hn : 4 ≤ n) {c d : ℝ}
    (hd : d ≠ 0) (hcd : |c| < |d|) (hprod : 0 ≤ c * d) :
    quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 3 (twoTopWitness n 3 d) ^ 2 <
      quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 2 (twoTopWitness n 3 d) *
        quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 4 (twoTopWitness n 3 d) := by
  rw [← sub_neg, quadSymmMean_complex_counterexample_case2_formula hn c d]
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : 0 < (n : ℝ) - 2 := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
  have hsq : c ^ 2 < d ^ 2 := sq_lt_sq.mpr hcd
  have hcd_le : c * d ≤ d ^ 2 := by nlinarith [sq_nonneg (c * d - d ^ 2)]
  have hcd_sub : c * (c - d) ≤ 0 := by
    have hmul_nonpos : c * (c - d) * d ^ 2 ≤ 0 := by
      have : c * (c - d) * d ^ 2 = (c * d) * (c * d - d ^ 2) := by ring
      rw [this]
      nlinarith
    exact nonpos_of_mul_nonpos_left hmul_nonpos hd2
  have hsplit :
      ((n : ℝ) - 1) * c ^ 4 + 2 * ((n : ℝ) - 4) * c ^ 2 * d ^ 2 -
        4 * ((n : ℝ) - 4) * c * d ^ 3 - 4 * d ^ 4 =
      c * (c - d) *
          (((n : ℝ) - 1) * c ^ 2 + ((n : ℝ) - 1) * (c * d) + 3 * ((n : ℝ) - 3) * d ^ 2) -
        4 * (d ^ 2 - c * d) * d ^ 2 - ((n : ℝ) - 3) * (c * d) * d ^ 2 := by ring
  have hquad_nonneg :
      0 ≤ ((n : ℝ) - 1) * c ^ 2 + ((n : ℝ) - 1) * (c * d) + 3 * ((n : ℝ) - 3) * d ^ 2 := by
    nlinarith [sq_nonneg c]
  have hterm1 :
      c * (c - d) *
        (((n : ℝ) - 1) * c ^ 2 + ((n : ℝ) - 1) * (c * d) + 3 * ((n : ℝ) - 3) * d ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcd_sub hquad_nonneg
  have hnonneg1 : 0 ≤ (d ^ 2 - c * d) * d ^ 2 := by nlinarith
  have hnonneg2 : 0 ≤ (c * d) * d ^ 2 := by nlinarith
  have hle2 : (c * d) * d ^ 2 ≤ ((n : ℝ) - 3) * ((c * d) * d ^ 2) := by nlinarith
  have hd4 : 0 < d ^ 4 := by positivity
  have hterm2 :
      -4 * (d ^ 2 - c * d) * d ^ 2 - ((n : ℝ) - 3) * (c * d) * d ^ 2 ≤ -d ^ 4 := by
    have hsum : (d ^ 2 - c * d) * d ^ 2 + (c * d) * d ^ 2 = d ^ 4 := by ring
    linarith [show ((n : ℝ) - 3) * (c * d) * d ^ 2 = ((n : ℝ) - 3) * ((c * d) * d ^ 2) by ring]
  have hpoly_neg :
      ((n : ℝ) - 1) * c ^ 4 + 2 * ((n : ℝ) - 4) * c ^ 2 * d ^ 2 -
        4 * ((n : ℝ) - 4) * c * d ^ 3 - 4 * d ^ 4 < 0 := by linarith
  have hnum_pos : 0 < 2 * ((n : ℝ) - 2) ^ 3 * d ^ 2 := by positivity
  have hden_pos : 0 < (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hnum_pos hpoly_neg) hden_pos

/-- Counterexample showing that the Case 2 witness `twoTopWitness n 3 d` fails when `c * d < 0`:
for `n = 5`, `c = -99/100`, `d = 1`, we have `d ≠ 0` and `|c| < |d|`, yet
$S_2'(z_0) S_4'(z_0) < [S_3'(z_0)]^2$. -/
theorem quadSymmMean_complex_counterexample_case2_neg_prod_counterexample :
    let c : ℝ := -(99 / 100 : ℝ)
    let d : ℝ := 1
    let z₀ : Fin 5 → ℝ := twoTopWitness 5 3 d
    d ≠ 0 ∧ |c| < |d| ∧
      quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 2 z₀ *
        quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 4 z₀ <
        quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 3 z₀ ^ 2 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [← sub_pos, quadSymmMean_complex_counterexample_case2_formula (by omega : 4 ≤ 5)]
  norm_num

/-- Unconditional existence of a counterexample $z_0 \in \mathbb{R}^n$ (`4 ≤ n`) with
$[S_3'(z_0)]^2 < S_2'(z_0) S_4'(z_0)$ whenever $t^2 + a t + b$ has negative discriminant
$a^2 < 4 b$. -/
theorem exists_quadSymmMean_complex_counterexample {n : ℕ} (hn : 4 ≤ n) {a b : ℝ}
    (hab : a ^ 2 < 4 * b) :
    ∃ z₀ : Fin n → ℝ,
      quadSymmMean a b 3 z₀ ^ 2 < quadSymmMean a b 2 z₀ * quadSymmMean a b 4 z₀ := by
  let c : ℝ := a / 2
  let d : ℝ := Real.sqrt (b - a ^ 2 / 4)
  have hdisc : 0 < b - a ^ 2 / 4 := by linarith
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hd_sq : d ^ 2 = b - a ^ 2 / 4 := Real.sq_sqrt hdisc.le
  have ha : 2 * c = a := by
    dsimp only [c]
    ring
  have hb : c ^ 2 + d ^ 2 = b := by
    dsimp only [c]
    linarith
  by_cases hcd : |d| ≤ |c|
  · refine ⟨twoTopWitness n 3 c, ?_⟩
    rw [← ha, ← hb]
    exact quadSymmMean_complex_counterexample_case1 hn hd_ne hcd
  · push Not at hcd
    by_cases hc : 0 ≤ c
    · refine ⟨twoTopWitness n 3 d, ?_⟩
      rw [← ha, ← hb]
      exact quadSymmMean_complex_counterexample_case2_of_mul_nonneg hn hd_ne hcd
        (mul_nonneg hc hd_pos.le)
    · push Not at hc
      have hneg_d_ne : -d ≠ 0 := neg_ne_zero.mpr hd_ne
      have hcd' : |c| < |-d| := by simpa [abs_neg] using hcd
      have hprod' : 0 ≤ c * (-d) := by nlinarith
      have hb' : c ^ 2 + (-d) ^ 2 = b := by linarith
      refine ⟨twoTopWitness n 3 (-d), ?_⟩
      rw [← ha, ← hb']
      exact quadSymmMean_complex_counterexample_case2_of_mul_nonneg hn hneg_d_ne hcd' hprod'

/-! ### 3. Higher-degree counterexamples for `k = 4` (`5 ≤ n`) and `k = 5` (`6 ≤ n ≤ 9`) -/

private lemma quadSymmMean_complex_counterexample_k4_formula {n : ℕ} (hn : 5 ≤ n) (c d : ℝ) :
    quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 4 (twoTopWitness n 4 c) ^ 2 -
      quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 3 (twoTopWitness n 4 c) *
        quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 5 (twoTopWitness n 4 c) =
      2 * ((n : ℝ) - 3) ^ 2 * c ^ 4 * d ^ 2 *
        (-2 * ((n : ℝ) - 3) ^ 2 * c ^ 2 + ((n : ℝ) ^ 2 - 7 * (n : ℝ) + 14) * d ^ 2) /
        ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [quadSymmMean_of_two_le (2 * c) (c ^ 2 + d ^ 2) (by omega : 2 ≤ 4),
    quadSymmMean_of_two_le (2 * c) (c ^ 2 + d ^ 2) (by omega : 2 ≤ 3),
    quadSymmMean_of_two_le (2 * c) (c ^ 2 + d ^ 2) (by omega : 2 ≤ 5),
    elemSymmMean_one_twoTopWitness (by omega : 2 ≤ n) 4 c,
    elemSymmMean_two_twoTopWitness (by omega : 2 ≤ n) 4 c,
    elemSymmMean_three_twoTopWitness (by omega : 3 ≤ n) 4 c,
    elemSymmMean_four_twoTopWitness (by omega : 4 ≤ n) 4 c,
    elemSymmMean_five_twoTopWitness hn 4 c]
  norm_num
  field_simp
  ring

/-- Counterexample for $k = 4$ (`5 ≤ n`) when $|d| \le |c|$ and $d \neq 0$:
$[S_4'(z_0)]^2 < S_3'(z_0) S_5'(z_0)$ at `z₀ = twoTopWitness n 4 c`. -/
theorem quadSymmMean_complex_counterexample_k4 {n : ℕ} (hn : 5 ≤ n) {c d : ℝ}
    (hd : d ≠ 0) (hcd : |d| ≤ |c|) :
    quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 4 (twoTopWitness n 4 c) ^ 2 <
      quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 3 (twoTopWitness n 4 c) *
        quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 5 (twoTopWitness n 4 c) := by
  rw [← sub_neg, quadSymmMean_complex_counterexample_k4_formula hn c d]
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn3 : 0 < (n : ℝ) - 3 := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
  have hsq : d ^ 2 ≤ c ^ 2 := sq_le_sq.mpr hcd
  have hc2 : 0 < c ^ 2 := lt_of_lt_of_le hd2 hsq
  have hc4 : 0 < c ^ 4 := by nlinarith
  have hnum_pos : 0 < 2 * ((n : ℝ) - 3) ^ 2 * c ^ 4 * d ^ 2 := by positivity
  have hcoeff : ((n : ℝ) ^ 2 - 7 * (n : ℝ) + 14) < 2 * ((n : ℝ) - 3) ^ 2 := by nlinarith
  have hlin_neg :
      -2 * ((n : ℝ) - 3) ^ 2 * c ^ 2 + ((n : ℝ) ^ 2 - 7 * (n : ℝ) + 14) * d ^ 2 < 0 := by
    nlinarith
  have hden_pos : 0 < (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hnum_pos hlin_neg) hden_pos

private lemma quadSymmMean_complex_counterexample_k5_formula {n : ℕ} (hn : 6 ≤ n) (c d : ℝ) :
    quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 5 (twoTopWitness n 5 c) ^ 2 -
      quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 4 (twoTopWitness n 5 c) *
        quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 6 (twoTopWitness n 5 c) =
      c ^ 6 * d ^ 2 *
        (-4 * ((n : ℝ) - 4) ^ 4 * c ^ 2 +
          ((-(n : ℝ) ^ 2 + 19 * (n : ℝ) - 72) ^ 2 -
            (-(n : ℝ) ^ 2 + 3 * (n : ℝ) + 16) *
              (5 * (n : ℝ) ^ 2 - 57 * (n : ℝ) + 160)) * d ^ 2) /
        ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [quadSymmMean_of_two_le (2 * c) (c ^ 2 + d ^ 2) (by omega : 2 ≤ 5),
    quadSymmMean_of_two_le (2 * c) (c ^ 2 + d ^ 2) (by omega : 2 ≤ 4),
    quadSymmMean_of_two_le (2 * c) (c ^ 2 + d ^ 2) (by omega : 2 ≤ 6),
    elemSymmMean_two_twoTopWitness (by omega : 2 ≤ n) 5 c,
    elemSymmMean_three_twoTopWitness (by omega : 3 ≤ n) 5 c,
    elemSymmMean_four_twoTopWitness (by omega : 4 ≤ n) 5 c,
    elemSymmMean_five_twoTopWitness (by omega : 5 ≤ n) 5 c,
    elemSymmMean_six_twoTopWitness hn 5 c]
  norm_num
  field_simp
  ring

/-- Counterexample for $k = 5$ (`6 ≤ n ≤ 9`) when $|d| \le |c|$ and $d \neq 0$:
$[S_5'(z_0)]^2 < S_4'(z_0) S_6'(z_0)$ at `z₀ = twoTopWitness n 5 c`. -/
theorem quadSymmMean_complex_counterexample_k5 {n : ℕ} (hn6 : 6 ≤ n) (hn9 : n ≤ 9) {c d : ℝ}
    (hd : d ≠ 0) (hcd : |d| ≤ |c|) :
    quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 5 (twoTopWitness n 5 c) ^ 2 <
      quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 4 (twoTopWitness n 5 c) *
        quadSymmMean (2 * c) (c ^ 2 + d ^ 2) 6 (twoTopWitness n 5 c) := by
  rw [← sub_neg, quadSymmMean_complex_counterexample_k5_formula hn6 c d]
  have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
  have hsq : d ^ 2 ≤ c ^ 2 := sq_le_sq.mpr hcd
  have hc2 : 0 < c ^ 2 := lt_of_lt_of_le hd2 hsq
  have hc6 : 0 < c ^ 6 := by
    have : c ^ 6 = (c ^ 2) ^ 3 := by ring
    rw [this]
    positivity
  have hnum_pos : 0 < c ^ 6 * d ^ 2 := by positivity
  have hden_pos : 0 < (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by positivity
  have hlin_neg :
      -4 * ((n : ℝ) - 4) ^ 4 * c ^ 2 +
        ((-(n : ℝ) ^ 2 + 19 * (n : ℝ) - 72) ^ 2 -
          (-(n : ℝ) ^ 2 + 3 * (n : ℝ) + 16) *
            (5 * (n : ℝ) ^ 2 - 57 * (n : ℝ) + 160)) * d ^ 2 < 0 := by
    interval_cases n <;> norm_num <;> nlinarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hnum_pos hlin_neg) hden_pos

end Papers.arxiv_2410_13913

end
