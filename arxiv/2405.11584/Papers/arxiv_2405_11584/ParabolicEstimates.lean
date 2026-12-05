module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "On the treewidth of
   generalized q-Kneser graphs", arXiv:2405.11584 (v1), https://arxiv.org/abs/2405.11584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Parabolic Exponential Sum Estimates

Formalizes Lemma 3.3 (`\label{parabola}`) from Section 3 of Klaus Metsch, "On the treewidth of
generalized $q$-Kneser graphs" (`arXiv:2405.11584v1`), under standard Lean axioms:

For a monic downward-opening real quadratic $f(x) = -x^2 + b x + c$ and an integer $q \ge 2$,
sharp one-sided geometric-series bounds hold when $b/2 \le a$
(`tsum_pow_quad_lt_of_vertex_le`, `sum_Icc_pow_quad_lt_of_vertex_le`,
`tsum_pow_polynomial_lt_of_max_le`) or $a \le b/2$
(`tsum_pow_quad_lt_of_le_vertex`, `sum_Icc_pow_quad_lt_of_le_vertex`,
(`tsum_pow_polynomial_lt_of_le_max`), together with the bilateral integer bound when
$b \in \mathbb{Z}$ (`tsum_int_pow_quad_lt_of_two_mul_vertex_eq_int`,
`sum_Icc_pow_quad_lt_of_two_mul_vertex_eq_int`,
`tsum_int_pow_polynomial_lt_of_two_mul_max_eq_int`).

## Main declarations

* `Papers.«arxiv-2405.11584».summable_pow_quad_add_nat`,
  `Papers.«arxiv-2405.11584».tsum_pow_quad_lt_of_vertex_le`,
  `Papers.«arxiv-2405.11584».summable_pow_quad_sub_nat`,
  `Papers.«arxiv-2405.11584».tsum_pow_quad_lt_of_le_vertex`,
  `Papers.«arxiv-2405.11584».summable_int_pow_quad`,
  `Papers.«arxiv-2405.11584».tsum_int_pow_quad_lt_of_two_mul_vertex_eq_int`,
  `Papers.«arxiv-2405.11584».sum_Icc_pow_quad_lt_of_vertex_le`,
  `Papers.«arxiv-2405.11584».sum_Icc_pow_quad_lt_of_le_vertex`,
  `Papers.«arxiv-2405.11584».sum_Icc_pow_quad_lt_of_two_mul_vertex_eq_int`: summability and sharp
  upper bounds for infinite and finite-interval quadratic exponential sums.
* `Papers.«arxiv-2405.11584».tsum_pow_polynomial_lt_of_max_le`,
  `Papers.«arxiv-2405.11584».tsum_pow_polynomial_lt_of_le_max`,
  `Papers.«arxiv-2405.11584».tsum_int_pow_polynomial_lt_of_two_mul_max_eq_int`: polynomial
  corollaries for $f = -X^2 + b X + c \in \mathbb{R}[X]$.

## Source correspondence

* Section 3 (A lower bound for the treewidth):
  - Lemma 3.3 (`\label{parabola}`): `summable_pow_quad_add_nat`,
    `tsum_pow_quad_lt_of_vertex_le`, `summable_pow_quad_sub_nat`,
    `tsum_pow_quad_lt_of_le_vertex`, `summable_int_pow_quad`,
    `tsum_int_pow_quad_lt_of_two_mul_vertex_eq_int`, `sum_Icc_pow_quad_lt_of_vertex_le`,
    `sum_Icc_pow_quad_lt_of_le_vertex`, `sum_Icc_pow_quad_lt_of_two_mul_vertex_eq_int`,
    `tsum_pow_polynomial_lt_of_max_le`, `tsum_pow_polynomial_lt_of_le_max`,
    `tsum_int_pow_polynomial_lt_of_two_mul_max_eq_int`.
-/

public section

namespace Papers.arxiv_2405_11584

/-- Summability of the rightward quadratic exponential series
$\sum_{n=0}^{\infty} q^{-(a+n)^2 + b(a+n) + c}$ for any integer $q \ge 2$. -/
theorem summable_pow_quad_add_nat {q : ℕ} (hq : 2 ≤ q) (a : ℤ) (b c : ℝ) :
    Summable (fun n : ℕ ↦ (q : ℝ) ^ (-((a + n : ℤ) : ℝ) ^ 2 + b * (a + n : ℤ) + c)) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < q := zero_lt_one.trans hq1
  let M : ℝ := (b - 2 * (a : ℝ) + 1) ^ 2 / 4 - (a : ℝ) ^ 2 + b * (a : ℝ) + c
  have hgeom : Summable (fun n : ℕ ↦ (q : ℝ) ^ M * ((q : ℝ)⁻¹) ^ n) :=
    (summable_geometric_of_lt_one (inv_pos.mpr hqpos).le (inv_lt_one_of_one_lt₀ hq1)).mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg hqpos.le _) (fun n ↦ ?_) hgeom
  have hexp_le :
      -((a + n : ℤ) : ℝ) ^ 2 + b * (a + n : ℤ) + c ≤ M - (n : ℝ) := by
    have hdiff :
        (M - (n : ℝ)) - (-((a + n : ℤ) : ℝ) ^ 2 + b * (a + n : ℤ) + c) =
          ((n : ℝ) - (b - 2 * (a : ℝ) + 1) / 2) ^ 2 := by
      push_cast
      ring
    linarith [sq_nonneg ((n : ℝ) - (b - 2 * (a : ℝ) + 1) / 2)]
  calc (q : ℝ) ^ (-((a + n : ℤ) : ℝ) ^ 2 + b * (a + n : ℤ) + c)
      ≤ (q : ℝ) ^ (M - (n : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq1.le hexp_le
    _ = (q : ℝ) ^ M * ((q : ℝ)⁻¹) ^ n := by
        rw [sub_eq_add_neg, Real.rpow_add hqpos, Real.rpow_neg hqpos.le, Real.rpow_natCast, inv_pow]

private lemma summable_pow_neg_sq {q : ℕ} (hq : 2 ≤ q) :
    Summable (fun n : ℕ ↦ (q : ℝ) ^ (-((n : ℝ) ^ 2))) := by
  simpa using summable_pow_quad_add_nat hq 0 0 0

private lemma tsum_pow_neg_sq_lt {q : ℕ} (hq : 2 ≤ q) :
    ∑' n : ℕ, (q : ℝ) ^ (-((n : ℝ) ^ 2)) < 1 + 1 / (q : ℝ) + 1 / (q : ℝ) ^ 3 := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < q := zero_lt_one.trans hq1
  have hinv_pos : 0 < (q : ℝ)⁻¹ := inv_pos.mpr hqpos
  have hinv_lt : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  let g : ℕ → ℝ
    | 0 => 1
    | 1 => (q : ℝ)⁻¹
    | m + 2 => (q : ℝ)⁻¹ ^ (m + 4)
  have hg_tail : Summable (fun m : ℕ ↦ (q : ℝ)⁻¹ ^ (m + 4)) := by
    have heq : (fun m : ℕ ↦ (q : ℝ)⁻¹ ^ (m + 4)) = fun m : ℕ ↦ (q : ℝ)⁻¹ ^ 4 * (q : ℝ)⁻¹ ^ m := by
      ext m
      rw [← pow_add, add_comm 4 m]
    rw [heq]
    exact (summable_geometric_of_lt_one hinv_pos.le hinv_lt).mul_left ((q : ℝ)⁻¹ ^ 4)
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff 2]
    exact hg_tail
  have hle : ∀ n : ℕ, (q : ℝ) ^ (-((n : ℝ) ^ 2)) ≤ g n := by
    intro n
    rcases n with _ | _ | m
    · simp [g]
    · simp [g, Real.rpow_neg_one]
    · have hexp_eq :
          (q : ℝ) ^ (-(((m + 2 : ℕ) : ℝ) ^ 2)) = (q : ℝ)⁻¹ ^ ((m + 2) ^ 2) := by
        rw [← Real.rpow_natCast ((q : ℝ)⁻¹) ((m + 2) ^ 2), Real.inv_rpow hqpos.le,
          ← Real.rpow_neg hqpos.le]
        push_cast
        rfl
      rw [hexp_eq]
      change (q : ℝ)⁻¹ ^ ((m + 2) ^ 2) ≤ (q : ℝ)⁻¹ ^ (m + 4)
      have hexp_le : m + 4 ≤ (m + 2) ^ 2 := by nlinarith
      exact pow_le_pow_of_le_one hinv_pos.le hinv_lt.le hexp_le
  have hlt3 : (q : ℝ) ^ (-(((3 : ℕ) : ℝ) ^ 2)) < g 3 := by
    have hexp_eq : (q : ℝ) ^ (-(((3 : ℕ) : ℝ) ^ 2)) = (q : ℝ)⁻¹ ^ 9 := by
      rw [← Real.rpow_natCast ((q : ℝ)⁻¹) 9, Real.inv_rpow hqpos.le, ← Real.rpow_neg hqpos.le]
      norm_num
    rw [hexp_eq]
    change (q : ℝ)⁻¹ ^ 9 < (q : ℝ)⁻¹ ^ 5
    exact pow_lt_pow_right_of_lt_one₀ hinv_pos hinv_lt (by norm_num)
  have htsum_lt : ∑' n : ℕ, (q : ℝ) ^ (-((n : ℝ) ^ 2)) < ∑' n : ℕ, g n :=
    (summable_pow_neg_sq hq).tsum_lt_tsum hle hlt3 hg_sum
  have hg_eval : ∑' n : ℕ, g n = 1 + (q : ℝ)⁻¹ + ∑' m : ℕ, (q : ℝ)⁻¹ ^ (m + 4) := by
    have hg1 : Summable (fun n : ℕ ↦ g (n + 1)) := (summable_nat_add_iff 1).mpr hg_sum
    rw [hg_sum.tsum_eq_zero_add, hg1.tsum_eq_zero_add]
    simp only [g, add_assoc]
  have htail_le : ∑' m : ℕ, (q : ℝ)⁻¹ ^ (m + 4) ≤ 1 / (q : ℝ) ^ 3 := by
    have htsum_tail :
        ∑' m : ℕ, (q : ℝ)⁻¹ ^ (m + 4) = (q : ℝ)⁻¹ ^ 4 * (1 - (q : ℝ)⁻¹)⁻¹ := by
      have hcongr :
          (fun m : ℕ ↦ (q : ℝ)⁻¹ ^ (m + 4)) = fun m : ℕ ↦ (q : ℝ)⁻¹ ^ 4 * (q : ℝ)⁻¹ ^ m := by
        ext m
        rw [← pow_add, add_comm 4 m]
      rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one hinv_pos.le hinv_lt]
    rw [htsum_tail]
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hqm1 : (1 : ℝ) ≤ (q : ℝ) - 1 := by linarith
    have hden : (0 : ℝ) < (q : ℝ) ^ 3 * ((q : ℝ) - 1) := by positivity
    have hrew : (q : ℝ)⁻¹ ^ 4 * (1 - (q : ℝ)⁻¹)⁻¹ = 1 / ((q : ℝ) ^ 3 * ((q : ℝ) - 1)) := by
      have hqm1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hqpos.ne', hqm1_ne]
    rw [hrew, one_div_le_one_div hden (pow_pos hqpos 3)]
    exact le_mul_of_one_le_right (pow_nonneg hqpos.le 3) hqm1
  calc ∑' n : ℕ, (q : ℝ) ^ (-((n : ℝ) ^ 2))
      < ∑' n : ℕ, g n := htsum_lt
    _ = 1 + (q : ℝ)⁻¹ + ∑' m : ℕ, (q : ℝ)⁻¹ ^ (m + 4) := hg_eval
    _ ≤ 1 + (q : ℝ)⁻¹ + 1 / (q : ℝ) ^ 3 := add_le_add_right htail_le _
    _ = 1 + 1 / (q : ℝ) + 1 / (q : ℝ) ^ 3 := by rw [one_div (q : ℝ)]

/-- Rightward parabolic exponential sum bound: for an integer $q \ge 2$, $a \in \mathbb{Z}$, and
$b, c \in \mathbb{R}$ with $b / 2 \le a$,
$\sum_{n=0}^{\infty} q^{-(a+n)^2 + b(a+n) + c} < q^{-a^2 + ba + c}(1 + q^{-1} + q^{-3})$. -/
theorem tsum_pow_quad_lt_of_vertex_le {q : ℕ} (hq : 2 ≤ q) {a : ℤ} {b c : ℝ}
    (hab : b / 2 ≤ a) :
    ∑' n : ℕ, (q : ℝ) ^ (-((a + n : ℤ) : ℝ) ^ 2 + b * (a + n : ℤ) + c) <
      (q : ℝ) ^ (-(a : ℝ) ^ 2 + b * a + c) * (1 + 1 / (q : ℝ) + 1 / (q : ℝ) ^ 3) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < q := zero_lt_one.trans hq1
  let A : ℝ := -(a : ℝ) ^ 2 + b * (a : ℝ) + c
  have hApos : 0 < (q : ℝ) ^ A := Real.rpow_pos_of_pos hqpos A
  have hterm :
      (fun n : ℕ ↦ (q : ℝ) ^ (-((a + n : ℤ) : ℝ) ^ 2 + b * (a + n : ℤ) + c)) =
        fun n : ℕ ↦ (q : ℝ) ^ A * (q : ℝ) ^ (-((n : ℝ) ^ 2 + (2 * (a : ℝ) - b) * (n : ℝ))) := by
    ext n
    have hexp :
        -((a + n : ℤ) : ℝ) ^ 2 + b * (a + n : ℤ) + c =
          A + (-((n : ℝ) ^ 2 + (2 * (a : ℝ) - b) * (n : ℝ))) := by
      push_cast
      ring
    rw [hexp, Real.rpow_add hqpos]
  have hsum_shift :
      Summable (fun n : ℕ ↦ (q : ℝ) ^ (-((n : ℝ) ^ 2 + (2 * (a : ℝ) - b) * (n : ℝ)))) := by
    have heq :
        (fun n : ℕ ↦ (q : ℝ) ^ (-((n : ℝ) ^ 2 + (2 * (a : ℝ) - b) * (n : ℝ)))) =
          fun n : ℕ ↦ (q : ℝ) ^ (-((0 + n : ℤ) : ℝ) ^ 2 + (b - 2 * a) * (0 + n : ℤ) + 0) := by
      ext n
      congr 1
      push_cast
      ring
    rw [heq]
    exact summable_pow_quad_add_nat hq 0 (b - 2 * a) 0
  have hle_neg_sq :
      ∑' n : ℕ, (q : ℝ) ^ (-((n : ℝ) ^ 2 + (2 * (a : ℝ) - b) * (n : ℝ))) ≤
        ∑' n : ℕ, (q : ℝ) ^ (-((n : ℝ) ^ 2)) := by
    refine hsum_shift.tsum_le_tsum (fun n ↦ ?_) (summable_pow_neg_sq hq)
    apply Real.rpow_le_rpow_of_exponent_le hq1.le
    have hlin : 0 ≤ (2 * (a : ℝ) - b) * (n : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg n)
    linarith
  rw [hterm, tsum_mul_left]
  exact mul_lt_mul_of_pos_left (hle_neg_sq.trans_lt (tsum_pow_neg_sq_lt hq)) hApos

/-- Summability of the leftward quadratic exponential series
$\sum_{n=0}^{\infty} q^{-(a-n)^2 + b(a-n) + c}$ for any integer $q \ge 2$. -/
theorem summable_pow_quad_sub_nat {q : ℕ} (hq : 2 ≤ q) (a : ℤ) (b c : ℝ) :
    Summable (fun n : ℕ ↦ (q : ℝ) ^ (-((a - n : ℤ) : ℝ) ^ 2 + b * (a - n : ℤ) + c)) := by
  have heq :
      (fun n : ℕ ↦ (q : ℝ) ^ (-((a - n : ℤ) : ℝ) ^ 2 + b * (a - n : ℤ) + c)) =
        fun n : ℕ ↦ (q : ℝ) ^ (-((-a + n : ℤ) : ℝ) ^ 2 + (-b) * (-a + n : ℤ) + c) := by
    ext n
    congr 1
    push_cast
    ring
  rw [heq]
  exact summable_pow_quad_add_nat hq (-a) (-b) c

/-- Leftward parabolic exponential sum bound: for an integer $q \ge 2$, $a \in \mathbb{Z}$, and
$b, c \in \mathbb{R}$ with $a \le b / 2$,
$\sum_{n=0}^{\infty} q^{-(a-n)^2 + b(a-n) + c} < q^{-a^2 + ba + c}(1 + q^{-1} + q^{-3})$. -/
theorem tsum_pow_quad_lt_of_le_vertex {q : ℕ} (hq : 2 ≤ q) {a : ℤ} {b c : ℝ}
    (hab : (a : ℝ) ≤ b / 2) :
    ∑' n : ℕ, (q : ℝ) ^ (-((a - n : ℤ) : ℝ) ^ 2 + b * (a - n : ℤ) + c) <
      (q : ℝ) ^ (-(a : ℝ) ^ 2 + b * a + c) * (1 + 1 / (q : ℝ) + 1 / (q : ℝ) ^ 3) := by
  have heq :
      (fun n : ℕ ↦ (q : ℝ) ^ (-((a - n : ℤ) : ℝ) ^ 2 + b * (a - n : ℤ) + c)) =
        fun n : ℕ ↦ (q : ℝ) ^ (-((-a + n : ℤ) : ℝ) ^ 2 + (-b) * (-a + n : ℤ) + c) := by
    ext n
    congr 1
    push_cast
    ring
  have hrhs : -((-a : ℤ) : ℝ) ^ 2 + (-b) * ((-a : ℤ) : ℝ) + c = -(a : ℝ) ^ 2 + b * a + c := by
    push_cast
    ring
  have hab' : (-b) / 2 ≤ ((-a : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [heq, ← hrhs]
  exact tsum_pow_quad_lt_of_vertex_le hq hab'

/-- Summability of the bilateral quadratic exponential series
$\sum_{z \in \mathbb{Z}} q^{-z^2 + bz + c}$ for any integer $q \ge 2$. -/
theorem summable_int_pow_quad {q : ℕ} (hq : 2 ≤ q) (b c : ℝ) :
    Summable (fun z : ℤ ↦ (q : ℝ) ^ (-(z : ℝ) ^ 2 + b * z + c)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa using summable_pow_quad_add_nat hq 0 b c
  · simpa using summable_pow_quad_sub_nat hq 0 b c

private lemma odd_parabola_const_lt {q : ℕ} (hq : 2 ≤ q) :
    2 * (q : ℝ) ^ (-1 / 4 : ℝ) * (1 + (q : ℝ)⁻¹ ^ 2 + (q : ℝ)⁻¹ ^ 5) <
      1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hq_ne : (q : ℝ) ≠ 0 := hqpos.ne'
  have hlhs_pos : 0 < 2 * (q : ℝ) ^ (-1 / 4 : ℝ) * (1 + (q : ℝ)⁻¹ ^ 2 + (q : ℝ)⁻¹ ^ 5) := by
    positivity
  have hrhs_pos : 0 < 1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3 := by positivity
  rw [← pow_lt_pow_iff_left₀ hlhs_pos.le hrhs_pos.le (by norm_num : 4 ≠ 0)]
  have hpow4 : ((q : ℝ) ^ (-1 / 4 : ℝ)) ^ 4 = (q : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast ((q : ℝ) ^ (-1 / 4 : ℝ)) 4, ← Real.rpow_mul hqpos.le]
    norm_num [Real.rpow_neg_one]
  have h21_pos : 0 < (q : ℝ) ^ 21 := pow_pos hqpos 21
  rw [← mul_lt_mul_iff_left₀ h21_pos]
  have hfac1 : (q : ℝ) ^ 5 * (1 + (q : ℝ)⁻¹ ^ 2 + (q : ℝ)⁻¹ ^ 5) =
      (q : ℝ) ^ 5 + (q : ℝ) ^ 3 + 1 := by
    field_simp [hq_ne]
  have hfac2 : (q : ℝ) ^ 5 * (1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3) =
      (q : ℝ) ^ 5 + 2 * (q : ℝ) ^ 4 + 2 * (q : ℝ) ^ 2 := by
    field_simp [hq_ne]
  have hlhs_eq :
      (q : ℝ) ^ 21 * (2 * (q : ℝ) ^ (-1 / 4 : ℝ) * (1 + (q : ℝ)⁻¹ ^ 2 + (q : ℝ)⁻¹ ^ 5)) ^ 4 =
        (2 * ((q : ℝ) ^ 5 + (q : ℝ) ^ 3 + 1)) ^ 4 := by
    calc (q : ℝ) ^ 21 *
            (2 * (q : ℝ) ^ (-1 / 4 : ℝ) * (1 + (q : ℝ)⁻¹ ^ 2 + (q : ℝ)⁻¹ ^ 5)) ^ 4
        = ((q : ℝ) * ((q : ℝ) ^ (-1 / 4 : ℝ)) ^ 4) *
            (2 * ((q : ℝ) ^ 5 * (1 + (q : ℝ)⁻¹ ^ 2 + (q : ℝ)⁻¹ ^ 5))) ^ 4 := by ring
      _ = ((q : ℝ) * (q : ℝ)⁻¹) * (2 * ((q : ℝ) ^ 5 + (q : ℝ) ^ 3 + 1)) ^ 4 := by
            rw [hpow4, hfac1]
      _ = (2 * ((q : ℝ) ^ 5 + (q : ℝ) ^ 3 + 1)) ^ 4 := by
            rw [mul_inv_cancel₀ hq_ne, one_mul]
  have hrhs_eq :
      (q : ℝ) ^ 21 * (1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3) ^ 4 =
        (q : ℝ) * ((q : ℝ) ^ 5 + 2 * (q : ℝ) ^ 4 + 2 * (q : ℝ) ^ 2) ^ 4 := by
    calc (q : ℝ) ^ 21 * (1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3) ^ 4
        = (q : ℝ) * ((q : ℝ) ^ 5 * (1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3)) ^ 4 := by ring
      _ = (q : ℝ) * ((q : ℝ) ^ 5 + 2 * (q : ℝ) ^ 4 + 2 * (q : ℝ) ^ 2) ^ 4 := by rw [hfac2]
  rw [mul_comm _ ((q : ℝ) ^ 21), mul_comm _ ((q : ℝ) ^ 21), hlhs_eq, hrhs_eq]
  let t : ℝ := (q : ℝ) - 2
  have ht : 0 ≤ t := by linarith
  have hpoly :
      (q : ℝ) * ((q : ℝ) ^ 5 + 2 * (q : ℝ) ^ 4 + 2 * (q : ℝ) ^ 2) ^ 4 -
        (2 * ((q : ℝ) ^ 5 + (q : ℝ) ^ 3 + 1)) ^ 4 =
        8535536 + 74936576 * t + 307138688 * t ^ 2 + 783452608 * t ^ 3 +
          1396730624 * t ^ 4 + 1851089216 * t ^ 5 + 1893065120 * t ^ 6 +
          1531132160 * t ^ 7 + 997309280 * t ^ 8 + 531852368 * t ^ 9 +
          237051424 * t ^ 10 + 91109248 * t ^ 11 + 31552784 * t ^ 12 +
          10255488 * t ^ 13 + 3142896 * t ^ 14 + 870424 * t ^ 15 +
          204544 * t ^ 16 + 38416 * t ^ 17 + 5448 * t ^ 18 +
          544 * t ^ 19 + 34 * t ^ 20 + t ^ 21 := by
    dsimp [t]
    ring
  have hpos :
      0 < 8535536 + 74936576 * t + 307138688 * t ^ 2 + 783452608 * t ^ 3 +
        1396730624 * t ^ 4 + 1851089216 * t ^ 5 + 1893065120 * t ^ 6 +
        1531132160 * t ^ 7 + 997309280 * t ^ 8 + 531852368 * t ^ 9 +
        237051424 * t ^ 10 + 91109248 * t ^ 11 + 31552784 * t ^ 12 +
        10255488 * t ^ 13 + 3142896 * t ^ 14 + 870424 * t ^ 15 +
        204544 * t ^ 16 + 38416 * t ^ 17 + 5448 * t ^ 18 +
        544 * t ^ 19 + 34 * t ^ 20 + t ^ 21 := by
    positivity
  linarith

private lemma tsum_pow_neg_mul_succ_le {q : ℕ} (hq : 2 ≤ q) :
    ∑' n : ℕ, (q : ℝ) ^ (-((n * (n + 1) : ℕ) : ℝ)) ≤
      1 + (q : ℝ)⁻¹ ^ 2 + (q : ℝ)⁻¹ ^ 5 := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < q := zero_lt_one.trans hq1
  have hinv_pos : 0 < (q : ℝ)⁻¹ := inv_pos.mpr hqpos
  have hinv_lt : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  have hterm :
      (fun n : ℕ ↦ (q : ℝ) ^ (-((n * (n + 1) : ℕ) : ℝ))) =
        fun n : ℕ ↦ (q : ℝ)⁻¹ ^ (n * (n + 1)) := by
    ext n
    rw [← Real.rpow_natCast ((q : ℝ)⁻¹) (n * (n + 1)), Real.inv_rpow hqpos.le,
      ← Real.rpow_neg hqpos.le]
  rw [hterm]
  have hsum : Summable (fun n : ℕ ↦ (q : ℝ)⁻¹ ^ (n * (n + 1))) := by
    refine Summable.of_nonneg_of_le (fun n ↦ pow_nonneg hinv_pos.le _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one hinv_pos.le hinv_lt)
    exact pow_le_pow_of_le_one hinv_pos.le hinv_lt.le (Nat.le_mul_self n |>.trans
      (Nat.mul_le_mul_left n (Nat.le_succ n)))
  have hsum1 : Summable (fun n : ℕ ↦ (q : ℝ)⁻¹ ^ ((n + 1) * (n + 2))) :=
    (summable_nat_add_iff 1).mpr hsum
  rw [hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
  simp only [pow_zero, zero_add, one_mul, mul_one]
  have htail_le :
      ∑' m : ℕ, (q : ℝ)⁻¹ ^ ((m + 2) * (m + 3)) ≤ (q : ℝ)⁻¹ ^ 5 := by
    have hgeom : Summable (fun m : ℕ ↦ (q : ℝ)⁻¹ ^ (m + 6)) := by
      have heq :
          (fun m : ℕ ↦ (q : ℝ)⁻¹ ^ (m + 6)) = fun m : ℕ ↦ (q : ℝ)⁻¹ ^ 6 * (q : ℝ)⁻¹ ^ m := by
        ext m
        rw [← pow_add, add_comm 6 m]
      rw [heq]
      exact (summable_geometric_of_lt_one hinv_pos.le hinv_lt).mul_left ((q : ℝ)⁻¹ ^ 6)
    have hle_term : ∀ m : ℕ, (q : ℝ)⁻¹ ^ ((m + 2) * (m + 3)) ≤ (q : ℝ)⁻¹ ^ (m + 6) := by
      intro m
      have hexp : m + 6 ≤ (m + 2) * (m + 3) := by nlinarith
      exact pow_le_pow_of_le_one hinv_pos.le hinv_lt.le hexp
    have hsum2 : Summable (fun m : ℕ ↦ (q : ℝ)⁻¹ ^ ((m + 2) * (m + 3))) :=
      (summable_nat_add_iff 2).mpr hsum
    have hle1 : ∑' m : ℕ, (q : ℝ)⁻¹ ^ ((m + 2) * (m + 3)) ≤ ∑' m : ℕ, (q : ℝ)⁻¹ ^ (m + 6) :=
      hsum2.tsum_le_tsum hle_term hgeom
    have htsum_geom :
        ∑' m : ℕ, (q : ℝ)⁻¹ ^ (m + 6) = (q : ℝ)⁻¹ ^ 6 * (1 - (q : ℝ)⁻¹)⁻¹ := by
      have hcongr :
          (fun m : ℕ ↦ (q : ℝ)⁻¹ ^ (m + 6)) = fun m : ℕ ↦ (q : ℝ)⁻¹ ^ 6 * (q : ℝ)⁻¹ ^ m := by
        ext m
        rw [← pow_add, add_comm 6 m]
      rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one hinv_pos.le hinv_lt]
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hinv_geom_le : (1 - (q : ℝ)⁻¹)⁻¹ ≤ (q : ℝ) := by
      have h1m : 0 < 1 - (q : ℝ)⁻¹ := sub_pos.mpr hinv_lt
      rw [inv_le_comm₀ h1m hqpos]
      have hinv2 : (q : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ hqpos (by norm_num)]
        linarith
      linarith
    calc ∑' m : ℕ, (q : ℝ)⁻¹ ^ ((m + 2) * (m + 3))
        ≤ (q : ℝ)⁻¹ ^ 6 * (1 - (q : ℝ)⁻¹)⁻¹ := hle1.trans_eq htsum_geom
      _ ≤ (q : ℝ)⁻¹ ^ 6 * (q : ℝ) :=
          mul_le_mul_of_nonneg_left hinv_geom_le (pow_nonneg hinv_pos.le 6)
      _ = (q : ℝ)⁻¹ ^ 5 := by
          field_simp [hqpos.ne']
  linarith

/-- Bilateral parabolic exponential sum bound: for an integer $q \ge 2$ and $b, c \in \mathbb{R}$
such that $b$ is an integer (i.e., twice the vertex $b/2$ is an integer),
$\sum_{z \in \mathbb{Z}} q^{-z^2 + bz + c} < q^{(b/2)^2 + c}(1 + 2q^{-1} + 2q^{-3})$. -/
theorem tsum_int_pow_quad_lt_of_two_mul_vertex_eq_int {q : ℕ} (hq : 2 ≤ q) {b c : ℝ}
    (hb : ∃ m : ℤ, b = m) :
    ∑' z : ℤ, (q : ℝ) ^ (-(z : ℝ) ^ 2 + b * z + c) <
      (q : ℝ) ^ ((b / 2) ^ 2 + c) * (1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < q := zero_lt_one.trans hq1
  obtain ⟨m, rfl⟩ := hb
  let f : ℤ → ℝ := fun z ↦ (q : ℝ) ^ (-(z : ℝ) ^ 2 + (m : ℝ) * z + c)
  rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hshift : ∑' z : ℤ, f z = ∑' z : ℤ, f (k + z) :=
      (Equiv.addLeft k).tsum_eq f |>.symm
    have h1 : Summable (fun n : ℕ ↦ f (k + n)) :=
      summable_pow_quad_add_nat hq k (2 * k : ℤ) c
    have h2 : Summable (fun n : ℕ ↦ f (k + -(n : ℤ))) := by
      have heq : (fun n : ℕ ↦ f (k + -(n : ℤ))) = fun n : ℕ ↦ f (k - n) := by
        ext n
        rw [← sub_eq_add_neg]
      rw [heq]
      exact summable_pow_quad_sub_nat hq k (2 * k : ℤ) c
    have hsplit := @Summable.tsum_of_nat_of_neg ℝ _ _ _ _ (fun z : ℤ ↦ f (k + z)) h1 h2
    have hneg_eq : (∑' n : ℕ, f (k + -(n : ℤ))) = ∑' n : ℕ, f (k - n) := by
      refine tsum_congr fun n ↦ ?_
      rw [← sub_eq_add_neg]
    have hcomb : (∑' z : ℤ, f z) + f k = (∑' n : ℕ, f (k + n)) + ∑' n : ℕ, f (k - n) := by
      rw [hshift, hsplit, hneg_eq, add_zero]
      ring
    have hvert : ((2 * k : ℤ) : ℝ) / 2 = (k : ℝ) := by
      push_cast
      ring
    have hfk : f k = (q : ℝ) ^ ((((2 * k : ℤ) : ℝ) / 2) ^ 2 + c) := by
      dsimp [f]
      congr 1
      push_cast
      ring
    have ha_lt :
        ∑' n : ℕ, f (k + n) < f k * (1 + 1 / (q : ℝ) + 1 / (q : ℝ) ^ 3) := by
      simpa [f] using tsum_pow_quad_lt_of_vertex_le hq (a := k) (b := ((2 * k : ℤ) : ℝ)) (c := c)
        (le_of_eq hvert)
    have hb_lt :
        ∑' n : ℕ, f (k - n) < f k * (1 + 1 / (q : ℝ) + 1 / (q : ℝ) ^ 3) := by
      simpa [f] using tsum_pow_quad_lt_of_le_vertex hq (a := k) (b := ((2 * k : ℤ) : ℝ)) (c := c)
        (le_of_eq hvert.symm)
    have hrhs_eq :
        f k * (1 + 1 / (q : ℝ) + 1 / (q : ℝ) ^ 3) +
          f k * (1 + 1 / (q : ℝ) + 1 / (q : ℝ) ^ 3) =
          f k * (1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3) + f k := by
      ring
    rw [← hfk]
    linarith
  · have hshift : ∑' z : ℤ, f z = ∑' z : ℤ, f (k + 1 + z) :=
      (Equiv.addLeft (k + 1)).tsum_eq f |>.symm
    have h1 : Summable (fun n : ℕ ↦ f (k + 1 + n)) :=
      summable_pow_quad_add_nat hq (k + 1) (2 * k + 1 : ℤ) c
    have h2_sub : Summable (fun n : ℕ ↦ f (k + 1 - n)) :=
      summable_pow_quad_sub_nat hq (k + 1) (2 * k + 1 : ℤ) c
    have h2 : Summable (fun n : ℕ ↦ f (k + 1 + -(n : ℤ))) := by
      have heq : (fun n : ℕ ↦ f (k + 1 + -(n : ℤ))) = fun n : ℕ ↦ f (k + 1 - n) := by
        ext n
        rw [← sub_eq_add_neg]
      rw [heq]
      exact h2_sub
    have hsplit := @Summable.tsum_of_nat_of_neg ℝ _ _ _ _ (fun z : ℤ ↦ f (k + 1 + z)) h1 h2
    have hsub_zero : (∑' n : ℕ, f (k + 1 - n)) = f (k + 1) + ∑' n : ℕ, f (k - n) := by
      have hz := h2_sub.tsum_eq_zero_add
      have hshift_sub :
          (∑' n : ℕ, f (k + 1 - ((n + 1 : ℕ) : ℤ))) = ∑' n : ℕ, f (k - n) := by
        refine tsum_congr fun n ↦ ?_
        congr 1
        omega
      simpa [hshift_sub] using hz
    have hsplit_clean :
        ∑' z : ℤ, f z = (∑' n : ℕ, f (k + 1 + n)) + ∑' n : ℕ, f (k - n) := by
      have hneg_eq : (∑' n : ℕ, f (k + 1 + -(n : ℤ))) = ∑' n : ℕ, f (k + 1 - n) := by
        refine tsum_congr fun n ↦ ?_
        rw [← sub_eq_add_neg]
      rw [hshift, hsplit, hneg_eq, hsub_zero]
      simp only [add_zero]
      ring
    let V : ℝ := (((2 * k + 1 : ℤ) : ℝ) / 2) ^ 2 + c
    have hVpos : 0 < (q : ℝ) ^ V := Real.rpow_pos_of_pos hqpos V
    have hpos_term :
        ∀ n : ℕ,
          f (k + 1 + n) =
            (q : ℝ) ^ V * (q : ℝ) ^ (-1 / 4 : ℝ) * (q : ℝ) ^ (-((n * (n + 1) : ℕ) : ℝ)) := by
      intro n
      dsimp [f, V]
      have hexp :
          -((k + 1 + n : ℤ) : ℝ) ^ 2 + ((2 * k + 1 : ℤ) : ℝ) * (k + 1 + n : ℤ) + c =
            ((((2 * k + 1 : ℤ) : ℝ) / 2) ^ 2 + c) + (-1 / 4 : ℝ) +
              (-((n * (n + 1) : ℕ) : ℝ)) := by
        push_cast
        ring
      rw [hexp, Real.rpow_add hqpos, Real.rpow_add hqpos]
    have hneg_term :
        ∀ n : ℕ,
          f (k - n) =
            (q : ℝ) ^ V * (q : ℝ) ^ (-1 / 4 : ℝ) * (q : ℝ) ^ (-((n * (n + 1) : ℕ) : ℝ)) := by
      intro n
      dsimp [f, V]
      have hexp :
          -((k - n : ℤ) : ℝ) ^ 2 + ((2 * k + 1 : ℤ) : ℝ) * (k - n : ℤ) + c =
            ((((2 * k + 1 : ℤ) : ℝ) / 2) ^ 2 + c) + (-1 / 4 : ℝ) +
              (-((n * (n + 1) : ℕ) : ℝ)) := by
        push_cast
        ring
      rw [hexp, Real.rpow_add hqpos, Real.rpow_add hqpos]
    have hsum_eval :
        ∑' z : ℤ, f z =
          (q : ℝ) ^ V *
            (2 * (q : ℝ) ^ (-1 / 4 : ℝ) * ∑' n : ℕ, (q : ℝ) ^ (-((n * (n + 1) : ℕ) : ℝ))) := by
      rw [hsplit_clean]
      simp_rw [hpos_term, hneg_term, tsum_mul_left]
      ring
    have hle_series := tsum_pow_neg_mul_succ_le hq
    have hconst_lt := odd_parabola_const_lt hq
    have hfactor_lt :
        2 * (q : ℝ) ^ (-1 / 4 : ℝ) * ∑' n : ℕ, (q : ℝ) ^ (-((n * (n + 1) : ℕ) : ℝ)) <
          1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3 := by
      have hmul :
          2 * (q : ℝ) ^ (-1 / 4 : ℝ) * ∑' n : ℕ, (q : ℝ) ^ (-((n * (n + 1) : ℕ) : ℝ)) ≤
            2 * (q : ℝ) ^ (-1 / 4 : ℝ) * (1 + (q : ℝ)⁻¹ ^ 2 + (q : ℝ)⁻¹ ^ 5) :=
        mul_le_mul_of_nonneg_left hle_series (by positivity)
      exact hmul.trans_lt hconst_lt
    rw [hsum_eval]
    exact mul_lt_mul_of_pos_left hfactor_lt hVpos

/-- Finite-interval rightward parabolic exponential sum bound: for an integer $q \ge 2$,
$lo, hi \in \mathbb{Z}$, and $b, c \in \mathbb{R}$ with $b / 2 \le lo$,
$\sum_{i=lo}^{hi} q^{-i^2 + bi + c} < q^{-lo^2 + b \cdot lo + c}(1 + q^{-1} + q^{-3})$. -/
theorem sum_Icc_pow_quad_lt_of_vertex_le {q : ℕ} (hq : 2 ≤ q) {lo hi : ℤ} {b c : ℝ}
    (hlo : b / 2 ≤ lo) :
    ∑ i ∈ Finset.Icc lo hi, (q : ℝ) ^ (-(i : ℝ) ^ 2 + b * i + c) <
      (q : ℝ) ^ (-(lo : ℝ) ^ 2 + b * lo + c) * (1 + 1 / (q : ℝ) + 1 / (q : ℝ) ^ 3) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  let s : Finset ℕ := (Finset.Icc lo hi).image (fun i : ℤ ↦ (i - lo).toNat)
  have hinj : Set.InjOn (fun i : ℤ ↦ (i - lo).toNat) (Finset.Icc lo hi) := by
    intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.coe_Icc, Set.mem_Icc] at hi₁ hi₂
    have h1 : ((i₁ - lo).toNat : ℤ) = i₁ - lo := Int.toNat_of_nonneg (by omega)
    have h2 : ((i₂ - lo).toNat : ℤ) = i₂ - lo := Int.toNat_of_nonneg (by omega)
    have h3 : ((i₁ - lo).toNat : ℤ) = ((i₂ - lo).toNat : ℤ) := congr_arg Int.ofNat heq
    omega
  have hsum_eq :
      ∑ i ∈ Finset.Icc lo hi, (q : ℝ) ^ (-(i : ℝ) ^ 2 + b * i + c) =
        ∑ n ∈ s, (q : ℝ) ^ (-((lo + n : ℤ) : ℝ) ^ 2 + b * (lo + n : ℤ) + c) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i mem ↦ ?_
    rw [Finset.mem_Icc] at mem
    have hcast : ((lo + ((i - lo).toNat : ℕ) : ℤ) : ℝ) = (i : ℝ) := by
      have h1 : ((i - lo).toNat : ℤ) = i - lo := Int.toNat_of_nonneg (by omega)
      exact_mod_cast (by omega : lo + ((i - lo).toNat : ℤ) = i)
    rw [hcast]
  have hle_tsum :
      ∑ n ∈ s, (q : ℝ) ^ (-((lo + n : ℤ) : ℝ) ^ 2 + b * (lo + n : ℤ) + c) ≤
        ∑' n : ℕ, (q : ℝ) ^ (-((lo + n : ℤ) : ℝ) ^ 2 + b * (lo + n : ℤ) + c) :=
    (summable_pow_quad_add_nat hq lo b c).sum_le_tsum s
      (fun n _ ↦ Real.rpow_nonneg hqpos.le _)
  exact (hsum_eq.trans_le hle_tsum).trans_lt (tsum_pow_quad_lt_of_vertex_le hq hlo)

/-- Finite-interval leftward parabolic exponential sum bound: for an integer $q \ge 2$,
$lo, hi \in \mathbb{Z}$, and $b, c \in \mathbb{R}$ with $hi \le b / 2$,
$\sum_{i=lo}^{hi} q^{-i^2 + bi + c} < q^{-hi^2 + b \cdot hi + c}(1 + q^{-1} + q^{-3})$. -/
theorem sum_Icc_pow_quad_lt_of_le_vertex {q : ℕ} (hq : 2 ≤ q) {lo hi : ℤ} {b c : ℝ}
    (hhi : (hi : ℝ) ≤ b / 2) :
    ∑ i ∈ Finset.Icc lo hi, (q : ℝ) ^ (-(i : ℝ) ^ 2 + b * i + c) <
      (q : ℝ) ^ (-(hi : ℝ) ^ 2 + b * hi + c) * (1 + 1 / (q : ℝ) + 1 / (q : ℝ) ^ 3) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  let s : Finset ℕ := (Finset.Icc lo hi).image (fun i : ℤ ↦ (hi - i).toNat)
  have hinj : Set.InjOn (fun i : ℤ ↦ (hi - i).toNat) (Finset.Icc lo hi) := by
    intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.coe_Icc, Set.mem_Icc] at hi₁ hi₂
    have h1 : ((hi - i₁).toNat : ℤ) = hi - i₁ := Int.toNat_of_nonneg (by omega)
    have h2 : ((hi - i₂).toNat : ℤ) = hi - i₂ := Int.toNat_of_nonneg (by omega)
    have h3 : ((hi - i₁).toNat : ℤ) = ((hi - i₂).toNat : ℤ) := congr_arg Int.ofNat heq
    omega
  have hsum_eq :
      ∑ i ∈ Finset.Icc lo hi, (q : ℝ) ^ (-(i : ℝ) ^ 2 + b * i + c) =
        ∑ n ∈ s, (q : ℝ) ^ (-((hi - n : ℤ) : ℝ) ^ 2 + b * (hi - n : ℤ) + c) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i mem ↦ ?_
    rw [Finset.mem_Icc] at mem
    have hcast : ((hi - ((hi - i).toNat : ℕ) : ℤ) : ℝ) = (i : ℝ) := by
      have h1 : ((hi - i).toNat : ℤ) = hi - i := Int.toNat_of_nonneg (by omega)
      exact_mod_cast (by omega : hi - ((hi - i).toNat : ℤ) = i)
    rw [hcast]
  have hle_tsum :
      ∑ n ∈ s, (q : ℝ) ^ (-((hi - n : ℤ) : ℝ) ^ 2 + b * (hi - n : ℤ) + c) ≤
        ∑' n : ℕ, (q : ℝ) ^ (-((hi - n : ℤ) : ℝ) ^ 2 + b * (hi - n : ℤ) + c) :=
    (summable_pow_quad_sub_nat hq hi b c).sum_le_tsum s
      (fun n _ ↦ Real.rpow_nonneg hqpos.le _)
  exact (hsum_eq.trans_le hle_tsum).trans_lt (tsum_pow_quad_lt_of_le_vertex hq hhi)

/-- Finite-interval bilateral parabolic exponential sum bound: for an integer $q \ge 2$,
$lo, hi \in \mathbb{Z}$, and $b, c \in \mathbb{R}$ such that $b$ is an integer,
$\sum_{i=lo}^{hi} q^{-i^2 + bi + c} < q^{(b/2)^2 + c}(1 + 2q^{-1} + 2q^{-3})$. -/
theorem sum_Icc_pow_quad_lt_of_two_mul_vertex_eq_int {q : ℕ} (hq : 2 ≤ q) {lo hi : ℤ}
    {b c : ℝ} (hb : ∃ m : ℤ, b = m) :
    ∑ i ∈ Finset.Icc lo hi, (q : ℝ) ^ (-(i : ℝ) ^ 2 + b * i + c) <
      (q : ℝ) ^ ((b / 2) ^ 2 + c) * (1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hle_tsum :
      ∑ i ∈ Finset.Icc lo hi, (q : ℝ) ^ (-(i : ℝ) ^ 2 + b * i + c) ≤
        ∑' z : ℤ, (q : ℝ) ^ (-(z : ℝ) ^ 2 + b * z + c) :=
    (summable_int_pow_quad hq b c).sum_le_tsum (Finset.Icc lo hi)
      (fun z _ ↦ Real.rpow_nonneg hqpos.le _)
  exact hle_tsum.trans_lt (tsum_int_pow_quad_lt_of_two_mul_vertex_eq_int hq hb)

/-- Rightward parabolic exponential sum bound stated for a monic downward-opening quadratic
polynomial $f = -X^2 + b X + c \in \mathbb{R}[X]$ evaluated at $a + n$ ($n \in \mathbb{N}$) when
$b / 2 \le a$. -/
theorem tsum_pow_polynomial_lt_of_max_le {q : ℕ} (hq : 2 ≤ q) {f : Polynomial ℝ}
    {a : ℤ} {b c : ℝ}
    (hf : f = -Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c)
    (hab : b / 2 ≤ a) :
    ∑' n : ℕ, (q : ℝ) ^ (f.eval ((a + n : ℤ) : ℝ)) <
      (q : ℝ) ^ (f.eval (a : ℝ)) * (1 + 1 / (q : ℝ) + 1 / (q : ℝ) ^ 3) := by
  subst hf
  simpa [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sub_eq_add_neg, add_assoc] using
    tsum_pow_quad_lt_of_vertex_le hq hab

/-- Leftward parabolic exponential sum bound stated for a monic downward-opening quadratic
polynomial $f = -X^2 + b X + c \in \mathbb{R}[X]$ evaluated at $a - n$ ($n \in \mathbb{N}$) when
$a \le b / 2$. -/
theorem tsum_pow_polynomial_lt_of_le_max {q : ℕ} (hq : 2 ≤ q) {f : Polynomial ℝ}
    {a : ℤ} {b c : ℝ}
    (hf : f = -Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c)
    (hab : (a : ℝ) ≤ b / 2) :
    ∑' n : ℕ, (q : ℝ) ^ (f.eval ((a - n : ℤ) : ℝ)) <
      (q : ℝ) ^ (f.eval (a : ℝ)) * (1 + 1 / (q : ℝ) + 1 / (q : ℝ) ^ 3) := by
  subst hf
  simpa [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sub_eq_add_neg, add_assoc] using
    tsum_pow_quad_lt_of_le_vertex hq hab

/-- Bilateral parabolic exponential sum bound stated for a monic downward-opening quadratic
polynomial $f = -X^2 + b X + c \in \mathbb{R}[X]$ evaluated across $m \in \mathbb{Z}$ when
twice the vertex $2(b/2) = k \in \mathbb{Z}$ is an integer. -/
theorem tsum_int_pow_polynomial_lt_of_two_mul_max_eq_int {q : ℕ} (hq : 2 ≤ q)
    {f : Polynomial ℝ} {b c : ℝ} {k : ℤ}
    (hf : f = -Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c)
    (hk : 2 * (b / 2) = (k : ℝ)) :
    ∑' m : ℤ, (q : ℝ) ^ (f.eval (m : ℝ)) <
      (q : ℝ) ^ (f.eval (b / 2)) * (1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3) := by
  subst hf
  have hb : ∃ m : ℤ, b = m := ⟨k, by linarith⟩
  have hval :
      (-Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c :
        Polynomial ℝ).eval (b / 2) = (b / 2) ^ 2 + c := by
    simp only [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  rw [hval]
  simpa [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sub_eq_add_neg, add_assoc] using
    tsum_int_pow_quad_lt_of_two_mul_vertex_eq_int hq (c := c) hb

end Papers.arxiv_2405_11584
