module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anita Pasotti, "More Heffter
   Spaces via finite fields", arXiv:2408.12412, https://arxiv.org/abs/2408.12412. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Buratti and Anita Pasotti,
"More Heffter Spaces via finite fields", arXiv:2408.12412 (v1),
https://arxiv.org/abs/2408.12412. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2408_12412/README.md.
-/

public import PaperLib.FieldTheory.Finite.PowerWaring

import Mathlib.Tactic.NormNum.Prime

/-!
# Jacobi-Sum Character Bounds for Shifted Cyclotomic Coset Intersections

Finite-field multiplicative character bounds and threshold inequalities underlying the main
asymptotic existence proof in Section 3 (`\section{Main result}`) and Section 4
(`\section{Connections with orthogonal cycle systems}`) of Marco Buratti and Anita Pasotti,
*More Heffter Spaces via finite fields* (`arXiv:2408.12412v1`).

Given a finite field `F` of cardinality `q = |F|`, an integer `m ≥ 1` dividing `q - 1`, units
`u₁, u₂ : Fˣ` (such as `g ^ a` and `g ^ b` for a cyclic generator `g` of `Fˣ`), and a nonzero shift
`s : F`, we express the cardinality of the shifted coset intersection
`{x ∈ u₁ · (Fˣ)^m : x + s ∈ u₂ · (Fˣ)^m}` via order-`m` complex multiplicative characters
(`FiniteField.orderPowChar`) and Jacobi sums (`PaperLib.NumberTheory.GaussSum.JacobiSum`).
Separating the trivial pair `(0, 0)`, the `2(m - 1)` boundary pairs, the `m - 1` resonant pairs
`i + j = m` of norm `1`, and the `(m - 1)(m - 2)` generic pairs of Weil norm `√q` yields the sharp
two-sided error bound
`|(m : ℝ)^2 * |X| - (q - 2)| ≤ (m - 1)(m - 2)√q + 3(m - 1)`,
from which the paper's threshold `q > Q(k, r)` at `m = 2k` forces
`|X| > n = (2r - 1)(k - 2) + r - 1` under standard Lean axioms.

## Main declarations

- **Threshold parameters and polynomial approximations**:
  - `paperN`, `paperN_def`, `paperN_zero`, `paperN_one`, `paperN_eq_sum_bounds`,
    `paperN_nat_sum_eq`, `paperN_of_one_le`, `paperN_nonneg`, `one_sub_le_paperN`.
  - `paperQ`, `paperQ_def`, `paperQ_radicand_pos`, `paperQ_pos`, `paperQ_nonneg`,
    `paperQ_mono_right`, `paperQ_lt_iff`, `mul_paperN_lt_of_paperQ_lt`,
    `nine_le_of_paperQ_lt`, `mul_sub_three_lt_div_of_paperQ_lt`.
  - `paperQ_lt_eight_mul`, `eight_mul_lt_paperQ_one`, `paperQ_lt_two_mul`,
    `paperQ_lt_two_mul_add_one`, `two_mul_add_one_lt_paperQ_three_thirtyTwo`.
- **Shifted cyclotomic coset intersections and Weil character bounds**:
  - `cosetShiftInter`, `cosetShiftInter_def`, `mem_cosetShiftInter`,
    `card_filter_coset_shift_eq`, `exists_unit_mul_pow_eq_iff`,
    `exists_unit_mul_pow_eq_iff_zpowers`, `exists_unit_mul_pow_eq_iff_pow_range`.
  - `card_cosetShiftInter_mul_eq_sum_jacobiSum`, `abs_card_cosetShiftInter_sub_le`,
    `card_cosetShiftInter_lower_bound`, `card_cosetShiftInter_gt`.
  - `card_cyclotomic_shift_inter_gt`, `card_coset_shift_inter_gt_paperN`,
    `card_filter_shift_mem_gt_paperN`.
- **Sharpness and intended-domain benchmarks**:
  - `card_cosetShiftInter_zmod_five`, `abs_card_cosetShiftInter_zmod_five_eq`: exact equality
    `3 = 3` in the Weil bound over `ZMod 5` at `m = 2, s = 1`.
  - `paperQ_three_one_lt_727`, `one_lt_card_cosetShiftInter_zmod_727`: concrete `(k, r) = (3, 1)`
    intended-domain witness at the smallest eligible prime `q = 727 ≡ 7 (mod 12)`.

## Source correspondence

- Section 3 (`\section{Main result}`), lines 508–570 of
  `main.tex` (`arXiv:2408.12412v1`).
- Section 4 (`\section{Connections with orthogonal cycle systems}`), lines 604–613 of
  `main.tex` (`arXiv:2408.12412v1`).

## Formalization Notes

- On line 564, the prose remark calls `8 * k ^ 4 * r` an approximation by excess of `Q(k, r)`;
  `Q(k, r) < 8 * k ^ 4 * r` holds for all `k ≥ 3` and `r ≥ 2` (`paperQ_lt_eight_mul`), whereas
  `8 * k ^ 4 < Q(k, 1)` for every `k ≥ 3` (`eight_mul_lt_paperQ_one`). Corollary `\label{e=k bis}`
  itself remains true for all `r ≥ 0` (proved in `AsymptoticExistence.lean`).
- In the proof of the cycle-system bound in Section 4 (line 610),
  `2k · 4k^3 · (n / (4k^3)) + 1` equals `8k^4 · (n / (4k^3)) + 1 = 2k^4 · (n / k^3) + 1` rather
  than exceeding `8k^4 · ⌊n / k^3⌋`; nonetheless, for all `k ≥ 3` and `r ≥ 33`,
  `Q(k, r) < 2 * k ^ 4 * r + 1` holds directly (`paperQ_lt_two_mul_add_one`, sharp at
  `(k, r) = (3, 32)` by `two_mul_add_one_lt_paperQ_three_thirtyTwo`).
-/

@[expose] public section

namespace Papers.arxiv_2408_12412

open Finset FiniteField

/-! ### 1. Threshold parameters `paperN` and `paperQ` and polynomial bounds -/

section ThresholdParameters

/-- Forbidden-set cardinality budget `n = (2r - 1)(k - 2) + r - 1` (valued in `ℤ` so that `r = 0`
evaluates faithfully to `1 - k` without natural-number subtraction truncation). -/
def paperN (k r : ℕ) : ℤ :=
  (2 * (r : ℤ) - 1) * ((k : ℤ) - 2) + (r : ℤ) - 1

lemma paperN_def (k r : ℕ) :
    paperN k r = (2 * (r : ℤ) - 1) * ((k : ℤ) - 2) + (r : ℤ) - 1 := rfl

@[simp, grind =]
lemma paperN_zero (k : ℕ) : paperN k 0 = 1 - (k : ℤ) := by
  rw [paperN_def]; ring

@[simp, grind =]
lemma paperN_one (k : ℕ) : paperN k 1 = (k : ℤ) - 2 := by
  rw [paperN_def]; ring

/-- Decomposition of `paperN k r` as the sum `2(r - 1)(k - 2) + (r - 1) + (k - 2)` of the four
excluded-set bounds in the inductive row extension. -/
lemma paperN_eq_sum_bounds (k r : ℕ) :
    2 * ((r : ℤ) - 1) * ((k : ℤ) - 2) + ((r : ℤ) - 1) + ((k : ℤ) - 2) = paperN k r := by
  rw [paperN_def]; ring

/-- Natural-number cast form of `paperN_eq_sum_bounds` when `2 ≤ k` and `1 ≤ r`. -/
lemma paperN_nat_sum_eq {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) :
    ((2 * (r - 1) * (k - 2) + (r - 1) + (k - 2) : ℕ) : ℤ) = paperN k r := by
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub hr, Nat.cast_sub hk, Nat.cast_one, Nat.cast_ofNat, paperN_eq_sum_bounds]

/-- When `2 ≤ k` and `1 ≤ r`, `paperN k r` agrees with the natural-number expression
`(2 * r - 1) * (k - 2) + r - 1`. -/
lemma paperN_of_one_le {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) :
    paperN k r = (((2 * r - 1) * (k - 2) + (r - 1) : ℕ) : ℤ) := by
  have hr2 : 1 ≤ 2 * r := by omega
  rw [paperN_def, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr2, Nat.cast_sub hk,
    Nat.cast_sub hr, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- For `2 ≤ k` and `1 ≤ r`, `paperN k r` is nonnegative. -/
lemma paperN_nonneg {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) : 0 ≤ paperN k r := by
  rw [paperN_of_one_le hk hr]
  exact Int.natCast_nonneg _

/-- For `2 ≤ k` and every `r : ℕ`, `1 - k ≤ paperN k r`. -/
lemma one_sub_le_paperN {k : ℕ} (hk : 2 ≤ k) (r : ℕ) : 1 - (k : ℤ) ≤ paperN k r := by
  have hdiff : paperN k r - (1 - (k : ℤ)) = (r : ℤ) * (2 * (k : ℤ) - 3) := by
    rw [paperN_def]; ring
  have hk' : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hnonneg : 0 ≤ (r : ℤ) * (2 * (k : ℤ) - 3) :=
    mul_nonneg (Int.natCast_nonneg r) (by linarith)
  linarith

/-- Prime-power lower threshold
`Q(k, r) = ((2k - 1)^2 + √((2k - 1)^4 + 16k(k · paperN k r + 1)))^2 / 4` ensuring that every
shifted cyclotomic coset intersection of order `2k` exceeds `paperN k r`. -/
noncomputable def paperQ (k r : ℕ) : ℝ :=
  (((2 * (k : ℝ) - 1) ^ 2 +
    Real.sqrt ((2 * (k : ℝ) - 1) ^ 4 +
      16 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1))) ^ 2) / 4

lemma paperQ_def (k r : ℕ) :
    paperQ k r =
      (((2 * (k : ℝ) - 1) ^ 2 +
        Real.sqrt ((2 * (k : ℝ) - 1) ^ 4 +
          16 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1))) ^ 2) / 4 := rfl

/-- For `2 ≤ k` and every `r : ℕ` (including `r = 0`), the discriminant inside the square root of
`paperQ k r` is strictly positive, so `Real.sqrt` never hits its nonpositive default. -/
theorem paperQ_radicand_pos {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    0 < (2 * (k : ℝ) - 1) ^ 4 + 16 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1) := by
  have hn : 1 - (k : ℝ) ≤ (paperN k r : ℝ) := by
    have h := one_sub_le_paperN hk r
    exact_mod_cast h
  have hmono : 16 * (k : ℝ) * ((k : ℝ) * (1 - (k : ℝ)) + 1) ≤
      16 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1) := by
    nlinarith [sq_nonneg (k : ℝ)]
  have hbase : (2 * (k : ℝ) - 1) ^ 4 + 16 * (k : ℝ) * ((k : ℝ) * (1 - (k : ℝ)) + 1) =
      16 * (k : ℝ) ^ 2 * ((k : ℝ) - 3 / 2) ^ 2 + 4 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 1 := by
    ring
  have hbase_pos :
      0 < 16 * (k : ℝ) ^ 2 * ((k : ℝ) - 3 / 2) ^ 2 + 4 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 1 := by
    positivity
  linarith

/-- `paperQ k r` is always nonnegative. -/
lemma paperQ_nonneg (k r : ℕ) : 0 ≤ paperQ k r := by
  rw [paperQ_def]
  positivity

/-- For `1 ≤ k` and any `r : ℕ`, `paperQ k r` is strictly positive. -/
lemma paperQ_pos {k : ℕ} (hk : 1 ≤ k) (r : ℕ) : 0 < paperQ k r := by
  rw [paperQ_def]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : 0 < (2 * (k : ℝ) - 1) ^ 2 := by nlinarith
  have h2 : 0 ≤ Real.sqrt ((2 * (k : ℝ) - 1) ^ 4 +
      16 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1)) := Real.sqrt_nonneg _
  have hsum : 0 < (2 * (k : ℝ) - 1) ^ 2 + Real.sqrt ((2 * (k : ℝ) - 1) ^ 4 +
      16 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1)) := by linarith
  positivity

/-- For fixed `k ≥ 2`, `paperQ k r` is monotone nondecreasing in `r`. -/
lemma paperQ_mono_right {k : ℕ} (hk : 2 ≤ k) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    paperQ k r₁ ≤ paperQ k r₂ := by
  rw [paperQ_def, paperQ_def]
  have hn : (paperN k r₁ : ℝ) ≤ (paperN k r₂ : ℝ) := by
    have hdiff : paperN k r₂ - paperN k r₁ = ((r₂ : ℤ) - (r₁ : ℤ)) * (2 * (k : ℤ) - 3) := by
      rw [paperN_def, paperN_def]; ring
    have hk' : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have hr' : (r₁ : ℤ) ≤ (r₂ : ℤ) := by exact_mod_cast hr
    have hle : paperN k r₁ ≤ paperN k r₂ := by
      linarith [mul_nonneg (sub_nonneg.mpr hr') (show (0 : ℤ) ≤ 2 * (k : ℤ) - 3 by linarith)]
    exact_mod_cast hle
  have hrad : (2 * (k : ℝ) - 1) ^ 4 + 16 * (k : ℝ) * ((k : ℝ) * (paperN k r₁ : ℝ) + 1) ≤
      (2 * (k : ℝ) - 1) ^ 4 + 16 * (k : ℝ) * ((k : ℝ) * (paperN k r₂ : ℝ) + 1) := by
    nlinarith [sq_nonneg (k : ℝ)]
  have hsqrt := Real.sqrt_le_sqrt hrad
  have hnonneg : 0 ≤ (2 * (k : ℝ) - 1) ^ 2 +
      Real.sqrt ((2 * (k : ℝ) - 1) ^ 4 +
        16 * (k : ℝ) * ((k : ℝ) * (paperN k r₁ : ℝ) + 1)) := by positivity
  nlinarith

/-- Exact algebraic characterization of `paperQ k r < x` for `2 ≤ k` and `0 ≤ x`, eliminating the
nested radical in favor of `√x`. -/
theorem paperQ_lt_iff {k r : ℕ} {x : ℝ} (hk : 2 ≤ k) (hx : 0 ≤ x) :
    paperQ k r < x ↔
      (2 * (k : ℝ) - 1) ^ 2 < 2 * Real.sqrt x ∧
        4 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1) +
          (2 * (k : ℝ) - 1) ^ 2 * Real.sqrt x < x := by
  set M : ℝ := (2 * (k : ℝ) - 1) ^ 2
  set D : ℝ := (2 * (k : ℝ) - 1) ^ 4 + 16 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hM_pos : 0 < M := by dsimp only [M]; nlinarith
  have hD_pos : 0 < D := paperQ_radicand_pos hk r
  have hsqrtD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hQ_eq : paperQ k r = ((M + Real.sqrt D) / 2) ^ 2 := by
    rw [paperQ_def]; dsimp only [M, D]; ring
  have hMD : D = M ^ 2 + 16 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1) := by
    dsimp only [M, D]; ring
  rw [hQ_eq]
  refine ⟨fun hlt ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hlt_sq : ((M + Real.sqrt D) / 2) ^ 2 < Real.sqrt x ^ 2 := by linarith
    have hlt_root : (M + Real.sqrt D) / 2 < Real.sqrt x := by
      nlinarith [Real.sqrt_nonneg x]
    have hdiff_gt : Real.sqrt D < 2 * Real.sqrt x - M := by linarith
    have hsq_diff : D < (2 * Real.sqrt x - M) ^ 2 := by nlinarith
    refine ⟨by linarith, ?_⟩
    nlinarith
  · have hsq_diff : D < (2 * Real.sqrt x - M) ^ 2 := by nlinarith
    have hdiff_gt : Real.sqrt D < 2 * Real.sqrt x - M := by
      nlinarith [Real.sqrt_nonneg D]
    have hlt_root : (M + Real.sqrt D) / 2 < Real.sqrt x := by linarith
    have hlt_sq : ((M + Real.sqrt D) / 2) ^ 2 < Real.sqrt x ^ 2 := by nlinarith
    linarith

/-- Whenever `2 ≤ k` and `paperQ k r < q`, the Weil quadratic threshold
`4k^2 · paperN k r < q - (2k - 1)^2 √q - 4k` holds. -/
theorem mul_paperN_lt_of_paperQ_lt {k r q : ℕ} (hk : 2 ≤ k) (hq : paperQ k r < (q : ℝ)) :
    4 * (k : ℝ) ^ 2 * (paperN k r : ℝ) <
      (q : ℝ) - (2 * (k : ℝ) - 1) ^ 2 * Real.sqrt q - 4 * (k : ℝ) := by
  have ⟨_, h2⟩ := (paperQ_lt_iff hk (Nat.cast_nonneg q)).mp hq
  linarith

/-- Whenever `2 ≤ k` and `paperQ k r < q`, `9 ≤ q` holds automatically (in fact `21 ≤ q`). -/
theorem nine_le_of_paperQ_lt {k r q : ℕ} (hk : 2 ≤ k) (hq : paperQ k r < (q : ℝ)) : 9 ≤ q := by
  have ⟨h1, _⟩ := (paperQ_lt_iff hk (Nat.cast_nonneg q)).mp hq
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h9 : (9 : ℝ) < 2 * Real.sqrt q := by nlinarith
  have hsq : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  have hq_real : (9 : ℝ) ≤ (q : ℝ) := by nlinarith
  exact_mod_cast hq_real

/-- Whenever `3 ≤ k` and `paperQ k r < q`, the greedy prefix-selection bound
`r * (k - 3) < (q - 1) / (2 * k)` holds, ensuring nonempty choices in `C^{2k}_j \ (Y_j ∪ Y'_j)`. -/
theorem mul_sub_three_lt_div_of_paperQ_lt {k r q : ℕ} (hk : 3 ≤ k) (hq : paperQ k r < (q : ℝ)) :
    r * (k - 3) < (q - 1) / (2 * k) := by
  have ⟨h1, h2⟩ := (paperQ_lt_iff (by omega) (Nat.cast_nonneg q)).mp hq
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt_nonneg : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hsq : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  suffices hmul : (r * (k - 3) + 1) * (2 * k) ≤ q - 1 by
    have hle : r * (k - 3) + 1 ≤ (q - 1) / (2 * k) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr hmul
    omega
  suffices hreal : (((r * (k - 3) + 1) * (2 * k) + 1 : ℕ) : ℝ) ≤ (q : ℝ) by
    have hnat : (r * (k - 3) + 1) * (2 * k) + 1 ≤ q := by exact_mod_cast hreal
    omega
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [zero_mul, zero_add, one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
    have h25 : (25 : ℝ) ≤ (2 * (k : ℝ) - 1) ^ 2 := by nlinarith
    have hsq_q : (2 * (k : ℝ) - 1) ^ 2 * (2 * (k : ℝ) - 1) ^ 2 < 4 * (q : ℝ) := by nlinarith
    nlinarith
  · have hr1 : 1 ≤ r := hr
    have hn_ge : ((r * (k - 3) + 1 : ℕ) : ℝ) ≤ (paperN k r : ℝ) := by
      have hid : paperN k r - (((r * (k - 3) + 1 : ℕ) : ℤ)) = ((r : ℤ) - 1) * (k : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one, Nat.cast_ofNat, paperN_def]
        ring
      have hr' : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr1
      have hle_z : ((r * (k - 3) + 1 : ℕ) : ℤ) ≤ paperN k r := by
        linarith [mul_nonneg (sub_nonneg.mpr hr') (Int.natCast_nonneg k)]
      exact_mod_cast hle_z
    push_cast
    have hterm_nn : 0 ≤ (2 * (k : ℝ) - 1) ^ 2 * Real.sqrt q := by positivity
    have hstep : 4 * (k : ℝ) ^ 2 * ((r : ℝ) * ((k : ℝ) - 3) + 1) ≤
        4 * (k : ℝ) ^ 2 * (paperN k r : ℝ) := by
      have hcast : ((r * (k - 3) + 1 : ℕ) : ℝ) = (r : ℝ) * ((k : ℝ) - 3) + 1 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one, Nat.cast_ofNat]
      rw [← hcast]
      exact mul_le_mul_of_nonneg_left hn_ge (by positivity)
    rw [Nat.cast_sub hk, Nat.cast_ofNat]
    nlinarith

private lemma paperQ_lt_of_sq_lt {k r : ℕ} {x : ℝ} (hk : 2 ≤ k) (hr : 1 ≤ r) (hx : 0 ≤ x)
    (hrhs : 0 < x - 4 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1))
    (hsq : ((2 * (k : ℝ) - 1) ^ 2) ^ 2 * x <
      (x - 4 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1)) ^ 2) :
    paperQ k r < x := by
  set M : ℝ := (2 * (k : ℝ) - 1) ^ 2
  set C : ℝ := 4 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_nn : (0 : ℝ) ≤ (paperN k r : ℝ) := by exact_mod_cast paperN_nonneg hk hr
  have hM_pos : 0 < M := by dsimp only [M]; nlinarith
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hx_pos : 0 < x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hprod_sq : (M * Real.sqrt x) ^ 2 < (x - C) ^ 2 := by
    calc (M * Real.sqrt x) ^ 2 = M ^ 2 * Real.sqrt x ^ 2 := by ring
      _ = M ^ 2 * x := by rw [hsqx]
      _ < (x - C) ^ 2 := hsq
  have hprod_lt : M * Real.sqrt x < x - C := by
    nlinarith [mul_nonneg hM_pos.le hsqrt_pos.le]
  have hM_lt : M < Real.sqrt x := by nlinarith
  exact (paperQ_lt_iff hk hx).mpr ⟨by linarith, by linarith⟩

private lemma lt_paperQ_of_sq_lt {k r : ℕ} {x : ℝ} (hk : 2 ≤ k) (hx : 0 ≤ x)
    (hsq : (x - 4 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1)) ^ 2 <
      ((2 * (k : ℝ) - 1) ^ 2) ^ 2 * x) :
    x < paperQ k r := by
  set M : ℝ := (2 * (k : ℝ) - 1) ^ 2
  set C : ℝ := 4 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1)
  set D : ℝ := (2 * (k : ℝ) - 1) ^ 4 + 16 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hM_pos : 0 < M := by dsimp only [M]; nlinarith
  have hD_pos : 0 < D := paperQ_radicand_pos hk r
  have hsqrtD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hprod_sq : (x - C) ^ 2 < (M * Real.sqrt x) ^ 2 := by
    calc (x - C) ^ 2 < M ^ 2 * x := hsq
      _ = M ^ 2 * Real.sqrt x ^ 2 := by rw [hsqx]
      _ = (M * Real.sqrt x) ^ 2 := by ring
  have hsub_lt : x - C < M * Real.sqrt x := by
    nlinarith [mul_nonneg hM_pos.le hsqrt_nn]
  have hMD : D = M ^ 2 + 4 * C := by dsimp only [D, M, C]; ring
  have hdiff_sq : (2 * Real.sqrt x - M) ^ 2 < Real.sqrt D ^ 2 := by nlinarith
  have hdiff_lt : 2 * Real.sqrt x - M < Real.sqrt D := by nlinarith
  have hroot_lt : Real.sqrt x < (M + Real.sqrt D) / 2 := by linarith
  have hQ_eq : paperQ k r = ((M + Real.sqrt D) / 2) ^ 2 := by
    rw [paperQ_def]; dsimp only [M, D]; ring
  rw [hQ_eq, ← hsqx]
  nlinarith

/-- Polynomial upper bound `paperQ k r < 8 * k ^ 4 * r` valid for all `k ≥ 3` and `r ≥ 2`. -/
theorem paperQ_lt_eight_mul {k r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) :
    paperQ k r < 8 * (k : ℝ) ^ 4 * (r : ℝ) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hkn : (k : ℝ) * (paperN k r : ℝ) + 1 <
      2 * (r : ℝ) * (k : ℝ) ^ 2 - 3 * (r : ℝ) * (k : ℝ) := by
    have hid : (2 * (r : ℝ) * (k : ℝ) ^ 2 - 3 * (r : ℝ) * (k : ℝ)) -
        ((k : ℝ) * (paperN k r : ℝ) + 1) = ((k : ℝ) - 1) ^ 2 + ((k : ℝ) - 2) := by
      rw [paperN_def]; push_cast; ring
    nlinarith
  set X : ℝ := 8 * (k : ℝ) ^ 4 * (r : ℝ)
  set P : ℝ := 4 * (k : ℝ) ^ 2 * (r : ℝ) * (2 * (k : ℝ) ^ 2 - 2 * (k : ℝ) + 3)
  have h2k : 0 < 2 * (k : ℝ) ^ 2 - 2 * (k : ℝ) + 3 := by nlinarith
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  have hrhs_gt : P < X - 4 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1) := by
    have h4k : 4 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1) <
        4 * (k : ℝ) * (2 * (r : ℝ) * (k : ℝ) ^ 2 - 3 * (r : ℝ) * (k : ℝ)) :=
      mul_lt_mul_of_pos_left hkn (by positivity)
    have hid :
        X - 4 * (k : ℝ) * (2 * (r : ℝ) * (k : ℝ) ^ 2 - 3 * (r : ℝ) * (k : ℝ)) = P := by
      dsimp only [X, P]; ring
    linarith
  refine paperQ_lt_of_sq_lt (by omega) (by omega) (by dsimp only [X]; positivity)
    (by linarith) ?_
  have hP_sq : P ^ 2 < (X - 4 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1)) ^ 2 := by nlinarith
  have hM_lt : ((2 * (k : ℝ) - 1) ^ 2) ^ 2 < (4 * (k : ℝ) ^ 2 - 4 * (k : ℝ) + 6) ^ 2 := by
    have hpos : 0 < (2 * (k : ℝ) - 1) ^ 2 := by nlinarith
    have hbase : (2 * (k : ℝ) - 1) ^ 2 < 4 * (k : ℝ) ^ 2 - 4 * (k : ℝ) + 6 := by linarith
    nlinarith
  have hstep1 : ((2 * (k : ℝ) - 1) ^ 2) ^ 2 * X <
      (4 * (k : ℝ) ^ 2 - 4 * (k : ℝ) + 6) ^ 2 * X :=
    mul_lt_mul_of_pos_right hM_lt (by dsimp only [X]; positivity)
  have hstep2 : (4 * (k : ℝ) ^ 2 - 4 * (k : ℝ) + 6) ^ 2 * X ≤ P ^ 2 := by
    have hid : P ^ 2 - (4 * (k : ℝ) ^ 2 - 4 * (k : ℝ) + 6) ^ 2 * X =
        16 * (k : ℝ) ^ 4 * (r : ℝ) * ((r : ℝ) - 2) *
          (2 * (k : ℝ) ^ 2 - 2 * (k : ℝ) + 3) ^ 2 := by
      dsimp only [X, P]; ring
    have hnn : 0 ≤ 16 * (k : ℝ) ^ 4 * (r : ℝ) * ((r : ℝ) - 2) *
        (2 * (k : ℝ) ^ 2 - 2 * (k : ℝ) + 3) ^ 2 := by
      have hr_sub : 0 ≤ (r : ℝ) - 2 := by linarith
      positivity
    linarith
  linarith

/-- Sharpness of `2 ≤ r` in `paperQ_lt_eight_mul`: at `r = 1`, `8 * k ^ 4 < paperQ k 1` for every
`k ≥ 3`. -/
theorem eight_mul_lt_paperQ_one {k : ℕ} (hk : 3 ≤ k) :
    8 * (k : ℝ) ^ 4 < paperQ k 1 := by
  refine lt_paperQ_of_sq_lt (by omega) (by positivity) ?_
  set u : ℝ := (k : ℝ) - 3
  have hu : 0 ≤ u := by dsimp only [u]; exact sub_nonneg.mpr (by exact_mod_cast hk)
  have hid : ((2 * (k : ℝ) - 1) ^ 2) ^ 2 * (8 * (k : ℝ) ^ 4) -
      (8 * (k : ℝ) ^ 4 - 4 * (k : ℝ) * ((k : ℝ) * (paperN k 1 : ℝ) + 1)) ^ 2 =
      64 * u ^ 8 + 1344 * u ^ 7 + 12144 * u ^ 6 + 61408 * u ^ 5 + 188792 * u ^ 4 +
        357280 * u ^ 3 + 398000 * u ^ 2 + 228000 * u + 45000 := by
    rw [paperN_one]; push_cast; dsimp only [u]; ring
  have hpos : 0 < 64 * u ^ 8 + 1344 * u ^ 7 + 12144 * u ^ 6 + 61408 * u ^ 5 + 188792 * u ^ 4 +
      357280 * u ^ 3 + 398000 * u ^ 2 + 228000 * u + 45000 := by positivity
  linarith

/-- Polynomial upper bound `paperQ k r < 2 * k ^ 4 * r` valid for all `k ≥ 3` and `r ≥ 33`. -/
theorem paperQ_lt_two_mul {k r : ℕ} (hk : 3 ≤ k) (hr : 33 ≤ r) :
    paperQ k r < 2 * (k : ℝ) ^ 4 * (r : ℝ) := by
  set v : ℝ := (r : ℝ) - 33
  have hv : 0 ≤ v := by dsimp only [v]; exact sub_nonneg.mpr (by exact_mod_cast hr)
  rcases eq_or_lt_of_le hk with rfl | hk4
  · refine paperQ_lt_of_sq_lt (by decide) (by omega) (by positivity) ?_ ?_
    · have hrhs : 2 * ((3 : ℕ) : ℝ) ^ 4 * (r : ℝ) -
          4 * ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (paperN 3 r : ℝ) + 1) = 54 * v + 1842 := by
        rw [paperN_def]; push_cast; dsimp only [v]; ring
      rw [hrhs]; positivity
    · have hdiff : (2 * ((3 : ℕ) : ℝ) ^ 4 * (r : ℝ) -
          4 * ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (paperN 3 r : ℝ) + 1)) ^ 2 -
          ((2 * ((3 : ℕ) : ℝ) - 1) ^ 2) ^ 2 * (2 * ((3 : ℕ) : ℝ) ^ 4 * (r : ℝ)) =
          2916 * v ^ 2 + 97686 * v + 51714 := by
        rw [paperN_def]; push_cast; dsimp only [v]; ring
      have hpos : 0 < 2916 * v ^ 2 + 97686 * v + 51714 := by positivity
      linarith
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk4) with rfl | hk5
    · refine paperQ_lt_of_sq_lt (by decide) (by omega) (by positivity) ?_ ?_
      · have hrhs : 2 * ((4 : ℕ) : ℝ) ^ 4 * (r : ℝ) -
            4 * ((4 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) * (paperN 4 r : ℝ) + 1) = 192 * v + 6512 := by
          rw [paperN_def]; push_cast; dsimp only [v]; ring
        rw [hrhs]; positivity
      · have hdiff : (2 * ((4 : ℕ) : ℝ) ^ 4 * (r : ℝ) -
            4 * ((4 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) * (paperN 4 r : ℝ) + 1)) ^ 2 -
            ((2 * ((4 : ℕ) : ℝ) - 1) ^ 2) ^ 2 * (2 * ((4 : ℕ) : ℝ) ^ 4 * (r : ℝ)) =
            36864 * v ^ 2 + 1271296 * v + 1838848 := by
          rw [paperN_def]; push_cast; dsimp only [v]; ring
        have hpos : 0 < 36864 * v ^ 2 + 1271296 * v + 1838848 := by positivity
        linarith
    · have hk5_real : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk5)
      have hr33 : (33 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hkn : (k : ℝ) * (paperN k r : ℝ) + 1 <
          2 * (r : ℝ) * (k : ℝ) ^ 2 - 3 * (r : ℝ) * (k : ℝ) := by
        have hid : (2 * (r : ℝ) * (k : ℝ) ^ 2 - 3 * (r : ℝ) * (k : ℝ)) -
            ((k : ℝ) * (paperN k r : ℝ) + 1) = ((k : ℝ) - 1) ^ 2 + ((k : ℝ) - 2) := by
          rw [paperN_def]; push_cast; ring
        nlinarith
      set X : ℝ := 2 * (k : ℝ) ^ 4 * (r : ℝ)
      set P : ℝ := 2 * (k : ℝ) ^ 2 * (r : ℝ) * ((k : ℝ) ^ 2 - 4 * (k : ℝ) + 6)
      have hquad : 0 < (k : ℝ) ^ 2 - 4 * (k : ℝ) + 6 := by nlinarith [sq_nonneg ((k : ℝ) - 2)]
      have hP_pos : 0 < P := by dsimp only [P]; positivity
      have hrhs_gt : P < X - 4 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1) := by
        have h4k : 4 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1) <
            4 * (k : ℝ) * (2 * (r : ℝ) * (k : ℝ) ^ 2 - 3 * (r : ℝ) * (k : ℝ)) :=
          mul_lt_mul_of_pos_left hkn (by positivity)
        have hid :
            X - 4 * (k : ℝ) * (2 * (r : ℝ) * (k : ℝ) ^ 2 - 3 * (r : ℝ) * (k : ℝ)) = P := by
          dsimp only [X, P]; ring
        linarith
      refine paperQ_lt_of_sq_lt (by omega) (by omega) (by dsimp only [X]; positivity)
        (by linarith) ?_
      have hP_sq : P ^ 2 < (X - 4 * (k : ℝ) * ((k : ℝ) * (paperN k r : ℝ) + 1)) ^ 2 := by nlinarith
      set u : ℝ := (k : ℝ) - 5
      have hu : 0 ≤ u := by dsimp only [u]; linarith
      have hM_lt : ((2 * (k : ℝ) - 1) ^ 2) ^ 2 < 66 * ((k : ℝ) ^ 2 - 4 * (k : ℝ) + 6) ^ 2 := by
        have hid : 66 * ((k : ℝ) ^ 2 - 4 * (k : ℝ) + 6) ^ 2 - ((2 * (k : ℝ) - 1) ^ 2) ^ 2 =
            50 * u ^ 4 + 504 * u ^ 3 + 1884 * u ^ 2 + 2880 * u + 1425 := by
          dsimp only [u]; ring
        have hpos : 0 < 50 * u ^ 4 + 504 * u ^ 3 + 1884 * u ^ 2 + 2880 * u + 1425 := by positivity
        linarith
      have hstep1 : ((2 * (k : ℝ) - 1) ^ 2) ^ 2 * X <
          66 * ((k : ℝ) ^ 2 - 4 * (k : ℝ) + 6) ^ 2 * X :=
        mul_lt_mul_of_pos_right hM_lt (by dsimp only [X]; positivity)
      have hstep2 : 66 * ((k : ℝ) ^ 2 - 4 * (k : ℝ) + 6) ^ 2 * X ≤ P ^ 2 := by
        have hid : P ^ 2 - 66 * ((k : ℝ) ^ 2 - 4 * (k : ℝ) + 6) ^ 2 * X =
            4 * (k : ℝ) ^ 4 * (r : ℝ) * ((r : ℝ) - 33) *
              ((k : ℝ) ^ 2 - 4 * (k : ℝ) + 6) ^ 2 := by
          dsimp only [X, P]; ring
        have hnn : 0 ≤ 4 * (k : ℝ) ^ 4 * (r : ℝ) * ((r : ℝ) - 33) *
            ((k : ℝ) ^ 2 - 4 * (k : ℝ) + 6) ^ 2 := by
          have hr_sub : 0 ≤ (r : ℝ) - 33 := by linarith
          positivity
        linarith
      linarith

/-- Polynomial upper bound `paperQ k r < 2 * k ^ 4 * r + 1` valid for all `k ≥ 3` and `r ≥ 33`. -/
theorem paperQ_lt_two_mul_add_one {k r : ℕ} (hk : 3 ≤ k) (hr : 33 ≤ r) :
    paperQ k r < 2 * (k : ℝ) ^ 4 * (r : ℝ) + 1 :=
  (paperQ_lt_two_mul hk hr).trans (by linarith)

/-- Sharpness of `33 ≤ r` in `paperQ_lt_two_mul_add_one`: at `(k, r) = (3, 32)`,
`2 * 3 ^ 4 * 32 + 1 < paperQ 3 32`. -/
theorem two_mul_add_one_lt_paperQ_three_thirtyTwo :
    2 * (3 : ℝ) ^ 4 * 32 + 1 < paperQ 3 32 := by
  have h := lt_paperQ_of_sq_lt (k := 3) (r := 32) (x := 2 * (3 : ℝ) ^ 4 * 32 + 1)
    (by decide) (by norm_num) (by rw [paperN_def]; norm_num)
  simpa using h

end ThresholdParameters

/-! ### 2. Shifted cyclotomic coset intersections and Weil Jacobi-sum bounds -/

section CharacterSumBounds

/-- Given units `u₁, u₂ : Rˣ` in a finite commutative ring `R`, an exponent `m : ℕ`, and a shift
`s : R`, `cosetShiftInter u₁ u₂ m s` is the `Finset` of elements `x : R` such that
`x ∈ u₁ · (Rˣ)^m` and `x + s ∈ u₂ · (Rˣ)^m`. -/
noncomputable def cosetShiftInter {R : Type*} [CommRing R] [Fintype R]
    (u₁ u₂ : Rˣ) (m : ℕ) (s : R) : Finset R :=
  @Finset.filter R
    (fun x : R ↦
      (∃ w : Rˣ, ((u₁ * w ^ m : Rˣ) : R) = x) ∧
        (∃ w : Rˣ, ((u₂ * w ^ m : Rˣ) : R) = x + s))
    (Classical.decPred _) univ

lemma cosetShiftInter_def {R : Type*} [CommRing R] [Fintype R]
    (u₁ u₂ : Rˣ) (m : ℕ) (s : R) :
    cosetShiftInter u₁ u₂ m s =
      @Finset.filter R
        (fun x : R ↦
          (∃ w : Rˣ, ((u₁ * w ^ m : Rˣ) : R) = x) ∧
            (∃ w : Rˣ, ((u₂ * w ^ m : Rˣ) : R) = x + s))
        (Classical.decPred _) univ := by
  rfl

@[simp, grind =]
theorem mem_cosetShiftInter {R : Type*} [CommRing R] [Fintype R]
    {u₁ u₂ : Rˣ} {m : ℕ} {s x : R} :
    x ∈ cosetShiftInter u₁ u₂ m s ↔
      (∃ w : Rˣ, ((u₁ * w ^ m : Rˣ) : R) = x) ∧
        (∃ w : Rˣ, ((u₂ * w ^ m : Rˣ) : R) = x + s) := by
  rw [cosetShiftInter_def]
  exact @Finset.mem_filter R _ (Classical.decPred _) univ x |>.trans
    (and_iff_right (mem_univ x))

/-- Cardinality bridge between `cosetShiftInter u₁ u₂ m s` and any `Finset.univ.filter` expression
with an arbitrary decidability instance. -/
theorem card_filter_coset_shift_eq {R : Type*} [CommRing R] [Fintype R]
    (u₁ u₂ : Rˣ) (m : ℕ) (s : R)
    [DecidablePred fun x : R ↦
      (∃ w : Rˣ, ((u₁ * w ^ m : Rˣ) : R) = x) ∧
        (∃ w : Rˣ, ((u₂ * w ^ m : Rˣ) : R) = x + s)] :
    (univ.filter fun x : R ↦
      (∃ w : Rˣ, ((u₁ * w ^ m : Rˣ) : R) = x) ∧
        (∃ w : Rˣ, ((u₂ * w ^ m : Rˣ) : R) = x + s)).card =
      (cosetShiftInter u₁ u₂ m s).card := by
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_cosetShiftInter]

/-- Equivalence between coset membership `x ∈ u · (Fˣ)^m` and `x * u⁻¹` being a nonzero `m`-th
power in `F`. -/
theorem exists_unit_mul_pow_eq_iff {F : Type*} [Field F] (u : Fˣ) {m : ℕ} (hm : 1 ≤ m) (x : F) :
    (∃ w : Fˣ, ((u * w ^ m : Fˣ) : F) = x) ↔
      x ≠ 0 ∧ ∃ y : F, y ^ m = x * ((u⁻¹ : Fˣ) : F) := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨hx, y, hy⟩ ↦ ?_⟩
  · refine ⟨hw ▸ (u * w ^ m).ne_zero, (w : F), ?_⟩
    rw [← hw, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    have hu0 : (u : F) ≠ 0 := u.ne_zero
    calc (w : F) ^ m = (w : F) ^ m * ((u : F) * (u : F)⁻¹) := by
          rw [mul_inv_cancel₀ hu0, mul_one]
      _ = (u : F) * (w : F) ^ m * (u : F)⁻¹ := by ring
  · have hy0 : y ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by omega)] at hy
      exact mul_ne_zero hx u⁻¹.ne_zero hy.symm
    refine ⟨Units.mk0 y hy0, ?_⟩
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, hy, Units.val_inv_eq_inv_val]
    have hu0 : (u : F) ≠ 0 := u.ne_zero
    calc (u : F) * (x * (u : F)⁻¹) = x * ((u : F) * (u : F)⁻¹) := by ring
      _ = x := by rw [mul_inv_cancel₀ hu0, mul_one]

/-- When `g` generates `Fˣ`, coset membership `∃ w : Fˣ, g ^ a * w ^ m = x` coincides with
membership in the coset `g ^ a · Subgroup.zpowers (g ^ m)`. -/
theorem exists_unit_mul_pow_eq_iff_zpowers {F : Type*} [Field F] {g : Fˣ}
    (hg : ∀ v : Fˣ, v ∈ Subgroup.zpowers g) (a m : ℕ) (x : F) :
    (∃ w : Fˣ, ((g ^ a * w ^ m : Fˣ) : F) = x) ↔
      ∃ z ∈ Subgroup.zpowers (g ^ m), ((g ^ a * z : Fˣ) : F) = x := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨z, hz, hzx⟩ ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg w)
    refine ⟨(g ^ m) ^ j, Subgroup.zpow_mem_zpowers (g ^ m) j, ?_⟩
    have hpow : (g ^ j) ^ m = (g ^ m) ^ j := by
      rw [← zpow_natCast (g ^ j) m, ← zpow_mul, mul_comm j (m : ℤ), zpow_mul, zpow_natCast]
    rwa [hpow] at hw
  · obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    refine ⟨g ^ j, ?_⟩
    have hpow : (g ^ j) ^ m = (g ^ m) ^ j := by
      rw [← zpow_natCast (g ^ j) m, ← zpow_mul, mul_comm j (m : ℤ), zpow_mul, zpow_natCast]
    rwa [hpow]

/-- When `g` generates `Fˣ` and `m ∣ |F| - 1`, coset membership `∃ w : Fˣ, g ^ a * w ^ m = x`
coincides with `x = g ^ a * (g ^ m) ^ t` for some `t < (|F| - 1) / m`. -/
theorem exists_unit_mul_pow_eq_iff_pow_range {F : Type*} [Field F] [Fintype F] {g : Fˣ}
    (hg : ∀ v : Fˣ, v ∈ Subgroup.zpowers g) {m : ℕ}
    (hdvd : m ∣ Fintype.card F - 1) (a : ℕ) (x : F) :
    (∃ w : Fˣ, ((g ^ a * w ^ m : Fˣ) : F) = x) ↔
      ∃ t < (Fintype.card F - 1) / m, ((g ^ a * (g ^ m) ^ t : Fˣ) : F) = x := by
  refine ⟨fun h ↦ ?_, fun ⟨t, _, ht⟩ ↦
    ⟨g ^ t, by rw [← pow_mul g t m, mul_comm t m, pow_mul g m t]; exact ht⟩⟩
  obtain ⟨z, hz, hzx⟩ := (exists_unit_mul_pow_eq_iff_zpowers hg a m x).mp h
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  set d := (Fintype.card F - 1) / m
  have hmd : m * d = Fintype.card F - 1 := Nat.mul_div_cancel' hdvd
  have hq1_pos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by rw [hd0, mul_zero] at hmd; omega
  have hd_pow : (g ^ m) ^ d = 1 := by
    classical
    rw [← pow_mul, hmd, ← Fintype.card_units]
    exact pow_card_eq_one
  set t := (j % (d : ℤ)).toNat
  have ht_cast : (t : ℤ) = j % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg j (by omega))
  have ht_lt : t < d := by
    exact_mod_cast ht_cast.trans_lt (Int.emod_lt_of_pos j (by omega))
  refine ⟨t, ht_lt, ?_⟩
  have hzpow : (g ^ m) ^ j = (g ^ m) ^ t := by
    have hdiv := (Int.mul_ediv_add_emod j (d : ℤ)).symm
    conv_lhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hd_pow, one_zpow, one_mul,
      ← ht_cast, zpow_natCast]
  rwa [hzpow] at hzx

private lemma sum_pow_orderPowChar_coset_of_exists {F : Type*} [Field F] [Finite F]
    {m : ℕ} (hm : 1 ≤ m) (hdvd : m ∣ Nat.card F - 1)
    {g : Fˣ} (hg : ∀ v : Fˣ, v ∈ Subgroup.zpowers g) {u : Fˣ} {x : F}
    (hex : ∃ w : Fˣ, ((u * w ^ m : Fˣ) : F) = x) :
    ∑ i ∈ range m, (orderPowChar hm hdvd hg ^ i) (x * ((u⁻¹ : Fˣ) : F)) = (m : ℂ) := by
  obtain ⟨hx, y, hy⟩ := (exists_unit_mul_pow_eq_iff u hm x).mp hex
  exact sum_pow_orderPowChar_of_exists hm hdvd hg (mul_ne_zero hx u⁻¹.ne_zero) ⟨y, hy⟩

private lemma sum_pow_orderPowChar_coset_of_not_exists {F : Type*} [Field F] [Finite F]
    {m : ℕ} (hm : 1 ≤ m) (hdvd : m ∣ Nat.card F - 1)
    {g : Fˣ} (hg : ∀ v : Fˣ, v ∈ Subgroup.zpowers g) {u : Fˣ} {x : F}
    (hnex : ¬ ∃ w : Fˣ, ((u * w ^ m : Fˣ) : F) = x) :
    ∑ i ∈ range m, (orderPowChar hm hdvd hg ^ i) (x * ((u⁻¹ : Fˣ) : F)) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_mul]
    exact sum_eq_zero fun i _ ↦ (orderPowChar hm hdvd hg ^ i).map_zero
  · refine sum_pow_orderPowChar_of_not_exists hm hdvd hg (mul_ne_zero hx u⁻¹.ne_zero) ?_
    exact fun ⟨y, hy⟩ ↦ hnex ((exists_unit_mul_pow_eq_iff u hm x).mpr ⟨hx, y, hy⟩)

/-- **Exact Jacobi-sum identity for shifted coset intersections**: for `m ∣ |F| - 1` (`1 ≤ m`),
cyclic generator `g` of `Fˣ`, units `u₁, u₂ : Fˣ`, and nonzero shift `s : F`,
`m^2 * |cosetShiftInter u₁ u₂ m s|` equals the double character-sum of twisted Jacobi sums
`(χ ^ i) (-s · u₁⁻¹) * (χ ^ j) (s · u₂⁻¹) * jacobiSum (χ ^ i) (χ ^ j)`. -/
theorem card_cosetShiftInter_mul_eq_sum_jacobiSum {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) (hdvd : m ∣ Nat.card F - 1)
    {g : Fˣ} (hg : ∀ v : Fˣ, v ∈ Subgroup.zpowers g)
    (u₁ u₂ : Fˣ) {s : F} (hs : s ≠ 0) :
    (m : ℂ) ^ 2 * ((cosetShiftInter u₁ u₂ m s).card : ℂ) =
      ∑ i ∈ range m, ∑ j ∈ range m,
        (orderPowChar hm hdvd hg ^ i) (-s * ((u₁⁻¹ : Fˣ) : F)) *
          (orderPowChar hm hdvd hg ^ j) (s * ((u₂⁻¹ : Fˣ) : F)) *
          jacobiSum (orderPowChar hm hdvd hg ^ i) (orderPowChar hm hdvd hg ^ j) := by
  classical
  set χ := orderPowChar hm hdvd hg
  have hlhs : (m : ℂ) ^ 2 * ((cosetShiftInter u₁ u₂ m s).card : ℂ) =
      ∑ x : F,
        (∑ i ∈ range m, (χ ^ i) (x * ((u₁⁻¹ : Fˣ) : F))) *
          (∑ j ∈ range m, (χ ^ j) ((x + s) * ((u₂⁻¹ : Fˣ) : F))) := by
    have hterm : ∀ x : F,
        (∑ i ∈ range m, (χ ^ i) (x * ((u₁⁻¹ : Fˣ) : F))) *
          (∑ j ∈ range m, (χ ^ j) ((x + s) * ((u₂⁻¹ : Fˣ) : F))) =
          if x ∈ cosetShiftInter u₁ u₂ m s then (m : ℂ) ^ 2 else 0 := fun x ↦ by
      by_cases h1 : ∃ w : Fˣ, ((u₁ * w ^ m : Fˣ) : F) = x
      · rw [sum_pow_orderPowChar_coset_of_exists hm hdvd hg h1]
        by_cases h2 : ∃ w : Fˣ, ((u₂ * w ^ m : Fˣ) : F) = x + s
        · rw [sum_pow_orderPowChar_coset_of_exists hm hdvd hg h2,
            ite_eq_left (mem_cosetShiftInter.mpr ⟨h1, h2⟩), sq]
        · rw [sum_pow_orderPowChar_coset_of_not_exists hm hdvd hg h2, mul_zero,
            ite_eq_right (fun h ↦ h2 (mem_cosetShiftInter.mp h).2)]
      · rw [sum_pow_orderPowChar_coset_of_not_exists hm hdvd hg h1, zero_mul,
          ite_eq_right (fun h ↦ h1 (mem_cosetShiftInter.mp h).1)]
    rw [Fintype.sum_congr _ _ hterm, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  rw [hlhs]
  have hexpand : ∀ x : F,
      (∑ i ∈ range m, (χ ^ i) (x * ((u₁⁻¹ : Fˣ) : F))) *
        (∑ j ∈ range m, (χ ^ j) ((x + s) * ((u₂⁻¹ : Fˣ) : F))) =
      ∑ i ∈ range m, ∑ j ∈ range m,
        (χ ^ i) (x * ((u₁⁻¹ : Fˣ) : F)) * (χ ^ j) ((x + s) * ((u₂⁻¹ : Fˣ) : F)) := fun x ↦ by
    rw [sum_mul]; simp_rw [mul_sum]
  rw [Fintype.sum_congr _ _ hexpand, sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  have hscale : ∑ x : F,
      (χ ^ i) (x * ((u₁⁻¹ : Fˣ) : F)) * (χ ^ j) ((x + s) * ((u₂⁻¹ : Fˣ) : F)) =
      ∑ y : F,
        (χ ^ i) ((-s * y) * ((u₁⁻¹ : Fˣ) : F)) *
          (χ ^ j) ((-s * y + s) * ((u₂⁻¹ : Fˣ) : F)) :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ (-s) (neg_ne_zero.mpr hs)) _ _ (fun _ ↦ rfl)).symm
  rw [hscale, jacobiSum, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [show (-s * y) * ((u₁⁻¹ : Fˣ) : F) = (-s * ((u₁⁻¹ : Fˣ) : F)) * y by ring,
    show (-s * y + s) * ((u₂⁻¹ : Fˣ) : F) = (s * ((u₂⁻¹ : Fˣ) : F)) * (1 - y) by ring,
    map_mul (χ ^ i), map_mul (χ ^ j)]
  ring

private lemma norm_pow_orderPowChar_apply {F : Type*} [Field F] [Finite F]
    {m : ℕ} (hm : 1 ≤ m) (hdvd : m ∣ Nat.card F - 1)
    {g : Fˣ} (hg : ∀ v : Fˣ, v ∈ Subgroup.zpowers g) (k : ℕ) {z : F} (hz : z ≠ 0) :
    ‖(orderPowChar hm hdvd hg ^ k) z‖ = 1 := by
  have hpow : ((orderPowChar hm hdvd hg ^ k) z) ^ m = 1 := by
    have hz_eq : z = ((Units.mk0 z hz : Fˣ) : F) := rfl
    rw [hz_eq, ← MulChar.pow_apply_coe, ← pow_mul, mul_comm k m, pow_mul,
      orderPowChar_pow_eq_one hm hdvd hg, one_pow, MulChar.one_apply_coe]
  exact Complex.norm_eq_one_of_pow_eq_one hpow (by omega)

/-- **Two-sided Weil error bound for shifted coset intersections**: for `m ∣ |F| - 1` (`1 ≤ m`),
arbitrary units `u₁, u₂ : Fˣ`, and `s ≠ 0`,
`|m^2 * |cosetShiftInter u₁ u₂ m s| - (|F| - 2)| ≤ (m - 1)(m - 2)√|F| + 3(m - 1)`. -/
theorem abs_card_cosetShiftInter_sub_le {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) (hdvd : m ∣ Fintype.card F - 1)
    (u₁ u₂ : Fˣ) {s : F} (hs : s ≠ 0) :
    |(m : ℝ) ^ 2 * ((cosetShiftInter u₁ u₂ m s).card : ℝ) - ((Fintype.card F : ℝ) - 2)| ≤
      ((m : ℝ) - 1) * ((m : ℝ) - 2) * Real.sqrt (Fintype.card F) + 3 * ((m : ℝ) - 1) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hdvd' : m ∣ Nat.card F - 1 := by rwa [Nat.card_eq_fintype_card]
  set χ := orderPowChar hm hdvd' hg
  set z₁ : F := -s * ((u₁⁻¹ : Fˣ) : F)
  set z₂ : F := s * ((u₂⁻¹ : Fˣ) : F)
  have hz₁ : z₁ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hs) u₁⁻¹.ne_zero
  have hz₂ : z₂ ≠ 0 := mul_ne_zero hs u₂⁻¹.ne_zero
  have hexp := card_cosetShiftInter_mul_eq_sum_jacobiSum hm hdvd' hg u₁ u₂ hs
  have hrange : range m = insert 0 (Ico 1 m) := by
    ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
  have h00 : (χ ^ 0) z₁ * (χ ^ 0) z₂ * jacobiSum (χ ^ 0) (χ ^ 0) =
      (Fintype.card F : ℂ) - 2 := by
    classical
    rw [pow_zero, MulChar.one_apply (isUnit_iff_ne_zero.mpr hz₁),
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hz₂), one_mul, one_mul, jacobiSum_one_one]
  set δ : ℝ := (m : ℝ) ^ 2 * ((cosetShiftInter u₁ u₂ m s).card : ℝ) -
    ((Fintype.card F : ℝ) - 2)
  have hsplit : (δ : ℂ) =
      (∑ j ∈ Ico 1 m, (χ ^ 0) z₁ * (χ ^ j) z₂ * jacobiSum (χ ^ 0) (χ ^ j)) +
        (∑ i ∈ Ico 1 m, (χ ^ i) z₁ * (χ ^ 0) z₂ * jacobiSum (χ ^ i) (χ ^ 0)) +
        (∑ i ∈ Ico 1 m, ∑ j ∈ Ico 1 m, (χ ^ i) z₁ * (χ ^ j) z₂ * jacobiSum (χ ^ i) (χ ^ j)) := by
    rw [hrange, sum_insert (by simp)] at hexp
    have hrow0 : ∑ j ∈ insert 0 (Ico 1 m),
        (χ ^ 0) z₁ * (χ ^ j) z₂ * jacobiSum (χ ^ 0) (χ ^ j) =
        ((Fintype.card F : ℂ) - 2) +
          ∑ j ∈ Ico 1 m, (χ ^ 0) z₁ * (χ ^ j) z₂ * jacobiSum (χ ^ 0) (χ ^ j) := by
      rw [sum_insert (by simp), h00]
    have hrows : ∑ i ∈ Ico 1 m, ∑ j ∈ insert 0 (Ico 1 m),
        (χ ^ i) z₁ * (χ ^ j) z₂ * jacobiSum (χ ^ i) (χ ^ j) =
        (∑ i ∈ Ico 1 m, (χ ^ i) z₁ * (χ ^ 0) z₂ * jacobiSum (χ ^ i) (χ ^ 0)) +
          ∑ i ∈ Ico 1 m, ∑ j ∈ Ico 1 m,
            (χ ^ i) z₁ * (χ ^ j) z₂ * jacobiSum (χ ^ i) (χ ^ j) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ sum_insert (by simp)
    rw [hrow0, hrows] at hexp
    dsimp only [δ]
    push_cast
    linear_combination hexp
  change |δ| ≤ _
  rw [← (Complex.norm_real δ).trans (Real.norm_eq_abs δ), hsplit]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · have hnorm1 (k : ℕ) : ‖(χ ^ k) z₁‖ = 1 := norm_pow_orderPowChar_apply hm hdvd' hg k hz₁
    have hnorm2 (k : ℕ) : ‖(χ ^ k) z₂‖ = 1 := norm_pow_orderPowChar_apply hm hdvd' hg k hz₂
    have hb1 : ‖∑ j ∈ Ico 1 m, (χ ^ 0) z₁ * (χ ^ j) z₂ * jacobiSum (χ ^ 0) (χ ^ j)‖ ≤
        (m : ℝ) - 1 := by
      refine (norm_sum_le (Ico 1 m) _).trans ?_
      have hterm : ∀ j ∈ Ico 1 m,
          ‖(χ ^ 0) z₁ * (χ ^ j) z₂ * jacobiSum (χ ^ 0) (χ ^ j)‖ ≤ 1 := fun j hj ↦ by
        rw [mem_Ico] at hj
        rw [norm_mul, norm_mul, hnorm1, hnorm2, pow_zero,
          jacobiSum_one_nontrivial (orderPowChar_pow_ne_one hm hdvd' hg hj.1 hj.2),
          norm_neg, norm_one, mul_one, mul_one]
      refine (sum_le_sum hterm).trans ?_
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hm, Nat.cast_one]
    have hb2 : ‖∑ i ∈ Ico 1 m, (χ ^ i) z₁ * (χ ^ 0) z₂ * jacobiSum (χ ^ i) (χ ^ 0)‖ ≤
        (m : ℝ) - 1 := by
      refine (norm_sum_le (Ico 1 m) _).trans ?_
      have hterm : ∀ i ∈ Ico 1 m,
          ‖(χ ^ i) z₁ * (χ ^ 0) z₂ * jacobiSum (χ ^ i) (χ ^ 0)‖ ≤ 1 := fun i hi ↦ by
        rw [mem_Ico] at hi
        rw [norm_mul, norm_mul, hnorm1, hnorm2, pow_zero,
          MulChar.jacobiSum_nontrivial_one (orderPowChar_pow_ne_one hm hdvd' hg hi.1 hi.2),
          norm_neg, norm_one, mul_one, mul_one]
      refine (sum_le_sum hterm).trans ?_
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hm, Nat.cast_one]
    have hb3 : ‖∑ i ∈ Ico 1 m, ∑ j ∈ Ico 1 m,
        (χ ^ i) z₁ * (χ ^ j) z₂ * jacobiSum (χ ^ i) (χ ^ j)‖ ≤
        ((m : ℝ) - 1) * ((m : ℝ) - 2) * Real.sqrt (Fintype.card F) + ((m : ℝ) - 1) := by
      refine (norm_sum_le (Ico 1 m) _).trans ?_
      have hinner : ∀ i ∈ Ico 1 m,
          ‖∑ j ∈ Ico 1 m, (χ ^ i) z₁ * (χ ^ j) z₂ * jacobiSum (χ ^ i) (χ ^ j)‖ ≤
            ((m : ℝ) - 2) * Real.sqrt (Fintype.card F) + 1 := fun i hi ↦ by
        rw [mem_Ico] at hi
        have hmem : m - i ∈ Ico 1 m := mem_Ico.mpr ⟨by omega, by omega⟩
        rw [← sum_erase_add _ _ hmem]
        refine (norm_add_le _ _).trans ?_
        have hres :
            ‖(χ ^ i) z₁ * (χ ^ (m - i)) z₂ * jacobiSum (χ ^ i) (χ ^ (m - i))‖ = 1 := by
          rw [norm_mul, norm_mul, hnorm1, hnorm2, one_mul, one_mul]
          exact MulChar.norm_jacobiSum_of_mul_eq_one
            (by rw [← pow_add, show i + (m - i) = m by omega, orderPowChar_pow_eq_one hm hdvd' hg])
            (orderPowChar_pow_ne_one hm hdvd' hg hi.1 hi.2)
        rw [hres]
        have herase : ‖∑ j ∈ (Ico 1 m).erase (m - i),
            (χ ^ i) z₁ * (χ ^ j) z₂ * jacobiSum (χ ^ i) (χ ^ j)‖ ≤
            ((m : ℝ) - 2) * Real.sqrt (Fintype.card F) := by
          refine (norm_sum_le ((Ico 1 m).erase (m - i)) _).trans ?_
          have hterm : ∀ j ∈ (Ico 1 m).erase (m - i),
              ‖(χ ^ i) z₁ * (χ ^ j) z₂ * jacobiSum (χ ^ i) (χ ^ j)‖ ≤
                Real.sqrt (Fintype.card F) := fun _ _ ↦ by
            rw [norm_mul, norm_mul, hnorm1, hnorm2, one_mul, one_mul]
            exact MulChar.norm_jacobiSum_le_sqrt_card
              (Or.inl (orderPowChar_pow_ne_one hm hdvd' hg hi.1 hi.2))
          refine (sum_le_sum hterm).trans ?_
          rw [sum_const, nsmul_eq_mul, card_erase_of_mem hmem, Nat.card_Ico, Nat.sub_sub,
            Nat.cast_sub (Nat.succ_le_of_lt hm2)]
          norm_num
        linarith
      refine (sum_le_sum hinner).trans ?_
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
      linarith
    set S₁ : ℂ := ∑ j ∈ Ico 1 m, (χ ^ 0) z₁ * (χ ^ j) z₂ * jacobiSum (χ ^ 0) (χ ^ j)
    set S₂ : ℂ := ∑ i ∈ Ico 1 m, (χ ^ i) z₁ * (χ ^ 0) z₂ * jacobiSum (χ ^ i) (χ ^ 0)
    set S₃ : ℂ := ∑ i ∈ Ico 1 m, ∑ j ∈ Ico 1 m,
      (χ ^ i) z₁ * (χ ^ j) z₂ * jacobiSum (χ ^ i) (χ ^ j)
    have htri1 := norm_add_le (S₁ + S₂) S₃
    have htri2 := norm_add_le S₁ S₂
    linarith

/-- **Weil lower bound for shifted coset intersections**: for `m ∣ |F| - 1` (`1 ≤ m`), arbitrary
units `u₁, u₂ : Fˣ`, and `s ≠ 0`,
`|F| - (m - 1)(m - 2)√|F| - (3m - 1) ≤ m^2 * |cosetShiftInter u₁ u₂ m s|`. -/
theorem card_cosetShiftInter_lower_bound {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) (hdvd : m ∣ Fintype.card F - 1)
    (u₁ u₂ : Fˣ) {s : F} (hs : s ≠ 0) :
    (Fintype.card F : ℝ) - ((m : ℝ) - 1) * ((m : ℝ) - 2) * Real.sqrt (Fintype.card F) -
        (3 * (m : ℝ) - 1) ≤
      (m : ℝ) ^ 2 * ((cosetShiftInter u₁ u₂ m s).card : ℝ) := by
  have habs := (abs_le.mp (abs_card_cosetShiftInter_sub_le hm hdvd u₁ u₂ hs)).1
  linarith

/-- Whenever `m ∣ |F| - 1` (`1 ≤ m`), `s ≠ 0`, and `m^2 * n < |F| - (m - 1)^2 √|F| - 2m`, the
shifted coset intersection `cosetShiftInter u₁ u₂ m s` strictly exceeds `n`. -/
theorem card_cosetShiftInter_gt {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) (hdvd : m ∣ Fintype.card F - 1)
    (u₁ u₂ : Fˣ) {s : F} (hs : s ≠ 0) {n : ℤ}
    (hgt : (m : ℝ) ^ 2 * (n : ℝ) <
      (Fintype.card F : ℝ) - ((m : ℝ) - 1) ^ 2 * Real.sqrt (Fintype.card F) - 2 * (m : ℝ)) :
    n < ((cosetShiftInter u₁ u₂ m s).card : ℤ) := by
  have hlow := card_cosetShiftInter_lower_bound hm hdvd u₁ u₂ hs
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _), one_pow]
    exact_mod_cast (Nat.one_le_of_lt Fintype.one_lt_card)
  have hgap : (Fintype.card F : ℝ) - ((m : ℝ) - 1) ^ 2 * Real.sqrt (Fintype.card F) -
      2 * (m : ℝ) ≤
      (Fintype.card F : ℝ) - ((m : ℝ) - 1) * ((m : ℝ) - 2) * Real.sqrt (Fintype.card F) -
        (3 * (m : ℝ) - 1) := by
    have hid : ((Fintype.card F : ℝ) -
        ((m : ℝ) - 1) * ((m : ℝ) - 2) * Real.sqrt (Fintype.card F) - (3 * (m : ℝ) - 1)) -
        ((Fintype.card F : ℝ) - ((m : ℝ) - 1) ^ 2 * Real.sqrt (Fintype.card F) - 2 * (m : ℝ)) =
        ((m : ℝ) - 1) * (Real.sqrt (Fintype.card F) - 1) := by ring
    have hnn : 0 ≤ ((m : ℝ) - 1) * (Real.sqrt (Fintype.card F) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hm_sq_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hmul_lt : (m : ℝ) ^ 2 * (n : ℝ) <
      (m : ℝ) ^ 2 * (((cosetShiftInter u₁ u₂ m s).card : ℤ) : ℝ) := by
    rw [Int.cast_natCast]
    linarith
  have hreal_lt : (n : ℝ) < (((cosetShiftInter u₁ u₂ m s).card : ℤ) : ℝ) :=
    lt_of_mul_lt_mul_left hmul_lt hm_sq_pos.le
  exact_mod_cast hreal_lt

/-- Filter-cardinality form of the shifted cyclotomic coset intersection bound under the general
quadratic hypothesis `m^2 * n < |F| - (m - 1)^2 √|F| - m` for `2 ≤ m` and `9 ≤ |F|`. -/
theorem card_cyclotomic_shift_inter_gt {F : Type*} [Field F] [Fintype F]
    {g : Fˣ} {m : ℕ} (hm : 2 ≤ m) (hdvd : m ∣ Fintype.card F - 1)
    (a b : ℕ) {s : F} (hs : s ≠ 0) {n : ℤ}
    (hq_gt : (m : ℝ) ^ 2 * (n : ℝ) <
      (Fintype.card F : ℝ) - ((m : ℝ) - 1) ^ 2 * Real.sqrt (Fintype.card F) - (m : ℝ))
    (hq9 : 9 ≤ Fintype.card F)
    [DecidablePred fun x : F ↦
      (∃ w : Fˣ, ((g ^ a * w ^ m : Fˣ) : F) = x) ∧
        (∃ w : Fˣ, ((g ^ b * w ^ m : Fˣ) : F) = x + s)] :
    n < ((univ.filter fun x : F ↦
      (∃ w : Fˣ, ((g ^ a * w ^ m : Fˣ) : F) = x) ∧
        (∃ w : Fˣ, ((g ^ b * w ^ m : Fˣ) : F) = x + s)).card : ℤ) := by
  rw [card_filter_coset_shift_eq]
  have hlow := card_cosetShiftInter_lower_bound (by omega : 1 ≤ m) hdvd (g ^ a) (g ^ b) hs
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrt3 : (3 : ℝ) ≤ Real.sqrt (Fintype.card F) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    have h9 : (9 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq9
    linarith
  have hgap : (Fintype.card F : ℝ) - ((m : ℝ) - 1) ^ 2 * Real.sqrt (Fintype.card F) - (m : ℝ) ≤
      (Fintype.card F : ℝ) - ((m : ℝ) - 1) * ((m : ℝ) - 2) * Real.sqrt (Fintype.card F) -
        (3 * (m : ℝ) - 1) := by
    have hid : ((Fintype.card F : ℝ) -
        ((m : ℝ) - 1) * ((m : ℝ) - 2) * Real.sqrt (Fintype.card F) - (3 * (m : ℝ) - 1)) -
        ((Fintype.card F : ℝ) - ((m : ℝ) - 1) ^ 2 * Real.sqrt (Fintype.card F) - (m : ℝ)) =
        ((m : ℝ) - 1) * (Real.sqrt (Fintype.card F) - 3) + ((m : ℝ) - 2) := by ring
    have hnn : 0 ≤ ((m : ℝ) - 1) * (Real.sqrt (Fintype.card F) - 3) + ((m : ℝ) - 2) :=
      add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  have hm_sq_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hmul_lt : (m : ℝ) ^ 2 * (n : ℝ) <
      (m : ℝ) ^ 2 * (((cosetShiftInter (g ^ a) (g ^ b) m s).card : ℤ) : ℝ) := by
    rw [Int.cast_natCast]
    linarith
  have hreal_lt : (n : ℝ) < (((cosetShiftInter (g ^ a) (g ^ b) m s).card : ℤ) : ℝ) :=
    lt_of_mul_lt_mul_left hmul_lt hm_sq_pos.le
  exact_mod_cast hreal_lt

/-- **Shifted cyclotomic coset intersection bound under `paperQ k r < |F|`**: for `2 ≤ k`,
`(2 * k) ∣ |F| - 1`, arbitrary coset exponents `a, b : ℕ`, `s ≠ 0`, and `paperQ k r < |F|`,
`paperN k r < |cosetShiftInter (g ^ a) (g ^ b) (2 * k) s|`. -/
theorem card_coset_shift_inter_gt_paperN {F : Type*} [Field F] [Fintype F]
    (g : Fˣ) {k : ℕ} (hk : 2 ≤ k) (hdvd : 2 * k ∣ Fintype.card F - 1)
    (a b r : ℕ) {s : F} (hs : s ≠ 0) (hq : paperQ k r < (Fintype.card F : ℝ)) :
    paperN k r < ((cosetShiftInter (g ^ a) (g ^ b) (2 * k) s).card : ℤ) := by
  refine card_cosetShiftInter_gt (by omega) hdvd (g ^ a) (g ^ b) hs ?_
  have hmul := mul_paperN_lt_of_paperQ_lt hk hq
  push_cast
  linarith

/-- `Finset.filter` interface for `card_coset_shift_inter_gt_paperN`: given arbitrary finite sets
`C₁, C₂ : Finset F` representing the `a`-th and `b`-th cyclotomic cosets of order `2k` (`2 ≤ k`,
`2k ∣ |F| - 1`), if `s ≠ 0` and `paperQ k r < |F|`, then
`paperN k r < |(C₁.filter fun x ↦ x + s ∈ C₂)|`. -/
theorem card_filter_shift_mem_gt_paperN {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {g : Fˣ} {k : ℕ} (hk : 2 ≤ k) (hdvd : 2 * k ∣ Fintype.card F - 1)
    {a b : ℕ} (r : ℕ) {C₁ C₂ : Finset F}
    (hC₁ : ∀ x : F, x ∈ C₁ ↔ ∃ w : Fˣ, ((g ^ a * w ^ (2 * k) : Fˣ) : F) = x)
    (hC₂ : ∀ x : F, x ∈ C₂ ↔ ∃ w : Fˣ, ((g ^ b * w ^ (2 * k) : Fˣ) : F) = x)
    {s : F} (hs : s ≠ 0) (hq : paperQ k r < (Fintype.card F : ℝ)) :
    paperN k r < ((C₁.filter fun x ↦ x + s ∈ C₂).card : ℤ) := by
  have heq : (C₁.filter fun x ↦ x + s ∈ C₂) = cosetShiftInter (g ^ a) (g ^ b) (2 * k) s := by
    ext x
    rw [mem_filter, mem_cosetShiftInter, hC₁ x, hC₂ (x + s)]
  rw [heq]
  exact card_coset_shift_inter_gt_paperN g hk hdvd a b r hs hq

end CharacterSumBounds

/-! ### 3. Concrete sharpness and intended-domain benchmarks -/

section Benchmarks

/-- Over `ZMod 5` with `m = 2`, `u₁ = u₂ = 1`, and `s = 1`, no nonzero square `x ∈ {1, 4}` has
`x + 1 ∈ {1, 4}`, so `cosetShiftInter 1 1 2 1` is empty. -/
theorem card_cosetShiftInter_zmod_five :
    (cosetShiftInter (1 : (ZMod 5)ˣ) (1 : (ZMod 5)ˣ) 2 (1 : ZMod 5)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro x hx
  rw [mem_cosetShiftInter] at hx
  obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := hx
  have h1 : (w₁ : ZMod 5) ^ 2 = x := by simpa using hw₁
  have h2 : (w₂ : ZMod 5) ^ 2 = x + 1 := by simpa using hw₂
  have : Fact (1 < 5) := ⟨by decide⟩
  have hy₁ : (w₁ : ZMod 5) ≠ 0 := w₁.isUnit.ne_zero
  have hy₂ : (w₂ : ZMod 5) ≠ 0 := w₂.isUnit.ne_zero
  set y₁ : ZMod 5 := (w₁ : ZMod 5)
  set y₂ : ZMod 5 := (w₂ : ZMod 5)
  change y₁ ^ 2 = x at h1
  change y₂ ^ 2 = x + 1 at h2
  change y₁ ≠ 0 at hy₁
  change y₂ ≠ 0 at hy₂
  clear_value y₁ y₂
  clear hw₁ hw₂ w₁ w₂
  revert x y₁ y₂ h1 h2 hy₁ hy₂
  decide

/-- Sharpness of `abs_card_cosetShiftInter_sub_le`: over `ZMod 5` at `m = 2`, `u₁ = u₂ = 1`,
`s = 1`, both the actual error `|m^2 * |X| - (q - 2)|` and the Weil bound
`(m - 1)(m - 2)√q + 3(m - 1)` evaluate to `3`. -/
theorem abs_card_cosetShiftInter_zmod_five_eq :
    |((2 : ℕ) : ℝ) ^ 2 *
        ((cosetShiftInter (1 : (ZMod 5)ˣ) (1 : (ZMod 5)ˣ) 2 (1 : ZMod 5)).card : ℝ) -
        ((Fintype.card (ZMod 5) : ℝ) - 2)| =
      (((2 : ℕ) : ℝ) - 1) * (((2 : ℕ) : ℝ) - 2) * Real.sqrt (Fintype.card (ZMod 5)) +
        3 * (((2 : ℕ) : ℝ) - 1) := by
  rw [card_cosetShiftInter_zmod_five, ZMod.card 5]
  norm_num

/-- At `(k, r) = (3, 1)`, the smallest prime `q ≡ 7 (mod 12)` exceeding `paperQ 3 1 ≈ 717.79` is
`q = 727`. -/
theorem paperQ_three_one_lt_727 : paperQ 3 1 < (727 : ℝ) :=
  paperQ_lt_of_sq_lt (by decide) (by decide) (by norm_num)
    (by rw [paperN_one]; norm_num) (by rw [paperN_one]; norm_num)

/-- Intended-domain inhabitation witness at `(k, r) = (3, 1)` over `ZMod 727` (`727 ≡ 7 (mod 12)`):
for every unit `g : (ZMod 727)ˣ`, coset indices `a, b : ℕ`, and nonzero shift `s : ZMod 727`, the
shifted order-`6` coset intersection has cardinality strictly greater than `paperN 3 1 = 1`. -/
theorem one_lt_card_cosetShiftInter_zmod_727 (g : (ZMod 727)ˣ) (a b : ℕ)
    {s : ZMod 727} (hs : s ≠ 0) :
    1 < (cosetShiftInter (g ^ a) (g ^ b) 6 s).card := by
  have : Fact (Nat.Prime 727) := ⟨by norm_num⟩
  have hdvd : 2 * 3 ∣ Fintype.card (ZMod 727) - 1 := by
    rw [ZMod.card 727]; decide
  have hq : paperQ 3 1 < (Fintype.card (ZMod 727) : ℝ) := by
    rw [ZMod.card 727]; exact paperQ_three_one_lt_727
  have hgt := card_coset_shift_inter_gt_paperN g (by decide : 2 ≤ 3) hdvd a b 1 hs hq
  rw [paperN_one] at hgt
  have hlt : 1 < (cosetShiftInter (g ^ a) (g ^ b) (2 * 3) s).card :=
    Int.ofNat_lt.mp hgt
  simpa only [show 2 * 3 = 6 from rfl] using hlt

end Benchmarks

end Papers.arxiv_2408_12412

end
