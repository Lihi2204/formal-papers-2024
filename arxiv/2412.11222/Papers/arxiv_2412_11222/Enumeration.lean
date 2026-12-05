module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AJ Bu, Doron Zeilberger, "A Short Proof
   that the number of $(a,b)$-parking functions of length n $a(a+bn)^{n-1}$", arXiv:2412.11222,
   https://arxiv.org/abs/2412.11222. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11222.OneDeletionBijection
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic Recurrence and Closed-Form Enumeration (`arxiv-2412.11222`)

This module formalizes the algebraic binomial recurrence and closed-form enumeration theorem from
AJ Bu and Doron Zeilberger, *A Short Proof that the number of $(a,b)$-parking functions of
length $n$ is $a(a+bn)^{n-1}$* (`arXiv:2412.11222`, lines 56 and 67–75).

We establish the Footnote 1 binomial identity over an arbitrary commutative ring `R`, specialize it
to `ℤ`, `ℚ`, and `ℝ` (with integer powers on `ℚ` and `ℝ` when `a + b * n - 1 ≠ 0`), deduce the
closed-form enumeration `abParkingCount n a b = a * (a + b * n) ^ (n - 1)` for `1 ≤ n` (and the
piecewise formula including `n = 0`) by applying `abParkingCount_unique` to the integer recurrence,
transfer the count to `Combinatorics.uParkingFunctions`, cast the closed form to `ℚ` and `ℝ`, and
record sharp boundary counterexamples at `a + b * n - 1 = 0`, `a = 0`, and `(n, a) = (0, 0)`.

## Main declarations

* `Papers.arxiv_2412_11222.abFormula_recurrence_ring`,
  `Papers.arxiv_2412_11222.abFormula_recurrence_int`,
  `Papers.arxiv_2412_11222.abFormula_recurrence_rat`,
  `Papers.arxiv_2412_11222.abFormula_recurrence_real`:
  algebraic binomial recurrence identities over commutative rings, `ℤ`, `ℚ`, and `ℝ`.
* `Papers.arxiv_2412_11222.abParkingCount_eq_piecewise`,
  `Papers.arxiv_2412_11222.abParkingCount_eq`,
  `Papers.arxiv_2412_11222.card_uParkingFunctions_ab`,
  `Papers.arxiv_2412_11222.abParkingCount_eq_rat`,
  `Papers.arxiv_2412_11222.abParkingCount_eq_real`:
  closed-form enumeration of $(a, b)$-parking functions in `ℕ`, `ℚ`, and `ℝ`.
* `Papers.arxiv_2412_11222.counterexample_recurrence_sum_a1_b0`,
  `Papers.arxiv_2412_11222.counterexample_bijection_a0`,
  `Papers.arxiv_2412_11222.counterexample_p_recurrence_a0`,
  `Papers.arxiv_2412_11222.counterexample_zero_zero`:
  sharpness counterexamples on canonical carriers at degenerate boundary parameters.

## Source correspondence

* `main.tex` (lines 56 and 67–75, Footnote 1):
  algebraic binomial recurrence for `a(a + b * n)^(n - 1)`, inductive proof that
  `p(n, a, b) = a(a + b * n)^(n - 1)`, and boundary conditions.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_11222

/-! ### Algebraic binomial recurrence identities -/

/-- Algebraic binomial recurrence identity over a commutative ring `R` for `1 ≤ n`:
`a * (a + b * n) ^ (n - 1)` equals `1` plus the sum over `r < n` of
`Nat.choose n r * (a + b * r - 1) * (a + b * n - 1) ^ (n - r - 1)`. -/
theorem abFormula_recurrence_ring {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (a b : R) :
    a * (a + b * n) ^ (n - 1) =
      1 + ∑ r ∈ Finset.range n,
        (Nat.choose n r : R) * (a + b * r - 1) * (a + b * n - 1) ^ (n - r - 1) := by
  let x : R := a + b * n - 1
  have hterm : ∀ r ∈ Finset.range n,
      (Nat.choose n r : R) * (a + b * r - 1) * x ^ (n - r - 1) =
        (Nat.choose n r : R) * x ^ (n - r) -
          (b * n) * ((Nat.choose (n - 1) r : R) * x ^ ((n - 1) - r)) := by
    intro r hr
    have hrn : r < n := Finset.mem_range.mp hr
    have hsplit : a + b * r - 1 = x - b * ((n - r : ℕ) : R) := by
      rw [Nat.cast_sub hrn.le]
      dsimp only [x]
      ring
    have hpow1 : x * x ^ (n - r - 1) = x ^ (n - r) := by
      rw [← pow_succ', show n - r - 1 + 1 = n - r by omega]
    have hpow2 : (n - r - 1 : ℕ) = (n - 1) - r := by omega
    have hchoose : ((n - r : ℕ) : R) * (Nat.choose n r : R) =
        (n : R) * (Nat.choose (n - 1) r : R) := by
      have hnat : (n - r) * Nat.choose n r = n * Nat.choose (n - 1) r := by
        have hcm := Nat.choose_mul_succ_eq (n - 1) r
        rw [Nat.sub_add_cancel hn] at hcm
        rw [mul_comm, ← hcm, mul_comm]
      rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]
    rw [hsplit]
    calc (Nat.choose n r : R) * (x - b * ((n - r : ℕ) : R)) * x ^ (n - r - 1)
        = (Nat.choose n r : R) * (x * x ^ (n - r - 1)) -
            b * (((n - r : ℕ) : R) * (Nat.choose n r : R)) * x ^ (n - r - 1) := by ring
      _ = (Nat.choose n r : R) * x ^ (n - r) -
            (b * n) * ((Nat.choose (n - 1) r : R) * x ^ ((n - 1) - r)) := by
          rw [hpow1, hchoose, hpow2]
          ring
  have hsum1 : 1 + ∑ r ∈ Finset.range n, (Nat.choose n r : R) * x ^ (n - r) = (x + 1) ^ n := by
    have hbin : (1 + x) ^ n =
        ∑ r ∈ Finset.range (n + 1), (1 : R) ^ r * x ^ (n - r) * (Nat.choose n r : R) :=
      add_pow 1 x n
    rw [Finset.sum_range_succ] at hbin
    simp only [one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
      mul_one] at hbin
    have hcomm : ∑ r ∈ Finset.range n, x ^ (n - r) * (Nat.choose n r : R) =
        ∑ r ∈ Finset.range n, (Nat.choose n r : R) * x ^ (n - r) :=
      Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hcomm, add_comm _ 1, add_comm 1 x] at hbin
    exact hbin.symm
  have hsum2 :
      ∑ r ∈ Finset.range n, (b * n) * ((Nat.choose (n - 1) r : R) * x ^ ((n - 1) - r)) =
        (b * n) * (x + 1) ^ (n - 1) := by
    rw [← Finset.mul_sum]
    congr 1
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    have hbin : (1 + x) ^ (n - 1) =
        ∑ r ∈ Finset.range ((n - 1) + 1),
          (1 : R) ^ r * x ^ ((n - 1) - r) * (Nat.choose (n - 1) r : R) :=
      add_pow 1 x (n - 1)
    simp only [one_pow, one_mul] at hbin
    rw [← hn_eq] at hbin
    rw [add_comm x 1, hbin]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  change a * (a + b * n) ^ (n - 1) =
    1 + ∑ r ∈ Finset.range n, (Nat.choose n r : R) * (a + b * r - 1) * x ^ (n - r - 1)
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← add_sub_assoc, hsum1, hsum2]
  have hpow_n : (x + 1) ^ n = (x + 1) * (x + 1) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hx1 : x + 1 = a + b * n := by dsimp only [x]; ring
  rw [hpow_n, hx1]
  ring

/-- Algebraic binomial recurrence identity over `ℤ` for `1 ≤ n`. -/
theorem abFormula_recurrence_int {n : ℕ} (hn : 1 ≤ n) (a b : ℤ) :
    a * (a + b * n) ^ (n - 1) =
      1 + ∑ r ∈ Finset.range n,
        (Nat.choose n r : ℤ) * (a + b * r - 1) * (a + b * n - 1) ^ (n - r - 1) :=
  abFormula_recurrence_ring hn a b

private lemma abFormula_recurrence_field {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {a b : K} (hne : a + b * n - 1 ≠ 0) :
    a * (a + b * n) ^ ((n : ℤ) - 1) =
      ∑ r ∈ Finset.range (n + 1),
        (Nat.choose n r : K) * (a + b * r - 1) * (a + b * n - 1) ^ ((n : ℤ) - r - 1) := by
  have hring := abFormula_recurrence_ring hn a b
  have hpow_lhs : (a + b * n) ^ ((n : ℤ) - 1) = (a + b * n) ^ (n - 1) := by
    rw [← Nat.cast_one, ← Nat.cast_sub hn, zpow_natCast]
  rw [Finset.sum_range_succ]
  have hlast :
      (Nat.choose n n : K) * (a + b * (n : ℕ) - 1) *
          (a + b * n - 1) ^ ((n : ℤ) - (n : ℕ) - 1) = 1 := by
    simp only [Nat.choose_self, Nat.cast_one, one_mul, sub_self, zero_sub, zpow_neg_one]
    exact mul_inv_cancel₀ hne
  have hrest :
      ∑ r ∈ Finset.range n,
        (Nat.choose n r : K) * (a + b * r - 1) * (a + b * n - 1) ^ ((n : ℤ) - r - 1) =
      ∑ r ∈ Finset.range n,
        (Nat.choose n r : K) * (a + b * r - 1) * (a + b * n - 1) ^ (n - r - 1) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r < n := Finset.mem_range.mp hr
    have hexp : (n : ℤ) - (r : ℕ) - 1 = ((n - r - 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
  rw [hpow_lhs, hlast, hrest, add_comm _ 1]
  exact hring

/-- Algebraic binomial recurrence identity over `ℚ` with integer exponents for `1 ≤ n` and
`a + b * n - 1 ≠ 0`. -/
theorem abFormula_recurrence_rat {n : ℕ} (hn : 1 ≤ n) {a b : ℚ} (hne : a + b * n - 1 ≠ 0) :
    a * (a + b * n) ^ ((n : ℤ) - 1) =
      ∑ r ∈ Finset.range (n + 1),
        (Nat.choose n r : ℚ) * (a + b * r - 1) * (a + b * n - 1) ^ ((n : ℤ) - r - 1) :=
  abFormula_recurrence_field hn hne

/-- Algebraic binomial recurrence identity over `ℝ` with integer exponents for `1 ≤ n` and
`a + b * n - 1 ≠ 0`. -/
theorem abFormula_recurrence_real {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hne : a + b * n - 1 ≠ 0) :
    a * (a + b * n) ^ ((n : ℤ) - 1) =
      ∑ r ∈ Finset.range (n + 1),
        (Nat.choose n r : ℝ) * (a + b * r - 1) * (a + b * n - 1) ^ ((n : ℤ) - r - 1) :=
  abFormula_recurrence_field hn hne

/-! ### Closed-form enumeration theorems -/

/-- Piecewise closed-form formula for the number of $(a, b)$-parking functions of length `n`:
`1` when `n = 0`, and `a * (a + b * n) ^ (n - 1)` when `1 ≤ n`. -/
theorem abParkingCount_eq_piecewise (n a b : ℕ) :
    abParkingCount n a b = if n = 0 then 1 else a * (a + b * n) ^ (n - 1) := by
  let q : ℕ → ℕ → ℕ → ℕ := fun m x y ↦ if m = 0 then 1 else x * (x + y * m) ^ (m - 1)
  have h0 : ∀ x y, q 0 x y = 1 := fun _ _ ↦ rfl
  have ha0 : ∀ m y, 1 ≤ m → q m 0 y = 0 := fun m y hm ↦ by
    dsimp only [q]
    rw [ite_eq_right (by omega), zero_mul]
  have hrec : ∀ m x y, 1 ≤ m → 1 ≤ x →
      q m x y = ∑ r ∈ Finset.range (m + 1), Nat.choose m r * q (m - r) (x + y * r - 1) y := by
    intro m x y hm hx
    dsimp only [q]
    rw [ite_eq_right (by omega), Finset.sum_range_succ, Nat.sub_self, ite_eq_left rfl,
      Nat.choose_self, mul_one]
    have hsum :
        ∑ r ∈ Finset.range m,
          Nat.choose m r *
            (if m - r = 0 then 1
            else (x + y * r - 1) * ((x + y * r - 1) + y * (m - r)) ^ (m - r - 1)) =
        ∑ r ∈ Finset.range m,
          Nat.choose m r * ((x + y * r - 1) * (x + y * m - 1) ^ (m - r - 1)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm : r < m := Finset.mem_range.mp hr
      rw [ite_eq_right (by omega)]
      have hbase : (x + y * r - 1) + y * (m - r) = x + y * m - 1 := by
        have hmul : y * r + y * (m - r) = y * m := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hrm.le]
        omega
      rw [hbase]
    rw [hsum]
    apply (@Nat.cast_inj ℤ _ _).mp
    push_cast
    have hint := abFormula_recurrence_int hm (x : ℤ) (y : ℤ)
    rw [add_comm _ (1 : ℤ)]
    refine hint.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 : 1 ≤ x + y * r := by omega
    have h2 : 1 ≤ x + y * m := by omega
    rw [Nat.cast_sub h1, Nat.cast_sub h2]
    push_cast
    ring
  exact (abParkingCount_unique q h0 ha0 hrec n a b).symm

/-- Closed-form enumeration of $(a, b)$-parking functions of positive length `1 ≤ n`:
`abParkingCount n a b = a * (a + b * n) ^ (n - 1)`. -/
theorem abParkingCount_eq {n : ℕ} (hn : 1 ≤ n) (a b : ℕ) :
    abParkingCount n a b = a * (a + b * n) ^ (n - 1) := by
  rw [abParkingCount_eq_piecewise, ite_eq_right (by omega)]

/-- Cardinality of `Combinatorics.uParkingFunctions` for the arithmetic progression
`i ↦ a + i.1 * b` when `1 ≤ n`. -/
theorem card_uParkingFunctions_ab {n : ℕ} (hn : 1 ≤ n) (a b : ℕ) :
    (Combinatorics.uParkingFunctions (fun i : Fin n ↦ a + i.1 * b)).card =
      a * (a + b * n) ^ (n - 1) := by
  rw [← abThreshold_def n a b, ← abParkingFunctions_def n a b, ← abParkingCount_def n a b,
    abParkingCount_eq hn a b]

private lemma abParkingCount_eq_field {K : Type*} [Field K] [CharZero K] {n a b : ℕ}
    (hna : 1 ≤ n ∨ 1 ≤ a) :
    (abParkingCount n a b : K) =
      (a : K) * ((a : K) + (b : K) * (n : K)) ^ ((n : ℤ) - 1) := by
  rcases hna with hn | ha
  · have hzpow : ((a : K) + (b : K) * (n : K)) ^ ((n : ℤ) - 1) =
        ((a : K) + (b : K) * (n : K)) ^ (n - 1) := by
      rw [← Nat.cast_one, ← Nat.cast_sub hn, zpow_natCast]
    rw [abParkingCount_eq hn a b, hzpow]
    push_cast
    rfl
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [abParkingCount_zero_left]
      simp only [Nat.cast_zero, mul_zero, add_zero, zero_sub, zpow_neg_one, Nat.cast_one]
      have ha0 : (a : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (mul_inv_cancel₀ ha0).symm
    · have hzpow : ((a : K) + (b : K) * (n : K)) ^ ((n : ℤ) - 1) =
          ((a : K) + (b : K) * (n : K)) ^ (n - 1) := by
        rw [← Nat.cast_one, ← Nat.cast_sub hn, zpow_natCast]
      rw [abParkingCount_eq hn a b, hzpow]
      push_cast
      rfl

/-- Closed-form formula for `abParkingCount n a b` in `ℚ` whenever `1 ≤ n ∨ 1 ≤ a`. -/
theorem abParkingCount_eq_rat {n a b : ℕ} (hna : 1 ≤ n ∨ 1 ≤ a) :
    (abParkingCount n a b : ℚ) =
      (a : ℚ) * ((a : ℚ) + (b : ℚ) * (n : ℚ)) ^ ((n : ℤ) - 1) :=
  abParkingCount_eq_field hna

/-- Closed-form formula for `abParkingCount n a b` in `ℝ` whenever `1 ≤ n ∨ 1 ≤ a`. -/
theorem abParkingCount_eq_real {n a b : ℕ} (hna : 1 ≤ n ∨ 1 ≤ a) :
    (abParkingCount n a b : ℝ) =
      (a : ℝ) * ((a : ℝ) + (b : ℝ) * (n : ℝ)) ^ ((n : ℤ) - 1) :=
  abParkingCount_eq_field hna

/-! ### Boundary counterexamples on canonical carriers -/

/-- Counterexample showing that the unsplit integer-power recurrence sum over `0 ≤ r ≤ n` fails
when `a + b * n - 1 = 0`, specifically at `(n, a, b) = (2, 1, 0)` over `ℚ`. -/
theorem counterexample_recurrence_sum_a1_b0 :
    ((1 : ℚ) * ((1 : ℚ) + 0 * 2) ^ ((2 : ℤ) - 1)) ≠
      ∑ r ∈ Finset.range 3,
        (Nat.choose 2 r : ℚ) * ((1 : ℚ) + 0 * r - 1) *
          ((1 : ℚ) + 0 * 2 - 1) ^ ((2 : ℤ) - r - 1) := by
  norm_num [Finset.sum_range_succ]

/-- Counterexample showing that the $1$-deletion bijection fails when `a = 0`: at
`(n, a, b, r) = (1, 0, 1, 1)`, `abParkingWithOnes 1 0 1 1` is empty while the target product has
cardinality `1`. -/
theorem counterexample_bijection_a0 :
    IsEmpty (abParkingWithOnes 1 0 1 1) ∧
      ((Finset.powersetCard 1 (Finset.univ : Finset (Fin 1))) ×ˢ
        abParkingFunctions 0 (0 + 1 * 1 - 1) 1).card = 1 := by
  refine ⟨⟨fun x ↦ ?_⟩, ?_⟩
  · have hx := (isABParkingFunction_iff.mp (mem_abParkingWithOnes.mp x.2).1)
    have h1 := hx.1 (Tuple.sort x.1 0)
    have h2 := hx.2 0
    simp only [Function.comp_apply, Fin.val_zero, zero_mul, add_zero] at h2
    omega
  · rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Nat.choose_self, one_mul, ← abParkingCount_def, abParkingCount_zero_left]

/-- Counterexample showing that the combinatorial recurrence for `abParkingCount` fails at `a = 0`
(specifically at `(n, a, b) = (1, 0, 1)`), necessitating the boundary condition
`abParkingCount n 0 b = 0` for `1 ≤ n`. -/
theorem counterexample_p_recurrence_a0 :
    abParkingCount 1 0 1 ≠
      Nat.choose 1 0 *
        Set.ncard {x : Fin 1 → ℤ |
          (∀ i, 1 ≤ x i) ∧ ∀ i, (x ∘ Tuple.sort x) i ≤ (-1 : ℤ) + i.1 * 1} +
      Nat.choose 1 1 * abParkingCount 0 (0 + 1 * 1 - 1) 1 := by
  have hempty :
      {x : Fin 1 → ℤ |
        (∀ i, 1 ≤ x i) ∧ ∀ i, (x ∘ Tuple.sort x) i ≤ (-1 : ℤ) + i.1 * 1} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_forall, not_le]
    intro hpos
    refine ⟨0, ?_⟩
    have hsort : Tuple.sort x 0 = 0 := Subsingleton.elim _ _
    have hx0 : 1 ≤ x 0 := hpos 0
    simp only [Function.comp_apply, hsort, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
    omega
  rw [hempty, Set.ncard_empty, abParkingCount_zero_mid le_rfl 1, abParkingCount_zero_left]
  norm_num

/-- Counterexample showing that `abParkingCount 0 0 1 = 1` whereas the rational closed-form
expression `a * (a + b * n) ^ ((n : ℤ) - 1)` evaluates to `0` at `(n, a, b) = (0, 0, 1)`. -/
theorem counterexample_zero_zero :
    (abParkingCount 0 0 1 : ℚ) = 1 ∧
      ((0 : ℚ) * ((0 : ℚ) + 1 * 0) ^ ((0 : ℤ) - 1)) = 0 := by
  refine ⟨?_, zero_mul _⟩
  rw [abParkingCount_zero_left, Nat.cast_one]

end Papers.arxiv_2412_11222
