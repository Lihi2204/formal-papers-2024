module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Segun Olofin Akerele, Robert
   Frontczak, "Convolutions of second order sequences: A direct approach", arXiv:2409.14358
   (v1), https://arxiv.org/abs/2409.14358. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14358.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Specialized Second-Order Sequence and Chebyshev Polynomial Convolutions

This module formalizes all classical background convolution identities of Section 1 and all
specialized Lucas, Fibonacci, Pell, Jacobsthal, balancing, and Chebyshev polynomial convolution
identities of Section 2 of Adegoke, Akerele, and Frontczak (`arXiv:2409.14358v1`).

## Main declarations

* Classical Section 1 convolutions (`main.tex:105–124`):
  `Papers.arxiv_2409_14358.conv_fib_fib`, `Papers.arxiv_2409_14358.conv_fib_fib_div`,
  `Papers.arxiv_2409_14358.conv_lucas_lucas`, `Papers.arxiv_2409_14358.conv_lucas_fib`,
  `Papers.arxiv_2409_14358.conv_jacobsthal_fib`, `Papers.arxiv_2409_14358.conv_pell_fib`,
  `Papers.arxiv_2409_14358.conv_lucas_jacobsthal`,
  `Papers.arxiv_2409_14358.conv_fib2_balancing2`,
  `Papers.arxiv_2409_14358.conv_fib2_balancing2_div`.
* Convolutions from Theorem 2 (`main.tex:232, 248, 261, 278`):
  `Papers.arxiv_2409_14358.conv_pell_pellLucas`,
  `Papers.arxiv_2409_14358.conv_jacobsthal_jacobsthalLucas`,
  `Papers.arxiv_2409_14358.conv_balancing_lucasBalancing`,
  `Papers.arxiv_2409_14358.conv_chebT_chebU`.
* Convolutions from Corollary 3 (`main.tex:306, 310`, repaired `320`):
  `Papers.arxiv_2409_14358.conv_lucasZ_fibZ`,
  `Papers.arxiv_2409_14358.conv_lucasUZ_lucasVZ`,
  `Papers.arxiv_2409_14358.conv_chebT_chebU_sub_one`,
  `Papers.arxiv_2409_14358.conv_chebT_chebU_sub_one_div`.
* Self-convolutions from Corollary 4 (`main.tex:341, 344, 348, 351, 358, 362`):
  `Papers.arxiv_2409_14358.self_conv_fibZ`, `Papers.arxiv_2409_14358.self_conv_lucasZ`,
  `Papers.arxiv_2409_14358.self_conv_lucasUZ`, `Papers.arxiv_2409_14358.self_conv_lucasVZ`,
  `Papers.arxiv_2409_14358.self_conv_chebT`, `Papers.arxiv_2409_14358.self_conv_chebU`.
* Even-index convolutions from Corollaries 5 and 6 (`main.tex:383`, repaired `390`, `408`, `415`):
  `Papers.arxiv_2409_14358.conv_lucasUZ_lucasVZ_even`,
  `Papers.arxiv_2409_14358.conv_chebT_chebU_even_sub_one`,
  `Papers.arxiv_2409_14358.conv_lucasVZ_even`, `Papers.arxiv_2409_14358.conv_lucasVZ_even_div`,
  `Papers.arxiv_2409_14358.conv_chebT_even`, `Papers.arxiv_2409_14358.conv_chebT_even_div`.

## Source correspondence

* `main.tex` (`arXiv:2409.14358v1`), compiled under standard Lean
  axioms:
  * Section 1 (`main.tex:105–124`): classical Fibonacci, Lucas, Jacobsthal, Pell, and balancing
    convolution identities.
  * Section 2 (`main.tex:229–417`): specialized sequence and Chebyshev polynomial examples
    following Theorem 2 and Corollaries 3, 4, 5, and 6.

## Formalization Notes

* `main.tex:320` and `main.tex:390`: the source paper omits the index shift `- 1` on `u_{r(n-k)}(x)`
  and `u_{rn}(x)` (and drops the factor `1/2` at `main.tex:320` when substituting `λ + γ = 2 x`).
  The repaired identities are formalized as `conv_chebT_chebU_sub_one` and
  `conv_chebT_chebU_even_sub_one` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2409_14358

open Finset LinearRecurrence

/-! ### Auxiliary recurrence and reflection lemmas -/

section Helpers

private lemma natCast_add_one (n : ℕ) : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by
  push_cast
  ring

private lemma natCast_add_two (n : ℕ) : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by
  push_cast
  ring

private lemma natCast_add_three (n : ℕ) : ((n + 3 : ℕ) : ℤ) = (n : ℤ) + 3 := by
  push_cast
  ring

/-- Two-step recurrence for the Cauchy convolution `∑ k ∈ range (n + 1), X k * Y (n - k)` when `X`
satisfies `X (k + 2) = P * X (k + 1) - Q * X k`. -/
private lemma conv_add_two {R : Type*} [CommRing R] (P Q : R) (X Y : ℤ → R)
    (hX : ∀ k : ℤ, X (k + 2) = P * X (k + 1) - Q * X k) (n : ℕ) :
    (∑ k ∈ range (n + 3), X k * Y ((n + 2 - k : ℕ) : ℤ)) =
      P * (∑ k ∈ range (n + 2), X k * Y ((n + 1 - k : ℕ) : ℤ)) -
        Q * (∑ k ∈ range (n + 1), X k * Y ((n - k : ℕ) : ℤ)) +
        X 0 * Y ((n + 2 : ℕ) : ℤ) + (X 1 - P * X 0) * Y ((n + 1 : ℕ) : ℤ) := by
  have hlhs : (∑ k ∈ range (n + 3), X k * Y ((n + 2 - k : ℕ) : ℤ)) =
      (∑ k ∈ range (n + 1), X ((k : ℤ) + 2) * Y ((n - k : ℕ) : ℤ)) +
        X 1 * Y ((n + 1 : ℕ) : ℤ) + X 0 * Y ((n + 2 : ℕ) : ℤ) := by
    rw [sum_range_succ', sum_range_succ']
    simp only [Nat.cast_zero, Nat.sub_zero, Nat.reduceSubDiff, Nat.cast_add, Nat.cast_one,
      add_assoc]
    have hcongr : (∑ x ∈ range (n + 1),
          X ((x : ℤ) + (1 + 1)) * Y ((n + 2 - (x + (1 + 1)) : ℕ) : ℤ)) =
        ∑ x ∈ range (n + 1), X ((x : ℤ) + 2) * Y ((n - x : ℕ) : ℤ) :=
      sum_congr rfl fun x _ ↦ by
        rw [show (x : ℤ) + (1 + 1) = (x : ℤ) + 2 by ring,
          show n + 2 - (x + (1 + 1)) = n - x by omega]
    rw [hcongr]
    ring_nf
  have hmid : (∑ k ∈ range (n + 2), X k * Y ((n + 1 - k : ℕ) : ℤ)) =
      (∑ k ∈ range (n + 1), X ((k : ℤ) + 1) * Y ((n - k : ℕ) : ℤ)) +
        X 0 * Y ((n + 1 : ℕ) : ℤ) := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero, Nat.sub_zero, Nat.reduceSubDiff, Nat.cast_add, Nat.cast_one]
  have hrec : (∑ k ∈ range (n + 1), X ((k : ℤ) + 2) * Y ((n - k : ℕ) : ℤ)) =
      P * (∑ k ∈ range (n + 1), X ((k : ℤ) + 1) * Y ((n - k : ℕ) : ℤ)) -
        Q * (∑ k ∈ range (n + 1), X k * Y ((n - k : ℕ) : ℤ)) := by
    have hterm (k : ℕ) : X ((k : ℤ) + 2) * Y ((n - k : ℕ) : ℤ) =
        P * (X ((k : ℤ) + 1) * Y ((n - k : ℕ) : ℤ)) - Q * (X k * Y ((n - k : ℕ) : ℤ)) := by
      rw [hX k]
      ring
    simp_rw [hterm, sum_sub_distrib, ← mul_sum]
  rw [hlhs, hmid, hrec]
  ring

/-- Index reflection `∑ k ∈ range (n + 1), f k * g (n - k) = ∑ k ∈ range (n + 1), g k * f (n - k)`
for any sequences `f g : ℤ → R`. -/
private lemma conv_comm {R : Type*} [CommRing R] (f g : ℤ → R) (n : ℕ) :
    (∑ k ∈ range (n + 1), f k * g ((n - k : ℕ) : ℤ)) =
      ∑ k ∈ range (n + 1), g k * f ((n - k : ℕ) : ℤ) := by
  rw [← sum_range_reflect (fun k ↦ g k * f ((n - k : ℕ) : ℤ)) (n + 1)]
  refine sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hi1 : n + 1 - 1 - k = n - k := by omega
  have hi2 : n - (n - k) = k := Nat.sub_sub_self hle
  rw [hi1, hi2, mul_comm]

private lemma lucasUZ_two {K : Type*} [Field K] {p q : K} (hq : q ≠ 0) :
    lucasUZ p q 2 = p := by
  rw [show (2 : ℤ) = 0 + 2 by norm_num, lucasUZ_add_two hq]
  simp

private lemma lucasVZ_two {K : Type*} [Field K] {p q : K} (hq : q ≠ 0) :
    lucasVZ p q 2 = p ^ 2 - 2 * q := by
  rw [show (2 : ℤ) = 0 + 2 by norm_num, lucasVZ_add_two hq]
  simp [sq]
  ring

private lemma lucasUZ_add_three {K : Type*} [Field K] {P Q : K} (hQ : Q ≠ 0) (n : ℤ) :
    lucasUZ P Q (n + 3) = P * lucasUZ P Q (n + 2) - Q * lucasUZ P Q (n + 1) := by
  rw [show n + 3 = (n + 1) + 2 by ring, lucasUZ_add_two hQ, show n + 1 + 1 = n + 2 by ring]

private lemma fibZ_two {K : Type*} [Field K] : (fibZ 2 : K) = 1 := by
  rw [fibZ_def]
  exact lucasUZ_two (p := (1 : K)) (q := (-1 : K)) (neg_ne_zero.mpr one_ne_zero)

private lemma lucasZ_two {K : Type*} [Field K] : (lucasZ 2 : K) = 3 := by
  rw [lucasZ_def, lucasVZ_two (p := (1 : K)) (q := (-1 : K)) (neg_ne_zero.mpr one_ne_zero)]
  ring

private lemma jacobsthalZ_two {K : Type*} [Field K] [NeZero (2 : K)] : (jacobsthalZ 2 : K) = 1 := by
  rw [jacobsthalZ_def]
  exact lucasUZ_two (p := (1 : K)) (q := (-2 : K)) (neg_ne_zero.mpr two_ne_zero)

private lemma jacobsthalLucasZ_two {K : Type*} [Field K] [NeZero (2 : K)] :
    (jacobsthalLucasZ 2 : K) = 5 := by
  rw [jacobsthalLucasZ_def,
    lucasVZ_two (p := (1 : K)) (q := (-2 : K)) (neg_ne_zero.mpr two_ne_zero)]
  ring

private lemma fibZ_add_two {K : Type*} [Field K] (k : ℤ) :
    (fibZ (k + 2) : K) = fibZ (k + 1) + fibZ k := by
  have h := lucasUZ_add_two (p := (1 : K)) (neg_ne_zero.mpr one_ne_zero) k
  rw [fibZ_def, fibZ_def, fibZ_def, h]
  ring

private lemma fibZ_add_three {K : Type*} [Field K] (n : ℤ) :
    (fibZ (n + 3) : K) = fibZ (n + 2) + fibZ (n + 1) := by
  rw [show n + 3 = (n + 1) + 2 by ring, fibZ_add_two, show n + 1 + 1 = n + 2 by ring]

private lemma lucasZ_add_two {K : Type*} [Field K] (k : ℤ) :
    (lucasZ (k + 2) : K) = lucasZ (k + 1) + lucasZ k := by
  have h := lucasVZ_add_two (p := (1 : K)) (neg_ne_zero.mpr one_ne_zero) k
  rw [lucasZ_def, lucasZ_def, lucasZ_def, h]
  ring

private lemma lucasZ_add_three {K : Type*} [Field K] (n : ℤ) :
    (lucasZ (n + 3) : K) = lucasZ (n + 2) + lucasZ (n + 1) := by
  rw [show n + 3 = (n + 1) + 2 by ring, lucasZ_add_two, show n + 1 + 1 = n + 2 by ring]

private lemma jacobsthalZ_add_two {K : Type*} [Field K] [NeZero (2 : K)] (k : ℤ) :
    (jacobsthalZ (k + 2) : K) = jacobsthalZ (k + 1) + 2 * jacobsthalZ k := by
  have h := lucasUZ_add_two (p := (1 : K)) (neg_ne_zero.mpr two_ne_zero) k
  rw [jacobsthalZ_def, jacobsthalZ_def, jacobsthalZ_def, h]
  ring

private lemma jacobsthalLucasZ_add_two {K : Type*} [Field K] [NeZero (2 : K)] (k : ℤ) :
    (jacobsthalLucasZ (k + 2) : K) = jacobsthalLucasZ (k + 1) + 2 * jacobsthalLucasZ k := by
  have h := lucasVZ_add_two (p := (1 : K)) (neg_ne_zero.mpr two_ne_zero) k
  rw [jacobsthalLucasZ_def, jacobsthalLucasZ_def, jacobsthalLucasZ_def, h]
  ring

private lemma pellZ_add_two {K : Type*} [Field K] (k : ℤ) :
    (pellZ (k + 2) : K) = 2 * pellZ (k + 1) + pellZ k := by
  have h := lucasUZ_add_two (p := (2 : K)) (neg_ne_zero.mpr one_ne_zero) k
  rw [pellZ_def, pellZ_def, pellZ_def, h]
  ring

private lemma fibZ_two_mul_add_two {K : Type*} [Field K] [NeZero (2 : K)] (k : ℤ) :
    (fibZ (2 * (k + 2)) : K) = 3 * fibZ (2 * (k + 1)) - fibZ (2 * k) := by
  have h := horadamZ_decimate_add_two (K := K) 0 1 1 (neg_ne_zero.mpr one_ne_zero) 2 k
  have hv2 : (lucasVZ (1 : K) (-1) 2 : K) = 3 := by
    rw [lucasVZ_two (neg_ne_zero.mpr one_ne_zero)]
    ring
  have hq2 : (-1 : K) ^ (2 : ℤ) = 1 := by norm_num
  simpa only [horadamZ_zero_one, ← fibZ_def, hv2, hq2, one_mul] using h

private lemma balancingZ_two_mul_add_two {K : Type*} [Field K] [NeZero (2 : K)] (k : ℤ) :
    (balancingZ (2 * (k + 2)) : K) = 34 * balancingZ (2 * (k + 1)) - balancingZ (2 * k) := by
  have h := horadamZ_decimate_add_two (K := K) 0 1 6 (one_ne_zero (α := K)) 2 k
  have hv2 : (lucasVZ (6 : K) 1 2 : K) = 34 := by
    rw [lucasVZ_two (one_ne_zero (α := K))]
    ring
  have hq2 : (1 : K) ^ (2 : ℤ) = 1 := by norm_num
  simpa only [horadamZ_zero_one, ← balancingZ_def, hv2, hq2, one_mul] using h

private lemma chebU_sub_one_eq {K : Type*} [Field K] (m : ℤ) (x : K) :
    chebU (m - 1) x = lucasUZ (2 * x) 1 m := by
  rw [chebU_eq_lucasUZ, sub_add_cancel]

private lemma chebU_mul_add_sub_one_eq {K : Type*} [Field K] (r : ℤ) (n : ℕ) (x : K) :
    chebU (r * n + r - 1) x = lucasUZ (2 * x) 1 (r * (n + 1 : ℕ)) := by
  rw [chebU_eq_lucasUZ]
  congr 1
  push_cast
  ring

private lemma four_mul_sum_chebT_sq {K : Type*} [Field K] (m : ℤ) (x : K) (n : ℕ) :
    (4 * ∑ k ∈ range (n + 1), chebT (m * k) x * chebT (m * (n - k : ℕ)) x) =
      ∑ k ∈ range (n + 1), lucasVZ (2 * x) 1 (m * k) * lucasVZ (2 * x) 1 (m * (n - k : ℕ)) := by
  rw [mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← two_mul_chebT_eq_lucasVZ, ← two_mul_chebT_eq_lucasVZ]
  ring

end Helpers

/-! ### Section 1 classical background convolutions (`main.tex:105–124`) -/

section ClassicalBackground

variable {K : Type*} [Field K] [NeZero (2 : K)]

omit [NeZero (2 : K)] in
/-- **Section 1 (`main.tex:105`).** Division-free Fibonacci self-convolution identity:
`5 * ∑_{k=0}^n F_k F_{n-k} = (n + 1) L_n - 2 F_{n+1}`. -/
theorem conv_fib_fib (n : ℕ) :
    5 * ∑ k ∈ range (n + 1), (fibZ (k : ℤ) : K) * fibZ ((n - k : ℕ) : ℤ) =
      (n + 1 : K) * lucasZ (n : ℤ) - 2 * fibZ ((n + 1 : ℕ) : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [fibZ_def, lucasZ_def]
  | one =>
    rw [sum_range_succ, sum_range_one]
    simp only [Nat.cast_zero, Nat.sub_zero, Nat.cast_one, Nat.sub_self, Nat.reduceAdd,
      Nat.cast_ofNat, fibZ_two]
    simp [fibZ_def, lucasZ_def]
    ring
  | more n ih0 ih1 =>
    rw [show n + 1 + 1 = n + 2 by ring] at ih1
    have hrec : ∀ k : ℤ, (fibZ (k + 2) : K) = 1 * fibZ (k + 1) - (-1) * fibZ k := fun k ↦ by
      rw [fibZ_add_two]; ring
    have hconv := conv_add_two (1 : K) (-1) (fibZ (K := K)) (fibZ (K := K)) hrec n
    simp only [natCast_add_three, natCast_add_two, natCast_add_one] at ih0 ih1 hconv ⊢
    have hf0 : (fibZ 0 : K) = 0 := by simp [fibZ_def]
    have hf1 : (fibZ 1 : K) = 1 := by simp [fibZ_def]
    have hlv1 : (lucasZ ((n : ℤ) + 1) : K) = fibZ ((n : ℤ) + 2) + fibZ (n : ℤ) := by
      rw [lucasZ_def, lucasVZ_eq_sub (neg_ne_zero.mpr one_ne_zero) ((n : ℤ) + 1),
        ← fibZ_def, ← fibZ_def, show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring,
        show (n : ℤ) + 1 - 1 = (n : ℤ) by ring]
      ring
    have hlv0 : (lucasZ (n : ℤ) : K) = fibZ ((n : ℤ) + 1) + fibZ ((n : ℤ) - 1) := by
      rw [lucasZ_def, lucasVZ_eq_sub (neg_ne_zero.mpr one_ne_zero) (n : ℤ),
        ← fibZ_def, ← fibZ_def]
      ring
    have hfn1 : (fibZ ((n : ℤ) + 1) : K) = fibZ (n : ℤ) + fibZ ((n : ℤ) - 1) := by
      rw [show (n : ℤ) + 1 = ((n : ℤ) - 1) + 2 by ring, fibZ_add_two,
        show (n : ℤ) - 1 + 1 = (n : ℤ) by ring]
    rw [hconv, hf0, hf1]
    push_cast at ih0 ih1 ⊢
    linear_combination ih1 + ih0 - ((n : K) + 3) * lucasZ_add_two (K := K) (n : ℤ) +
      2 * fibZ_add_three (K := K) (n : ℤ) - hlv1 - 2 * hlv0 - fibZ_add_two (K := K) (n : ℤ) +
      2 * hfn1

omit [NeZero (2 : K)] in
/-- **Section 1 (`main.tex:105`, quotient form).** When `(5 : K) ≠ 0`,
`∑_{k=0}^n F_k F_{n-k} = ((n + 1) L_n - 2 F_{n+1}) / 5`. -/
theorem conv_fib_fib_div (h5 : (5 : K) ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), (fibZ (k : ℤ) : K) * fibZ ((n - k : ℕ) : ℤ) =
      ((n + 1 : K) * lucasZ (n : ℤ) - 2 * fibZ ((n + 1 : ℕ) : ℤ)) / 5 := by
  rw [eq_div_iff h5, mul_comm, conv_fib_fib]

omit [NeZero (2 : K)] in
/-- **Section 1 (`main.tex:108`).** Classical Lucas self-convolution identity:
`∑_{k=0}^n L_k L_{n-k} = (n + 1) L_n + 2 F_{n+1}`. -/
theorem conv_lucas_lucas (n : ℕ) :
    ∑ k ∈ range (n + 1), (lucasZ (k : ℤ) : K) * lucasZ ((n - k : ℕ) : ℤ) =
      (n + 1 : K) * lucasZ (n : ℤ) + 2 * fibZ ((n + 1 : ℕ) : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [fibZ_def, lucasZ_def]; ring
  | one =>
    rw [sum_range_succ, sum_range_one]
    simp only [Nat.cast_zero, Nat.sub_zero, Nat.cast_one, Nat.sub_self, Nat.reduceAdd,
      Nat.cast_ofNat, fibZ_two]
    simp [lucasZ_def]
    ring
  | more n ih0 ih1 =>
    rw [show n + 1 + 1 = n + 2 by ring] at ih1
    have hrec : ∀ k : ℤ, (lucasZ (k + 2) : K) = 1 * lucasZ (k + 1) - (-1) * lucasZ k := fun k ↦ by
      rw [lucasZ_add_two]; ring
    have hconv := conv_add_two (1 : K) (-1) (lucasZ (K := K)) (lucasZ (K := K)) hrec n
    simp only [natCast_add_three, natCast_add_two, natCast_add_one] at ih0 ih1 hconv ⊢
    have hl0 : (lucasZ 0 : K) = 2 := by simp [lucasZ_def]
    have hl1 : (lucasZ 1 : K) = 1 := by simp [lucasZ_def]
    rw [hconv, hl0, hl1]
    push_cast at ih0 ih1 ⊢
    linear_combination ih1 + ih0 - ((n : K) + 1) * lucasZ_add_two (K := K) (n : ℤ) -
      2 * fibZ_add_three (K := K) (n : ℤ)

omit [NeZero (2 : K)] in
/-- **Section 1 (`main.tex:111`).** Classical Lucas--Fibonacci convolution identity:
`∑_{k=0}^n L_k F_{n-k} = (n + 1) F_n`. -/
theorem conv_lucas_fib (n : ℕ) :
    ∑ k ∈ range (n + 1), (lucasZ (k : ℤ) : K) * fibZ ((n - k : ℕ) : ℤ) =
      (n + 1 : K) * fibZ (n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [fibZ_def, lucasZ_def]
  | one => rw [sum_range_succ, sum_range_one]; simp [fibZ_def, lucasZ_def]; ring
  | more n ih0 ih1 =>
    rw [show n + 1 + 1 = n + 2 by ring] at ih1
    have hrec : ∀ k : ℤ, (lucasZ (k + 2) : K) = 1 * lucasZ (k + 1) - (-1) * lucasZ k := fun k ↦ by
      rw [lucasZ_add_two]; ring
    have hconv := conv_add_two (1 : K) (-1) (lucasZ (K := K)) (fibZ (K := K)) hrec n
    simp only [natCast_add_two, natCast_add_one] at ih0 ih1 hconv ⊢
    have hl0 : (lucasZ 0 : K) = 2 := by simp [lucasZ_def]
    have hl1 : (lucasZ 1 : K) = 1 := by simp [lucasZ_def]
    rw [hconv, hl0, hl1]
    push_cast at ih0 ih1 ⊢
    linear_combination ih1 + ih0 - ((n : K) + 1) * fibZ_add_two (K := K) (n : ℤ)

/-- **Section 1 (`main.tex:115`).** Mixed Jacobsthal--Fibonacci convolution identity:
`∑_{k=0}^n J_k F_{n-k} = J_{n+1} - F_{n+1}`. -/
theorem conv_jacobsthal_fib (n : ℕ) :
    ∑ k ∈ range (n + 1), (jacobsthalZ (k : ℤ) : K) * fibZ ((n - k : ℕ) : ℤ) =
      jacobsthalZ ((n + 1 : ℕ) : ℤ) - fibZ ((n + 1 : ℕ) : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [jacobsthalZ_def, fibZ_def]
  | one =>
    rw [sum_range_succ, sum_range_one]
    simp only [Nat.cast_zero, Nat.sub_zero, Nat.cast_one, Nat.sub_self, Nat.reduceAdd,
      Nat.cast_ofNat, jacobsthalZ_two, fibZ_two]
    simp [jacobsthalZ_def, fibZ_def]
  | more n ih0 ih1 =>
    rw [show n + 1 + 1 = n + 2 by ring] at ih1
    have hrec : ∀ k : ℤ,
        (jacobsthalZ (k + 2) : K) = 1 * jacobsthalZ (k + 1) - (-2) * jacobsthalZ k := fun k ↦ by
      rw [jacobsthalZ_add_two]; ring
    have hconv := conv_add_two (1 : K) (-2) (jacobsthalZ (K := K)) (fibZ (K := K)) hrec n
    simp only [natCast_add_three, natCast_add_two, natCast_add_one] at ih0 ih1 hconv ⊢
    have hj0 : (jacobsthalZ 0 : K) = 0 := by simp [jacobsthalZ_def]
    have hj1 : (jacobsthalZ 1 : K) = 1 := by simp [jacobsthalZ_def]
    have hj_n3 : (jacobsthalZ ((n : ℤ) + 3) : K) =
        jacobsthalZ ((n : ℤ) + 2) + 2 * jacobsthalZ ((n : ℤ) + 1) := by
      rw [show (n : ℤ) + 3 = ((n : ℤ) + 1) + 2 by ring, jacobsthalZ_add_two,
        show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring]
    rw [hconv, hj0, hj1]
    linear_combination ih1 + 2 * ih0 - hj_n3 + fibZ_add_three (K := K) (n : ℤ)

omit [NeZero (2 : K)] in
/-- **Section 1 (`main.tex:118`).** Mixed Pell--Fibonacci convolution identity:
`∑_{k=0}^n P_k F_{n-k} = P_n - F_n`. -/
theorem conv_pell_fib (n : ℕ) :
    ∑ k ∈ range (n + 1), (pellZ (k : ℤ) : K) * fibZ ((n - k : ℕ) : ℤ) =
      pellZ (n : ℤ) - fibZ (n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pellZ_def, fibZ_def]
  | one => rw [sum_range_succ, sum_range_one]; simp [pellZ_def, fibZ_def]
  | more n ih0 ih1 =>
    rw [show n + 1 + 1 = n + 2 by ring] at ih1
    have hrec : ∀ k : ℤ, (pellZ (k + 2) : K) = 2 * pellZ (k + 1) - (-1) * pellZ k := fun k ↦ by
      rw [pellZ_add_two]; ring
    have hconv := conv_add_two (2 : K) (-1) (pellZ (K := K)) (fibZ (K := K)) hrec n
    simp only [natCast_add_two, natCast_add_one] at ih0 ih1 hconv ⊢
    have hp0 : (pellZ 0 : K) = 0 := by simp [pellZ_def]
    have hp1 : (pellZ 1 : K) = 1 := by simp [pellZ_def]
    rw [hconv, hp0, hp1]
    linear_combination 2 * ih1 + ih0 - pellZ_add_two (K := K) (n : ℤ) +
      fibZ_add_two (K := K) (n : ℤ)

/-- **Section 1 (`main.tex:121`).** Mixed Lucas--Jacobsthal convolution identity:
`∑_{k=0}^n L_k J_{n-k} = j_{n+1} - L_{n+1}`. -/
theorem conv_lucas_jacobsthal (n : ℕ) :
    ∑ k ∈ range (n + 1), (lucasZ (k : ℤ) : K) * jacobsthalZ ((n - k : ℕ) : ℤ) =
      jacobsthalLucasZ ((n + 1 : ℕ) : ℤ) - lucasZ ((n + 1 : ℕ) : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasZ_def, jacobsthalZ_def, jacobsthalLucasZ_def]
  | one =>
    rw [sum_range_succ, sum_range_one]
    simp only [Nat.cast_zero, Nat.sub_zero, Nat.cast_one, Nat.sub_self, Nat.reduceAdd,
      Nat.cast_ofNat, jacobsthalLucasZ_two, lucasZ_two]
    simp [lucasZ_def, jacobsthalZ_def]
    ring
  | more n ih0 ih1 =>
    rw [show n + 1 + 1 = n + 2 by ring] at ih1
    have hrec : ∀ k : ℤ, (lucasZ (k + 2) : K) = 1 * lucasZ (k + 1) - (-1) * lucasZ k := fun k ↦ by
      rw [lucasZ_add_two]; ring
    have hconv := conv_add_two (1 : K) (-1) (lucasZ (K := K)) (jacobsthalZ (K := K)) hrec n
    simp only [natCast_add_three, natCast_add_two, natCast_add_one] at ih0 ih1 hconv ⊢
    have hl0 : (lucasZ 0 : K) = 2 := by simp [lucasZ_def]
    have hl1 : (lucasZ 1 : K) = 1 := by simp [lucasZ_def]
    have hjl_n3 : (jacobsthalLucasZ ((n : ℤ) + 3) : K) =
        jacobsthalLucasZ ((n : ℤ) + 2) + 2 * jacobsthalLucasZ ((n : ℤ) + 1) := by
      rw [show (n : ℤ) + 3 = ((n : ℤ) + 1) + 2 by ring, jacobsthalLucasZ_add_two,
        show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring]
    have hrel : (jacobsthalLucasZ ((n : ℤ) + 1) : K) =
        2 * jacobsthalZ ((n : ℤ) + 2) - jacobsthalZ ((n : ℤ) + 1) := by
      have h1 : (jacobsthalLucasZ ((n : ℤ) + 1) : K) =
          jacobsthalZ ((n : ℤ) + 2) + 2 * jacobsthalZ (n : ℤ) := by
        rw [jacobsthalLucasZ_def, lucasVZ_eq_sub (neg_ne_zero.mpr two_ne_zero) ((n : ℤ) + 1),
          ← jacobsthalZ_def, ← jacobsthalZ_def, show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring,
          show (n : ℤ) + 1 - 1 = (n : ℤ) by ring]
        ring
      have h2 := jacobsthalZ_add_two (K := K) (n : ℤ)
      linear_combination h1 - h2
    rw [hconv, hl0, hl1]
    linear_combination ih1 + ih0 - hjl_n3 + lucasZ_add_three (K := K) (n : ℤ) - hrel

/-- **Section 1 (`main.tex:124`).** Division-free even-index Fibonacci--balancing convolution:
`31 * ∑_{k=0}^n F_{2k} B_{2(n-k)} = B_{2n} - 6 F_{2n}`. -/
theorem conv_fib2_balancing2 (n : ℕ) :
    31 * ∑ k ∈ range (n + 1),
        (fibZ ((2 * k : ℕ) : ℤ) : K) * balancingZ ((2 * (n - k) : ℕ) : ℤ) =
      balancingZ ((2 * n : ℕ) : ℤ) - 6 * fibZ ((2 * n : ℕ) : ℤ) := by
  let f2 : ℤ → K := fun j ↦ fibZ (2 * j)
  let b2 : ℤ → K := fun j ↦ balancingZ (2 * j)
  have hcast : ∀ m : ℕ,
      31 * ∑ k ∈ range (m + 1),
          (fibZ ((2 * k : ℕ) : ℤ) : K) * balancingZ ((2 * (m - k) : ℕ) : ℤ) =
        31 * ∑ k ∈ range (m + 1), f2 k * b2 ((m - k : ℕ) : ℤ) := fun _ ↦ by congr 1
  rw [hcast]
  suffices h : ∀ m : ℕ, 31 * ∑ k ∈ range (m + 1), f2 k * b2 ((m - k : ℕ) : ℤ) =
      b2 m - 6 * f2 m by
    simpa only [f2, b2, Nat.cast_mul, Nat.cast_ofNat] using h n
  intro m
  induction m using Nat.twoStepInduction with
  | zero => simp [f2, b2, fibZ_def, balancingZ_def]
  | one =>
    rw [sum_range_succ, sum_range_one]
    have hf0 : f2 0 = 0 := by simp [f2, fibZ_def]
    have hb0 : b2 0 = 0 := by simp [b2, balancingZ_def]
    have hf2 : f2 1 = 1 := by simp only [f2, mul_one, fibZ_two]
    have hb2 : b2 1 = 6 := by simp only [b2, mul_one, balancingZ_def]; exact lucasUZ_two one_ne_zero
    simp only [Nat.cast_zero, Nat.sub_zero, Nat.cast_one, Nat.sub_self, hf0, hb0, hf2, hb2]
    ring
  | more m ih0 ih1 =>
    rw [show m + 1 + 1 = m + 2 by ring] at ih1
    have hfrec : ∀ k : ℤ, f2 (k + 2) = 3 * f2 (k + 1) - 1 * f2 k := fun k ↦ by
      simp only [f2]; rw [fibZ_two_mul_add_two, show 2 * (k + 1) = 2 * k + 2 by ring]; ring
    have hbrec : ∀ k : ℤ, b2 (k + 2) = 34 * b2 (k + 1) - 1 * b2 k := fun k ↦ by
      simp only [b2]; rw [balancingZ_two_mul_add_two, show 2 * (k + 1) = 2 * k + 2 by ring]; ring
    have hconv := conv_add_two (3 : K) 1 f2 b2 hfrec m
    simp only [natCast_add_two, natCast_add_one] at ih0 ih1 hconv ⊢
    have hf0 : f2 0 = 0 := by simp [f2, fibZ_def]
    have hf1 : f2 1 = 1 := by simp only [f2, mul_one, fibZ_two]
    have hb_m2 : b2 ((m : ℤ) + 2) = 34 * b2 ((m : ℤ) + 1) - b2 (m : ℤ) := by rw [hbrec]; ring
    have hf_m2 : f2 ((m : ℤ) + 2) = 3 * f2 ((m : ℤ) + 1) - f2 (m : ℤ) := by rw [hfrec]; ring
    rw [hconv, hf0, hf1]
    linear_combination 3 * ih1 - ih0 - hb_m2 + 6 * hf_m2

/-- **Section 1 (`main.tex:124`, quotient form).** When `(31 : K) ≠ 0`,
`∑_{k=0}^n F_{2k} B_{2(n-k)} = (B_{2n} - 6 F_{2n}) / 31`. -/
theorem conv_fib2_balancing2_div (h31 : (31 : K) ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), (fibZ ((2 * k : ℕ) : ℤ) : K) * balancingZ ((2 * (n - k) : ℕ) : ℤ) =
      (balancingZ ((2 * n : ℕ) : ℤ) - 6 * fibZ ((2 * n : ℕ) : ℤ)) / 31 := by
  rw [eq_div_iff h31, mul_comm, conv_fib2_balancing2]

end ClassicalBackground

/-! ### Core two-sided Lucas convolutions (`main.tex:310, 348, 351, 383, 408`) -/

section LucasConvolutions

variable {K : Type*} [Field K]

/-- Base `r = 1` alternating Lucas convolution (`main.tex:310` at `r = 1`). -/
private lemma conv_lucasUZ_lucasVZ_one {P Q : K} (hQ : Q ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), lucasUZ P Q k * lucasVZ P Q (n - k : ℕ) =
      (n + 1 : K) * lucasUZ P Q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [sum_range_succ, sum_range_one]; simp; ring
  | more n ih0 ih1 =>
    rw [show n + 1 + 1 = n + 2 by ring] at ih1
    have hconv := conv_add_two P Q (lucasUZ P Q) (lucasVZ P Q) (lucasUZ_add_two hQ) n
    simp only [natCast_add_two, natCast_add_one] at ih0 ih1 hconv ⊢
    have hv_n1 : lucasVZ P Q ((n : ℤ) + 1) =
        P * lucasUZ P Q ((n : ℤ) + 1) - 2 * Q * lucasUZ P Q (n : ℤ) := by
      rw [lucasVZ_eq_mul_sub hQ, show (n : ℤ) + 1 - 1 = (n : ℤ) by ring]
    rw [hconv, lucasUZ_zero, lucasUZ_one]
    push_cast at ih0 ih1 ⊢
    linear_combination P * ih1 - Q * ih0 - ((n : K) + 3) * lucasUZ_add_two hQ (n : ℤ) + hv_n1

/-- Base `r = 1` self-convolution of `lucasUZ` (`main.tex:348` at `r = 1`). -/
private lemma self_conv_lucasUZ_one {P Q : K} (hQ : Q ≠ 0) (n : ℕ) :
    (P ^ 2 - 4 * Q) * ∑ k ∈ range (n + 1), lucasUZ P Q k * lucasUZ P Q (n - k : ℕ) =
      (n + 1 : K) * lucasVZ P Q n - 2 * lucasUZ P Q (n + 1 : ℕ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [sum_range_succ, sum_range_one]; simp [lucasUZ_two hQ]; ring
  | more n ih0 ih1 =>
    rw [show n + 1 + 1 = n + 2 by ring] at ih1
    have hconv := conv_add_two P Q (lucasUZ P Q) (lucasUZ P Q) (lucasUZ_add_two hQ) n
    simp only [natCast_add_three, natCast_add_two, natCast_add_one] at ih0 ih1 hconv ⊢
    have hdisc : (P ^ 2 - 4 * Q) * lucasUZ P Q ((n : ℤ) + 1) =
        2 * lucasVZ P Q ((n : ℤ) + 2) - P * lucasVZ P Q ((n : ℤ) + 1) := by
      rw [discriminant_mul_lucasUZ_eq_mul_sub hQ, show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring]
    rw [hconv, lucasUZ_zero, lucasUZ_one]
    push_cast at ih0 ih1 ⊢
    linear_combination P * ih1 - Q * ih0 - ((n : K) + 1) * lucasVZ_add_two hQ (n : ℤ) +
      2 * lucasUZ_add_three hQ (n : ℤ) + hdisc

/-- Base `r = 1` self-convolution of `lucasVZ` (`main.tex:351` at `r = 1`). -/
private lemma self_conv_lucasVZ_one {P Q : K} (hQ : Q ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), lucasVZ P Q k * lucasVZ P Q (n - k : ℕ) =
      (n + 1 : K) * lucasVZ P Q n + 2 * lucasUZ P Q (n + 1 : ℕ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp; ring
  | one => rw [sum_range_succ, sum_range_one]; simp [lucasUZ_two hQ]; ring
  | more n ih0 ih1 =>
    rw [show n + 1 + 1 = n + 2 by ring] at ih1
    have hconv := conv_add_two P Q (lucasVZ P Q) (lucasVZ P Q) (lucasVZ_add_two hQ) n
    simp only [natCast_add_three, natCast_add_two, natCast_add_one] at ih0 ih1 hconv ⊢
    rw [hconv, lucasVZ_zero, lucasVZ_one]
    push_cast at ih0 ih1 ⊢
    linear_combination P * ih1 - Q * ih0 - ((n : K) + 1) * lucasVZ_add_two hQ (n : ℤ) -
      2 * lucasUZ_add_three hQ (n : ℤ)

/-- **Corollary 3 (`main.tex:310`).** General Lucas convolution identity:
`∑_{k=0}^n U_{rk} V_{r(n-k)} = (n + 1) U_{rn}` for any `q ≠ 0` and all `r : ℤ`, `n : ℕ`. -/
theorem conv_lucasUZ_lucasVZ {p q : K} (hq : q ≠ 0) (r : ℤ) (n : ℕ) :
    ∑ k ∈ range (n + 1), lucasUZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ)) =
      (n + 1 : K) * lucasUZ p q (r * n) := by
  have hqr : q ^ r ≠ 0 := zpow_ne_zero r hq
  have hsum : (∑ k ∈ range (n + 1), lucasUZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ))) =
      lucasUZ p q r * ∑ k ∈ range (n + 1),
        lucasUZ (lucasVZ p q r) (q ^ r) k * lucasVZ (lucasVZ p q r) (q ^ r) (n - k : ℕ) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← lucasUZ_mul_eq (p := p) hq r k, ← lucasVZ_mul_eq (p := p) hq r (n - k : ℕ)]
    ring
  rw [hsum, conv_lucasUZ_lucasVZ_one hqr n, ← mul_assoc, mul_comm (lucasUZ p q r) (n + 1 : K),
    mul_assoc, lucasUZ_mul_eq (p := p) hq r n]

/-- **Corollary 4 (`main.tex:348`).** General self-convolution of `lucasUZ`:
`U_r (p^2 - 4q) ∑_{k=0}^n U_{rk} U_{r(n-k)} = (n + 1) U_r V_{rn} - 2 U_{r(n+1)}`. -/
theorem self_conv_lucasUZ {p q : K} (hq : q ≠ 0) (r : ℤ) (n : ℕ) :
    lucasUZ p q r * (p ^ 2 - 4 * q) *
        ∑ k ∈ range (n + 1), lucasUZ p q (r * k) * lucasUZ p q (r * (n - k : ℕ)) =
      (n + 1 : K) * lucasUZ p q r * lucasVZ p q (r * n) - 2 * lucasUZ p q (r * (n + 1 : ℕ)) := by
  have hqr : q ^ r ≠ 0 := zpow_ne_zero r hq
  have hdisc : lucasVZ p q r ^ 2 - 4 * q ^ r = (p ^ 2 - 4 * q) * lucasUZ p q r ^ 2 := by
    have hd := lucasVZ_sq_sub_discriminant_mul_lucasUZ_sq (p := p) hq r
    linear_combination hd
  have hsum : (∑ k ∈ range (n + 1), lucasUZ p q (r * k) * lucasUZ p q (r * (n - k : ℕ))) =
      lucasUZ p q r ^ 2 * ∑ k ∈ range (n + 1),
        lucasUZ (lucasVZ p q r) (q ^ r) k * lucasUZ (lucasVZ p q r) (q ^ r) (n - k : ℕ) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← lucasUZ_mul_eq (p := p) hq r k, ← lucasUZ_mul_eq (p := p) hq r (n - k : ℕ)]
    ring
  calc
    lucasUZ p q r * (p ^ 2 - 4 * q) *
        ∑ k ∈ range (n + 1), lucasUZ p q (r * k) * lucasUZ p q (r * (n - k : ℕ))
      = lucasUZ p q r * (((p ^ 2 - 4 * q) * lucasUZ p q r ^ 2) *
          ∑ k ∈ range (n + 1),
            lucasUZ (lucasVZ p q r) (q ^ r) k * lucasUZ (lucasVZ p q r) (q ^ r) (n - k : ℕ)) := by
          rw [hsum]
          ring
    _ = lucasUZ p q r * ((lucasVZ p q r ^ 2 - 4 * q ^ r) *
          ∑ k ∈ range (n + 1),
            lucasUZ (lucasVZ p q r) (q ^ r) k * lucasUZ (lucasVZ p q r) (q ^ r) (n - k : ℕ)) := by
          rw [hdisc]
    _ = lucasUZ p q r * ((n + 1 : K) * lucasVZ (lucasVZ p q r) (q ^ r) n -
          2 * lucasUZ (lucasVZ p q r) (q ^ r) (n + 1 : ℕ)) := by
          rw [self_conv_lucasUZ_one hqr n]
    _ = (n + 1 : K) * lucasUZ p q r * lucasVZ p q (r * n) -
          2 * lucasUZ p q (r * (n + 1 : ℕ)) := by
          rw [lucasVZ_mul_eq (p := p) hq r n,
            ← lucasUZ_mul_eq (p := p) hq r (n + 1 : ℕ)]
          ring

/-- **Corollary 4 (`main.tex:351`).** General self-convolution of `lucasVZ`:
`U_r ∑_{k=0}^n V_{rk} V_{r(n-k)} = (n + 1) U_r V_{rn} + 2 U_{r(n+1)}`. -/
theorem self_conv_lucasVZ {p q : K} (hq : q ≠ 0) (r : ℤ) (n : ℕ) :
    lucasUZ p q r *
        ∑ k ∈ range (n + 1), lucasVZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ)) =
      (n + 1 : K) * lucasUZ p q r * lucasVZ p q (r * n) + 2 * lucasUZ p q (r * (n + 1 : ℕ)) := by
  have hqr : q ^ r ≠ 0 := zpow_ne_zero r hq
  have hsum : (∑ k ∈ range (n + 1), lucasVZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ))) =
      ∑ k ∈ range (n + 1),
        lucasVZ (lucasVZ p q r) (q ^ r) k * lucasVZ (lucasVZ p q r) (q ^ r) (n - k : ℕ) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← lucasVZ_mul_eq (p := p) hq r k, ← lucasVZ_mul_eq (p := p) hq r (n - k : ℕ)]
  calc
    lucasUZ p q r *
        ∑ k ∈ range (n + 1), lucasVZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ))
      = lucasUZ p q r * ((n + 1 : K) * lucasVZ (lucasVZ p q r) (q ^ r) n +
          2 * lucasUZ (lucasVZ p q r) (q ^ r) (n + 1 : ℕ)) := by
          rw [hsum, self_conv_lucasVZ_one hqr n]
    _ = (n + 1 : K) * lucasUZ p q r * lucasVZ p q (r * n) +
          2 * lucasUZ p q (r * (n + 1 : ℕ)) := by
          rw [lucasVZ_mul_eq (p := p) hq r n,
            ← lucasUZ_mul_eq (p := p) hq r (n + 1 : ℕ)]
          ring

/-- **Corollary 5 (`main.tex:383`).** Even-index alternating Lucas convolution:
`∑_{k=0}^n U_{2r(n-k)} V_{2rk} = (n + 1) U_{rn} V_{rn}`. -/
theorem conv_lucasUZ_lucasVZ_even {p q : K} (hq : q ≠ 0) (r : ℤ) (n : ℕ) :
    ∑ k ∈ range (n + 1), lucasUZ p q (2 * r * (n - k : ℕ)) * lucasVZ p q (2 * r * k) =
      (n + 1 : K) * lucasUZ p q (r * n) * lucasVZ p q (r * n) := by
  have hcongr : (∑ k ∈ range (n + 1),
        lucasUZ p q (2 * r * (n - k : ℕ)) * lucasVZ p q (2 * r * k)) =
      ∑ k ∈ range (n + 1), lucasUZ p q ((2 * r) * k) * lucasVZ p q ((2 * r) * (n - k : ℕ)) := by
    rw [conv_comm (fun j ↦ lucasUZ p q (2 * r * j)) (fun j ↦ lucasVZ p q (2 * r * j)) n]
    refine sum_congr rfl fun k _ ↦ ?_
    ring_nf
  have hdup : lucasUZ p q ((2 * r) * n) = lucasUZ p q (r * n) * lucasVZ p q (r * n) := by
    have hi : (2 * r) * (n : ℤ) = (r * n) * 2 := by ring
    have hu2 : lucasUZ (lucasVZ p q (r * n)) (q ^ (r * n)) 2 = lucasVZ p q (r * n) :=
      lucasUZ_two (zpow_ne_zero (r * n) hq)
    rw [hi, ← lucasUZ_mul_eq (p := p) hq (r * n) 2, hu2]
  rw [hcongr, conv_lucasUZ_lucasVZ hq (2 * r) n, hdup]
  ring

/-- **Corollary 6 (`main.tex:408`, division-free form).** Even-index Lucas--`V` self-convolution:
`U_{2r} ∑_{k=0}^n V_{2rk} V_{2r(n-k)} = U_{2r} (n + 1) (V_{rn}^2 - 2 q^{rn}) + 2 U_{2r(n+1)}`. -/
theorem conv_lucasVZ_even {p q : K} (hq : q ≠ 0) (r : ℤ) (n : ℕ) :
    lucasUZ p q (2 * r) *
        ∑ k ∈ range (n + 1), lucasVZ p q (2 * r * k) * lucasVZ p q (2 * r * (n - k : ℕ)) =
      lucasUZ p q (2 * r) * ((n + 1 : K) * (lucasVZ p q (r * n) ^ 2 - 2 * q ^ (r * n))) +
        2 * lucasUZ p q (2 * r * (n + 1 : ℕ)) := by
  have hcongr : (∑ k ∈ range (n + 1),
        lucasVZ p q (2 * r * k) * lucasVZ p q (2 * r * (n - k : ℕ))) =
      ∑ k ∈ range (n + 1), lucasVZ p q ((2 * r) * k) * lucasVZ p q ((2 * r) * (n - k : ℕ)) := by
    refine sum_congr rfl fun k _ ↦ ?_
    ring_nf
  have hdup : lucasVZ p q ((2 * r) * n) = lucasVZ p q (r * n) ^ 2 - 2 * q ^ (r * n) := by
    have hi : (2 * r) * (n : ℤ) = (r * n) * 2 := by ring
    have hv2 : lucasVZ (lucasVZ p q (r * n)) (q ^ (r * n)) 2 =
        lucasVZ p q (r * n) ^ 2 - 2 * q ^ (r * n) :=
      lucasVZ_two (zpow_ne_zero (r * n) hq)
    rw [hi, ← lucasVZ_mul_eq (p := p) hq (r * n) 2, hv2]
  have hi2 : (2 * r) * ((n + 1 : ℕ) : ℤ) = 2 * r * ((n + 1 : ℕ) : ℤ) := by ring
  rw [hcongr, self_conv_lucasVZ hq (2 * r) n, hdup, hi2]
  ring

/-- **Corollary 6 (`main.tex:408`, quotient form).** When `U_{2r}(p, q) ≠ 0`,
`∑_{k=0}^n V_{2rk} V_{2r(n-k)} = (n + 1) (V_{rn}^2 - 2 q^{rn}) + 2 U_{2r(n+1)} / U_{2r}`. -/
theorem conv_lucasVZ_even_div {p q : K} (hq : q ≠ 0) {r : ℤ} (hu : lucasUZ p q (2 * r) ≠ 0)
    (n : ℕ) :
    ∑ k ∈ range (n + 1), lucasVZ p q (2 * r * k) * lucasVZ p q (2 * r * (n - k : ℕ)) =
      (n + 1 : K) * (lucasVZ p q (r * n) ^ 2 - 2 * q ^ (r * n)) +
        2 * (lucasUZ p q (2 * r * (n + 1 : ℕ)) / lucasUZ p q (2 * r)) := by
  apply mul_left_cancel₀ hu
  rw [conv_lucasVZ_even hq r n, mul_add]
  congr 1
  field_simp [hu]

end LucasConvolutions

/-! ### Specialized Fibonacci, Lucas, Pell, Jacobsthal, and balancing convolutions -/

section NamedSequenceConvolutionsGeneral

variable {K : Type*} [Field K]

/-- **Theorem 2, Example 1 (`main.tex:232`).** Pell--Pell--Lucas convolution:
`∑_{k=0}^n P_{rk} Q_{r(n-k)} = (n + 1) P_{rn}`. -/
theorem conv_pell_pellLucas (r : ℤ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (pellZ (r * k) : K) * pellLucasZ (r * (n - k : ℕ)) =
      (n + 1 : K) * pellZ (r * n) := by
  simpa only [pellZ_def, pellLucasZ_def] using
    conv_lucasUZ_lucasVZ (p := (2 : K)) (q := -1) (neg_ne_zero.mpr one_ne_zero) r n

/-- **Theorem 2, Example 3 (`main.tex:261`).** Balancing--Lucas--balancing convolution:
`∑_{k=0}^n B_{rk} C_{r(n-k)} = ((n + 1) / 2) B_{rn}`. -/
theorem conv_balancing_lucasBalancing (r : ℤ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (balancingZ (r * k) : K) * lucasBalancingZ (r * (n - k : ℕ)) =
      ((n + 1 : K) / 2) * balancingZ (r * n) := by
  have h := conv_lucasUZ_lucasVZ (p := (6 : K)) (q := 1) (one_ne_zero (α := K)) r n
  have hsum : (∑ k ∈ range (n + 1), (balancingZ (r * k) : K) * lucasBalancingZ (r * (n - k : ℕ))) =
      (∑ k ∈ range (n + 1), lucasUZ (6 : K) 1 (r * k) * lucasVZ 6 1 (r * (n - k : ℕ))) / 2 := by
    simp_rw [balancingZ_def, lucasBalancingZ_def, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  rw [hsum, h, balancingZ_def, div_mul_eq_mul_div]

/-- **Corollary 3, Example 1 (`main.tex:306`).** Scaled Lucas--Fibonacci convolution:
`∑_{k=0}^n L_{rk} F_{r(n-k)} = (n + 1) F_{rn}`. -/
theorem conv_lucasZ_fibZ (r : ℤ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (lucasZ (r * k) : K) * fibZ (r * (n - k : ℕ)) =
      (n + 1 : K) * fibZ (r * n) := by
  rw [conv_comm (fun j ↦ (lucasZ (r * j) : K)) (fun j ↦ (fibZ (r * j) : K)) n]
  simpa only [fibZ_def, lucasZ_def] using
    conv_lucasUZ_lucasVZ (p := (1 : K)) (q := -1) (neg_ne_zero.mpr one_ne_zero) r n

/-- **Corollary 4, Example 1 (`main.tex:341`).** Scaled Fibonacci self-convolution:
`5 F_r ∑_{k=0}^n F_{rk} F_{r(n-k)} = (n + 1) F_r L_{rn} - 2 F_{r(n+1)}`. -/
theorem self_conv_fibZ (r : ℤ) (n : ℕ) :
    5 * fibZ r * ∑ k ∈ range (n + 1), (fibZ (r * k) : K) * fibZ (r * (n - k : ℕ)) =
      (n + 1 : K) * fibZ r * lucasZ (r * n) - 2 * fibZ (r * (n + 1 : ℕ)) := by
  have h := self_conv_lucasUZ (p := (1 : K)) (q := -1) (neg_ne_zero.mpr one_ne_zero) r n
  have h5 : (1 : K) ^ 2 - 4 * (-1) = 5 := by norm_num
  rw [h5, mul_comm (lucasUZ (1 : K) (-1) r) 5, ← fibZ_def, ← lucasZ_def] at h
  exact h

/-- **Corollary 4, Example 1 (`main.tex:344`).** Scaled Lucas self-convolution:
`F_r ∑_{k=0}^n L_{rk} L_{r(n-k)} = (n + 1) F_r L_{rn} + 2 F_{r(n+1)}`. -/
theorem self_conv_lucasZ (r : ℤ) (n : ℕ) :
    fibZ r * ∑ k ∈ range (n + 1), (lucasZ (r * k) : K) * lucasZ (r * (n - k : ℕ)) =
      (n + 1 : K) * fibZ r * lucasZ (r * n) + 2 * fibZ (r * (n + 1 : ℕ)) := by
  simpa only [fibZ_def, lucasZ_def] using
    self_conv_lucasVZ (p := (1 : K)) (q := -1) (neg_ne_zero.mpr one_ne_zero) r n

end NamedSequenceConvolutionsGeneral

section NamedSequenceConvolutionsCharNeTwo

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- **Theorem 2, Example 2 (`main.tex:248`).** Jacobsthal--Jacobsthal--Lucas convolution:
`∑_{k=0}^n J_{rk} j_{r(n-k)} = (n + 1) J_{rn}`. -/
theorem conv_jacobsthal_jacobsthalLucas (r : ℤ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (jacobsthalZ (r * k) : K) * jacobsthalLucasZ (r * (n - k : ℕ)) =
      (n + 1 : K) * jacobsthalZ (r * n) := by
  simpa only [jacobsthalZ_def, jacobsthalLucasZ_def] using
    conv_lucasUZ_lucasVZ (p := (1 : K)) (q := -2) (neg_ne_zero.mpr two_ne_zero) r n

end NamedSequenceConvolutionsCharNeTwo

/-! ### Chebyshev polynomial convolutions (`main.tex:278, 320, 358, 362, 390, 415`) -/

section ChebyshevConvolutions

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- **Theorem 2, Example 4 (`main.tex:278`).** Chebyshev `t_{rk} u_{r(n-k)}` convolution:
`2 u_{r-1}(x) ∑_{k=0}^n t_{rk}(x) u_{r(n-k)}(x) = (n + 1) u_{r-1}(x) u_{rn}(x) + u_{rn+r-1}(x)`. -/
theorem conv_chebT_chebU (r : ℤ) (x : K) (n : ℕ) :
    2 * chebU (r - 1) x * ∑ k ∈ range (n + 1), chebT (r * k) x * chebU (r * (n - k : ℕ)) x =
      (n + 1 : K) * chebU (r - 1) x * chebU (r * n) x + chebU (r * n + r - 1) x := by
  have h1 : (1 : K) ≠ 0 := one_ne_zero
  let U : ℤ → K := lucasUZ (2 * x) 1
  let V : ℤ → K := lucasVZ (2 * x) 1
  have hterm : ∀ k : ℕ, 2 * (chebT (r * k) x * chebU (r * (n - k : ℕ)) x) =
      x * (V (r * k) * U (r * (n - k : ℕ))) + (1 / 2 : K) * (V (r * k) * V (r * (n - k : ℕ))) := by
    intro k
    have ht : 2 * chebT (r * k) x = V (r * k) := two_mul_chebT_eq_lucasVZ (r * k) x
    have hu : 2 * chebU (r * (n - k : ℕ)) x =
        2 * x * U (r * (n - k : ℕ)) + V (r * (n - k : ℕ)) := by
      rw [chebU_eq_lucasUZ]; exact two_mul_lucasUZ_add_one h1 (r * (n - k : ℕ))
    calc
      2 * (chebT (r * k) x * chebU (r * (n - k : ℕ)) x)
        = (1 / 2 : K) * ((2 * chebT (r * k) x) * (2 * chebU (r * (n - k : ℕ)) x)) := by field_simp
      _ = (1 / 2 : K) * (V (r * k) * (2 * x * U (r * (n - k : ℕ)) + V (r * (n - k : ℕ)))) := by
            rw [ht, hu]
      _ = x * (V (r * k) * U (r * (n - k : ℕ))) +
            (1 / 2 : K) * (V (r * k) * V (r * (n - k : ℕ))) := by field_simp
  have huv : (∑ k ∈ range (n + 1), V (r * k) * U (r * (n - k : ℕ))) = (n + 1 : K) * U (r * n) := by
    rw [conv_comm (fun j ↦ V (r * j)) (fun j ↦ U (r * j)) n]; exact conv_lucasUZ_lucasVZ h1 r n
  calc
    2 * chebU (r - 1) x * ∑ k ∈ range (n + 1), chebT (r * k) x * chebU (r * (n - k : ℕ)) x
      = U r * ∑ k ∈ range (n + 1), 2 * (chebT (r * k) x * chebU (r * (n - k : ℕ)) x) := by
          rw [chebU_sub_one_eq, ← mul_sum]; ring
    _ = x * U r * (∑ k ∈ range (n + 1), V (r * k) * U (r * (n - k : ℕ))) +
          (1 / 2 : K) * (U r * ∑ k ∈ range (n + 1), V (r * k) * V (r * (n - k : ℕ))) := by
          simp_rw [hterm, sum_add_distrib, ← mul_sum]; ring
    _ = (1 / 2 : K) * ((n + 1 : K) * U r * (2 * x * U (r * n) + V (r * n))) +
          U (r * (n + 1 : ℕ)) := by
          rw [huv, self_conv_lucasVZ h1 r n]
          dsimp only [U, V]
          field_simp
          ring
    _ = (n + 1 : K) * chebU (r - 1) x * chebU (r * n) x + chebU (r * n + r - 1) x := by
          dsimp only [U, V]
          rw [← two_mul_lucasUZ_add_one h1 (r * n), chebU_sub_one_eq, chebU_eq_lucasUZ,
            chebU_mul_add_sub_one_eq]
          field_simp

omit [NeZero (2 : K)] in
/-- **Corollary 3, Example 2 (repaired `main.tex:320`).** Shifted Chebyshev convolution:
`2 ∑_{k=0}^n t_{rk}(x) u_{r(n-k)-1}(x) = (n + 1) u_{rn-1}(x)`. -/
theorem conv_chebT_chebU_sub_one (r : ℤ) (x : K) (n : ℕ) :
    2 * ∑ k ∈ range (n + 1), chebT (r * k) x * chebU (r * (n - k : ℕ) - 1) x =
      (n + 1 : K) * chebU (r * n - 1) x := by
  have hsum : (2 * ∑ k ∈ range (n + 1), chebT (r * k) x * chebU (r * (n - k : ℕ) - 1) x) =
      ∑ k ∈ range (n + 1), lucasVZ (2 * x) 1 (r * k) * lucasUZ (2 * x) 1 (r * (n - k : ℕ)) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, two_mul_chebT_eq_lucasVZ, chebU_sub_one_eq]
  rw [hsum, conv_comm (fun j ↦ lucasVZ (2 * x) 1 (r * j)) (fun j ↦ lucasUZ (2 * x) 1 (r * j)) n,
    conv_lucasUZ_lucasVZ one_ne_zero r n, chebU_sub_one_eq]

/-- **Corollary 3, Example 2 (repaired `main.tex:320`, quotient form).**
`∑_{k=0}^n t_{rk}(x) u_{r(n-k)-1}(x) = ((n + 1) / 2) u_{rn-1}(x)`. -/
theorem conv_chebT_chebU_sub_one_div (r : ℤ) (x : K) (n : ℕ) :
    ∑ k ∈ range (n + 1), chebT (r * k) x * chebU (r * (n - k : ℕ) - 1) x =
      ((n + 1 : K) / 2) * chebU (r * n - 1) x := by
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  rw [conv_chebT_chebU_sub_one]
  field_simp

/-- **Corollary 4, Example 2 (`main.tex:358`).** Chebyshev `t_{rk}`
self-convolution:
`2 u_{r-1}(x) ∑_{k=0}^n t_{rk}(x) t_{r(n-k)}(x) = (n + 1) u_{r-1}(x) t_{rn}(x) + u_{rn+r-1}(x)`. -/
theorem self_conv_chebT (r : ℤ) (x : K) (n : ℕ) :
    2 * chebU (r - 1) x * ∑ k ∈ range (n + 1), chebT (r * k) x * chebT (r * (n - k : ℕ)) x =
      (n + 1 : K) * chebU (r - 1) x * chebT (r * n) x + chebU (r * n + r - 1) x := by
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  calc
    2 * (2 * chebU (r - 1) x * ∑ k ∈ range (n + 1), chebT (r * k) x * chebT (r * (n - k : ℕ)) x)
      = lucasUZ (2 * x) 1 r *
          (4 * ∑ k ∈ range (n + 1), chebT (r * k) x * chebT (r * (n - k : ℕ)) x) := by
          rw [chebU_sub_one_eq]; ring
    _ = (n + 1 : K) * lucasUZ (2 * x) 1 r * lucasVZ (2 * x) 1 (r * n) +
          2 * lucasUZ (2 * x) 1 (r * (n + 1 : ℕ)) := by
          rw [four_mul_sum_chebT_sq, self_conv_lucasVZ one_ne_zero r n]
    _ = 2 * ((n + 1 : K) * chebU (r - 1) x * chebT (r * n) x + chebU (r * n + r - 1) x) := by
          rw [← chebU_sub_one_eq, ← two_mul_chebT_eq_lucasVZ, ← chebU_mul_add_sub_one_eq]; ring

/-- **Corollary 4, Example 2 (`main.tex:362`).** Chebyshev `u_{rk}`
self-convolution:
`2 (x^2 - 1) u_{r-1}(x) ∑_{k=0}^n u_{rk}(x) u_{r(n-k)}(x) =
  (n + 1) u_{r-1}(x) t_{rn+2}(x) - u_{rn+r-1}(x)`. -/
theorem self_conv_chebU (r : ℤ) (x : K) (n : ℕ) :
    2 * (x ^ 2 - 1) * chebU (r - 1) x *
        ∑ k ∈ range (n + 1), chebU (r * k) x * chebU (r * (n - k : ℕ)) x =
      (n + 1 : K) * chebU (r - 1) x * chebT (r * n + 2) x - chebU (r * n + r - 1) x := by
  have h1 : (1 : K) ≠ 0 := one_ne_zero
  let U : ℤ → K := lucasUZ (2 * x) 1
  let V : ℤ → K := lucasVZ (2 * x) 1
  have hterm : ∀ k : ℕ, 4 * (chebU (r * k) x * chebU (r * (n - k : ℕ)) x) =
      4 * x ^ 2 * (U (r * k) * U (r * (n - k : ℕ))) +
        2 * x * (U (r * k) * V (r * (n - k : ℕ)) + V (r * k) * U (r * (n - k : ℕ))) +
        V (r * k) * V (r * (n - k : ℕ)) := by
    intro k
    have ha : 2 * chebU (r * k) x = 2 * x * U (r * k) + V (r * k) := by
      rw [chebU_eq_lucasUZ]; exact two_mul_lucasUZ_add_one h1 (r * k)
    have hb : 2 * chebU (r * (n - k : ℕ)) x =
        2 * x * U (r * (n - k : ℕ)) + V (r * (n - k : ℕ)) := by
      rw [chebU_eq_lucasUZ]; exact two_mul_lucasUZ_add_one h1 (r * (n - k : ℕ))
    calc
      4 * (chebU (r * k) x * chebU (r * (n - k : ℕ)) x)
        = (2 * chebU (r * k) x) * (2 * chebU (r * (n - k : ℕ)) x) := by ring
      _ = 4 * x ^ 2 * (U (r * k) * U (r * (n - k : ℕ))) +
            2 * x * (U (r * k) * V (r * (n - k : ℕ)) + V (r * k) * U (r * (n - k : ℕ))) +
            V (r * k) * V (r * (n - k : ℕ)) := by rw [ha, hb]; ring
  have huu : 4 * (x ^ 2 - 1) * U r * (∑ k ∈ range (n + 1), U (r * k) * U (r * (n - k : ℕ))) =
      (n + 1 : K) * U r * V (r * n) - 2 * U (r * (n + 1 : ℕ)) := by
    have h := self_conv_lucasUZ (p := 2 * x) h1 r n
    have hd : (2 * x) ^ 2 - 4 * (1 : K) = 4 * (x ^ 2 - 1) := by ring
    rwa [hd, mul_comm (U r) (4 * (x ^ 2 - 1))] at h
  have huv2 : (∑ k ∈ range (n + 1), V (r * k) * U (r * (n - k : ℕ))) = (n + 1 : K) * U (r * n) := by
    rw [conv_comm (fun j ↦ V (r * j)) (fun j ↦ U (r * j)) n]; exact conv_lucasUZ_lucasVZ h1 r n
  have htn2 : 2 * chebT (r * n + 2) x =
      4 * x * (x ^ 2 - 1) * U (r * n) + (2 * x ^ 2 - 1) * V (r * n) := by
    rw [two_mul_chebT_eq_lucasVZ]
    have hv2 : lucasVZ (2 * x) 1 (r * n + 2) =
        2 * x * lucasVZ (2 * x) 1 (r * n + 1) - lucasVZ (2 * x) 1 (r * n) := by
      rw [lucasVZ_add_two (p := 2 * x) h1 (r * n)]; ring
    have hv1 : lucasVZ (2 * x) 1 (r * n + 1) = 2 * x * U (r * n + 1) - 2 * U (r * n) := by
      simpa only [add_sub_cancel_right, mul_one] using
        lucasVZ_eq_mul_sub (p := 2 * x) h1 (r * n + 1)
    have hu1 : 2 * U (r * n + 1) = 2 * x * U (r * n) + lucasVZ (2 * x) 1 (r * n) :=
      two_mul_lucasUZ_add_one h1 (r * n)
    change lucasVZ (2 * x) 1 (r * n + 2) =
      4 * x * (x ^ 2 - 1) * U (r * n) + (2 * x ^ 2 - 1) * lucasVZ (2 * x) 1 (r * n)
    linear_combination hv2 + 2 * x * hv1 + 2 * x ^ 2 * hu1
  have h8 : (8 : K) ≠ 0 := by
    have h4 : (4 : K) ≠ 0 := by
      have h := mul_ne_zero (two_ne_zero (α := K)) (two_ne_zero (α := K))
      norm_num at h; exact h
    rw [show (8 : K) = 2 * 4 by norm_num]; exact mul_ne_zero two_ne_zero h4
  apply mul_left_cancel₀ h8
  calc
    8 * (2 * (x ^ 2 - 1) * chebU (r - 1) x *
          ∑ k ∈ range (n + 1), chebU (r * k) x * chebU (r * (n - k : ℕ)) x)
      = 4 * (x ^ 2 - 1) * U r *
          ∑ k ∈ range (n + 1), 4 * (chebU (r * k) x * chebU (r * (n - k : ℕ)) x) := by
          rw [chebU_sub_one_eq, ← mul_sum]; ring
    _ = 4 * x ^ 2 * (4 * (x ^ 2 - 1) * U r *
            ∑ k ∈ range (n + 1), U (r * k) * U (r * (n - k : ℕ))) +
          2 * x * (4 * (x ^ 2 - 1) * U r) *
            ((∑ k ∈ range (n + 1), U (r * k) * V (r * (n - k : ℕ))) +
              ∑ k ∈ range (n + 1), V (r * k) * U (r * (n - k : ℕ))) +
          4 * (x ^ 2 - 1) * (U r * ∑ k ∈ range (n + 1), V (r * k) * V (r * (n - k : ℕ))) := by
          simp_rw [hterm, sum_add_distrib, ← mul_sum]; rw [sum_add_distrib]; ring
    _ = 4 * ((n + 1 : K) * U r *
            (4 * x * (x ^ 2 - 1) * U (r * n) + (2 * x ^ 2 - 1) * V (r * n)) -
          2 * U (r * (n + 1 : ℕ))) := by
          rw [huu, conv_lucasUZ_lucasVZ h1 r n, huv2, self_conv_lucasVZ h1 r n]; ring
    _ = 8 * ((n + 1 : K) * chebU (r - 1) x * chebT (r * n + 2) x - chebU (r * n + r - 1) x) := by
          dsimp only [U]
          rw [← htn2, ← chebU_sub_one_eq, ← chebU_mul_add_sub_one_eq]; ring

/-- **Corollary 5, Example 2 (repaired `main.tex:390`).** Even-index Chebyshev convolution:
`∑_{k=0}^n t_{2rk}(x) u_{2r(n-k)-1}(x) = (n + 1) t_{rn}(x) u_{rn-1}(x)`. -/
theorem conv_chebT_chebU_even_sub_one (r : ℤ) (x : K) (n : ℕ) :
    ∑ k ∈ range (n + 1), chebT (2 * r * k) x * chebU (2 * r * (n - k : ℕ) - 1) x =
      (n + 1 : K) * chebT (r * n) x * chebU (r * n - 1) x := by
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  have hsum : (2 * ∑ k ∈ range (n + 1),
        chebT (2 * r * k) x * chebU (2 * r * (n - k : ℕ) - 1) x) =
      ∑ k ∈ range (n + 1),
        lucasUZ (2 * x) 1 (2 * r * (n - k : ℕ)) * lucasVZ (2 * x) 1 (2 * r * k) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, two_mul_chebT_eq_lucasVZ, chebU_sub_one_eq, mul_comm]
  rw [hsum, conv_lucasUZ_lucasVZ_even one_ne_zero r n, ← two_mul_chebT_eq_lucasVZ,
    chebU_sub_one_eq]
  ring

/-- **Corollary 6, Example 2 (`main.tex:415`, division-free form).** Even-index Chebyshev `t_{2rk}`
self-convolution:
`2 u_{2r-1}(x) ∑_{k=0}^n t_{2rk}(x) t_{2r(n-k)}(x) =
  u_{2r-1}(x) (n + 1) (2 t_{rn}(x)^2 - 1) + u_{2r(n+1)-1}(x)`. -/
theorem conv_chebT_even (r : ℤ) (x : K) (n : ℕ) :
    2 * chebU (2 * r - 1) x *
        ∑ k ∈ range (n + 1), chebT (2 * r * k) x * chebT (2 * r * (n - k : ℕ)) x =
      chebU (2 * r - 1) x * ((n + 1 : K) * (2 * chebT (r * n) x ^ 2 - 1)) +
        chebU (2 * r * (n + 1 : ℕ) - 1) x := by
  have hsq : lucasVZ (2 * x) 1 (r * n) ^ 2 - 2 * (1 : K) ^ (r * n) =
      2 * (2 * chebT (r * n) x ^ 2 - 1) := by
    rw [← two_mul_chebT_eq_lucasVZ, one_zpow]; ring
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  calc
    2 * (2 * chebU (2 * r - 1) x *
          ∑ k ∈ range (n + 1), chebT (2 * r * k) x * chebT (2 * r * (n - k : ℕ)) x)
      = lucasUZ (2 * x) 1 (2 * r) *
          (4 * ∑ k ∈ range (n + 1), chebT (2 * r * k) x * chebT (2 * r * (n - k : ℕ)) x) := by
          rw [chebU_sub_one_eq]; ring
    _ = lucasUZ (2 * x) 1 (2 * r) *
          ((n + 1 : K) * (lucasVZ (2 * x) 1 (r * n) ^ 2 - 2 * (1 : K) ^ (r * n))) +
          2 * lucasUZ (2 * x) 1 (2 * r * (n + 1 : ℕ)) := by
          rw [four_mul_sum_chebT_sq, conv_lucasVZ_even one_ne_zero r n]
    _ = 2 * (chebU (2 * r - 1) x * ((n + 1 : K) * (2 * chebT (r * n) x ^ 2 - 1)) +
          chebU (2 * r * (n + 1 : ℕ) - 1) x) := by
          rw [hsq, ← chebU_sub_one_eq, ← chebU_sub_one_eq]; ring

/-- **Corollary 6, Example 2 (`main.tex:415`, quotient form).** When `u_{2r-1}(x) ≠ 0`,
`∑_{k=0}^n t_{2rk}(x) t_{2r(n-k)}(x) =
  (n + 1) (t_{rn}(x)^2 - 1 / 2) + (1 / 2) (u_{2r(n+1)-1}(x) / u_{2r-1}(x))`. -/
theorem conv_chebT_even_div (r : ℤ) {x : K} (hu : chebU (2 * r - 1) x ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), chebT (2 * r * k) x * chebT (2 * r * (n - k : ℕ)) x =
      (n + 1 : K) * (chebT (r * n) x ^ 2 - 1 / 2) +
        (1 / 2 : K) * (chebU (2 * r * (n + 1 : ℕ) - 1) x / chebU (2 * r - 1) x) := by
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hu)
  rw [conv_chebT_even r x n]
  field_simp [hu]

end ChebyshevConvolutions

end Papers.arxiv_2409_14358
