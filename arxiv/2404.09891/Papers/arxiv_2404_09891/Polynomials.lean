module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadia Na Li, Wenchang Chu, "Convolution
   Identities of Stirling Numbers", arXiv:2404.09891 (v1), https://arxiv.org/abs/2404.09891v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.RingTheory.Binomial

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stenlund's Bivariate Polynomials and Li--Chu's Extended Polynomial Sequence

This module formalizes Section 1 of Nadia Na Li and Wenchang Chu, *Convolution Identities of
Stirling Numbers* (`arXiv:2404.09891v1`), defining Stenlund's bivariate sequence
$\{P_n(x, z)\}_{n \in \mathbb{N}}$ and Li--Chu's three-parameter sequence
$\{Q_n(x, y, \lambda)\}_{n \in \mathbb{N}_0}$ over arbitrary commutative binomial rings $R$,
proving their recurrence characterizations, deriving the explicit closed forms of $Q_1, Q_2, Q_3$
over characteristic-zero fields, and establishing the specialization identity
$P_{n+1}(x, z) = x\, Q_n(x, -z, -1 - z)$.

## Main declarations

- `Papers.arxiv_2404_09891.stenlundP`: Stenlund's bivariate polynomial sequence $P_n(x, z)$
  defined by the linear recurrence.
- `Papers.arxiv_2404_09891.stirlingQ`: Li--Chu's three-parameter polynomial sequence
  $Q_n(x, y, \lambda)$ defined by the linear recurrence.
- `Papers.arxiv_2404_09891.stirlingQ_one`, `Papers.arxiv_2404_09891.stirlingQ_two`,
  `Papers.arxiv_2404_09891.stirlingQ_three`: explicit closed forms of $Q_1, Q_2, Q_3$ over
  characteristic-zero fields.
- `Papers.arxiv_2404_09891.stenlundP_succ_eq_mul_stirlingQ`: specialization identity
  $P_{n+1}(x, z) = x\, Q_n(x, -z, -1 - z)$ for all $n \in \mathbb{N}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2404.09891v1`, Section 1):

- `\label{P-rr}` (lines 481--484): `stenlundP`, `stenlundP_zero`, `stenlundP_one`,
  `stenlundP_succ_succ`, `stenlundP_succ`.
- `\label{Q-rr}` (lines 495--499): `stirlingQ`, `stirlingQ_zero`, `stirlingQ_succ`,
  `stirlingQ_succ_range`.
- Unlabelled evaluations (lines 501--504): `stirlingQ_one`, `stirlingQ_two`, `stirlingQ_three`,
  `stirlingQ_small_values_rat`.
- Unlabelled specialization remark (lines 506--508): `stenlundP_succ_eq_mul_stirlingQ`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2404_09891

/-! ### Stenlund's bivariate polynomial sequence $P_n(x, z)$ -/

section StenlundP

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- Stenlund's bivariate sequence $P_n(x, z)$ over a commutative binomial ring $R$ (with
$P_0(x, z) = 0$ outside the positive-index domain $\mathbb{N}$), defined recursively for $n \ge 1$
by $P_1(x, z) = x$ and
$P_{n+1}(x, z) = x \binom{n+z}{n} - x \sum_{m=1}^{n} \binom{n-m+z}{n-m+1} P_m(x, z)$. -/
def stenlundP : ℕ → R → R → R
  | 0, _, _ => 0
  | 1, x, _ => x
  | n + 2, x, z =>
      x * Ring.choose ((n + 1 : ℕ) + z) (n + 1) -
        x * ∑ m ∈ (Finset.Icc 1 (n + 1)).attach,
          Ring.choose (((n + 1 - m.1 : ℕ) : R) + z) (n + 1 - m.1 + 1) * stenlundP m.1 x z
decreasing_by
  have hm : m.1 ≤ n + 1 := (Finset.mem_Icc.mp m.2).2
  omega

/-- Guard value $P_0(x, z) = 0$ at $n = 0$. -/
@[simp]
theorem stenlundP_zero (x z : R) : stenlundP 0 x z = 0 := by
  simp [stenlundP]

/-- Initial value $P_1(x, z) = x$. -/
@[simp]
theorem stenlundP_one (x z : R) : stenlundP 1 x z = x := by
  simp [stenlundP]

/-- Recurrence relation for $P_{n+2}(x, z)$. -/
theorem stenlundP_succ_succ (n : ℕ) (x z : R) :
    stenlundP (n + 2) x z =
      x * Ring.choose ((n + 1 : ℕ) + z) (n + 1) -
        x * ∑ m ∈ Finset.Icc 1 (n + 1),
          Ring.choose (((n + 1 - m : ℕ) : R) + z) (n + 1 - m + 1) * stenlundP m x z := by
  rw [stenlundP]
  congr 2
  exact Finset.sum_attach (Finset.Icc 1 (n + 1))
    (fun m ↦ Ring.choose (((n + 1 - m : ℕ) : R) + z) (n + 1 - m + 1) * stenlundP m x z)

/-- Unified recurrence relation for $P_{n+1}(x, z)$ valid for all $n \in \mathbb{N}$ (when $n = 0$,
the sum over `Icc 1 0` is empty and $\binom{z}{0} = 1$). -/
theorem stenlundP_succ (n : ℕ) (x z : R) :
    stenlundP (n + 1) x z =
      x * Ring.choose ((n : R) + z) n -
        x * ∑ m ∈ Finset.Icc 1 n,
          Ring.choose (((n - m : ℕ) : R) + z) (n - m + 1) * stenlundP m x z := by
  cases n with
  | zero => simp
  | succ n => rw [stenlundP_succ_succ]

end StenlundP

/-! ### Li--Chu's three-parameter polynomial sequence $Q_n(x, y, \lambda)$ -/

section StirlingQ

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- Li--Chu's three-parameter polynomial sequence $Q_n(x, y, \lambda)$ over a commutative binomial
ring $R$, defined recursively by $Q_0 = 1$ and
$Q_n = \binom{\lambda}{n}(-1)^n - x \sum_{k=1}^{n} (-1)^k \binom{y}{k} Q_{n-k}$ for $n \ge 1$. -/
def stirlingQ : ℕ → R → R → R → R
  | 0, _, _, _ => 1
  | n + 1, x, y, lam =>
      Ring.choose lam (n + 1) * (-1 : R) ^ (n + 1) -
        x * ∑ k ∈ (Finset.Icc 1 (n + 1)).attach,
          (-1 : R) ^ k.1 * Ring.choose y k.1 * stirlingQ (n + 1 - k.1) x y lam
decreasing_by
  have hk : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
  omega

/-- Initial value $Q_0(x, y, \lambda) = 1$. -/
@[simp]
theorem stirlingQ_zero (x y lam : R) : stirlingQ 0 x y lam = 1 := by
  simp [stirlingQ]

/-- Recurrence relation for $Q_{n+1}(x, y, \lambda)$. -/
theorem stirlingQ_succ (n : ℕ) (x y lam : R) :
    stirlingQ (n + 1) x y lam =
      Ring.choose lam (n + 1) * (-1 : R) ^ (n + 1) -
        x * ∑ k ∈ Finset.Icc 1 (n + 1),
          (-1 : R) ^ k * Ring.choose y k * stirlingQ (n + 1 - k) x y lam := by
  rw [stirlingQ]
  congr 2
  exact Finset.sum_attach (Finset.Icc 1 (n + 1))
    (fun k ↦ (-1 : R) ^ k * Ring.choose y k * stirlingQ (n + 1 - k) x y lam)

/-- Recurrence relation for $Q_{n+1}(x, y, \lambda)$ indexed over `Finset.range (n + 1)` via
$j = k - 1 \in \{0, \dots, n\}$. -/
theorem stirlingQ_succ_range (n : ℕ) (x y lam : R) :
    stirlingQ (n + 1) x y lam =
      Ring.choose lam (n + 1) * (-1 : R) ^ (n + 1) -
        x * ∑ j ∈ Finset.range (n + 1),
          (-1 : R) ^ (j + 1) * Ring.choose y (j + 1) * stirlingQ (n - j) x y lam := by
  rw [stirlingQ_succ]
  congr 2
  refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    simp only [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro j hj
    refine ⟨j + 1, ?_, by omega⟩
    simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
    omega
  · intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    have hdiff : n + 1 - k = n - (k - 1) := by omega
    rw [hsub, hdiff]

end StirlingQ

/-! ### Explicit evaluations of $Q_1, Q_2, Q_3$ over characteristic-zero fields -/

section SmallValues

variable {K : Type*} [Field K] [CharZero K]

private lemma choose_two_eq_div (r : K) :
    Ring.choose r 2 = r * (r - 1) / 2 := by
  rw [eq_div_iff (two_ne_zero : (2 : K) ≠ 0)]
  have h := Ring.descPochhammer_eq_factorial_smul_choose r 2
  rw [show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_right, descPochhammer_one,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast] at h
  simp only [npow_one, npow_zero, one_smul, nsmul_eq_mul] at h
  norm_num at h
  linear_combination h.symm

private lemma choose_three_eq_div (r : K) :
    Ring.choose r 3 = r * (r - 1) * (r - 2) / 6 := by
  rw [eq_div_iff (by norm_num : (6 : K) ≠ 0)]
  have h := Ring.descPochhammer_eq_factorial_smul_choose r 3
  rw [show (3 : ℕ) = 2 + 1 from rfl, descPochhammer_succ_right,
    show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_right, descPochhammer_one,
    Polynomial.smeval_mul, Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast, Polynomial.smeval_natCast] at h
  simp only [npow_one, npow_zero, one_smul, Nat.factorial, Nat.succ_eq_add_one,
    nsmul_eq_mul] at h
  norm_num at h
  linear_combination h.symm

/-- First term $Q_1(x, y, \lambda) = x y - \lambda$ over any characteristic-zero field. -/
theorem stirlingQ_one (x y lam : K) :
    stirlingQ 1 x y lam = x * y - lam := by
  rw [stirlingQ_succ 0]
  simp only [Finset.Icc_self, Finset.sum_singleton, tsub_self, stirlingQ_zero, pow_one, mul_one]
  rw [Ring.choose_one_right, Ring.choose_one_right]
  ring

/-- Second term
$Q_2(x, y, \lambda) = \frac{xy}{2}(1 - y + 2xy) - \frac{\lambda}{2}(1 - \lambda + 2xy)$
over any characteristic-zero field. -/
theorem stirlingQ_two (x y lam : K) :
    stirlingQ 2 x y lam =
      x * y / 2 * (1 - y + 2 * x * y) - lam / 2 * (1 - lam + 2 * x * y) := by
  rw [stirlingQ_succ 1, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self,
    Finset.sum_singleton]
  simp only [show 2 - 1 = 1 from rfl, tsub_self, stirlingQ_one, stirlingQ_zero,
    Ring.choose_one_right, pow_one, mul_one]
  rw [choose_two_eq_div, choose_two_eq_div]
  ring

/-- Third term
$Q_3(x, y, \lambda) = \frac{xy}{6}(y - 1)(y - 2) - \frac{\lambda}{6}(\lambda - 1)(\lambda - 2)
  - x y (1 - y + x y)(\lambda - x y) + \frac{\lambda x y}{2}(\lambda - y)$
over any characteristic-zero field. -/
theorem stirlingQ_three (x y lam : K) :
    stirlingQ 3 x y lam =
      x * y / 6 * (y - 1) * (y - 2) - lam / 6 * (lam - 1) * (lam - 2) -
        x * y * (1 - y + x * y) * (lam - x * y) + lam * x * y / 2 * (lam - y) := by
  rw [stirlingQ_succ 2, Finset.sum_Icc_succ_top (by omega : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  simp only [show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl, tsub_self,
    stirlingQ_two, stirlingQ_one, stirlingQ_zero, Ring.choose_one_right, pow_one, mul_one]
  rw [choose_two_eq_div, choose_three_eq_div, choose_three_eq_div]
  ring

/-- Non-vacuity witness on `ℚ`: concrete evaluations of $Q_1, Q_2, Q_3$ at
$(x, y, \lambda) = (2, 3, 5)$. -/
theorem stirlingQ_small_values_rat :
    stirlingQ (1 : ℕ) (2 : ℚ) 3 5 = 1 ∧
      stirlingQ (2 : ℕ) (2 : ℚ) 3 5 = 10 ∧
      stirlingQ (3 : ℕ) (2 : ℚ) 3 5 = 46 := by
  rw [stirlingQ_one, stirlingQ_two, stirlingQ_three]
  norm_num

end SmallValues

/-! ### Specialization to Stenlund's polynomial sequence $P_{n+1}(x, z)$ -/

section Specialization

variable {R : Type*} [CommRing R] [BinomialRing R]

private lemma choose_neg_sub_one_mul_neg_one_pow (z : R) (n : ℕ) :
    Ring.choose (-1 - z) n * (-1 : R) ^ n = Ring.choose ((n : R) + z) n := by
  have h1 : (-1 - z : R) = -(1 + z) := by ring
  rw [h1, Ring.choose_neg]
  simp only [Units.smul_def, Int.cast_negOnePow_natCast, zsmul_eq_mul]
  rw [mul_right_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  congr 1
  ring

private lemma neg_one_pow_mul_choose_neg (z : R) (k : ℕ) :
    (-1 : R) ^ k * Ring.choose (-z) k = Ring.choose (((k - 1 : ℕ) : R) + z) k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Ring.choose_neg]
    simp only [Units.smul_def, Int.cast_negOnePow_natCast, zsmul_eq_mul, Nat.add_sub_cancel]
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    congr 1
    push_cast
    ring

/-- Specialization relation $P_{n+1}(x, z) = x\, Q_n(x, -z, -1 - z)$ for all $n \in \mathbb{N}$
over any commutative binomial ring $R$. -/
theorem stenlundP_succ_eq_mul_stirlingQ (n : ℕ) (x z : R) :
    stenlundP (n + 1) x z = x * stirlingQ n x (-z) (-1 - z) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simp [stenlundP_one, stirlingQ_zero]
    | succ n =>
      rw [stenlundP_succ, stirlingQ_succ, mul_sub,
        choose_neg_sub_one_mul_neg_one_pow z (n + 1)]
      congr 1
      have hsum :
          ∑ m ∈ Finset.Icc 1 (n + 1),
              Ring.choose (((n + 1 - m : ℕ) : R) + z) (n + 1 - m + 1) * stenlundP m x z =
            x * ∑ k ∈ Finset.Icc 1 (n + 1),
              (-1 : R) ^ k * Ring.choose (-z) k * stirlingQ (n + 1 - k) x (-z) (-1 - z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun m _ ↦ n + 2 - m) ?_ ?_ ?_ ?_
        · intro m hm
          simp only [Finset.mem_Icc] at hm ⊢
          omega
        · intro m₁ hm₁ m₂ hm₂ h
          simp only [Finset.mem_Icc] at hm₁ hm₂
          omega
        · intro k hk
          refine ⟨n + 2 - k, ?_, ?_⟩
          · simp only [Finset.mem_Icc] at hk ⊢
            omega
          · simp only [Finset.mem_Icc] at hk
            omega
        · intro m hm
          simp only [Finset.mem_Icc] at hm
          have hm1 : 1 ≤ m := hm.1
          have hm_sub : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
          have hlt : m - 1 < n + 1 := by omega
          have hk_sub : n + 2 - m - 1 = n + 1 - m := by omega
          have hq_idx : n + 1 - (n + 2 - m) = m - 1 := by omega
          have harg : n + 1 - m + 1 = n + 2 - m := by omega
          rw [neg_one_pow_mul_choose_neg z (n + 2 - m), hk_sub, hq_idx]
          conv_lhs => rw [hm_sub, ih (m - 1) hlt, ← hm_sub]
          rw [harg]
          ring
      rw [hsum]

end Specialization

end Papers.arxiv_2404_09891
